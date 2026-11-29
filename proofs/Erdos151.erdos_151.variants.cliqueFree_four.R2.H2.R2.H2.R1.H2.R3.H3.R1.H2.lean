import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1

/-!
Credit: @shawnveltman. This proof discharges the no-full critical-core leaf
at order 64 using the corrected compatible-outsider count, the restricted
triangle-rank inequality, the eight-vertex link structure, and checked
nine-vertex port certificates.

The inherited parent machinery retains its credits to @SanskarX10,
@Exten298, @divmxnd0x, @tameraktasTU, @FelixDou, and the other contributors
credited there. The public parent helpers are reused without repeating
their seven-vertex certificate. Every finite certificate below is checked
in Lean's kernel.
-/



section ParentFoundationSource


/-! Compact compatibility layer for the order-64 branches.  Definitions keep
Threshold13Base's API; inherited proofs are applications of the public exports
in the parent R3.  The seven-vertex certificate data is not copied here.
Credits remain with the parent reduction and its cited contributors. -/


 


open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
def Good {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false

theorem double_common {n : ℕ} (C : SimpleGraph (Fin n))
    (bad : ¬ ∃ c, Good C c)
    (del : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c)
    (a b : Fin n) (hab : C.Adj a b) :
    ∃ w z : Fin n, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
  exact Erdos151.Pack_FullNeighborhood_double_common C bad del a b hab

end FullNeighborhood


namespace Clique151Pivot
open Finset SimpleGraph
open scoped Classical

def Bare {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

def Good {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
   ∀ a ∈ U, ∀ b ∈ U, ¬ Bare G a b

noncomputable def pivot {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
  classical exact G.Adj x s ∧ Good G (insert x (S.erase s))

noncomputable def cost {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
  classical exact (S.filter (G.Adj x)).card + (S.filter (Bare G x)).card

end Clique151Pivot

open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot


lemma free_of_neighbor_subset {V : Type} {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  exact Erdos151.Pack_Clique151Pivot_free_of_neighbor_subset hS

lemma not_four_clique {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  exact Erdos151.Pack_Clique151Pivot_not_four_clique hG hva hvb hvc hab hac hbc

lemma free_iff_no_tri_no_lone {V : Type} {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (S : Finset V) :
    (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  exact Erdos151.Pack_Clique151Pivot_free_iff_no_tri_no_lone hG S

lemma good_iff_free {V : Type} {G : SimpleGraph V} (hg : G.CliqueFree 4) (U : Finset V) :
    Good G U ↔ ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ U := by
  exact Erdos151.Pack_Clique151Pivot_good_iff_free hg U

lemma good_neighborhood {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (v : Fin n) : Good G (G.neighborFinset v) := by
  exact Erdos151.Pack_Clique151Pivot_good_neighborhood G hg v

end Clique151Pivot

open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot

lemma bare_symm {V : Type} {G : SimpleGraph V} {a b : V}
    (h : Bare G a b) : Bare G b a := by
  exact Erdos151.Pack_Clique151Pivot_bare_symm h

lemma good_insert_iff {V : Type} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x : V) :
    Good G (insert x R) ↔ Good G R ∧ (∀ a ∈ R, ¬ Bare G x a) ∧
      (∀ a ∈ R, ∀ b ∈ R, G.Adj x a → G.Adj x b → ¬ G.Adj a b) := by
  exact Erdos151.Pack_Clique151Pivot_good_insert_iff G R x

lemma good_pair {V : Type} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x y : V)
    (hx : Good G (insert x R)) (hy : Good G (insert y R))
    (hb : ¬Bare G x y) (ht : ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    Good G (insert x (insert y R)) := by
  exact Erdos151.Pack_Clique151Pivot_good_pair G R x y hx hy hb ht

lemma not_pair {V : Type} [DecidableEq V] (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S) :
    ¬Good G (insert x (insert y (S.erase s))) := by
  exact Erdos151.Pack_Clique151Pivot_not_pair G hd hm hx hy hne hs

lemma co_pivot_adj {V : Type} (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
    (px : pivot G S x s) (py : pivot G S y s) : G.Adj x y := by
  exact Erdos151.Pack_Clique151Pivot_co_pivot_adj G hd hm hx hy hne hs px py

lemma co_pivot_link {V : Type} (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
    (px : pivot G S x s) (py : pivot G S y s) :
    ∃ z ∈ S.erase s, G.Adj x z ∧ G.Adj y z := by
  exact Erdos151.Pack_Clique151Pivot_co_pivot_link G hd hm hx hy hne hs px py

lemma fiber_cap {V : Type} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {s : V} (hs : s∈S) : (X.filter (pivot G S · s)).card ≤ 2 := by
  convert Erdos151.Pack_Clique151Pivot_fiber_cap G hg hd hm hs using 1 <;> congr

lemma fiber_exclusive {V : Type} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
    (hS : Good G S) (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x s : V} (hx : x∈X) (hc : cost G S x = 2) (hs : s∈S)
    (px : pivot G S x s) : (X.filter (pivot G S · s)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  suffices h : ∀ y ∈ X.filter (pivot G S · s), y = x by
    exact fun a ha b hb => (h a ha).trans (h b hb).symm
  intro y hy
  by_contra hne
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  have hxy := co_pivot_adj G hd hm hx hy (Ne.symm hne) hs px py
  obtain ⟨z,hz,hxz,hyz⟩ := co_pivot_link G hd hm hx hy (Ne.symm hne) hs px py
  have hzs := ne_of_mem_erase hz
  have hzn := mem_of_mem_erase hz
  have hno : ¬ G.Adj s z := fun hsz => not_four_clique hg hxy px.1 hxz py.1 hyz hsz
  let T := S.filter (G.Adj x)
  have hsub : ({s,z} : Finset V) ⊆ T := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact mem_filter.mpr ⟨hs,px.1⟩
    · exact mem_filter.mpr ⟨hzn,hxz⟩
  have h2 := card_le_card hsub
  rw [card_pair (Ne.symm hzs)] at h2
  change T.card + (S.filter (Bare G x)).card = 2 at hc
  have hcT : T = {s,z} := (eq_of_subset_of_card_le hsub (by rw [card_pair (Ne.symm hzs)]; omega)).symm
  have hb0 : S.filter (Bare G x) = ∅ := card_eq_zero.mp (by omega)
  have hgood : Good G (insert x S) := by
    apply (good_insert_iff ..).mpr
    refine ⟨hS,?_,?_⟩
    · intro a ha hba
      have hmem : a ∈ S.filter (Bare G x) := mem_filter.mpr ⟨ha,hba⟩
      simpa [hb0] using hmem
    · intro a ha b hb hxa hxb hab
      have haT : a ∈ T := mem_filter.mpr ⟨ha,hxa⟩
      have hbT : b ∈ T := mem_filter.mpr ⟨hb,hxb⟩
      rw [hcT] at haT hbT
      simp only [mem_insert,mem_singleton] at haT hbT
      rcases haT with rfl|rfl <;> rcases hbT with rfl|rfl
      all_goals first | exact hab.ne rfl | exact hno hab | exact hno hab.symm
  have h := hm _ hgood
  rw [card_insert_of_notMem (fun hxS => disjoint_left.mp hd hxS hx)] at h
  omega

end Clique151Pivot


namespace Clique151Pivot
open Finset SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {x : V}

theorem low_bare_symm {a b : V} (h : Bare G a b) : Bare G b a := by
  exact Erdos151.Pack_Clique151Pivot_low_bare_symm h

theorem low_good_insert (hS : Good G S)
    (hB : ∀ a ∈ S, ¬ Bare G x a)
    (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → ¬ G.Adj a b) :
    Good G (insert x S) := by
  exact Erdos151.Pack_Clique151Pivot_low_good_insert hS hB hT

theorem low_pivot (hS : Good G S) {s : V} (hadj : G.Adj x s)
    (hB : ∀ a ∈ S, Bare G x a → a = s)
    (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → G.Adj a b → a = s ∨ b = s) :
    pivot G S x s := by
  exact Erdos151.Pack_Clique151Pivot_low_pivot hS hadj hB hT

theorem low_and_cover (hS : Good G S) (hfail : ¬ Good G (insert x S)) :
    2 ≤ cost G S x ∧ (cost G S x ≤ 3 → ∃ s ∈ S, pivot G S x s) := by
  classical
  let N := S.filter (G.Adj x)
  let B := S.filter (Bare G x)
  have nmem {a} : a ∈ N ↔ a ∈ S ∧ G.Adj x a := mem_filter
  have bmem {a} : a ∈ B ↔ a ∈ S ∧ Bare G x a := mem_filter
  have sub : B ⊆ N := fun a ha => nmem.mpr ⟨(bmem.mp ha).1,(bmem.mp ha).2.1⟩
  have subcard := card_le_card sub
  change 2 ≤ N.card+B.card ∧ (_ → _)
  change 2 ≤ N.card+B.card ∧ (N.card+B.card ≤ 3 → _)
  by_cases hB : B.Nonempty
  · obtain ⟨s,hs⟩ := hB
    have hpos := card_pos.mpr (show B.Nonempty from ⟨s,hs⟩)
    refine ⟨by omega, fun hh => ?_⟩
    have buniq := card_le_one.mp (show B.card ≤ 1 by omega)
    refine ⟨s,(bmem.mp hs).1, low_pivot hS (bmem.mp hs).2.1 (fun a ha hb => buniq _ (bmem.mpr ⟨ha,hb⟩) _ hs) ?_⟩
    have hsz := card_erase_of_mem (sub hs)
    have uniq := card_le_one.mp (show (N.erase s).card ≤ 1 by omega)
    intro a ha b hb hxa hxb hab
    by_contra! hn
    exact hab.ne (uniq _ (mem_erase.mpr ⟨hn.1,nmem.mpr ⟨ha,hxa⟩⟩) _
      (mem_erase.mpr ⟨hn.2,nmem.mpr ⟨hb,hxb⟩⟩))
  · have nb : ∀ a ∈ S, ¬ Bare G x a := fun a ha hb => hB ⟨a,bmem.mpr ⟨ha,hb⟩⟩
    have ex : ∃ a ∈ N, ∃ b ∈ N, G.Adj a b := by
      by_contra! h
      exact hfail (low_good_insert hS nb fun a ha b hb hxa hxb => h a (nmem.mpr ⟨ha,hxa⟩) b (nmem.mpr ⟨hb,hxb⟩))
    obtain ⟨a,ha,b,hb,hab⟩ := ex
    have hcard : 1 < N.card := one_lt_card.mpr ⟨a,ha,b,hb,hab.ne⟩
    refine ⟨by omega, fun hh => ?_⟩
    have aS := (nmem.mp ha).1
    have bS := (nmem.mp hb).1
    have mk {s : V} (hs : s ∈ N)
        (h : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = s ∨ j = s) : ∃ z ∈ S, pivot G S x z :=
      ⟨s,(nmem.mp hs).1, low_pivot hS (nmem.mp hs).2 (fun i hi hh => (nb i hi hh).elim)
         (fun i hi j hj hxi hxj hij => h i (nmem.mpr ⟨hi,hxi⟩) j (nmem.mpr ⟨hj,hxj⟩) hij)⟩
    by_cases good : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = a ∨ j = a
    · exact mk ha good
    push Not at good
    obtain ⟨i,hi,j,hj,hij,hia,hja⟩ := good
    by_cases hit : ∀ u ∈ N, ∀ w ∈ N, G.Adj u w → u=b ∨ w=b
    · exact mk hb hit
    push Not at hit
    obtain ⟨u,hu,w,hw,huw,hub,hwb⟩ := hit
    have iz : ∃ c ∈ N, c ≠ a ∧ c ≠ b ∧ G.Adj b c := by
      have ac := card_erase_of_mem ha
      have bc := card_erase_of_mem (mem_erase.mpr ⟨hab.ne.symm,hb⟩ : b ∈ N.erase a)
      have unq := card_le_one.mp (show ((N.erase a).erase b).card ≤ 1 by omega)
      by_cases h : i=b
      · subst i; exact ⟨j,hj,hja,hij.ne.symm,hij⟩
      · have h' : j=b := by
          by_contra hn
          exact hij.ne (unq _ (mem_erase.mpr ⟨h,mem_erase.mpr ⟨hia,hi⟩⟩) _
            (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨hja,hj⟩⟩))
        subst j; exact ⟨i,hi,hia,h,hij.symm⟩
    obtain ⟨c,hc,hca,hcb,hbc⟩ := iz
    have eq3 : N = {a,b,c} := by
      refine (eq_of_subset_of_card_le (s := {a,b,c}) (t := N) ?_ ?_).symm
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact ha
        · exact hb
        · exact hc
      · simpa [hab.ne,hca.symm,hcb.symm] using (show N.card ≤ 3 by omega)
    have hu' : u=a ∨ u=c := by simpa [eq3,hub] using hu
    have hw' : w=a ∨ w=c := by simpa [eq3,hwb] using hw
    have hac : G.Adj a c := by
      rcases hu' with rfl|rfl <;> rcases hw' with rfl|rfl
      · exact (G.irrefl huw).elim
      · exact huw
      · exact huw.symm
      · exact (G.irrefl huw).elim
    exact (hS.1 a aS b bS c (nmem.mp hc).1 ⟨hab,hac,hbc⟩).elim

end Clique151Pivot


open Finset
open scoped Classical
namespace Erdos151Pivot

 


theorem pivot_count {V : Type} [DecidableEq V] (S X : Finset V) (cost : V → ℕ)
    (can : V → V → Prop) [DecidableRel can]
    (low : ∀ x ∈ X, 2 ≤ cost x)
    (cover : ∀ x ∈ X, cost x ≤ 3 → ∃ s ∈ S, can x s)
    (capacity : ∀ s ∈ S, (X.filter fun x => can x s).card ≤ 2)
    (exclusive : ∀ x ∈ X, cost x = 2 → ∀ s ∈ S, can x s →
      (X.filter fun y => can y s).card ≤ 1) :
    4 * X.card ≤ 2 * S.card + ∑ x ∈ X, cost x := by
  exact Erdos151.Pack_Erdos151Pivot_pivot_count S X cost can low cover capacity exclusive

end Erdos151Pivot


open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot
theorem neighborhood_cost_lower_general {n d : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ d)
    (v : Fin n) (hv : G.degree v = d) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    4 * X.card ≤ 2 * d + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) := by
  exact Erdos151.Pack_Clique151Pivot_neighborhood_cost_lower_general G hg hno v hv

theorem neighborhood_cost_lower {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (hv : G.degree v = 11) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    4 * X.card ≤ 22 + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) :=
  neighborhood_cost_lower_general G hg hno v hv
end Clique151Pivot


open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood

theorem cost_upper_loss {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (hdeg : ∀ u, G.degree u ≤ 11)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 11) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    (∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220 := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  let T := C.neighborFinset v
  let B (a b : Fin n) := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  change (∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (B x)).card)) +
    (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220
  have hbcomm (a b : Fin n) : B a b ↔ B b a := by
    constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm,fun ⟨z,h₁,h₂⟩ => h' ⟨z,h₂,h₁⟩⟩
  have htranspose (f : Fin n → Fin n → Prop) [DecidableRel f] (hs : ∀ x y, f x y ↔ f y x) :
      (∑ x ∈ X, (S.filter (f x)).card) = ∑ s ∈ S, (X.filter (f s)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [hs x s]
  rw [sum_add_distrib,htranspose G.Adj (G.adj_comm),htranspose B hbcomm,←sum_add_distrib,←sum_add_distrib]
  let f (u : Fin n) := (X.filter (G.Adj u)).card + (X.filter (B u)).card + (S.filter (G.Adj u)).card
  change (∑ u ∈ S, f u) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220
  have hs : S.card = 11 := (G.card_neighborFinset_eq_degree v).trans hd
  have ht : T.card = C.degree v := C.card_neighborFinset_eq_degree v
  have hTS : T ⊆ S := fun _ hu => (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hu))
  have hvX : v ∉ X := fun h => (mem_compl.mp h) (mem_insert_self _ _)
  have hnX (w : Fin n) (hw : w ∈ S) : w ∉ X := fun h => (mem_compl.mp h) (mem_insert_of_mem hw)
  have hmax (u : Fin n) (hu : u ∈ S) :
      (X.filter (G.Adj u)).card + (S.filter (G.Adj u)).card + 1 ≤ G.degree u := by
    let U := (X.filter (G.Adj u)) ∪ (S.filter (G.Adj u))
    have hsub : insert v U ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm
      · rcases mem_union.mp hx with hx | hx <;>
          exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
    have hvS : v ∉ S := by simp [S]
    have hvU : v ∉ U := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hvX (mem_filter.mp h).1
      · exact hvS (mem_filter.mp h).1
    have hdj : Disjoint (X.filter (G.Adj u)) (S.filter (G.Adj u)) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact hnX a (mem_filter.mp hb).1 (mem_filter.mp ha).1
    have h := card_le_card hsub
    rw [card_insert_of_notMem hvU,show U.card = _ from card_union_of_disjoint hdj,
        G.card_neighborFinset_eq_degree] at h
    have := hdeg u
    omega
  have h20 (u : Fin n) (hu : u ∈ S) : f u ≤ 20 := by
    have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    have := card_le_card hsub
    have := hmax u hu
    have := hdeg u
    dsimp [f]
    omega
  have h13 (u : Fin n) (hu : u ∈ T) : f u + (if G.degree u < 11 then 2 else 0) ≤ 13 := by
    have hvu := (C.mem_neighborFinset _ _).mp hu
    have hdis : Disjoint (C.neighborFinset u) (X.filter (B u)) := by
      apply Finset.disjoint_left.mpr
      intro x hxu hx
      obtain ⟨z,_,_,hz₁,hz₂,_,_⟩ := htri u x ((C.mem_neighborFinset _ _).mp hxu)
      exact (mem_filter.mp hx).2.2 ⟨z,hCG hz₁,hCG hz₂⟩
    have hsub' : C.neighborFinset u ∪ X.filter (B u) ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp h))
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1
    have hcount' := card_le_card hsub'
    rw [card_union_of_disjoint hdis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hcount'
    have hpos : 0 < C.degree u := (C.degree_pos_iff_exists_adj u).mpr ⟨v,hvu.symm⟩
    have := hcore u hpos
    have := hdeg u
    have := hmax u (hTS hu)
    dsimp [f]
    split_ifs <;> omega
  rw [←sum_sdiff hTS]
  have h1 := sum_le_sum (fun u (hu : u ∈ T) => h13 u hu)
  have h2 := sum_le_sum (fun u (hu : u ∈ S \ T) => h20 u (mem_sdiff.mp hu).1)
  have twocount : (∑ u ∈ T, if G.degree u < 11 then 2 else 0) =
      2 * (T.filter fun u => G.degree u < 11).card := by
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [sum_add_distrib,twocount] at h1
  have htc := card_le_card hTS
  simp [hs,ht,card_sdiff_of_subset hTS] at h1 h2 htc
  change _ + _ + _ + 2 * (T.filter fun u => G.degree u < 11).card ≤ 220
  omega
end FullNeighborhood


open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood

theorem weak_core_profile {n : ℕ} (hn : 53 ≤ n)
    (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (hdeg : ∀ u, G.degree u ≤ 11)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 11) (hv : 0 < C.degree v) :
    let r := ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card
    C.degree v = 8 ∧
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3 := by
  classical
  let S := G.neighborFinset v
  let T := C.neighborFinset v
  let X := (insert v S)ᶜ
  have hST : T ⊆ S := fun _ ha =>
    (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp ha))
  have hint : (∑ u ∈ T, (T.filter (C.Adj u)).card) ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    calc
      _ ≤ ∑ u ∈ T, (S.filter (G.Adj u)).card :=
        sum_le_sum fun u _ => card_le_card (fun _ h =>
          mem_filter.mpr ⟨hST (mem_filter.mp h).1, hCG (mem_filter.mp h).2⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Nat.zero_le _)
  have hmin (u : Fin n) (hu : u ∈ T) : 2 ≤ (T.filter (C.Adj u)).card := by
    obtain ⟨w,z,hwz,hwv,hwu,hzv,hzu⟩ := htri v u ((C.mem_neighborFinset _ _).mp hu)
    have hw : w ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hwv.symm,hwu.symm⟩
    have hz : z ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hzv.symm,hzu.symm⟩
    exact (Finset.one_lt_card.mpr ⟨w,hw,z,hz,hwz⟩)
  have hmin' : 2 * C.degree v ≤ ∑ u ∈ T, (T.filter (C.Adj u)).card := by
    calc
      2 * C.degree v = ∑ _ ∈ T, 2 := by simp [T,Nat.mul_comm]
      _ ≤ _ := sum_le_sum hmin
  have hcard : X.card = n-12 := by
    simp [X,card_compl,S,hd]
    omega
  have hl := Clique151Pivot.neighborhood_cost_lower G hg hno v hd
  have hh := cost_upper_loss G C hCG hdeg hcore htri v hd
  let total := ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)
  let r := (T.filter (fun u => G.degree u < 11)).card
  change 4*X.card ≤ 22+total at hl
  rw [hcard] at hl
  change total + (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7*C.degree v + 2*r ≤ 220 at hh
  have hc := hcore v hv
  have h8 : C.degree v = 8 := by omega
  change C.degree v = 8 ∧ (∑ u ∈ T, (T.filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3
  exact ⟨h8, by omega, by omega⟩

end FullNeighborhood

open Finset
open scoped BigOperators Classical
noncomputable section
lemma localRank_both_signs {E : Type} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  exact Erdos151.Pack_localRank_both_signs s z htot hnz

theorem OMA.restricted_row_density {E T : Type} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) : S.card ≤ (univ.filter (fun t => ¬ Disjoint (row t) S)).card := by
  exact Erdos151.Pack_OMA_restricted_row_density row hram hmin S

open Finset SimpleGraph
open scoped Classical
noncomputable section

def OMA.TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)


namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n))
abbrev CE := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
abbrev CT := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
def pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
def row (t : CT C) : Finset (CE C) := (pairs t.val).subtype (· ∈ C.edgeFinset)
lemma hmem_pairs {t : Finset (Fin n)} {a b : Fin n} :
    s(a, b) ∈ pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
  exact Erdos151.Pack_Clique151Rank_hmem_pairs

lemma hpairs_edge (t : CT C) {e : Sym2 (Fin n)} (he : e ∈ pairs t.val) : e ∈ C.edgeFinset := by
  exact Erdos151.Pack_Clique151Rank_hpairs_edge C t he

lemma harrow (h : ¬ OMA.TriangleEdgeColorable C) :
    ¬ ∃ c : CE C → Bool, ∀ t : CT C,
       (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  exact Erdos151.Pack_Clique151Rank_harrow C h

lemma deletion (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) :
    ∀ e : CE C, ∃ c : CE C → Bool, ∀ t : CT C, e ∉ row C t →
      (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  exact Erdos151.Pack_Clique151Rank_deletion C hdelE

def selected (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)
def selSub (A : Finset (Fin n)) : Finset (CE C) := (selected C A).subtype (· ∈ C.edgeFinset)
lemma selCard (A : Finset (Fin n)) : (selSub C A).card = (selected C A).card := by
  exact Erdos151.Pack_Clique151Rank_selCard C A

def trHit (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)
lemma mapHitFrom (A : Finset (Fin n)) (u : CT C) (hn : ¬ Disjoint (row C u) (selSub C A)) : u.val ∈ trHit C A := by
  exact Erdos151.Pack_Clique151Rank_mapHitFrom C A u hn

end Clique151Rank

theorem OMA.restricted_row_density_mapped {E T Z : Type} [Fintype E] [Fintype T]
    (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
       (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) (V : Finset Z) (f : T → Z) (hf : Function.Injective f)
    (hm : ∀ t, ¬ Disjoint (row t) S → f t ∈ V) : S.card ≤ V.card := by
  exact Erdos151.Pack_OMA_restricted_row_density_mapped row hram hmin S V f hf hm

open Clique151Rank

theorem OMA.ramsey_core_incident_triangle_count {n : ℕ} (C : SimpleGraph (Fin n))
    (hramC : ¬ OMA.TriangleEdgeColorable C)
    (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (A : Finset (Fin n)) :
    (selected C A).card ≤ (trHit C A).card := by
  exact Erdos151.Pack_OMA_ramsey_core_incident_triangle_count C hramC hdelE A

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Clique151Rank

def endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
  A.filter (fun a => a ∈ e)
def crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (selected C A).filter (fun e => (endsIn A e).card = 1)
def triangleType {n : ℕ} (A t : Finset (Fin n)) :=
  A.filter (fun a => a ∈ t)
def typeTwo {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (trHit C A).filter (fun t => (triangleType A t).card = 2)

lemma card_plus_deficit {T : Type} (D : Finset T) (f : T → ℕ) (k : ℕ)
    (h : ∀ t ∈ D, f t = k ∨ f t = k+1) :
    (∑ t ∈ D, f t) + (D.filter (fun t => f t = k)).card = (k+1)*D.card := by
  exact Erdos151.Pack_Clique151Rank_card_plus_deficit D f k h

lemma sum_incidence {V T : Type} (A : Finset V) (D : Finset T)
    (r : V → T → Prop) [∀ v t, Decidable (r v t)] :
    (∑ a ∈ A, (D.filter (r a)).card) = ∑ t ∈ D, (A.filter (fun a => r a t)).card := by
  exact Erdos151.Pack_Clique151Rank_sum_incidence A D r

theorem selected_edge_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, C.degree a) + (crossEdges C A).card = 2*(selected C A).card := by
  exact Erdos151.Pack_Clique151Rank_selected_edge_identity C A

theorem selected_triangle_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (atleastTwo : ∀ t ∈ trHit C A, 2 ≤ (triangleType A t).card) :
    (∑ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card) + (typeTwo C A).card
      = 3*(trHit C A).card := by
  classical
  have hv (a : Fin n) (ha : a ∈ A) :
      ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card =
        ((trHit C A).filter (fun t => a ∈ t)).card := by
    apply congrArg Finset.card
    ext t
    simp only [trHit, mem_filter]
    constructor
    · intro ⟨ht,hat⟩
      exact ⟨⟨ht, fun hd => disjoint_left.mp hd hat ha⟩,hat⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl hv, sum_incidence A (trHit C A) (fun a t => a ∈ t)]
  apply card_plus_deficit (trHit C A) (fun t => (triangleType A t).card) 2
  intro t ht
  have hlow := atleastTwo t ht
  have hcard := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
  have hsub : triangleType A t ⊆ t := fun _ h => (mem_filter.mp h).2
  have hb := card_le_card hsub
  omega

end Clique151Rank


open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))

lemma ends_of_edge {a b : Fin n} (ha : a ∈ A) (hab : a ≠ b) :
    (endsIn A s(a,b)).card = if b ∈ A then 2 else 1 := by
  exact Erdos151.Pack_Clique151Rank_ends_of_edge A ha hab

lemma vertex_cross_card (a : Fin n) (ha : a ∈ A) :
    ((C.neighborFinset a).filter (· ∉ A)).card =
      ((crossEdges C A).filter (fun e => a ∈ e)).card := by
  exact Erdos151.Pack_Clique151Rank_vertex_cross_card C A a ha

theorem crossing_sum_identity :
    (∑ a ∈ A, ((C.neighborFinset a).filter (· ∉ A)).card) = (crossEdges C A).card := by
  exact Erdos151.Pack_Clique151Rank_crossing_sum_identity C A

end Clique151Rank


open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Clique151Rank

 

theorem local_low_pairs {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) :
    (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter
      (fun t => (t.filter (· ∉ A)).card = 2)).card ≤
    ((C.neighborFinset a).filter (· ∉ A)).card.choose 2 := by
  exact Erdos151.Pack_Clique151Rank_local_low_pairs C A a ha

end Clique151Rank

open Finset SimpleGraph
open scoped Classical

namespace Clique151Rank

theorem high_spokes_bound {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) (hc : C.degree a = 8)
    (htri : ∀ u, C.Adj a u → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w u ∧ C.Adj z a ∧ C.Adj z u) :
    let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
    let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
    (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card := by
  exact Erdos151.Pack_Clique151Rank_high_spokes_bound C A a ha hc htri

end Clique151Rank

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank

def triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
  2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

theorem local_weight_sum {n : ℕ} (A : Finset (Fin n)) (T : Finset (Finset (Fin n))) :
    (∑ t ∈ T, triangleWeight A t) =
      2*T.card + (∑ t ∈ T, (t.filter (· ∉ A)).card) +
      2*(T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card := by
  exact Erdos151.Pack_Clique151Rank_local_weight_sum A T

theorem global_weight_sum {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) =
      6*(trHit C A).card := by
  exact Erdos151.Pack_Clique151Rank_global_weight_sum C A

theorem local_weight_numeric {e r g h : ℕ}
    (total : e+r ≤ 11) (minimum : 8 ≤ e) (high : g+2*(8-r) ≤ 2*e)
    (pairs : h ≤ r.choose 2) (emptyLow : r=0 → g=0) : 2*e+g+2*h+1 ≤ 24+3*r := by
  have rr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases rr with rfl|rfl|rfl|rfl <;> norm_num [Nat.choose] at pairs emptyLow <;> omega

theorem weighted_rank_conflict {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hne : A.Nonempty) (deg : ∀ a ∈ A, C.degree a = 8)
    (localBound : ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) + 1
      ≤ 24+3*((C.neighborFinset a).filter (· ∉ A)).card) : False := by
  classical
  have pos := card_pos.mpr hne
  have ec := selected_edge_identity C A
  rw [sum_congr rfl deg] at ec
  have L := sum_le_sum localBound
  rw [sum_add_distrib,sum_add_distrib,global_weight_sum C A,←Finset.mul_sum,crossing_sum_identity C A] at L
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at L ec
  have rank := OMA.ramsey_core_incident_triangle_count C hram hdel A
  omega
end Clique151Rank


open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank

theorem weighted_core_contradiction {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hne : A.Nonempty) (deg : ∀ a ∈ A, C.degree a = 8)
    (tri : ∀ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card +
        ((C.neighborFinset a).filter (· ∉ A)).card ≤ 11)
    (two : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) : False := by
  classical
  apply weighted_rank_conflict C A hram hdel hne deg
  intro a ha
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let B := (C.neighborFinset a).filter (· ∉ A)
  change (∑ t ∈ T, triangleWeight A t) + 1 ≤ 24+3*B.card
  rw [local_weight_sum]
  apply local_weight_numeric (tri a ha) _ (high_spokes_bound C A a ha (deg a ha) (two a))
    (local_low_pairs C A a ha)
  · intro hB
    change B.card = 0 at hB
    apply sum_eq_zero
    intro t ht
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro u hu hnot
    obtain ⟨htC,hat⟩ := mem_filter.mp ht
    have cl := C.mem_cliqueFinset_iff.mp htC
    have au : a ≠ u := fun heq => hnot (heq ▸ ha)
    have hmem : u ∈ B := mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr (cl.1 hat hu au),hnot⟩
    exact Finset.notMem_empty u (card_eq_zero.mp hB ▸ hmem)
  · have mi := high_spokes_bound C univ a (mem_univ _) (deg a ha) (two a)
    dsimp only at mi
    simp only [mem_univ, not_true_eq_false, filter_false,card_empty,sum_const_zero,Nat.sub_zero,
      Nat.reduceMul,zero_add] at mi
    change 8 ≤ T.card
    change 16 ≤ 2*T.card at mi
    omega
end Clique151Rank


namespace FullNeighborhood.Case53Support
def H1 : Prop :=
  ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
    ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
      ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)


 


theorem certified_link7 : H1 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7

lemma transversal_le_of_free {n k : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hk : k ≤ S.card)
    (hfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S) :
    G.cliqueTransversalNumber ≤ n - k := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G S hk hfree

lemma free_of_subset {V : Type} {G : SimpleGraph V} {S T : Finset V}
    (hST : S ⊆ T) (hT : ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S :=
  fun K hK hKS => hT K hK (hKS.trans hST)

lemma free_of_indep {V : Type} {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ I := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_indep hI

lemma free_of_neighbor_subset {V : Type} {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset hS

lemma not_four_clique {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_not_four_clique hG hva hvb hvc hab hac hbc

lemma free_iff_no_tri_no_lone {V : Type} {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (S : Finset V) :
    (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG S

lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_H_attained F hF

lemma bound_of_good_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Bool)
    (hc : ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_bound_of_good_coloring G c hc

lemma has_both_signs {E : Type} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_has_both_signs s z htot hnz

lemma hypergraph_density {E T : Type} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false) :
    Fintype.card E ≤ Fintype.card T := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_hypergraph_density row hram hmin

lemma core_with_two_triangles {n : ℕ} (hlink : H1) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (harrow : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    ∃ C : SimpleGraph (Fin n), C ≤ G ∧
      (∃ u v, C.Adj u v) ∧
      (∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) ∧
      (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
      (C.edgeFinset.card ≤ (C.cliqueFinset 3).card) ∧
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
      (¬ OMA.TriangleEdgeColorable C) ∧
      (∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles hlink G hG harrow

lemma link_eq_twice_tri {n : ℕ} (C : SimpleGraph (Fin n)) : ∀ v : Fin n,
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_link_eq_twice_tri C

lemma sum_link_eq_six_tri {n : ℕ} (C : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      6 * (C.cliqueFinset 3).card := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_sum_link_eq_six_tri C

lemma indep_two_of_K4_free {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 4 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 2 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_two_of_K4_free G hG A hA

lemma indep_two_of_K3_free_on {V : Type} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 3 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 2 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_two_of_K3_free_on G A h3 hA

lemma indep_three_of_K3_free_on {V : Type} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 6 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 3 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K3_free_on G A h3 hA

lemma indep_four_of_K3_free_on {V : Type} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 9 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 4 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K3_free_on G A h3 hA

lemma indep_three_of_K4_free {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 9 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 3 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_three_of_K4_free G hG A hA

lemma indep_four_of_K4_free {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 18 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 4 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_indep_four_of_K4_free G hG A hA

lemma free_three_of_six {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (W : Finset V) (hW : 6 ≤ W.card) :
    ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_free_three_of_six G hG W hW

lemma free_four_of_nine {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (W : Finset V) (hW : 9 ≤ W.card) :
    ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 4 := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_free_four_of_nine G hG W hW

lemma compatible_union_free {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S T : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ T)
    (hsafe : ∀ x ∈ T, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hcompat : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S ∪ T := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_compatible_union_free G hG v S T hSv hTfree hsafe hcompat

lemma partition_compatible_U34 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 9) :
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 11 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 3 ≤ U.card) ∧
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 19 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 4 ≤ U.card) := by
  classical
  let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
  let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
  have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
    rw [hsumE]
    have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
        (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
        (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
      intro x _; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
      rw [← Finset.sum_filter]; simp [Z, mul_comm]
    have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
      rw [← Finset.sum_filter]; simp [P1]
    rw [hZ, hP1] at htot
    omega
  have hdisZP1 : Disjoint Z P1 :=
    disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hZP1_le_A : Z.card + P1.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisZP1]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  
  let Pu (u : Fin n) := P1.filter (G.Adj u)
  have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
    intro u hu w hw huw
    refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
    have h1 := (mem_filter.mp hxu).2
    have h2 := (mem_filter.mp hxw).2
    have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
    exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
  have hP1_biUnion : S.biUnion Pu = P1 := by
    ext x
    simp only [Pu, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, _, hxP1, _⟩; exact hxP1
    · intro hxP1
      have hcard1 := (mem_filter.mp hxP1).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
      obtain ⟨huS, hxu⟩ := mem_filter.mp hu
      exact ⟨u, huS, hxP1, hxu.symm⟩
  have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
    rw [← hP1_biUnion, card_biUnion hPu_dis]
  
  have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 3 * (Pu u).card ≤ 8 * E.card := by
    intro u hu
    have hle9 : (Pu u).card ≤ 9 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
    have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    by_cases h9 : 9 ≤ (Pu u).card
    · obtain ⟨E, hE, hEi, hEc⟩ := indep_four_of_K3_free_on G (Pu u) h3 h9
      exact ⟨E, hE, hEi, by omega⟩
    · by_cases h6 : 6 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := indep_three_of_K3_free_on G (Pu u) h3 h6
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h3c : 3 ≤ (Pu u).card
        · obtain ⟨E, hE, hEi, hEc⟩ := indep_two_of_K3_free_on G (Pu u) h3 h3c
          exact ⟨E, hE, hEi, by omega⟩
        · by_cases h1 : 1 ≤ (Pu u).card
          · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
            refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
            rw [← SimpleGraph.isClique_compl, coe_singleton]
            exact SimpleGraph.isClique_singleton x
          · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
  choose E hEPu hEi hEcard using hexE
  let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
  have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
    intro u hu w hw huw
    have hu' : u ∈ S := hu
    have hw' : w ∈ S := hw
    change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
    rw [dif_pos hu', dif_pos hw']
    exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
  have hEall_sub_P1 : Eall ⊆ P1 := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    simp only [hu, ↓reduceDIte] at hxu
    exact (filter_subset _ _) (hEPu u hu hxu)
  have hEall_card : 3 * P1.card ≤ 8 * Eall.card := by
    rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    simp only [hu, ↓reduceDIte]
    exact hEcard u hu
  let W := Z ∪ Eall
  have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
  have hW_card : W.card = Z.card + Eall.card :=
    card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
  have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
    intro x hx y hy hxy u hu hxu hyu
    have hxZ : x ∉ Z := fun hxZ => by
      have h0 := (mem_filter.mp hxZ).2
      have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
      omega
    have hyZ : y ∉ Z := fun hyZ => by
      have h0 := (mem_filter.mp hyZ).2
      have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
      omega
    have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
    have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
    obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
    obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
    simp only [hux, ↓reduceDIte] at hxux
    simp only [huy, ↓reduceDIte] at hyuy
    have hux_eq : ux = u := by
      have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
      have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
    have huy_eq : uy = u := by
      have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
      have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
      exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
    have huxy : ux = uy := hux_eq.trans huy_eq.symm
    subst huxy
    exact hEi ux hux hxux hyuy hxy.ne hxy
  constructor
  · intro hgt
    by_cases hA9 : 9 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI3⟩ := indep_three_of_K4_free G hG A hA9
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI3]
    · have hW6 : 6 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT3⟩ := free_three_of_six G hG W hW6
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT3]
  · intro hgt
    by_cases hA18 : 18 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI4⟩ := indep_four_of_K4_free G hG A hA18
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI4]
    · have hW9 : 9 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT4⟩ := free_four_of_nine G hG W hW9
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT4]

lemma extend_two_of_gt_four {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 4) :
    ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 2 ≤ U.card := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_extend_two_of_gt_four G hG v S A hSv hdis hsafe hgt

lemma lone_nbhd_indep {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (B : Finset (Fin n))
    (hB : ∀ x ∈ B, G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x) :
    G.IsIndepSet (B : Set (Fin n)) := by
  intro x hx y hy _ hxy
  exact (hB x hx).2 ⟨y, (hB y hy).1.symm, hxy.symm⟩

lemma full_nbhd_disj_lone {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) :
    (∀ w ∈ L, ∀ u ∈ S, ¬ G.Adj w u) ∧ (∀ w1 ∈ L, ∀ w2 ∈ L, ¬ G.Adj w1 w2) := by
  refine ⟨fun w hw u hu hwu => (hL w hw).2 ⟨u, (hS u hu).symm, hwu.symm⟩,
    fun w1 hw1 w2 hw2 h12 => (hL w1 hw1).2 ⟨w2, (hL w2 hw2).1.symm, h12.symm⟩⟩

lemma safe_for_union_lone {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S L : Finset (Fin n)) (x : Fin n)
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hxS : G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hxL : ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w) :
    G.IsIndepSet {a | a ∈ S ∪ L ∧ G.Adj x a} ∧
      ∀ a ∈ S ∪ L, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := by
  have hno := full_nbhd_disj_lone G v S L hS hL
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab hadj
    rcases mem_union.mp ha.1 with haS | haL <;> rcases mem_union.mp hb.1 with hbS | hbL
    · exact hxS.1 ⟨haS, ha.2⟩ ⟨hbS, hb.2⟩ hab hadj
    · exact hno.1 b hbL a haS hadj.symm
    · exact hno.1 a haL b hbS hadj
    · exact hno.2 a haL b hbL hadj
  · intro a ha hxa
    rcases mem_union.mp ha with haS | haL
    · exact hxS.2 a haS hxa
    · exact hxL a haL hxa

lemma Bstar_card_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (w : Fin n) (hwL : w ∈ L)
    (B : Finset (Fin n))
    (hBdis : Disjoint (S ∪ L) B)
    (hBlone : ∀ x ∈ B, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x)
    (hBsafeS : ∀ x ∈ B, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hBsafeL : ∀ x ∈ B, ∀ w' ∈ L.erase w, G.Adj x w' → ∃ z, G.Adj z x ∧ G.Adj z w') :
    B.card ≤ 1 := by
  classical
  let S' := S ∪ L.erase w
  have hS'v : ∀ u ∈ S', G.Adj v u := by
    intro u hu
    rcases mem_union.mp hu with h1 | h2
    · exact hS u h1
    · exact (hL u (erase_subset w L h2)).1
  have hS'card : S'.card = 10 := by
    rw [card_union_of_disjoint (hdisSL.mono_right (erase_subset w L)), card_erase_of_mem hwL]
    have hwpos : 0 < L.card := card_pos.mpr ⟨w, hwL⟩
    omega
  have hBi : G.IsIndepSet (B : Set (Fin n)) := lone_nbhd_indep G w B hBlone
  have hUfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S' ∪ B :=
    compatible_union_free G hG v S' B hS'v (free_of_indep hBi)
      (fun x hx => safe_for_union_lone G v S (L.erase w) x hS
        (fun w' hw' => hL w' (erase_subset w L hw')) (hBsafeS x hx) (hBsafeL x hx))
      (fun x hx y hy hxy => (hBi hx hy hxy.ne hxy).elim)
  have hdis' : Disjoint S' B := hBdis.mono_left (union_subset_union_right (erase_subset w L))
  have hle := hno12 (S' ∪ B) hUfree
  rw [card_union_of_disjoint hdis', hS'card] at hle
  omega

lemma Bstar_core_card_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (u : Fin n) (huS : u ∈ S)
    (B : Finset (Fin n))
    (hBdis : Disjoint (S ∪ L) B)
    (hBlone : ∀ x ∈ B, G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x)
    (hBnoS : ∀ x ∈ B, ∀ a ∈ S.erase u, ¬ G.Adj x a)
    (hBsafeL : ∀ x ∈ B, ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w) :
    B.card ≤ 1 := by
  classical
  let S' := S.erase u ∪ L
  have hS'v : ∀ a ∈ S', G.Adj v a := by
    intro a ha
    rcases mem_union.mp ha with h1 | h2
    · exact hS a (erase_subset u S h1)
    · exact (hL a h2).1
  have hS'card : S'.card = 10 := by
    rw [card_union_of_disjoint (hdisSL.mono_left (erase_subset u S)), card_erase_of_mem huS]
    have hupos : 0 < S.card := card_pos.mpr ⟨u, huS⟩
    omega
  have hBi : G.IsIndepSet (B : Set (Fin n)) := lone_nbhd_indep G u B hBlone
  have hsafe : ∀ x ∈ B, G.IsIndepSet {a | a ∈ S' ∧ G.Adj x a} ∧
      ∀ a ∈ S', G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := by
    intro x hx
    refine safe_for_union_lone G v (S.erase u) L x
      (fun a ha => hS a (erase_subset u S ha)) hL ?_ (hBsafeL x hx)
    refine ⟨?_, ?_⟩
    · intro a ha _ _ _ _
      exact (hBnoS x hx a ha.1 ha.2).elim
    · intro a ha hxa
      exact (hBnoS x hx a ha hxa).elim
  have hUfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S' ∪ B :=
    compatible_union_free G hG v S' B hS'v (free_of_indep hBi) hsafe
      (fun x hx y hy hxy => (hBi hx hy hxy.ne hxy).elim)
  have hdis' : Disjoint S' B := hBdis.mono_left (union_subset_union_left (erase_subset u S))
  have hle := hno12 (S' ∪ B) hUfree
  rw [card_union_of_disjoint hdis', hS'card] at hle
  omega

lemma safe_indep_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S I : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S I)
    (hIi : G.IsIndepSet (I : Set (Fin n)))
    (hsafe : ∀ x ∈ I, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    S.card + I.card ≤ 11 := by
  have hUfree := compatible_union_free G hG v S I hSv (free_of_indep hIi) hsafe
    (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim)
  have hle := hno12 (S ∪ I) hUfree
  rwa [card_union_of_disjoint hdis] at hle

lemma AT_has_lone_to_L {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (x : Fin n) (hxS : x ∉ S) (hxL : x ∉ L)
    (hsafeS : G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    ∃ w ∈ L, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x := by
  by_contra! hnone
  have hxL' : ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w := by
    intro w hw hxw
    obtain ⟨z, hzw, hzx⟩ := hnone w hw hxw.symm
    exact ⟨z, hzx, hzw⟩
  have hIi : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x
  have hUfree := compatible_union_free G hG v (S ∪ L) {x}
    (fun u hu => (mem_union.mp hu).elim (hS u) (fun h => (hL u h).1))
    (free_of_indep hIi)
    (fun y hy => by
      rw [mem_singleton.mp hy]
      exact safe_for_union_lone G v S L x hS hL hsafeS hxL')
    (fun y hy z hz hyz => (hIi hy hz hyz.ne hyz).elim)
  have hdis : Disjoint (S ∪ L) {x} :=
    disjoint_singleton_right.mpr (by simp [hxS, hxL])
  have hle := hno12 ((S ∪ L) ∪ {x}) hUfree
  rw [card_union_of_disjoint hdis, card_union_of_disjoint hdisSL, card_singleton] at hle
  omega

lemma U_nine_two_le_ten {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L A : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hScard : S.card = 9) (hLcard : L.card = 2)
    (hLA : L ⊆ A)
    (hdisSA : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    A.card ≤ 5 := by
  classical
  obtain ⟨w1, w2, hw12, hLeq⟩ := card_eq_two.mp hLcard
  have hw1L : w1 ∈ L := by rw [hLeq]; simp
  have hw2L : w2 ∈ L := by rw [hLeq]; simp
  let AT := A \ L
  let B1 := AT.filter (fun x => (G.Adj w1 x ∧ ¬ ∃ z, G.Adj z w1 ∧ G.Adj z x) ∧
    ¬ (G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x))
  let N2 := AT.filter (fun x => G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x)
  have hATsub : AT ⊆ B1 ∪ N2 := by
    intro x hx
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxL : x ∉ L := (mem_sdiff.mp hx).2
    have hxS : x ∉ S := disjoint_right.mp hdisSA hxA
    obtain ⟨w, hwL, hwx⟩ := AT_has_lone_to_L G hG hno12 v S L hS hL hdisSL (by omega) x hxS hxL (hsafe x hxA)
    by_cases h2 : G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h2⟩)
    · have hw1 : w = w1 := by
        rw [hLeq] at hwL; simp only [mem_insert, mem_singleton] at hwL
        rcases hwL with rfl | rfl
        · rfl
        · exact (h2 hwx).elim
      subst hw1
      exact mem_union_left _ (mem_filter.mpr ⟨hx, hwx, h2⟩)
  have hB1 : B1.card ≤ 1 := by
    refine Bstar_card_le_one G hG hno12 v S L hS hL hdisSL (by omega) w1 hw1L B1 ?_ ?_ ?_ ?_
    · refine disjoint_union_left.mpr ⟨hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset),
        disjoint_left.mpr fun y hyL hyB => (mem_sdiff.mp (mem_filter.mp hyB).1).2 hyL⟩
    · exact fun x hx => (mem_filter.mp hx).2.1
    · exact fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1
    · intro x hx w' hw' hxw'
      have hw'2 : w' = w2 := by
        have h1 := mem_erase.mp hw'
        rw [hLeq] at h1
        simp only [mem_insert, mem_singleton] at h1
        rcases h1.2 with rfl | rfl
        · exact (h1.1 rfl).elim
        · rfl
      subst hw'2
      by_contra hno
      exact (mem_filter.mp hx).2.2 ⟨hxw'.symm, fun ⟨z, hz1, hz2⟩ => hno ⟨z, hz2, hz1⟩⟩
  have hN2 : N2.card ≤ 2 := by
    have hle := safe_indep_card_le G hG hno12 v S N2 hS
      (hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset))
      (lone_nbhd_indep G w2 N2 (fun x hx => (mem_filter.mp hx).2))
      (fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1)
    omega
  have hATle : AT.card ≤ 3 := (card_le_card hATsub).trans ((card_union_le B1 N2).trans (by omega))
  have hsplit : AT.card + L.card = A.card := card_sdiff_add_card_eq_card hLA
  omega

lemma U_eight_three_props {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L A : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hScard : S.card = 8) (hLcard : L.card = 3)
    (hLA : L ⊆ A)
    (hdisSA : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    A.card ≤ 9 ∧
    2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 16 ∧
    ((∃ x ∈ A \ L, ∀ w ∈ L, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x) → A.card ≤ 8) := by
  classical
  let AT := A \ L
  let lone (a b : Fin n) : Prop := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  let degL (x : Fin n) : ℕ := (L.filter (fun w => lone w x)).card
  have hpos : ∀ x ∈ AT, 1 ≤ degL x := by
    intro x hx
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxL : x ∉ L := (mem_sdiff.mp hx).2
    have hxS : x ∉ S := disjoint_right.mp hdisSA hxA
    obtain ⟨w, hwL, hwx⟩ := AT_has_lone_to_L G hG hno12 v S L hS hL hdisSL (by omega) x hxS hxL (hsafe x hxA)
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hwL, hwx⟩⟩
  let B1 := AT.filter (fun x => degL x = 1)
  let Q := AT.filter (fun x => 2 ≤ degL x)
  have hATcard : AT.card = B1.card + Q.card := by
    have hdis : Disjoint B1 Q :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hdis]
    congr 1
    ext x
    simp only [B1, Q, mem_union, mem_filter]
    constructor
    · intro hx
      have := hpos x hx
      by_cases h1 : degL x = 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hB1w : ∀ w ∈ L, (B1.filter (fun x => lone w x)).card ≤ 1 := by
    intro w hwL
    refine Bstar_card_le_one G hG hno12 v S L hS hL hdisSL (by omega) w hwL (B1.filter (fun x => lone w x)) ?_ ?_ ?_ ?_
    · refine disjoint_union_left.mpr ⟨hdisSA.mono_right (((filter_subset _ _).trans (filter_subset _ _)).trans sdiff_subset),
        disjoint_left.mpr fun y hyL hyB => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hyB).1).1).2 hyL⟩
    · exact fun x hx => (mem_filter.mp hx).2
    · exact fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    · intro x hx w' hw' hxw'
      by_contra hno
      have hlw' : lone w' x := ⟨hxw'.symm, fun ⟨z, hz1, hz2⟩ => hno ⟨z, hz2, hz1⟩⟩
      have hlw : lone w x := (mem_filter.mp hx).2
      have hdeg1 : degL x = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
      have hne : w' ≠ w := (mem_erase.mp hw').1
      have hw'L : w' ∈ L := erase_subset w L hw'
      exact hne (card_le_one_iff.mp hdeg1.le (mem_filter.mpr ⟨hw'L, hlw'⟩) (mem_filter.mpr ⟨hwL, hlw⟩))
  have hNw : ∀ w ∈ L, (AT.filter (fun x => lone w x)).card ≤ 3 := by
    intro w hwL
    have hle := safe_indep_card_le G hG hno12 v S (AT.filter (fun x => lone w x)) hS
      (hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset))
      (lone_nbhd_indep G w _ (fun x hx => (mem_filter.mp hx).2))
      (fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1)
    omega
  have hsumB1 : B1.card = ∑ w ∈ L, (B1.filter (fun x => lone w x)).card := by
    have h1 : B1.card = ∑ x ∈ B1, degL x := by
      trans ∑ _x ∈ B1, 1
      · simp
      · exact sum_congr rfl fun x hx => ((mem_filter.mp hx).2).symm
    rw [h1]
    simp_rw [degL, card_filter]
    rw [sum_comm]
  have hB1le3 : B1.card ≤ 3 := by
    rw [hsumB1]
    calc ∑ w ∈ L, (B1.filter (fun x => lone w x)).card
      _ ≤ ∑ _w ∈ L, 1 := sum_le_sum hB1w
      _ = 3 := by simp [hLcard]
  have hsumAT : (∑ x ∈ AT, degL x) ≤ 9 := by
    have hswap : (∑ x ∈ AT, degL x) = ∑ w ∈ L, (AT.filter (fun x => lone w x)).card := by
      simp_rw [degL, card_filter]; rw [sum_comm]
    rw [hswap]
    calc ∑ w ∈ L, (AT.filter (fun x => lone w x)).card
      _ ≤ ∑ _w ∈ L, 3 := sum_le_sum hNw
      _ = 9 := by simp [hLcard]
  have hsumSplit : (∑ x ∈ AT, degL x) = B1.card + ∑ x ∈ Q, degL x := by
    have hdis : Disjoint B1 Q :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hunion : B1 ∪ Q = AT := by
      ext x; simp only [B1, Q, mem_union, mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have := hpos x hx
        by_cases h1 : degL x = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
    rw [← hunion, sum_union hdis]
    congr 1
    trans ∑ _x ∈ B1, 1
    · exact sum_congr rfl fun x hx => (mem_filter.mp hx).2
    · simp
  have hQbound : 2 * Q.card + ∑ x ∈ Q, (degL x - 2) = ∑ x ∈ Q, degL x := by
    have hpt : ∀ x ∈ Q, 2 + (degL x - 2) = degL x := fun x hx => by have := (mem_filter.mp hx).2; omega
    rw [← sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have hmain : 2 * AT.card + ∑ x ∈ Q, (degL x - 2) ≤ 12 := by omega
  have hAcard_eq : A.card = AT.card + 3 := by
    have : AT.card + L.card = A.card := card_sdiff_add_card_eq_card hLA
    omega
  have hAle9 : A.card ≤ 9 := by omega
  refine ⟨hAle9, ?_, ?_⟩
  · by_cases hA9 : A.card = 9
    · by_contra! hlt
      have hE_le1 : (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 1 := by omega
      have hcompat : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
        intro x hx y hy hxy u hu hxu hyu
        have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
          have hsub : ({x, y} : Finset (Fin n)) ⊆ A.filter (G.Adj u) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨hx, hxu.symm⟩
            · exact mem_filter.mpr ⟨hy, hyu.symm⟩
          have := card_le_card hsub
          rwa [card_pair hxy.ne] at this
        have hle := single_le_sum (f := fun u => (A.filter (G.Adj u)).card) (fun _ _ => Nat.zero_le _) hu
        omega
      obtain ⟨T, hTA, hTfree, hT4⟩ := free_four_of_nine G hG A (by omega)
      have hUfree := compatible_union_free G hG v S T hS hTfree
        (fun x hx => hsafe x (hTA hx)) (fun x hx y hy => hcompat x (hTA hx) y (hTA hy))
      have hle := hno12 (S ∪ T) hUfree
      rw [card_union_of_disjoint (hdisSA.mono_right hTA), hScard, hT4] at hle
      omega
    · omega
  · rintro ⟨x, hxAT, hxall⟩
    have hx3 : degL x = 3 := by
      have heq : L.filter (fun w => lone w x) = L := filter_true_of_mem fun w hw => hxall w hw
      dsimp only [degL]; rw [heq, hLcard]
    have hxQ : x ∈ Q := mem_filter.mpr ⟨hxAT, by omega⟩
    have hge1 : 1 ≤ ∑ y ∈ Q, (degL y - 2) := by
      have := single_le_sum (f := fun y => degL y - 2) (fun _ _ => Nat.zero_le _) hxQ
      omega
    omega


lemma core_averaged_outsider_with_slack {n : ℕ} (G C : SimpleGraph (Fin n))
    (hCG : C ≤ G) (hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (Vc : Finset (Fin n)) (hVc : Vc = univ.filter (fun v : Fin n => 0 < C.degree v))
    (loneDeg : Fin n → ℕ)
    (hloneDeg : ∀ u, loneDeg u = (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card)
    (A : Fin n → Finset (Fin n))
    (hA : ∀ v, A v = (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
      G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
      ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    (∑ v ∈ Vc, (2 * n + 2 * C.degree v +
      ∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card)) +
    (∑ v ∈ Vc, ∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
      (((C.neighborFinset v).filter (G.Adj x)).card +
        ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
    (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v,
      (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
      ∑ v ∈ Vc, (2 * (A v).card + 2 + C.degree v * (G.degree v + loneDeg v)) := by
  exact Erdos151.Pack_FullNeighborhood_Threshold13Support_core_averaged_outsider_with_slack G C hCG hdens Vc hVc loneDeg hloneDeg A hA

end FullNeighborhood.Case53Support

namespace FullNeighborhood
theorem cost_upper_loss13 {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 12) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    (∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264 := by
  exact Erdos151.Pack_FullNeighborhood_cost_upper_loss13 G C hCG hdeg hcore htri v hd

theorem weak_core_profile13 {n : ℕ} (hn : 66 ≤ n)
    (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 12) (hv : 0 < C.degree v) :
    let r := ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card
    C.degree v = 8 ∧
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3 := by
  classical
  let S := G.neighborFinset v
  let T := C.neighborFinset v
  let X := (insert v S)ᶜ
  have hST : T ⊆ S := fun _ ha =>
    (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp ha))
  have hint : (∑ u ∈ T, (T.filter (C.Adj u)).card) ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    calc
      _ ≤ ∑ u ∈ T, (S.filter (G.Adj u)).card :=
        sum_le_sum fun u _ => card_le_card (fun _ h =>
          mem_filter.mpr ⟨hST (mem_filter.mp h).1, hCG (mem_filter.mp h).2⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Nat.zero_le _)
  have hmin (u : Fin n) (hu : u ∈ T) : 2 ≤ (T.filter (C.Adj u)).card := by
    obtain ⟨w,z,hwz,hwv,hwu,hzv,hzu⟩ := htri v u ((C.mem_neighborFinset _ _).mp hu)
    have hw : w ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hwv.symm,hwu.symm⟩
    have hz : z ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hzv.symm,hzu.symm⟩
    exact (Finset.one_lt_card.mpr ⟨w,hw,z,hz,hwz⟩)
  have hmin' : 2 * C.degree v ≤ ∑ u ∈ T, (T.filter (C.Adj u)).card := by
    calc
      2 * C.degree v = ∑ _ ∈ T, 2 := by simp [T,Nat.mul_comm]
      _ ≤ _ := sum_le_sum hmin
  have hcard : X.card = n-13 := by
    simp [X,card_compl,S,hd]
    omega
  have hl := Clique151Pivot.neighborhood_cost_lower_general G hg hno v hd
  have hh := cost_upper_loss13 G C hCG hdeg hcore htri v hd
  let total := ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)
  let r := (T.filter (fun u => G.degree u < 12)).card
  change 4*X.card ≤ 24+total at hl
  rw [hcard] at hl
  change total + (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7*C.degree v + 2*r ≤ 264 at hh
  have hc := hcore v hv
  have h8 : C.degree v = 8 := by omega
  change C.degree v = 8 ∧ (∑ u ∈ T, (T.filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3
  exact ⟨h8, by omega, by omega⟩


end FullNeighborhood



end
end
end
end
end
end
end
end ParentFoundationSource


section ExtensionsSource

open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood.Case53Support

theorem indep_five_of_K3_free_on {V : Type} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 14 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 5 := by
  classical
  by_cases h5 : ∃ v ∈ A, 5 ≤ (A.filter (G.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := h5
    obtain ⟨I, hIN, hI5⟩ := exists_subset_card_eq hdv
    refine ⟨I, hIN.trans (filter_subset _ _), ?_, hI5⟩
    intro x hx y hy hxy hadj
    have hx' := mem_filter.mp (hIN hx)
    have hy' := mem_filter.mp (hIN hy)
    exact h3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
  · push Not at h5
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
    let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
    have hMcard : 9 ≤ M.card := by
      have hdis : Disjoint (A.filter (G.Adj v)) M :=
        disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : (A.filter (G.Adj v)) ∪ M = A.erase v := by
        ext x
        simp only [M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hne, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      have htot := card_union_of_disjoint hdis
      rw [hunion, card_erase_of_mem hv] at htot
      have := h5 v hv
      omega
    have hMA : M ⊆ A := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJi, hJ4⟩ := indep_four_of_K3_free_on G M
      (fun a ha b hb c hc => h3 a (hMA ha) b (hMA hb) c (hMA hc)) hMcard
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans hMA⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ4]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

theorem indep_five_of_K4_free {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 32 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 5 := by
  classical
  by_cases h14 : ∃ v ∈ A, 14 ≤ (A.filter (G.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := h14
    let N := A.filter (G.Adj v)
    have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      exact not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (mem_filter.mp hc).2 hab hac hbc
    obtain ⟨I, hIN, hIi, hI5⟩ := indep_five_of_K3_free_on G N hN3 hdv
    exact ⟨I, hIN.trans (filter_subset _ _), hIi, hI5⟩
  · push Not at h14
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
    let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
    have hMcard : 18 ≤ M.card := by
      have hdis : Disjoint (A.filter (G.Adj v)) M :=
        disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : (A.filter (G.Adj v)) ∪ M = A.erase v := by
        ext x
        simp only [M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hne, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      have htot := card_union_of_disjoint hdis
      rw [hunion, card_erase_of_mem hv] at htot
      have := h14 v hv
      omega
    obtain ⟨J, hJM, hJi, hJ4⟩ := indep_four_of_K4_free G hG M hMcard
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hv,
      hJM.trans ((filter_subset _ _).trans (erase_subset _ _))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ4]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

theorem free_five_of_fourteen {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (W : Finset V) (hW : 14 ≤ W.card) :
    ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 5 := by
  classical
  by_cases h5 : ∃ v ∈ W, 5 ≤ (W.filter (G.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := h5
    obtain ⟨T, hTN, hTc⟩ := exists_subset_card_eq hdv
    exact ⟨T, hTN.trans (filter_subset _ _),
      free_of_neighbor_subset (fun x hx => (mem_filter.mp (hTN hx)).2), hTc⟩
  push Not at h5
  by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
    let M := W \ ((W.filter (G.Adj a)) ∪ (W.filter (G.Adj b)))
    have hsub : (W.filter (G.Adj a)) ∪ (W.filter (G.Adj b)) ⊆ W :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hMc : 6 ≤ M.card := by
      have hU := card_union_le (W.filter (G.Adj a)) (W.filter (G.Adj b))
      have ha4 := h5 a ha
      have hb4 := h5 b hb
      dsimp [M]
      rw [card_sdiff_of_subset hsub]
      omega
    obtain ⟨T, hTM, hTf, hTc⟩ := free_three_of_six G hG M hMc
    have haT : a ∉ T := fun h => (mem_sdiff.mp (hTM h)).2
      (mem_union_right _ (mem_filter.mpr ⟨ha, hab.symm⟩))
    have hbT : b ∉ T := fun h => (mem_sdiff.mp (hTM h)).2
      (mem_union_left _ (mem_filter.mpr ⟨hb, hab⟩))
    have hnoa : ∀ x ∈ T, ¬ G.Adj a x := fun x hx hadj =>
      (mem_sdiff.mp (hTM hx)).2 (mem_union_left _
        (mem_filter.mpr ⟨(mem_sdiff.mp (hTM hx)).1, hadj⟩))
    have hnob : ∀ x ∈ T, ¬ G.Adj b x := fun x hx hadj =>
      (mem_sdiff.mp (hTM hx)).2 (mem_union_right _
        (mem_filter.mpr ⟨(mem_sdiff.mp (hTM hx)).1, hadj⟩))
    have hTprops := (free_iff_no_tri_no_lone hG T).mp hTf
    refine ⟨insert a (insert b T), ?_,
      (free_iff_no_tri_no_lone hG _).mpr ⟨?_, ?_⟩, ?_⟩
    · exact insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb,
        hTM.trans sdiff_subset⟩⟩
    · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
      simp only [mem_insert] at hx hy hz
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy <;>
        rcases hz with rfl | rfl | hz <;> first
        | exact G.irrefl hxy | exact G.irrefl hxz | exact G.irrefl hyz
        | exact hnoa _ hx hxy.symm | exact hnoa _ hy hxy
        | exact hnoa _ hx hxz.symm | exact hnoa _ hy hyz.symm
        | exact hnoa _ hz hxz | exact hnoa _ hz hyz
        | exact hnob _ hx hxy.symm | exact hnob _ hy hxy
        | exact hnob _ hx hxz.symm | exact hnob _ hy hyz.symm
        | exact hnob _ hz hxz | exact hnob _ hz hyz
        | exact hTprops.1 _ hx _ hy _ hz ⟨hxy, hxz, hyz⟩
    · intro x hx y hy hxy
      simp only [mem_insert] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact (G.irrefl hxy).elim
      · exact ⟨c, hac.symm, hbc.symm⟩
      · exact (hnoa _ hy hxy).elim
      · exact ⟨c, hbc.symm, hac.symm⟩
      · exact (G.irrefl hxy).elim
      · exact (hnob _ hy hxy).elim
      · exact (hnoa _ hx hxy.symm).elim
      · exact (hnob _ hx hxy.symm).elim
      · exact hTprops.2 _ hx _ hy hxy
    · rw [card_insert_of_notMem (by simp [hab.ne, haT]), card_insert_of_notMem hbT, hTc]
  · push Not at htri
    obtain ⟨I, hIW, hIi, hIc⟩ := indep_five_of_K3_free_on G W
      (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
    exact ⟨I, hIW, free_of_indep hIi, hIc⟩


theorem partition_compatible_U34_cap10 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 10) :
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 11 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 3 ≤ U.card) ∧
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 19 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 4 ≤ U.card) := by
  classical
  let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
  let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
  have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
    rw [hsumE]
    have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
        (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
        (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
      intro x _; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
      rw [← Finset.sum_filter]; simp [Z, mul_comm]
    have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
      rw [← Finset.sum_filter]; simp [P1]
    rw [hZ, hP1] at htot
    omega
  have hdisZP1 : Disjoint Z P1 :=
    disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hZP1_le_A : Z.card + P1.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisZP1]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Partition P1 by unique neighbor in S
  let Pu (u : Fin n) := P1.filter (G.Adj u)
  have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
    intro u hu w hw huw
    refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
    have h1 := (mem_filter.mp hxu).2
    have h2 := (mem_filter.mp hxw).2
    have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
    exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
  have hP1_biUnion : S.biUnion Pu = P1 := by
    ext x
    simp only [Pu, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, _, hxP1, _⟩; exact hxP1
    · intro hxP1
      have hcard1 := (mem_filter.mp hxP1).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
      obtain ⟨huS, hxu⟩ := mem_filter.mp hu
      exact ⟨u, huS, hxP1, hxu.symm⟩
  have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
    rw [← hP1_biUnion, card_biUnion hPu_dis]
  -- For each u ∈ S, Pu u is triangle-free of size <= 9, so pick independent E_u with 3*|Pu u| <= 8*|E_u|
  have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 3 * (Pu u).card ≤ 8 * E.card := by
    intro u hu
    have hle9 : (Pu u).card ≤ 10 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
    have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    by_cases h9 : 9 ≤ (Pu u).card
    · obtain ⟨E, hE, hEi, hEc⟩ := indep_four_of_K3_free_on G (Pu u) h3 h9
      exact ⟨E, hE, hEi, by omega⟩
    · by_cases h6 : 6 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := indep_three_of_K3_free_on G (Pu u) h3 h6
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h3c : 3 ≤ (Pu u).card
        · obtain ⟨E, hE, hEi, hEc⟩ := indep_two_of_K3_free_on G (Pu u) h3 h3c
          exact ⟨E, hE, hEi, by omega⟩
        · by_cases h1 : 1 ≤ (Pu u).card
          · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
            refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
            rw [← SimpleGraph.isClique_compl, coe_singleton]
            exact SimpleGraph.isClique_singleton x
          · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
  choose E hEPu hEi hEcard using hexE
  let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
  have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
    intro u hu w hw huw
    have hu' : u ∈ S := hu
    have hw' : w ∈ S := hw
    change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
    rw [dif_pos hu', dif_pos hw']
    exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
  have hEall_sub_P1 : Eall ⊆ P1 := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    simp only [hu, ↓reduceDIte] at hxu
    exact (filter_subset _ _) (hEPu u hu hxu)
  have hEall_card : 3 * P1.card ≤ 8 * Eall.card := by
    rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    simp only [hu, ↓reduceDIte]
    exact hEcard u hu
  let W := Z ∪ Eall
  have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
  have hW_card : W.card = Z.card + Eall.card :=
    card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
  have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
    intro x hx y hy hxy u hu hxu hyu
    have hxZ : x ∉ Z := fun hxZ => by
      have h0 := (mem_filter.mp hxZ).2
      have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
      omega
    have hyZ : y ∉ Z := fun hyZ => by
      have h0 := (mem_filter.mp hyZ).2
      have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
      omega
    have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
    have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
    obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
    obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
    simp only [hux, ↓reduceDIte] at hxux
    simp only [huy, ↓reduceDIte] at hyuy
    have hux_eq : ux = u := by
      have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
      have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
    have huy_eq : uy = u := by
      have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
      have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
      exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
    have huxy : ux = uy := hux_eq.trans huy_eq.symm
    subst huxy
    exact hEi ux hux hxux hyuy hxy.ne hxy
  constructor
  · intro hgt
    by_cases hA9 : 9 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI3⟩ := indep_three_of_K4_free G hG A hA9
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI3]
    · have hW6 : 6 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT3⟩ := free_three_of_six G hG W hW6
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT3]
  · intro hgt
    by_cases hA18 : 18 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI4⟩ := indep_four_of_K4_free G hG A hA18
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI4]
    · have hW9 : 9 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT4⟩ := free_four_of_nine G hG W hW9
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT4]

theorem partition_compatible_U5 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 10)
    (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 33) :
    ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 5 ≤ U.card := by
  classical
  let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
  let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
  have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
    rw [hsumE]
    have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
        (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
        (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
      intro x _; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
      rw [← Finset.sum_filter]; simp [Z, mul_comm]
    have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
      rw [← Finset.sum_filter]; simp [P1]
    rw [hZ, hP1] at htot
    omega
  have hdisZP1 : Disjoint Z P1 :=
    disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hZP1_le_A : Z.card + P1.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisZP1]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Partition P1 by unique neighbor in S
  let Pu (u : Fin n) := P1.filter (G.Adj u)
  have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
    intro u hu w hw huw
    refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
    have h1 := (mem_filter.mp hxu).2
    have h2 := (mem_filter.mp hxw).2
    have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
    exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
  have hP1_biUnion : S.biUnion Pu = P1 := by
    ext x
    simp only [Pu, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, _, hxP1, _⟩; exact hxP1
    · intro hxP1
      have hcard1 := (mem_filter.mp hxP1).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
      obtain ⟨huS, hxu⟩ := mem_filter.mp hu
      exact ⟨u, huS, hxP1, hxu.symm⟩
  have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
    rw [← hP1_biUnion, card_biUnion hPu_dis]
  -- For each u ∈ S, Pu u is triangle-free of size <= 9, so pick independent E_u with 3*|Pu u| <= 8*|E_u|
  have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 3 * (Pu u).card ≤ 8 * E.card := by
    intro u hu
    have hle9 : (Pu u).card ≤ 10 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
    have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    by_cases h9 : 9 ≤ (Pu u).card
    · obtain ⟨E, hE, hEi, hEc⟩ := indep_four_of_K3_free_on G (Pu u) h3 h9
      exact ⟨E, hE, hEi, by omega⟩
    · by_cases h6 : 6 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := indep_three_of_K3_free_on G (Pu u) h3 h6
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h3c : 3 ≤ (Pu u).card
        · obtain ⟨E, hE, hEi, hEc⟩ := indep_two_of_K3_free_on G (Pu u) h3 h3c
          exact ⟨E, hE, hEi, by omega⟩
        · by_cases h1 : 1 ≤ (Pu u).card
          · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
            refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
            rw [← SimpleGraph.isClique_compl, coe_singleton]
            exact SimpleGraph.isClique_singleton x
          · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
  choose E hEPu hEi hEcard using hexE
  let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
  have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
    intro u hu w hw huw
    have hu' : u ∈ S := hu
    have hw' : w ∈ S := hw
    change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
    rw [dif_pos hu', dif_pos hw']
    exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
  have hEall_sub_P1 : Eall ⊆ P1 := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    simp only [hu, ↓reduceDIte] at hxu
    exact (filter_subset _ _) (hEPu u hu hxu)
  have hEall_card : 3 * P1.card ≤ 8 * Eall.card := by
    rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    simp only [hu, ↓reduceDIte]
    exact hEcard u hu
  let W := Z ∪ Eall
  have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
  have hW_card : W.card = Z.card + Eall.card :=
    card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
  have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
    intro x hx y hy hxy u hu hxu hyu
    have hxZ : x ∉ Z := fun hxZ => by
      have h0 := (mem_filter.mp hxZ).2
      have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
      omega
    have hyZ : y ∉ Z := fun hyZ => by
      have h0 := (mem_filter.mp hyZ).2
      have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
      omega
    have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
    have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
    obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
    obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
    simp only [hux, ↓reduceDIte] at hxux
    simp only [huy, ↓reduceDIte] at hyuy
    have hux_eq : ux = u := by
      have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
      have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
    have huy_eq : uy = u := by
      have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
      have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
      exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
    have huxy : ux = uy := hux_eq.trans huy_eq.symm
    subst huxy
    exact hEi ux hux hxux hyuy hxy.ne hxy
  by_cases hA32 : 32 ≤ A.card
  · obtain ⟨I, hIA, hIi, hI5⟩ := indep_five_of_K4_free G hG A hA32
    refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
      (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
    rw [card_union_of_disjoint (hdis.mono_right hIA), hI5]
  · have hW14 : 14 ≤ W.card := by omega
    obtain ⟨T, hTW, hTfree, hT5⟩ := free_five_of_fourteen G hG W hW14
    refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
      (fun x hx => hsafe x (hW_sub_A (hTW hx)))
      (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
    rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT5]

end FullNeighborhood.Case53Support

end ExtensionsSource


section Ramsey45ParitySource

/- The elementary parity refinement R(4,5) <= 31 for the threshold13 attack. -/

open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support

theorem indep_five_order31 {V : Type} [Fintype V]
    (hV : Fintype.card V = 31) (G : SimpleGraph V) (hG : G.CliqueFree 4) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = 5 := by
  classical
  by_contra! hno
  have hdeg (v : V) : G.degree v = 13 := by
    let N := univ.filter (G.Adj v)
    let M := (univ.erase v).filter (fun u => ¬ G.Adj v u)
    have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N,
        ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      exact not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (mem_filter.mp hc).2 hab hac hbc
    have hNlt : N.card < 14 := by
      by_contra! h
      obtain ⟨I, _, hI, hc⟩ := indep_five_of_K3_free_on G N hN3 h
      exact hno I hI hc
    have hMlt : M.card < 18 := by
      by_contra! h
      obtain ⟨J, hJM, hJi, hJ4⟩ := indep_four_of_K4_free G hG M h
      have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
      have hI : G.IsIndepSet ((insert v J : Finset V) : Set V) := by
        intro x hx y hy hxy hadj
        simp only [coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact hxy rfl
        · exact (mem_filter.mp (hJM hy)).2 hadj
        · exact (mem_filter.mp (hJM hx)).2 hadj.symm
        · exact hJi hx hy hxy hadj
      exact hno (insert v J) hI (by rw [card_insert_of_notMem hvJ, hJ4])
    have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 =>
      (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : N ∪ M = univ.erase v := by
      ext x
      simp only [N, M, mem_union, mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact h.ne.symm
        · exact hne
      · intro hne
        by_cases h : G.Adj v x
        · exact Or.inl h
        · exact Or.inr ⟨hne, h⟩
    have htot := card_union_of_disjoint hdis
    rw [hunion, card_erase_of_mem (mem_univ v), card_univ, hV] at htot
    have hNc : N.card = G.degree v := by
      dsimp only [N]
      rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, hV, smul_eq_mul] at hsum
  omega

theorem indep_five_of_K4_free_31 {V : Type} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 31 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 5 := by
  classical
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq hA
  let e : (↥B) ↪ V := Function.Embedding.subtype (· ∈ B)
  let Q := G.comap e
  have hQ : Q.CliqueFree 4 :=
    CliqueFree.comap (SimpleGraph.Embedding.comap e G).isContained hG
  have hcard : Fintype.card (↥B) = 31 := by simpa using hB
  obtain ⟨J, hJi, hJc⟩ := indep_five_order31 hcard Q hQ
  refine ⟨J.map e, ?_, ?_, by simpa using hJc⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact hBA y.property
  · intro x hx y hy hxy hadj
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hJi ha hb (fun h => hxy (congrArg e h)) hadj

theorem partition_compatible_U5_32 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 10)
    (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 32) :
    ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 5 ≤ U.card := by
  classical
  let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
  let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
  have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
    rw [hsumE]
    have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
        (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
        (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
      intro x _; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
      rw [← Finset.sum_filter]; simp [Z, mul_comm]
    have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
      rw [← Finset.sum_filter]; simp [P1]
    rw [hZ, hP1] at htot
    omega
  have hdisZP1 : Disjoint Z P1 :=
    disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hZP1_le_A : Z.card + P1.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisZP1]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Partition P1 by unique neighbor in S
  let Pu (u : Fin n) := P1.filter (G.Adj u)
  have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
    intro u hu w hw huw
    refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
    have h1 := (mem_filter.mp hxu).2
    have h2 := (mem_filter.mp hxw).2
    have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
    exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
  have hP1_biUnion : S.biUnion Pu = P1 := by
    ext x
    simp only [Pu, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, _, hxP1, _⟩; exact hxP1
    · intro hxP1
      have hcard1 := (mem_filter.mp hxP1).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
      obtain ⟨huS, hxu⟩ := mem_filter.mp hu
      exact ⟨u, huS, hxP1, hxu.symm⟩
  have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
    rw [← hP1_biUnion, card_biUnion hPu_dis]
  -- For each u ∈ S, Pu u is triangle-free of size <= 9, so pick independent E_u with 3*|Pu u| <= 8*|E_u|
  have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 3 * (Pu u).card ≤ 8 * E.card := by
    intro u hu
    have hle9 : (Pu u).card ≤ 10 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
    have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    by_cases h9 : 9 ≤ (Pu u).card
    · obtain ⟨E, hE, hEi, hEc⟩ := indep_four_of_K3_free_on G (Pu u) h3 h9
      exact ⟨E, hE, hEi, by omega⟩
    · by_cases h6 : 6 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := indep_three_of_K3_free_on G (Pu u) h3 h6
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h3c : 3 ≤ (Pu u).card
        · obtain ⟨E, hE, hEi, hEc⟩ := indep_two_of_K3_free_on G (Pu u) h3 h3c
          exact ⟨E, hE, hEi, by omega⟩
        · by_cases h1 : 1 ≤ (Pu u).card
          · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
            refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
            rw [← SimpleGraph.isClique_compl, coe_singleton]
            exact SimpleGraph.isClique_singleton x
          · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
  choose E hEPu hEi hEcard using hexE
  let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
  have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
    intro u hu w hw huw
    have hu' : u ∈ S := hu
    have hw' : w ∈ S := hw
    change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
    rw [dif_pos hu', dif_pos hw']
    exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
  have hEall_sub_P1 : Eall ⊆ P1 := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    simp only [hu, ↓reduceDIte] at hxu
    exact (filter_subset _ _) (hEPu u hu hxu)
  have hEall_card : 3 * P1.card ≤ 8 * Eall.card := by
    rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    simp only [hu, ↓reduceDIte]
    exact hEcard u hu
  let W := Z ∪ Eall
  have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
  have hW_card : W.card = Z.card + Eall.card :=
    card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
  have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
    intro x hx y hy hxy u hu hxu hyu
    have hxZ : x ∉ Z := fun hxZ => by
      have h0 := (mem_filter.mp hxZ).2
      have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
      omega
    have hyZ : y ∉ Z := fun hyZ => by
      have h0 := (mem_filter.mp hyZ).2
      have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
      omega
    have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
    have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
    obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
    obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
    simp only [hux, ↓reduceDIte] at hxux
    simp only [huy, ↓reduceDIte] at hyuy
    have hux_eq : ux = u := by
      have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
      have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
    have huy_eq : uy = u := by
      have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
      have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
      exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
    have huxy : ux = uy := hux_eq.trans huy_eq.symm
    subst huxy
    exact hEi ux hux hxux hyuy hxy.ne hxy
  by_cases hA31 : 31 ≤ A.card
  · obtain ⟨I, hIA, hIi, hI5⟩ := indep_five_of_K4_free_31 G hG A hA31
    refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
      (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
    rw [card_union_of_disjoint (hdis.mono_right hIA), hI5]
  · have hW14 : 14 ≤ W.card := by omega
    obtain ⟨T, hTW, hTfree, hT5⟩ := free_five_of_fourteen G hG W hW14
    refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
      (fun x hx => hsafe x (hW_sub_A (hTW hx)))
      (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
    rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT5]


end FullNeighborhood.Case53Support

end Ramsey45ParitySource


section SafeCharge64Source

open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support

/-- The five sharp safe-outsider charges used at threshold thirteen. -/
theorem safe_outsider_charge_by_degree {n : ℕ}
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hCtri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hcv8 : 8 ≤ C.degree v) (hcv12 : C.degree v ≤ 12) :
    let A := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
      G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
      ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    let Uval := if C.degree v = 8 then 32 else if C.degree v = 9 then 19
      else if C.degree v = 10 then 11 else if C.degree v = 11 then 4 else 0
    2*A.card ≤ (∑ u ∈ C.neighborFinset v, (A.filter (G.Adj u)).card) + Uval := by
  classical
  let A (v : Fin n) := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
    G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
    ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
  let Uval (c : ℕ) : ℕ :=
    if c = 8 then 32 else if c = 9 then 19 else if c = 10 then 11
    else if c = 11 then 4 else 0
  change 2*(A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) + Uval (C.degree v)
  let S := C.neighborFinset v
  let L := univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w
  have hSv : ∀ u ∈ S, G.Adj v u := fun u hu => hCG ((C.mem_neighborFinset v u).mp hu)
  have hdis : Disjoint S (A v) := disjoint_left.mpr fun u hu hAv =>
    (mem_compl.mp (mem_filter.mp hAv).1) (mem_insert_of_mem hu)
  have hsafe : ∀ x ∈ A v, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := fun x hx => (mem_filter.mp hx).2
  have hdisSL : Disjoint S L := disjoint_left.mpr fun w hwC hwL => by
    obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
    exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
  have hLA : L ⊆ A v := by
    intro w hw
    have hlw := (mem_filter.mp hw).2
    have hnw : ∀ u ∈ S, ¬ G.Adj w u := fun u hu hwu =>
      hlw.2 ⟨u, (hSv u hu).symm, hwu.symm⟩
    refine mem_filter.mpr ⟨mem_compl.mpr ?_, fun a ha _ _ _ _ => (hnw a ha.1 ha.2).elim,
      fun a ha hwa => (hnw a ha hwa).elim⟩
    intro hmem
    rcases mem_insert.mp hmem with rfl | hS
    · exact G.irrefl hlw.1
    · exact (disjoint_left.mp hdisSL hS) hw
  have hpartCap : ∀ u ∈ S, ((A v).filter (G.Adj u)).card ≤ 10 := by
    intro u hu
    have huvC : C.Adj v u := (C.mem_neighborFinset v u).mp hu
    obtain ⟨w, hwu, hwv⟩ := hCtri u v huvC.symm
    have hwS : w ∈ S := (C.mem_neighborFinset v w).mpr hwv.symm
    have hvw : v ≠ w := hwv.ne.symm
    have hvA : v ∉ (A v).filter (G.Adj u) := fun h =>
      (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_self v S)
    have hwA : w ∉ (A v).filter (G.Adj u) := fun h =>
      (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_of_mem hwS)
    have hsub : insert v (insert w ((A v).filter (G.Adj u))) ⊆ G.neighborFinset u := by
      intro x hx
      apply (G.mem_neighborFinset u x).mpr
      rcases mem_insert.mp hx with rfl | hx
      · exact hCG huvC.symm
      · rcases mem_insert.mp hx with rfl | hx
        · exact hCG hwu.symm
        · exact (mem_filter.mp hx).2
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hvw, hvA]), card_insert_of_notMem hwA,
      G.card_neighborFinset_eq_degree] at hle
    have := hdeg12 u
    omega
  have hpc := partition_compatible_U34_cap10 G hG v S (A v) hSv hdis hsafe hpartCap
  have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
  have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 ∨ C.degree v = 12 := by omega
  rcases hcases with h8 | h9 | h10 | h11 | h12
  · simp only [Uval, h8, ↓reduceIte]
    by_contra! hgt
    obtain ⟨U, hUf, hUc⟩ := partition_compatible_U5_32 G hG v S (A v) hSv hdis hsafe hpartCap hgt
    have := hno13 U hUf
    omega
  · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, ↓reduceIte]
    by_contra! hgt
    obtain ⟨U, hUf, hUc⟩ := hpc.2 hgt
    have := hno13 U hUf
    omega
  · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte]
    by_contra! hgt
    obtain ⟨U, hUf, hUc⟩ := hpc.1 hgt
    have := hno13 U hUf
    omega
  · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
      show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]
    by_contra! hgt
    obtain ⟨U, hUf, hUc⟩ := extend_two_of_gt_four G hG v S (A v) hSv hdis hsafe hgt
    have := hno13 U hUf
    omega
  · simp only [Uval, h12, show (12 : ℕ) ≠ 8 by omega, show (12 : ℕ) ≠ 9 by omega,
      show (12 : ℕ) ≠ 10 by omega, show (12 : ℕ) ≠ 11 by omega, ↓reduceIte]
    by_contra! hgt
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (A v).card)
    have hIi : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
      rw [← SimpleGraph.isClique_compl, coe_singleton]
      exact SimpleGraph.isClique_singleton x
    have hUfree := compatible_union_free G hG v S {x} hSv (free_of_indep hIi)
      (fun y hy => by rw [mem_singleton.mp hy]; exact hsafe x hx)
      (fun y hy z hz hyz => (hIi hy hz hyz.ne hyz).elim)
    have hle := hno13 (S ∪ {x}) hUfree
    rw [card_union_of_disjoint (hdis.mono_right (singleton_subset_iff.mpr hx)), card_singleton, hScard, h12] at hle
    omega

end FullNeighborhood.Case53Support

end SafeCharge64Source


section WagnerSafe31Source

/- A stronger five-vertex extension for safe outsider classes of size at most seven,
with three vertices having no neighbor in the anchor neighborhood. This is intended
for the order-64 analysis; it does not claim to close that case. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support

theorem partition_compatible_U5_31_cap7 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 7)
    (hZ3 : 3 ≤ (A.filter (fun x => (S.filter (G.Adj x)).card = 0)).card)
    (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 31) :
    ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 5 ≤ U.card := by
  classical
  let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
  let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
  have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
    rw [hsumE]
    have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
        (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
        (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
      intro x _; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
      rw [← Finset.sum_filter]; simp [Z, mul_comm]
    have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
      rw [← Finset.sum_filter]; simp [P1]
    rw [hZ, hP1] at htot
    omega
  have hdisZP1 : Disjoint Z P1 :=
    disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hZP1_le_A : Z.card + P1.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisZP1]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Partition P1 by unique neighbor in S
  let Pu (u : Fin n) := P1.filter (G.Adj u)
  have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
    intro u hu w hw huw
    refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
    have h1 := (mem_filter.mp hxu).2
    have h2 := (mem_filter.mp hxw).2
    have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
    exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
  have hP1_biUnion : S.biUnion Pu = P1 := by
    ext x
    simp only [Pu, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, _, hxP1, _⟩; exact hxP1
    · intro hxP1
      have hcard1 := (mem_filter.mp hxP1).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
      obtain ⟨huS, hxu⟩ := mem_filter.mp hu
      exact ⟨u, huS, hxP1, hxu.symm⟩
  have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
    rw [← hP1_biUnion, card_biUnion hPu_dis]
  have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 2 * (Pu u).card ≤ 5 * E.card := by
    intro u hu
    have hle7 : (Pu u).card ≤ 7 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
    have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    by_cases h6 : 6 ≤ (Pu u).card
    · obtain ⟨E, hE, hEi, hEc⟩ := indep_three_of_K3_free_on G (Pu u) h3 h6
      exact ⟨E, hE, hEi, by omega⟩
    · by_cases h3c : 3 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := indep_two_of_K3_free_on G (Pu u) h3 h3c
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h1 : 1 ≤ (Pu u).card
        · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
          refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
          rw [← SimpleGraph.isClique_compl, coe_singleton]
          exact SimpleGraph.isClique_singleton x
        · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
  choose E hEPu hEi hEcard using hexE
  let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
  have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
    intro u hu w hw huw
    have hu' : u ∈ S := hu
    have hw' : w ∈ S := hw
    change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
    rw [dif_pos hu', dif_pos hw']
    exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
  have hEall_sub_P1 : Eall ⊆ P1 := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    simp only [hu, ↓reduceDIte] at hxu
    exact (filter_subset _ _) (hEPu u hu hxu)
  have hEall_card : 2 * P1.card ≤ 5 * Eall.card := by
    rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    simp only [hu, ↓reduceDIte]
    exact hEcard u hu
  let W := Z ∪ Eall
  have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
  have hW_card : W.card = Z.card + Eall.card :=
    card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
  have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
    intro x hx y hy hxy u hu hxu hyu
    have hxZ : x ∉ Z := fun hxZ => by
      have h0 := (mem_filter.mp hxZ).2
      have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
      omega
    have hyZ : y ∉ Z := fun hyZ => by
      have h0 := (mem_filter.mp hyZ).2
      have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
      omega
    have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
    have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
    obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
    obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
    simp only [hux, ↓reduceDIte] at hxux
    simp only [huy, ↓reduceDIte] at hyuy
    have hux_eq : ux = u := by
      have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
      have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
    have huy_eq : uy = u := by
      have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
      have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
      exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
    have huxy : ux = uy := hux_eq.trans huy_eq.symm
    subst huxy
    exact hEi ux hux hxux hyuy hxy.ne hxy
  have hZ3' : 3 ≤ Z.card := hZ3
  have hW14 : 14 ≤ W.card := by omega
  obtain ⟨T, hTW, hTfree, hT5⟩ := free_five_of_fourteen G hG W hW14
  refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
    (fun x hx => hsafe x (hW_sub_A (hTW hx)))
    (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
  rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT5]

end FullNeighborhood.Case53Support

end WagnerSafe31Source


section WagnerCharge31Source

/- Apply the seven-vertex outsider-class bound when a core link has
minimum degree three and the pivot has at least three globally bare edges. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support

theorem safe_charge31_of_link_min_three {n : ℕ}
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hCtri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hcv : C.degree v = 8)
    (hgu : ∀ u ∈ C.neighborFinset v, G.degree u ≤ 11)
    (hlink3 : ∀ u ∈ C.neighborFinset v,
      3 ≤ ((C.neighborFinset v).filter (C.Adj u)).card)
    (hbare3 : 3 ≤ (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w).card) :
    let A := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
      G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
      ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    2*A.card ≤ (∑ u ∈ C.neighborFinset v, (A.filter (G.Adj u)).card) + 31 := by
  classical
  let S := C.neighborFinset v
  let A := (insert v S)ᶜ.filter (fun x =>
    G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
    ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
  let L := univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w
  change 2*A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 31
  have hSv : ∀ u ∈ S, G.Adj v u := fun u hu => hCG ((C.mem_neighborFinset v u).mp hu)
  have hdis : Disjoint S A := disjoint_left.mpr fun u hu hA =>
    (mem_compl.mp (mem_filter.mp hA).1) (mem_insert_of_mem hu)
  have hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := fun x hx => (mem_filter.mp hx).2
  have hpart (u : Fin n) (hu : u ∈ S) : (A.filter (G.Adj u)).card ≤ 7 := by
    let K := S.filter (C.Adj u)
    have hvK : v ∉ K := fun h => C.notMem_neighborFinset_self v (mem_filter.mp h).1
    have hdj : Disjoint (insert v K) (A.filter (G.Adj u)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      apply (mem_compl.mp (mem_filter.mp (mem_filter.mp hy).1).1)
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mp hx).1
    have hsub : (insert v K) ∪ A.filter (G.Adj u) ⊆ G.neighborFinset u := by
      intro x hx
      apply (G.mem_neighborFinset u x).mpr
      rcases mem_union.mp hx with hx | hx
      · rcases mem_insert.mp hx with rfl | hx
        · exact (hSv u hu).symm
        · exact hCG (mem_filter.mp hx).2
      · exact (mem_filter.mp hx).2
    have hcount := card_le_card hsub
    rw [card_union_of_disjoint hdj,card_insert_of_notMem hvK,G.card_neighborFinset_eq_degree] at hcount
    have hk : 3 ≤ K.card := hlink3 u hu
    have hg := hgu u hu
    omega
  have hLZ : L ⊆ A.filter (fun x => (S.filter (G.Adj x)).card = 0) := by
    intro w hw
    have hl := (mem_filter.mp hw).2
    have hnw : ∀ u ∈ S, ¬ G.Adj w u := fun u hu hwu =>
      hl.2 ⟨u,(hSv u hu).symm,hwu.symm⟩
    have hwout : w ∉ insert v S := by
      intro hm
      rcases mem_insert.mp hm with rfl | hwS
      · exact G.irrefl hl.1
      · obtain ⟨z,hzv,hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwS)
        exact hl.2 ⟨z,hCG hzv,hCG hzw⟩
    have hwA : w ∈ A := mem_filter.mpr ⟨mem_compl.mpr hwout,
      fun a ha _ _ _ _ => (hnw a ha.1 ha.2).elim,
      fun a ha hwa => (hnw a ha hwa).elim⟩
    refine mem_filter.mpr ⟨hwA,card_eq_zero.mpr ?_⟩
    exact filter_eq_empty_iff.mpr hnw
  have hz3 : 3 ≤ (A.filter (fun x => (S.filter (G.Adj x)).card = 0)).card :=
    hbare3.trans (card_le_card hLZ)
  by_contra! hgt
  obtain ⟨U,hUf,hUc⟩ := partition_compatible_U5_31_cap7 G hG v S A hSv hdis hsafe hpart hz3 hgt
  have hS : S.card = 8 := (C.card_neighborFinset_eq_degree v).trans hcv
  have hh := hno13 U hUf
  omega

end FullNeighborhood.Case53Support

end WagnerCharge31Source


section NoFullAverage64Source

/- Sharp averaged safe-outsider pressure in the no-full order-64 case. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support

theorem nofull64_average {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hCtri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (hCdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (hCdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hnofull : ∀ v, 0 < C.degree v → G.degree v < 12)
    (W : Finset (Fin n))
    (hW8 : ∀ v ∈ W, C.degree v = 8)
    (hW3 : ∀ v ∈ W, ∀ u ∈ C.neighborFinset v,
      3 ≤ ((C.neighborFinset v).filter (C.Adj u)).card) :
    let Vc := univ.filter (fun v : Fin n => 0 < C.degree v)
    8*(Vc.filter (fun v => C.degree v=9)).card +
      15*(Vc.filter (fun v => C.degree v=10)).card +
      23*(Vc.filter (fun v => C.degree v=11)).card + W.card ≤
      2*(Vc.filter (fun v => C.degree v=8)).card := by
  classical
  let Vc := univ.filter (fun v : Fin n => 0 < C.degree v)
  let loneDeg (u : Fin n) := (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card
  let A (v : Fin n) := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
    G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
    ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
  let hi (v : Fin n) := (if C.degree v=9 then 8 else 0) +
    (if C.degree v=10 then 15 else 0) + (if C.degree v=11 then 23 else 0)
  let lo (v : Fin n) := if C.degree v=8 then (if v ∈ W then 1 else 2) else 0
  have hcl_le_g : ∀ v : Fin n, C.degree v + loneDeg v ≤ G.degree v := by
    intro v
    have hdis : Disjoint (C.neighborFinset v)
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) := by
      refine disjoint_left.mpr fun w hwC hwL => ?_
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hsub : C.neighborFinset v ∪
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) ⊆ G.neighborFinset v := by
      intro w hw
      apply (G.mem_neighborFinset v w).mpr
      rcases mem_union.mp hw with h1 | h2
      · exact hCG ((C.mem_neighborFinset v w).mp h1)
      · exact (mem_filter.mp h2).2.1
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis, C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
    exact hle

  have hWVc : W ⊆ Vc := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, by rw [hW8 v hv]; omega⟩
  have hpoint (v : Fin n) (hv : v ∈ Vc) :
      2*(A v).card + 2 + C.degree v*(G.degree v+loneDeg v) + hi v ≤
      (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
        2*n+2*C.degree v+lo v := by
    have hvpos := (mem_filter.mp hv).2
    have hc8 := hCdeg v hvpos
    have hg11 := hnofull v hvpos
    have hcl := hcl_le_g v
    have hc12 : C.degree v ≤ 12 := (C.degree_le_of_le (v:=v) hCG).trans (hdeg12 v)
    have hb := safe_outsider_charge_by_degree G C hG hCG hno13 hdeg12 hCtri v hc8 hc12
    change 2*(A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
      (if C.degree v=8 then 32 else if C.degree v=9 then 19 else if C.degree v=10 then 11 else if C.degree v=11 then 4 else 0) at hb
    have hcases : C.degree v=8 ∨ C.degree v=9 ∨ C.degree v=10 ∨ C.degree v=11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · simp [h8] at hb
      simp only [hi,lo,h8]; norm_num only
      by_cases hw : v ∈ W
      · simp only [hw,↓reduceIte]
        by_cases hl3 : 3 ≤ loneDeg v
        · have h31 := safe_charge31_of_link_min_three G C hG hCG hno13 hCtri v h8
            (fun u hu => Nat.le_of_lt_succ (hnofull u ((C.degree_pos_iff_exists_adj u).mpr ⟨v, ((C.mem_neighborFinset v u).mp hu).symm⟩)))
            (hW3 v hw) hl3
          change 2*(A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) + 31 at h31
          omega
        · omega
      · simp only [hw,↓reduceIte]
        omega
    · have hw : v ∉ W := fun hw => by have := hW8 v hw; omega
      simp [hi,lo,h9] at hb ⊢
      omega
    · have hw : v ∉ W := fun hw => by have := hW8 v hw; omega
      simp [hi,lo,h10] at hb ⊢
      omega
    · have hw : v ∉ W := fun hw => by have := hW8 v hw; omega
      simp [hi,lo,h11] at hb ⊢
      omega
  have havg := core_averaged_outsider_with_slack G C hCG hCdens Vc rfl loneDeg
    (fun _ => rfl) A (fun _ => rfl)
  have hsum := sum_le_sum hpoint
  have hpressure : (∑ v ∈ Vc, hi v) ≤ ∑ v ∈ Vc, lo v := by
    simp only [sum_add_distrib] at havg hsum
    omega
  have hlo : (∑ v ∈ Vc, lo v) + W.card = 2*(Vc.filter (fun v => C.degree v=8)).card := by
    have hp : ∀ v ∈ Vc, lo v + (if v ∈ W then 1 else 0) = (if C.degree v=8 then 2 else 0) := by
      intro v hv
      by_cases hw : v ∈ W
      · simp [lo,hw,hW8 v hw]
      · simp [lo,hw]
    have hs := sum_congr rfl hp
    have hf : Vc.filter (fun v => v ∈ W) = W := filter_mem_eq_inter.trans (inter_eq_right.mpr hWVc)
    simpa only [sum_add_distrib,← sum_filter, sum_const,smul_eq_mul,mul_one,hf,mul_comm] using hs
  have hhi : (∑ v ∈ Vc, hi v) =
      8*(Vc.filter (fun v => C.degree v=9)).card +
      15*(Vc.filter (fun v => C.degree v=10)).card +
      23*(Vc.filter (fun v => C.degree v=11)).card := by
    simp only [hi,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm]
  change 8*(Vc.filter (fun v => C.degree v=9)).card +
      15*(Vc.filter (fun v => C.degree v=10)).card +
      23*(Vc.filter (fun v => C.degree v=11)).card + W.card ≤
      2*(Vc.filter (fun v => C.degree v=8)).card
  rw [←hhi]
  omega

end FullNeighborhood.Case53Support

end NoFullAverage64Source


section LocalOutsider64Source

/- Retain the local core-neighbor degree information before averaging the
safe-outsider inequality. This is extracted from the checked H13 source. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support

theorem core_outsider_per_vertex {n : ℕ} (G C : SimpleGraph (Fin n))
    (hCG : C ≤ G)
    (loneDeg : Fin n → ℕ)
    (hloneDeg : ∀ u, loneDeg u = (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card)
    (A : Fin n → Finset (Fin n))
    (hA : ∀ v, A v = (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
      G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
      ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) : ∀ v : Fin n,
    2 * n + (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
      (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
      (∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
        (((C.neighborFinset v).filter (G.Adj x)).card +
          ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
      (∑ u ∈ C.neighborFinset v,
        (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
    2 * (A v).card + C.degree v + 2 +
      ∑ u ∈ C.neighborFinset v, (G.degree u + loneDeg u) := by
  classical
  intro v
  let S := C.neighborFinset v
  let X := (insert v S)ᶜ
  let B := X \ A v
  have hAX : A v ⊆ X := by rw [hA v]; exact filter_subset _ _
  have hBX : B ⊆ X := sdiff_subset
  have hunsafe : ∀ x ∈ B,
      2 ≤ (S.filter (G.Adj x)).card +
        (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := by
    intro x hx
    have hxX : x ∈ X := (mem_sdiff.mp hx).1
    have hbad : ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) := by
      intro hok
      apply (mem_sdiff.mp hx).2
      rw [hA v]
      exact mem_filter.mpr ⟨hxX, hok⟩
    by_cases hl : ∃ a ∈ S, G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a
    · obtain ⟨a, ha, hadj, hlone⟩ := hl
      have h1 : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj⟩⟩
      have h2 : 0 < (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card :=
        card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj, hlone⟩⟩
      omega
    · by_contra! hlt
      apply hbad
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab _
        have hle1 : (S.filter (G.Adj x)).card ≤ 1 := by omega
        exact hab (card_le_one_iff.mp hle1 (mem_filter.mpr ha) (mem_filter.mpr hb))
      · intro a ha hadj
        by_contra hnone
        exact hl ⟨a, ha, hadj, hnone⟩
  have hBbound : 2 * B.card +
      (∑ x ∈ B, ((S.filter (G.Adj x)).card +
        (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) ≤
      (∑ u ∈ S, (B.filter (G.Adj u)).card) +
      (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
    have hpt : ∀ x ∈ B, 2 + ((S.filter (G.Adj x)).card +
        (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2) =
        (S.filter (G.Adj x)).card +
        (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := fun x hx => by
      have := hunsafe x hx; omega
    calc
      2 * B.card + (∑ x ∈ B, ((S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2))
        = ∑ x ∈ B, (2 + ((S.filter (G.Adj x)).card +
            (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      _ = ∑ x ∈ B, ((S.filter (G.Adj x)).card +
            (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
          sum_congr rfl hpt
      _ = (∑ x ∈ B, (S.filter (G.Adj x)).card) +
          (∑ x ∈ B, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
          sum_add_distrib
      _ ≤ (∑ x ∈ B, (S.filter (G.Adj x)).card) +
          (∑ x ∈ X, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
          Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)) _
      _ = (∑ u ∈ S, (B.filter (G.Adj u)).card) +
          (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
          congr 1
          · simp_rw [card_filter]; rw [sum_comm]
            exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by simp [G.adj_comm]
          · simp_rw [card_filter]; rw [sum_comm]
            refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
            have hiff : (G.Adj x u ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z u) ↔
                (G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x) := by
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, fun ⟨z, hz1, hz2⟩ => h2 ⟨z, hz2, hz1⟩⟩
            exact if_congr hiff rfl rfl
  have hpart : (∑ u ∈ S, (B.filter (G.Adj u)).card) + (∑ u ∈ S, ((A v).filter (G.Adj u)).card) =
      ∑ u ∈ S, (X.filter (G.Adj u)).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    have hdis : Disjoint (B.filter (G.Adj u)) ((A v).filter (G.Adj u)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    rw [← card_union_of_disjoint hdis, ← filter_union, sdiff_union_of_subset hAX]
  have hcap : ∀ u ∈ S,
      (X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 ≤ G.degree u ∧
      (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card ≤ loneDeg u := by
    intro u hu
    have huv : G.Adj u v := hCG ((C.mem_neighborFinset v u).mp hu).symm
    constructor
    · have hdis1 : Disjoint (X.filter (G.Adj u)) (S.filter (C.Adj u)) := by
        apply Finset.disjoint_left.mpr
        intro x hx1 hx2
        exact (mem_compl.mp (mem_filter.mp hx1).1) (mem_insert_of_mem (mem_filter.mp hx2).1)
      have hnv : v ∉ (X.filter (G.Adj u)) ∪ (S.filter (C.Adj u)) := by
        intro hv
        rcases mem_union.mp hv with h1 | h2
        · exact (mem_compl.mp (mem_filter.mp h1).1) (mem_insert_self _ _)
        · exact C.notMem_neighborFinset_self v (mem_filter.mp h2).1
      have hsub : insert v ((X.filter (G.Adj u)) ∪ (S.filter (C.Adj u))) ⊆ G.neighborFinset u := by
        intro x hx
        apply (G.mem_neighborFinset u x).mpr
        rcases mem_insert.mp hx with rfl | hx
        · exact huv
        · rcases mem_union.mp hx with h1 | h2
          · exact (mem_filter.mp h1).2
          · exact hCG (mem_filter.mp h2).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnv, card_union_of_disjoint hdis1, G.card_neighborFinset_eq_degree] at hle
      omega
    · rw [hloneDeg u]
      exact card_le_card (filter_subset_filter _ (subset_univ X))
  have hsumcap : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      (∑ u ∈ S, (S.filter (C.Adj u)).card) + S.card +
      (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) +
      (∑ u ∈ S, (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
      ∑ u ∈ S, (G.degree u + loneDeg u) := by
    have h1 : (∑ u ∈ S, ((X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 +
        (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card +
        (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card))) ≤
        ∑ u ∈ S, (G.degree u + loneDeg u) :=
      sum_le_sum fun u hu => by have := hcap u hu; omega
    simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] using h1
  have hXcard : X.card + (S.card + 1) = n := by
    have hvS : v ∉ S := C.notMem_neighborFinset_self v
    change (insert v S)ᶜ.card + (S.card + 1) = n
    rw [← card_insert_of_notMem hvS, card_compl_add_card, Fintype.card_fin]
  have hAB : B.card + (A v).card = X.card := card_sdiff_add_card_eq_card hAX
  have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
  dsimp only [S, X, B] at hBbound hpart hsumcap hXcard hScard hAB
  omega

theorem core_neighbor_excess_bound {n : ℕ} (G C : SimpleGraph (Fin n))
    (hCG : C ≤ G)
    (loneDeg : Fin n → ℕ)
    (hloneDeg : ∀ u, loneDeg u = (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card)
    (A : Fin n → Finset (Fin n))
    (hA : ∀ v, A v = (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
      G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
      ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a))
    (v : Fin n) (U : ℕ)
    (hU : 2*(A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) + U)
    (hg : ∀ u ∈ C.neighborFinset v, G.degree u ≤ 11)
    (hc : ∀ u ∈ C.neighborFinset v, 8 ≤ C.degree u)
    (hl : ∀ u ∈ C.neighborFinset v, C.degree u + loneDeg u ≤ G.degree u) :
    2*n + 2*((C.cliqueFinset 3).filter (fun t => v ∈ t)).card +
      (∑ u ∈ C.neighborFinset v, (C.degree u - 8)) ≤ U + 15*C.degree v + 2 := by
  classical
  have hp := core_outsider_per_vertex G C hCG loneDeg hloneDeg A hA v
  rw [link_eq_twice_tri C v] at hp
  have hpt (u : Fin n) (hu : u ∈ C.neighborFinset v) :
      (G.degree u + loneDeg u) + (C.degree u - 8) ≤ 14 := by
    have h1 := hg u hu
    have h2 := hc u hu
    have h3 := hl u hu
    omega
  have hs := sum_le_sum hpt
  rw [sum_add_distrib] at hs
  simp only [sum_const,smul_eq_mul,C.card_neighborFinset_eq_degree] at hs
  omega

end FullNeighborhood.Case53Support

end LocalOutsider64Source


section NoFullLocal64Source

/- Local degree and triangle restrictions for the no-full order-64 core. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support

theorem nofull64_local_bounds {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hCtri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (hCdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hnofull : ∀ v, 0 < C.degree v → G.degree v < 12)
    (v : Fin n) (hv : 0 < C.degree v) :
    let e := ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card
    let q := ∑ u ∈ C.neighborFinset v, (C.degree u-8)
    (C.degree v=8 → 2*e+q≤26) ∧
    (C.degree v=9 → e≤14) ∧
    (C.degree v=10 → e≤17) ∧
    (C.degree v=11 → e≤21) := by
  classical
  let loneDeg (u : Fin n) := (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card
  let A (v : Fin n) := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
    G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
    ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
  let Uval (c : ℕ) : ℕ :=
    if c = 8 then 32 else if c = 9 then 19 else if c = 10 then 11
    else if c = 11 then 4 else 0
  have hcl_le_g : ∀ v : Fin n, C.degree v + loneDeg v ≤ G.degree v := by
    intro v
    have hdis : Disjoint (C.neighborFinset v)
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) := by
      refine disjoint_left.mpr fun w hwC hwL => ?_
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hsub : C.neighborFinset v ∪
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) ⊆ G.neighborFinset v := by
      intro w hw
      apply (G.mem_neighborFinset v w).mpr
      rcases mem_union.mp hw with h1 | h2
      · exact hCG ((C.mem_neighborFinset v w).mp h1)
      · exact (mem_filter.mp h2).2.1
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis, C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
    exact hle

  have hu := safe_outsider_charge_by_degree G C hG hCG hno13 hdeg12 hCtri v (hCdeg v hv)
    ((C.degree_le_of_le (v:=v) hCG).trans (hdeg12 v))
  change 2*(A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card)+Uval (C.degree v) at hu
  have hpos (u : Fin n) (hu : u ∈ C.neighborFinset v) : 0 < C.degree u :=
    (C.degree_pos_iff_exists_adj u).mpr ⟨v,((C.mem_neighborFinset v u).mp hu).symm⟩
  have hp := core_neighbor_excess_bound G C hCG loneDeg (fun _ => rfl) A (fun _ => rfl)
    v (Uval (C.degree v)) hu
    (fun u hu => Nat.le_of_lt_succ (hnofull u (hpos u hu)))
    (fun u hu => hCdeg u (hpos u hu)) (fun u _ => hcl_le_g u)
  refine ⟨?_,?_,?_,?_⟩
  · intro h8
    simp [Uval,h8] at hp
    omega
  · intro h9
    simp [Uval,h9] at hp
    omega
  · intro h10
    simp [Uval,h10] at hp
    omega
  · intro h11
    simp [Uval,h11] at hp
    omega

end FullNeighborhood.Case53Support

end NoFullLocal64Source


section WagnerGeometrySource

/- Local geometry of the eight-vertex Wagner graph. -/

namespace DegreeEight

open SimpleGraph
noncomputable section

def WagnerAdj (i j : Fin 8) : Prop := j = i + 1 ∨ i = j + 1 ∨ j = i + 4

instance (i j : Fin 8) : Decidable (WagnerAdj i j) := by
  unfold WagnerAdj
  infer_instance

def WagnerChord (i j : Fin 8) : Bool := decide (j = i + 4)

theorem wagnerAdj_of_chord {i j : Fin 8} (h : WagnerChord i j = true) : WagnerAdj i j :=
  Or.inr (Or.inr (of_decide_eq_true h))

theorem wagner_shift :
    ∀ i j : Fin 8, WagnerAdj i j → WagnerAdj (i + 4) (j + 4) := by decide +kernel

theorem wagnerChord_symm : ∀ i j : Fin 8, WagnerChord i j = WagnerChord j i := by
  decide +kernel

def normalizedSecond (k : Bool) : Fin 8 := if k then 4 else 1

def normalizedMap (i j p : Fin 8) : Fin 8 := if j = i - 1 then i - p else i + p

theorem normalizedMap_inj :
    ∀ i j p q : Fin 8, normalizedMap i j p = normalizedMap i j q → p = q := by
  decide +kernel

def normalizedPerm (i j : Fin 8) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (normalizedMap i j)
    ⟨normalizedMap_inj i j, Finite.surjective_of_injective (normalizedMap_inj i j)⟩

theorem normalizedMap_first :
    ∀ i j : Fin 8, normalizedMap i j 0 = i := by decide +kernel

theorem normalizedMap_second :
    ∀ i j : Fin 8, WagnerAdj i j →
      normalizedMap i j (normalizedSecond (WagnerChord i j)) = j := by decide +kernel

theorem normalizedMap_adj :
    ∀ i j p q : Fin 8, WagnerAdj (normalizedMap i j p) (normalizedMap i j q) ↔ WagnerAdj p q := by
  decide +kernel

theorem normalizedMap_opp :
    ∀ i j p : Fin 8, normalizedMap i j (p + 4) = normalizedMap i j p + 4 := by
  decide +kernel

variable {V : Type} {G : SimpleGraph V} {a b c : V}

structure WagnerChart (G : SimpleGraph V) (a : V) where
  label : Fin 8 ≃ G.neighborSet a
  adj_iff (p q : Fin 8) : G.Adj (label p).val (label q).val ↔ WagnerAdj p q

def LocallyWagner (G : SimpleGraph V) : Prop :=
  ∀ a, (G.neighborSet a).Nonempty → Nonempty (WagnerChart G a)

namespace WagnerChart

def vertex (L : WagnerChart G a) (p : Fin 8) : V := (L.label p).val

theorem adj_vertex_iff (L : WagnerChart G a) (p q : Fin 8) :
    G.Adj (L.vertex p) (L.vertex q) ↔ WagnerAdj p q := L.adj_iff p q

theorem vertex_inj (L : WagnerChart G a) : Function.Injective L.vertex :=
  fun _ _ h => L.label.injective (Subtype.ext h)

theorem adj_vertex (L : WagnerChart G a) (p : Fin 8) : G.Adj a (L.vertex p) :=
  (L.label p).property

def index (L : WagnerChart G a) {v : V} (h : G.Adj a v) : Fin 8 :=
  L.label.symm ⟨v,h⟩

@[simp] theorem vertex_index (L : WagnerChart G a) {v : V} (h : G.Adj a v) :
    L.vertex (L.index h) = v :=
  congrArg Subtype.val (L.label.apply_symm_apply ⟨v,h⟩)

@[simp] theorem index_vertex (L : WagnerChart G a) (p : Fin 8) :
    L.index (L.adj_vertex p) = p :=
  L.label.symm_apply_apply p

def chord (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c) : Bool :=
  WagnerChord (L.index hab) (L.index hac)

theorem chord_symm (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c) :
    L.chord hab hac = L.chord hac hab :=
  wagnerChord_symm _ _

def normalize (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c) :
    WagnerChart G a where
  label := (normalizedPerm (L.index hab) (L.index hac)).trans L.label
  adj_iff p q := (L.adj_iff _ _).trans (normalizedMap_adj _ _ _ _)

theorem normalize_vertex (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c)
    (p : Fin 8) :
    (L.normalize hab hac).vertex p = L.vertex (normalizedMap (L.index hab) (L.index hac) p) :=
  rfl

@[simp] theorem normalize_first (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c) :
    (L.normalize hab hac).vertex 0 = b := by
  rw [normalize_vertex, normalizedMap_first, vertex_index]

@[simp] theorem normalize_second (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) :
    (L.normalize hab hac).vertex (normalizedSecond (L.chord hab hac)) = c := by
  have h : WagnerAdj (L.index hab) (L.index hac) :=
    (L.adj_vertex_iff _ _).mp (by simpa using hbc)
  rw [normalize_vertex, chord, normalizedMap_second _ _ h, vertex_index]

theorem normalize_chord (L : WagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c)
    (p q : Fin 8) :
    L.chord ((L.normalize hab hac).adj_vertex p) ((L.normalize hab hac).adj_vertex q) =
      WagnerChord p q := by
  unfold chord
  have h : ∀ j, L.index ((L.normalize hab hac).adj_vertex j) =
      normalizedMap (L.index hab) (L.index hac) j := by
    intro j
    apply L.vertex_inj
    simp only [vertex_index, normalize_vertex]
  rw [h, h]
  unfold WagnerChord
  rw [← normalizedMap_opp]
  exact Bool.decide_congr ⟨normalizedMap_inj _ _ _ _, congrArg _⟩

theorem chord_partner (L : WagnerChart G a) (hab : G.Adj a b) :
    ∃ (x : V) (hax : G.Adj a x), G.Adj b x ∧ L.chord hab hax = true := by
  let i := L.index hab
  let x := L.vertex (i + 4)
  let hax := L.adj_vertex (i + 4)
  refine ⟨x, hax, ?_, ?_⟩
  · have h := (L.adj_vertex_iff i (i + 4)).mpr (Or.inr (Or.inr rfl))
    simpa [i, x] using h
  · simp [chord, i, WagnerChord]

end WagnerChart

end

end DegreeEight

end WagnerGeometrySource


section CubicWagnerFiniteSource

/- Closed finite verification for a cubic link on eight canonically labelled vertices. -/

namespace DegreeEight.CubicWagnerFinite

open Finset

def pairTable (i : Fin 6) : Fin 8 × Fin 8 :=
  ![(4,5), (4,6), (4,7), (5,6), (5,7), (6,7)] i

def pairMem (i : Fin 6) (j : Fin 8) : Bool :=
  j == (pairTable i).1 || j == (pairTable i).2

def edgeForward (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
  if i = 0 then j == 1 || j == 2 || j == 3
  else if i = 1 then pairMem 0 j
  else if i = 2 then pairMem r j
  else if i = 3 then pairMem s j
  else (List.finRange 6).any fun k =>
    (i,j) == pairTable k && m.val.testBit k.val

def adj (r s : Fin 6) (m : Fin 64) (i j : Fin 8) : Bool :=
  edgeForward r s m i j || edgeForward r s m j i

def cubic (r s : Fin 6) (m : Fin 64) : Prop :=
  ∀ i : Fin 8, ((List.finRange 8).filter (adj r s m i)).length = 3

instance (r s : Fin 6) (m : Fin 64) : Decidable (cubic r s m) := by
  unfold cubic
  infer_instance

def triangleFree (r s : Fin 6) (m : Fin 64) : Prop :=
  ∀ i j k : Fin 8, ¬ (adj r s m i j = true ∧ adj r s m i k = true ∧ adj r s m j k = true)

instance (r s : Fin 6) (m : Fin 64) : Decidable (triangleFree r s m) := by
  unfold triangleFree
  infer_instance

def code (r s : Fin 6) (m : Fin 64) : ℕ := 384 * r.val + 64 * s.val + m.val

def witness : ℕ → Option (Sum (Fin 8 → Fin 8) (Fin 8 → Bool))
  | 628 => some (.inr ![false,true,true,true,false,false,false,true])
  | 684 => some (.inl ![0,2,6,5,1,4,7,3])
  | 732 => some (.inl ![0,1,5,6,2,4,7,3])
  | 1010 => some (.inl ![0,2,7,5,1,4,6,3])
  | 1066 => some (.inr ![false,true,true,true,false,false,true,false])
  | 1114 => some (.inl ![0,1,5,7,2,4,6,3])
  | 1268 => some (.inr ![false,true,true,true,false,false,false,true])
  | 1330 => some (.inl ![0,2,6,4,1,5,7,3])
  | 1494 => some (.inl ![0,1,4,6,2,5,7,3])
  | 1644 => some (.inl ![0,2,7,4,1,5,6,3])
  | 1706 => some (.inr ![false,true,true,true,false,false,true,false])
  | 1870 => some (.inl ![0,1,4,7,2,5,6,3])
  | 2012 => some (.inl ![0,1,5,6,3,4,7,2])
  | 2074 => some (.inl ![0,1,5,7,3,4,6,2])
  | 2134 => some (.inl ![0,1,4,6,3,5,7,2])
  | 2190 => some (.inl ![0,1,4,7,3,5,6,2])
  | _ => none


def validWitness (r s : Fin 6) (m : Fin 64) : Prop :=
  match witness (code r s m) with
  | none => False
  | some (.inl f) =>
    (∀ i j : Fin 8, f i = f j → i = j) ∧
    ∀ i j : Fin 8, adj r s m (f i) (f j) = true ↔ WagnerAdj i j
  | some (.inr p) => ∀ i j : Fin 8, adj r s m i j = true → p i ≠ p j

instance (r s : Fin 6) (m : Fin 64) : Decidable (validWitness r s m) := by
  unfold validWitness
  split <;> infer_instance


private theorem finRangeEight : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide
private theorem finRangeSix : List.finRange 6 = [0,1,2,3,4,5] := by decide

private theorem toNat_bit (b : Bool) : (if b then (1 : ℕ) else 0) = b.toNat := by
  cases b <;> rfl

private theorem pair_beq (a b c d : Fin 8) :
    ((a,b) == (c,d)) = ((a == c) && (b == d)) := rfl


private theorem degreeAt4 (r s : Fin 6) (m : Fin 64) :
    ((List.finRange 8).filter (adj r s m 4)).length =
      (pairMem r 4).toNat + (pairMem s 4).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 1).toNat + (m.val.testBit 2).toNat := by
  rw [← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, toNat_bit,
    adj, edgeForward, finRangeSix, List.any_cons, List.any_nil]
  simp [pairTable, pairMem, pair_beq]
  omega

private theorem degreeAt5 (r s : Fin 6) (m : Fin 64) :
    ((List.finRange 8).filter (adj r s m 5)).length =
      (pairMem r 5).toNat + (pairMem s 5).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 3).toNat + (m.val.testBit 4).toNat := by
  rw [← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, toNat_bit,
    adj, edgeForward, finRangeSix, List.any_cons, List.any_nil]
  simp [pairTable, pairMem, pair_beq]
  omega

private theorem degreeAt6 (r s : Fin 6) (m : Fin 64) :
    ((List.finRange 8).filter (adj r s m 6)).length =
      (pairMem r 6).toNat + (pairMem s 6).toNat + (m.val.testBit 1).toNat + (m.val.testBit 3).toNat + (m.val.testBit 5).toNat := by
  rw [← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, toNat_bit,
    adj, edgeForward, finRangeSix, List.any_cons, List.any_nil]
  simp [pairTable, pairMem, pair_beq]
  omega

private theorem degreeAt7 (r s : Fin 6) (m : Fin 64) :
    ((List.finRange 8).filter (adj r s m 7)).length =
      (pairMem r 7).toNat + (pairMem s 7).toNat + (m.val.testBit 2).toNat + (m.val.testBit 4).toNat + (m.val.testBit 5).toNat := by
  rw [← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, toNat_bit,
    adj, edgeForward, finRangeSix, List.any_cons, List.any_nil]
  simp [pairTable, pairMem, pair_beq]
  omega

private def variableCubic (r s : Fin 6) (m : Fin 64) : Prop :=
    (pairMem r 4).toNat + (pairMem s 4).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 1).toNat + (m.val.testBit 2).toNat = 3 ∧
    (pairMem r 5).toNat + (pairMem s 5).toNat + 1 + (m.val.testBit 0).toNat + (m.val.testBit 3).toNat + (m.val.testBit 4).toNat = 3 ∧
    (pairMem r 6).toNat + (pairMem s 6).toNat + (m.val.testBit 1).toNat + (m.val.testBit 3).toNat + (m.val.testBit 5).toNat = 3 ∧
    (pairMem r 7).toNat + (pairMem s 7).toNat + (m.val.testBit 2).toNat + (m.val.testBit 4).toNat + (m.val.testBit 5).toNat = 3

private instance (r s : Fin 6) (m : Fin 64) : Decidable (variableCubic r s m) := by
  unfold variableCubic
  infer_instance

private def triangleWitness : ℕ → Option (Fin 8 × Fin 8 × Fin 8)
  | 364 => some (3,6,7)
  | 370 => some (3,6,7)
  | 568 => some (5,6,7)
  | 690 => some (2,4,6)
  | 753 => some (1,4,5)
  | 888 => some (5,6,7)
  | 1004 => some (2,4,7)
  | 1129 => some (1,4,5)
  | 1324 => some (2,5,6)
  | 1446 => some (4,6,7)
  | 1509 => some (1,4,5)
  | 1650 => some (2,5,7)
  | 1766 => some (4,6,7)
  | 1891 => some (1,4,5)
  | 1964 => some (2,6,7)
  | 1970 => some (2,6,7)
  | 2033 => some (1,4,5)
  | 2089 => some (1,4,5)
  | 2149 => some (1,4,5)
  | 2211 => some (1,4,5)
  | 2253 => some (1,4,5)
  | 2259 => some (1,4,5)
  | _ => none

private def hasCheckedTriangle (r s : Fin 6) (m : Fin 64) : Prop :=
  match triangleWitness (code r s m) with
  | none => False
  | some (i,j,k) => adj r s m i j = true ∧ adj r s m i k = true ∧ adj r s m j k = true

private instance (r s : Fin 6) (m : Fin 64) : Decidable (hasCheckedTriangle r s m) := by
  unfold hasCheckedTriangle
  split <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkModelCandidates : ∀ (r s : Fin 6) (m : Fin 64),
    variableCubic r s m → validWitness r s m ∨ hasCheckedTriangle r s m := by
  decide +kernel

theorem checkModel (r s : Fin 6) (m : Fin 64)
    (hc : cubic r s m) (ht : triangleFree r s m) : validWitness r s m := by
  have d4 := (degreeAt4 r s m).symm.trans (hc 4)
  have d5 := (degreeAt5 r s m).symm.trans (hc 5)
  have d6 := (degreeAt6 r s m).symm.trans (hc 6)
  have d7 := (degreeAt7 r s m).symm.trans (hc 7)
  rcases checkModelCandidates r s m ⟨d4,d5,d6,d7⟩ with hw | bad
  · exact hw
  · unfold hasCheckedTriangle at bad
    split at bad
    · exact bad.elim
    · exact (ht _ _ _ bad).elim

def encode (f : Fin 6 → Bool) : Fin 64 :=
  Fin.ofNat 64 ((List.finRange 6).foldl (fun acc i => acc + if f i then 2 ^ i.val else 0) 0)

theorem encode_agrees : ∀ (f : Fin 6 → Bool) (i : Fin 6),
    (encode f).val.testBit i.val = f i := by decide +kernel

theorem pair_cover : ∀ d e : Fin 8, 4 ≤ d.val → 4 ≤ e.val → d ≠ e →
    ∃ i : Fin 6, pairTable i = (d,e) ∨ pairTable i = (e,d) := by decide +kernel

theorem pair_outside : ∀ i : Fin 6, 4 ≤ (pairTable i).1.val ∧ 4 ≤ (pairTable i).2.val := by
  decide +kernel


end DegreeEight.CubicWagnerFinite

end CubicWagnerFiniteSource


section EightLinkStructureSource

open Finset SimpleGraph
open scoped Classical

namespace DegreeEight

def NearBipartite {V : Type} (L : SimpleGraph V) : Prop :=
  ∃ (side : V → Bool) (a b : V), ∀ x y, L.Adj x y → side x = side y →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem nearBipartite_adapted {V : Type} (L : SimpleGraph V)
    (h : NearBipartite L) (c : V → V → Bool) (hc : ∀ x y, c x y = c y x) :
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  obtain ⟨side,a,b,hs⟩ := h
  let d (x : V) := if side x = side a then !(c a b) else c a b
  refine ⟨d, ?_⟩
  intro x y hxy ⟨hx,hy⟩
  have hinj (i j r k : Bool) :
      (if i = r then !k else k) = (if j = r then !k else k) → i = j := by
    cases i <;> cases j <;> cases r <;> cases k <;> decide
  have he := hinj (side x) (side y) (side a) (c a b) (hx.trans hy.symm)
  have flip (k : Bool) : (!k) ≠ k := by cases k <;> decide
  rcases hs x y hxy he with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
  · have hx' := hx
    rw [show d x = !(c a b) by simp [d, hxa]] at hx'
    rw [hxa,hyb] at hx'
    exact flip _ hx'
  · have hy' := hy
    rw [show d y = !(c a b) by simp [d, hya]] at hy'
    rw [hxb,hya,hc b a] at hy'
    exact flip _ hy'

theorem triangle_false {V : Type} (L : SimpleGraph V) (hL : L.CliqueFree 3)
    {a b c : V} (hab : L.Adj a b) (hbc : L.Adj b c) (hac : L.Adj a c) : False := by
  classical
  apply hL {a,b,c}
  rw [is3Clique_triple_iff]
  exact ⟨hab, hac, hbc⟩

/-- A triangle-free graph with a vertex missing at most two other vertices
is bipartite after removing at most one edge. -/
theorem nearBipartite_of_two_nonneighbors {V : Type} [Fintype V]
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v : V)
    (hsmall : (insert v (L.neighborFinset v))ᶜ.card ≤ 2) : NearBipartite L := by
  classical
  let T := (insert v (L.neighborFinset v))ᶜ
  let side (z : V) : Bool := decide (L.Adj v z)
  have internal (x y : V) (hxy : L.Adj x y) (hs : side x = side y) :
      x ∈ T ∧ y ∈ T := by
    have he : L.Adj v x ↔ L.Adj v y := by
      simpa [side] using congrArg (fun b : Bool => b = true) hs
    have hnx : ¬ L.Adj v x := fun h => triangle_false L hL h hxy (he.mp h)
    have hny : ¬ L.Adj v y := fun h => hnx (he.mpr h)
    have hxv : x ≠ v := fun h => hny (h ▸ hxy)
    have hyv : y ≠ v := fun h => hnx (by simpa [h] using hxy.symm)
    simpa [T, mem_compl, mem_insert, mem_neighborFinset, not_or] using
      And.intro (And.intro hxv hnx) (And.intro hyv hny)
  by_cases hex : ∃ a ∈ T, ∃ b ∈ T, L.Adj a b
  · obtain ⟨a,ha,b,hb,hab⟩ := hex
    have heq : ({a,b} : Finset V) = T := by
      apply eq_of_subset_of_card_le
      · simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨ha,hb⟩
      · calc T.card ≤ 2 := hsmall
             _ = ({a,b} : Finset V).card := by simp [hab.ne]
    refine ⟨side,a,b,?_⟩
    intro x y hxy hs
    obtain ⟨hx,hy⟩ := internal x y hxy hs
    rw [← heq] at hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (L.irrefl hxy).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (L.irrefl hxy).elim
  · refine ⟨side,v,v,?_⟩
    intro x y hxy hs
    obtain ⟨hx,hy⟩ := internal x y hxy hs
    exact False.elim (hex ⟨x,hx,y,hy,hxy⟩)

theorem max_degree_four {V : Type} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (hbad : ¬ NearBipartite L)
    (v : V) : L.degree v ≤ 4 := by
  classical
  by_contra! hd
  apply hbad
  apply nearBipartite_of_two_nonneighbors L hL v
  rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree, hV]
  omega

/-- Two adjacent vertices of degree four already give a bipartition of a
triangle-free eight-vertex graph. -/
theorem nearBipartite_of_adjacent_degree_four {V : Type} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (x y : V) (hxy : L.Adj x y) (hx : L.degree x = 4) (hy : L.degree y = 4) :
    NearBipartite L := by
  classical
  have hdis : Disjoint (L.neighborFinset x) (L.neighborFinset y) := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact triangle_false L hL hxy ((L.mem_neighborFinset y z).mp hzy)
      ((L.mem_neighborFinset x z).mp hzx)
  have hcover : L.neighborFinset x ∪ L.neighborFinset y = univ := by
    apply Finset.eq_univ_of_card
    rw [card_union_of_disjoint hdis, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, hx,hy,hV]
  have cover (z : V) : L.Adj x z ∨ L.Adj y z := by
    have hz : z ∈ L.neighborFinset x ∪ L.neighborFinset y := by rw [hcover]; exact mem_univ z
    simpa only [mem_union, mem_neighborFinset] using hz
  refine ⟨fun z => decide (L.Adj x z), x,x, ?_⟩
  intro a b hab hs
  have he : L.Adj x a ↔ L.Adj x b := by
    simpa using congrArg (fun q : Bool => q = true) hs
  by_cases hxa : L.Adj x a
  · exact (triangle_false L hL hxa hab (he.mp hxa)).elim
  · have hxb : ¬ L.Adj x b := fun h => hxa (he.mpr h)
    exact (triangle_false L hL ((cover a).resolve_left hxa) hab
      ((cover b).resolve_left hxb)).elim

theorem not_adjacent_degree_four {V : Type} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) (x y : V)
    (hx : L.degree x = 4) (hy : L.degree y = 4) : ¬ L.Adj x y :=
  fun hxy => hbad (nearBipartite_of_adjacent_degree_four hV L hL x y hxy hx hy)

theorem nearBipartite_of_outside_edge_cover {V : Type} [Fintype V]
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v a b : V)
    (hcover : ∀ x y, x ∈ (insert v (L.neighborFinset v))ᶜ →
      y ∈ (insert v (L.neighborFinset v))ᶜ → L.Adj x y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)) : NearBipartite L := by
  classical
  refine ⟨fun z => decide (L.Adj v z), a, b, ?_⟩
  intro x y hxy hs
  have he : L.Adj v x ↔ L.Adj v y := by
    simpa using congrArg (fun b : Bool => b = true) hs
  have hnx : ¬ L.Adj v x := fun h => triangle_false L hL h hxy (he.mp h)
  have hny : ¬ L.Adj v y := fun h => hnx (he.mpr h)
  have hxv : x ≠ v := fun h => hny (h ▸ hxy)
  have hyv : y ≠ v := fun h => hnx (by simpa [h] using hxy.symm)
  apply hcover x y _ _ hxy
  · simpa using And.intro hxv hnx
  · simpa using And.intro hyv hny

/-- The three nonneighbors of a degree-four vertex induce a path. -/
theorem degree_four_complement_path {V : Type} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) (v : V) (hv : L.degree v = 4) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (insert v (L.neighborFinset v))ᶜ = {a,b,c} ∧
      L.Adj a b ∧ L.Adj a c ∧ ¬ L.Adj b c := by
  classical
  have hcard : (insert v (L.neighborFinset v))ᶜ.card = 3 := by
    rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, hV, hv]
  obtain ⟨a,b,c,hab,hac,hbc,hT⟩ := card_eq_three.mp hcard
  have near (p q : V)
      (hpq : ∀ x y, x ∈ ({a,b,c} : Finset V) → y ∈ ({a,b,c} : Finset V) →
        L.Adj x y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) : False := by
    apply hbad
    apply nearBipartite_of_outside_edge_cover L hL v p q
    simpa only [hT] using hpq
  by_cases eab : L.Adj a b <;> by_cases eac : L.Adj a c <;> by_cases ebc : L.Adj b c
  · exact (triangle_false L hL eab ebc eac).elim
  · exact ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩
  · refine ⟨b,a,c,hab.symm,hbc,hac,?_,eab.symm,ebc,eac⟩
    rw [hT]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · exfalso
    apply near a b
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eac hxy).elim |
      exact (eac hxy.symm).elim | exact (ebc hxy).elim | exact (ebc hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · refine ⟨c,a,b,hac.symm,hbc.symm,hab,?_,eac.symm,ebc.symm,eab⟩
    rw [hT]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · exfalso
    apply near a c
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (ebc hxy).elim | exact (ebc hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · exfalso
    apply near b c
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (eac hxy).elim | exact (eac hxy.symm).elim |
      exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
  · exfalso
    apply near a a
    intro x y hx hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (L.irrefl hxy).elim | exact (eab hxy).elim |
      exact (eab hxy.symm).elim | exact (eac hxy).elim | exact (eac hxy.symm).elim |
      exact (ebc hxy).elim | exact (ebc hxy.symm).elim

/-- A proper coloring after removing a vertex can be extended with at most
one exceptional edge if either side contains at most one neighbor. -/
theorem nearBipartite_of_small_side {V : Type} [Fintype V]
    (L : SimpleGraph V) (v : V) (p : V → Bool)
    (hp : ∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y)
    (b : Bool) (hb : ((L.neighborFinset v).filter (fun z => p z = b)).card ≤ 1) :
    NearBipartite L := by
  classical
  letI : Nonempty V := ⟨v⟩
  obtain ⟨a,ha⟩ := card_le_one_iff_subset_singleton.mp hb
  let side (z : V) := if z = v then b else p z
  refine ⟨side,v,a,?_⟩
  intro x y hxy hs
  by_cases hx : x = v
  · subst x
    have hyv : y ≠ v := hxy.ne.symm
    have hpy : p y = b := by simpa [side,hyv] using hs.symm
    have hya : y = a := mem_singleton.mp (ha (mem_filter.mpr
      ⟨(L.mem_neighborFinset v y).mpr hxy,hpy⟩))
    exact Or.inl ⟨rfl,hya⟩
  · by_cases hy : y = v
    · subst y
      have hpx : p x = b := by simpa [side,hx] using hs
      have hxa : x = a := mem_singleton.mp (ha (mem_filter.mpr
        ⟨(L.mem_neighborFinset v x).mpr hxy.symm,hpx⟩))
      exact Or.inr ⟨hxa,rfl⟩
    · exact (hp x y hx hy hxy (by simpa [side,hx,hy] using hs)).elim

theorem balanced_of_not_near {V : Type} [Fintype V]
    (L : SimpleGraph V) (hbad : ¬ NearBipartite L) (v : V)
    (hv : L.degree v = 4) (p : V → Bool)
    (hp : ∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) :
    ∀ b : Bool, ((L.neighborFinset v).filter (fun z => p z = b)).card = 2 := by
  classical
  have hlo (b : Bool) : 2 ≤ ((L.neighborFinset v).filter (fun z => p z = b)).card := by
    by_contra! h
    exact hbad (nearBipartite_of_small_side L v p hp b (by omega))
  have hsum : ((L.neighborFinset v).filter (fun z => p z = false)).card +
      ((L.neighborFinset v).filter (fun z => p z = true)).card = 4 := by
    have h := card_filter_add_card_filter_not (s := L.neighborFinset v) (fun z => p z = false)
    simpa [Bool.not_eq_false,card_neighborFinset_eq_degree,hv] using h
  intro b
  cases b <;> have hfalse := hlo false <;> have htrue := hlo true <;> omega

/-- A path on the three nonneighbors produces a proper two-coloring after
the degree-four vertex is removed. -/
theorem path_complement_coloring {V : Type} [Fintype V]
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : (insert v (L.neighborFinset v))ᶜ = {a,b,c})
    (eab : L.Adj a b) (eac : L.Adj a c) (ebc : ¬ L.Adj b c) :
    ∃ p : V → Bool,
      (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
      (∀ x, L.Adj v x → L.Adj a x → p x = false) ∧
      (∀ x, L.Adj v x → p x = false → ∀ z, z ≠ v → L.Adj x z → z = a) := by
  classical
  have outside (z : V) (hz : z ∈ ({a,b,c} : Finset V)) : z ≠ v ∧ ¬ L.Adj v z := by
    have h : z ∈ (insert v (L.neighborFinset v))ᶜ := by rw [hT]; exact hz
    simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using h
  have oa := outside a (by simp)
  have ob := outside b (by simp)
  have oc := outside c (by simp)
  have casesT (z : V) (hzv : z ≠ v) (hzn : ¬ L.Adj v z) : z = a ∨ z = b ∨ z = c := by
    have hz : z ∈ (insert v (L.neighborFinset v))ᶜ := by
      simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using And.intro hzv hzn
    rw [hT] at hz
    simpa only [mem_insert,mem_singleton] using hz
  let p (z : V) : Bool := decide (z = a ∨ (L.Adj v z ∧ ¬ L.Adj a z))
  have cross (x z : V) (hx : L.Adj v x) (hzv : z ≠ v) (hzn : ¬ L.Adj v z)
      (hxz : L.Adj x z) : p x ≠ p z := by
    have hxa : x ≠ a := fun h => oa.2 (h ▸ hx)
    rcases casesT z hzv hzn with rfl | rfl | rfl
    · simp [p,hxa,hxz.symm]
    · have hax : ¬ L.Adj a x := fun h => triangle_false L hL eab hxz.symm h
      simp [p,hx,hax,hab.symm,ob.2]
    · have hax : ¬ L.Adj a x := fun h => triangle_false L hL eac hxz.symm h
      simp [p,hx,hax,hac.symm,oc.2]
  refine ⟨p,?_,?_,?_⟩
  · intro x y hxv hyv hxy
    by_cases hx : L.Adj v x
    · by_cases hy : L.Adj v y
      · exact (triangle_false L hL hx hxy hy).elim
      · exact cross x y hx hyv hy hxy
    · by_cases hy : L.Adj v y
      · exact Ne.symm (cross y x hy hxv hx hxy.symm)
      · rcases casesT x hxv hx with rfl | rfl | rfl <;>
          rcases casesT y hyv hy with rfl | rfl | rfl
        all_goals first | exact (L.irrefl hxy).elim | exact (ebc hxy).elim |
          exact (ebc hxy.symm).elim | simp [p,oa.2,ob.2,oc.2,hab.symm,hac.symm]
  · intro x hx hax
    have hxa : x ≠ a := fun h => oa.2 (h ▸ hx)
    simp [p,hxa,hax]
  · intro x hx hpx z hzv hxz
    have hax : L.Adj a x := by
      by_contra hn
      have : p x = true := by simp [p,hx,hn]
      rw [this] at hpx
      contradiction
    have hzn : ¬ L.Adj v z := fun h => triangle_false L hL hx hxz h
    rcases casesT z hzv hzn with rfl | rfl | rfl
    · rfl
    · exact (triangle_false L hL eab hxz.symm hax).elim
    · exact (triangle_false L hL eac hxz.symm hax).elim

theorem degree_four_profile {V : Type} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) (v : V) (hv : L.degree v = 4) :
    ∃ p : V → Bool,
      (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
      (∀ b : Bool, ((L.neighborFinset v).filter (fun z => p z = b)).card = 2) ∧
      ∃ leaf w, L.Adj v leaf ∧ w ≠ v ∧
        (∀ z, z ≠ v → L.Adj leaf z → z = w) := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩ := degree_four_complement_path hV L hL hbad v hv
  obtain ⟨p,hp,-,hleaf⟩ := path_complement_coloring L hL v a b c hab hac hbc hT eab eac ebc
  have hbal := balanced_of_not_near L hbad v hv p hp
  obtain ⟨leaf,hleafN⟩ := card_pos.mp (show 0 < ((L.neighborFinset v).filter (fun z => p z = false)).card by rw [hbal]; omega)
  obtain ⟨hleafN,hleafFalse⟩ := mem_filter.mp hleafN
  have hleafAdj := (L.mem_neighborFinset v leaf).mp hleafN
  have hav : a ≠ v := by
    have ha : a ∈ (insert v (L.neighborFinset v))ᶜ := by rw [hT]; simp
    intro h
    exact mem_compl.mp ha (mem_insert.mpr (Or.inl h))
  exact ⟨p,hp,hbal,leaf,a,hleafAdj,hav,hleaf leaf hleafAdj hleafFalse⟩

end DegreeEight

end EightLinkStructureSource


section CubicWagnerSource

/- A triangle-free cubic eight-vertex graph is Wagner or bipartite. -/

namespace DegreeEight

open Finset SimpleGraph CubicWagnerFinite
open scoped Classical

private theorem canonical_chart {V : Type} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (hc : ∀ v : V, L.degree v = 3) :
    ∃ f : Fin 8 ≃ V,
      (∀ j, L.Adj (f 0) (f j) ↔ j = 1 ∨ j = 2 ∨ j = 3) ∧
      ∀ j, L.Adj (f 1) (f j) ↔ j = 0 ∨ pairMem 0 j = true := by
  obtain ⟨o⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hN0c : (L.neighborFinset o).card = 3 := (L.card_neighborFinset_eq_degree o).trans (hc o)
  obtain ⟨a,b,c,hab,hac,hbc,hN0⟩ := Finset.card_eq_three.mp hN0c
  have oa : L.Adj o a := (L.mem_neighborFinset o a).mp (by rw [hN0]; simp)
  have ob : L.Adj o b := (L.mem_neighborFinset o b).mp (by rw [hN0]; simp)
  have oc : L.Adj o c := (L.mem_neighborFinset o c).mp (by rw [hN0]; simp)
  have ho : o ∈ L.neighborFinset a := (L.mem_neighborFinset a o).mpr oa.symm
  have hN1c : ((L.neighborFinset a).erase o).card = 2 := by
    rw [card_erase_of_mem ho, L.card_neighborFinset_eq_degree, hc]
  obtain ⟨d,e,hde,hN1erase⟩ := card_eq_two.mp hN1c
  have hN1 : L.neighborFinset a = {o,d,e} := by rw [← insert_erase ho, hN1erase]
  have hdm : d ∈ (L.neighborFinset a).erase o := by rw [hN1erase]; simp
  have hem : e ∈ (L.neighborFinset a).erase o := by rw [hN1erase]; simp
  have hdo := (mem_erase.mp hdm).1
  have heo := (mem_erase.mp hem).1
  have ad := (L.mem_neighborFinset a d).mp (mem_erase.mp hdm).2
  have ae := (L.mem_neighborFinset a e).mp (mem_erase.mp hem).2
  have hdb : d ≠ b := fun h => triangle_false L hL oa (h ▸ ad) ob
  have hdc : d ≠ c := fun h => triangle_false L hL oa (h ▸ ad) oc
  have heb : e ≠ b := fun h => triangle_false L hL oa (h ▸ ae) ob
  have hec : e ≠ c := fun h => triangle_false L hL oa (h ▸ ae) oc
  have on : o ∉ ({a,b,c,d,e} : Finset V) := by
    simp [oa.ne,ob.ne,oc.ne,hdo.symm,heo.symm]
  have an : a ∉ ({b,c,d,e} : Finset V) := by simp [hab,hac,ad.ne,ae.ne]
  have bn : b ∉ ({c,d,e} : Finset V) := by simp [hbc,hdb.symm,heb.symm]
  have cn : c ∉ ({d,e} : Finset V) := by simp [hdc.symm,hec.symm]
  have hrest : (({o,a,b,c,d,e} : Finset V)ᶜ).card = 2 := by
    rw [card_compl, card_insert_of_notMem on, card_insert_of_notMem an,
      card_insert_of_notMem bn, card_insert_of_notMem cn, card_pair hde, hV]
  obtain ⟨f,g,hfg,hfgset⟩ := card_eq_two.mp hrest
  have fn : f ∉ ({o,a,b,c,d,e} : Finset V) := mem_compl.mp (by rw [hfgset]; simp)
  have gn : g ∉ ({o,a,b,c,d,e} : Finset V) := mem_compl.mp (by rw [hfgset]; simp)
  simp only [mem_insert,mem_singleton,not_or] at fn gn
  let label : Fin 8 → V := ![o,a,b,c,d,e,f,g]
  have hlabel : Function.Injective label := by
    have f0 : f ≠ o := fn.1
    have f1 : f ≠ a := fn.2.1
    have f2 : f ≠ b := fn.2.2.1
    have f3 : f ≠ c := fn.2.2.2.1
    have f4 : f ≠ d := fn.2.2.2.2.1
    have f5 : f ≠ e := fn.2.2.2.2.2
    have g0 : g ≠ o := gn.1
    have g1 : g ≠ a := gn.2.1
    have g2 : g ≠ b := gn.2.2.1
    have g3 : g ≠ c := gn.2.2.2.1
    have g4 : g ≠ d := gn.2.2.2.2.1
    have g5 : g ≠ e := gn.2.2.2.2.2
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [label, oa.ne, oa.ne.symm, ob.ne, ob.ne.symm, oc.ne, oc.ne.symm,
        hab, hab.symm, hac, hac.symm, hbc, hbc.symm, ad.ne, ad.ne.symm, ae.ne, ae.ne.symm,
        hdo, hdo.symm, heo, heo.symm, hdb, hdb.symm, hdc, hdc.symm, heb, heb.symm, hec, hec.symm,
        hde, hde.symm, f0, f0.symm, f1, f1.symm, f2, f2.symm, f3, f3.symm, f4, f4.symm,
        f5, f5.symm, g0, g0.symm, g1, g1.symm, g2, g2.symm, g3, g3.symm, g4, g4.symm,
        g5, g5.symm, hfg, hfg.symm]
  have hs : Function.Surjective label :=
    (Fintype.bijective_iff_injective_and_card label).mpr ⟨hlabel, by simp [hV]⟩ |>.2
  refine ⟨Equiv.ofBijective label ⟨hlabel,hs⟩, ?_, ?_⟩
  · intro j
    change L.Adj o (label j) ↔ _
    rw [← L.mem_neighborFinset, hN0]
    change label j ∈ ({label 1,label 2,label 3} : Finset V) ↔ _
    simp only [mem_insert, mem_singleton, hlabel.eq_iff]
  · intro j
    change L.Adj a (label j) ↔ _
    rw [← L.mem_neighborFinset, hN1]
    change label j ∈ ({label 0,label 4,label 5} : Finset V) ↔ _
    simp only [mem_insert, mem_singleton, hlabel.eq_iff]
    simp [pairMem, pairTable]

private theorem below_cases : ∀ i : Fin 8, i.val < 4 →
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel

private theorem pairMem_zero : ∀ k : Fin 6, pairMem k 0 = false := by decide +kernel

private theorem remaining_row (Q : SimpleGraph (Fin 8)) (hQ : Q.CliqueFree 3)
    (h0 : ∀ j, Q.Adj 0 j ↔ j = 1 ∨ j = 2 ∨ j = 3)
    (i : Fin 8) (hi : i = 2 ∨ i = 3) (hc : Q.degree i = 3) :
    ∃ r : Fin 6, ∀ j, Q.Adj i j ↔ j = 0 ∨ pairMem r j = true := by
  have h0i : Q.Adj 0 i := (h0 i).mpr (Or.inr hi)
  have hN0 : 0 ∈ Q.neighborFinset i := (Q.mem_neighborFinset i 0).mpr h0i.symm
  have hc2 : ((Q.neighborFinset i).erase 0).card = 2 := by
    rw [card_erase_of_mem hN0, Q.card_neighborFinset_eq_degree, hc]
  obtain ⟨d,e,hde,hN⟩ := card_eq_two.mp hc2
  have outside (j : Fin 8) (hj : j ∈ (Q.neighborFinset i).erase 0) : 4 ≤ j.val := by
    by_contra! hn
    rcases below_cases j hn with hj0 | hj1 | hj2 | hj3
    · exact (mem_erase.mp hj).1 hj0
    all_goals
      have h0j := (h0 j).mpr (by tauto)
      exact triangle_false Q hQ h0i
        ((Q.mem_neighborFinset i j).mp (mem_erase.mp hj).2) h0j
  obtain ⟨r,hr⟩ := pair_cover d e
    (outside d (by rw [hN]; simp)) (outside e (by rw [hN]; simp)) hde
  have hN' : Q.neighborFinset i = {0,d,e} := by rw [← insert_erase hN0, hN]
  refine ⟨r, fun j => ?_⟩
  rw [← Q.mem_neighborFinset, hN']
  rcases hr with hr | hr
  · simp [pairMem, hr]
  · simp [pairMem, hr, or_comm]

private theorem represented_adj (Q : SimpleGraph (Fin 8))
    (h0 : ∀ j, Q.Adj 0 j ↔ j = 1 ∨ j = 2 ∨ j = 3)
    (r s : Fin 6) (h1 : ∀ j, Q.Adj 1 j ↔ j = 0 ∨ pairMem 0 j = true)
    (h2 : ∀ j, Q.Adj 2 j ↔ j = 0 ∨ pairMem r j = true)
    (h3 : ∀ j, Q.Adj 3 j ↔ j = 0 ∨ pairMem s j = true) :
    ∃ m : Fin 64, ∀ i j, Q.Adj i j ↔ adj r s m i j = true := by
  let m := encode (fun k => decide (Q.Adj (pairTable k).1 (pairTable k).2))
  have hmask (k : Fin 6) : m.val.testBit k.val = true ↔
      Q.Adj (pairTable k).1 (pairTable k).2 := by
    simp [m, encode_agrees]
  have low (i j : Fin 8) (hi : i.val < 4) :
      edgeForward r s m i j = true ↔ Q.Adj i j ∧ (i = 0 ∨ j ≠ 0) := by
    rcases below_cases i hi with rfl | rfl | rfl | rfl
    · simp [edgeForward, h0, or_assoc]
    · by_cases hj : j = 0 <;> simp [edgeForward, h1, hj, pairMem_zero]
    · by_cases hj : j = 0 <;> simp [edgeForward, h2, hj, pairMem_zero]
    · by_cases hj : j = 0 <;> simp [edgeForward, h3, hj, pairMem_zero]
  have high (i j : Fin 8) (hi : 4 ≤ i.val) :
      edgeForward r s m i j = true ↔ ∃ k : Fin 6, (i,j) = pairTable k ∧ Q.Adj i j := by
    have hi0 : i ≠ 0 := fun h => by subst i; omega
    have hi1 : i ≠ 1 := fun h => by subst i; omega
    have hi2 : i ≠ 2 := fun h => by subst i; omega
    have hi3 : i ≠ 3 := fun h => by subst i; omega
    simp only [edgeForward, hi0, hi1, hi2, hi3, if_false, List.any_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨k,hk,hbit⟩
      exact ⟨k,hk,by simpa only [← hk] using (hmask k).mp hbit⟩
    · rintro ⟨k,hk,hadj⟩
      exact ⟨k,hk,(hmask k).mpr (by simpa only [← hk] using hadj)⟩
  have forward_sound (i j : Fin 8) (h : edgeForward r s m i j = true) : Q.Adj i j := by
    by_cases hi : i.val < 4
    · exact ((low i j hi).mp h).1
    · obtain ⟨_,_,h⟩ := (high i j (by omega)).mp h
      exact h
  refine ⟨m, fun i j => ?_⟩
  simp only [adj, Bool.or_eq_true]
  constructor
  · intro hij
    by_cases h0i : i = 0
    · subst i
      exact Or.inl ((low 0 j (by decide)).mpr ⟨hij, Or.inl rfl⟩)
    by_cases h0j : j = 0
    · subst j
      exact Or.inr ((low 0 i (by decide)).mpr ⟨hij.symm, Or.inl rfl⟩)
    by_cases hi : i.val < 4
    · exact Or.inl ((low i j hi).mpr ⟨hij, Or.inr h0j⟩)
    by_cases hj : j.val < 4
    · exact Or.inr ((low j i hj).mpr ⟨hij.symm, Or.inr h0i⟩)
    obtain ⟨k,hk | hk⟩ := pair_cover i j (by omega) (by omega) hij.ne
    · exact Or.inl ((high i j (by omega)).mpr ⟨k,hk.symm,hij⟩)
    · exact Or.inr ((high j i (by omega)).mpr ⟨k,hk.symm,hij.symm⟩)
  · exact fun h => h.elim (forward_sound i j) (fun hh => (forward_sound j i hh).symm)

theorem cubic_eq_wagner {V : Type} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (hbad : ¬ NearBipartite L)
    (hc : ∀ v : V, L.degree v = 3) :
    ∃ f : Fin 8 ≃ V, ∀ i j : Fin 8, L.Adj (f i) (f j) ↔ WagnerAdj i j := by
  obtain ⟨f,h0,h1⟩ := canonical_chart hV L hL hc
  let Q := L.comap f
  have hQc (i : Fin 8) : Q.degree i = 3 :=
    ((SimpleGraph.Iso.comap f L).degree_eq i).symm.trans (hc (f i))
  have hQ : Q.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact triangle_false L hL ab bc ac
  obtain ⟨r,h2⟩ := remaining_row Q hQ h0 2 (Or.inl rfl) (hQc 2)
  obtain ⟨s,h3⟩ := remaining_row Q hQ h0 3 (Or.inr rfl) (hQc 3)
  obtain ⟨m,hm⟩ := represented_adj Q h0 r s h1 h2 h3
  have hd : CubicWagnerFinite.cubic r s m := by
    intro i
    let li := (List.finRange 8).filter (CubicWagnerFinite.adj r s m i)
    have hn := (List.nodup_finRange 8).filter (CubicWagnerFinite.adj r s m i)
    have he : li.toFinset = Q.neighborFinset i := by
      ext j
      simp [li, Q.mem_neighborFinset, hm]
    change li.length = 3
    rw [← List.toFinset_card_of_nodup (show li.Nodup from hn), he, Q.card_neighborFinset_eq_degree]
    exact hQc i
  have ht : CubicWagnerFinite.triangleFree r s m := by
    intro i j k ⟨hij,hik,hjk⟩
    exact triangle_false Q hQ ((hm i j).mpr hij) ((hm j k).mpr hjk) ((hm i k).mpr hik)
  have hw := checkModel r s m hd ht
  unfold validWitness at hw
  split at hw
  · exact hw.elim
  · rename_i p hp
    let ep := Equiv.ofBijective p ⟨hw.1, Finite.surjective_of_injective hw.1⟩
    exact ⟨ep.trans f, fun i j => (hm (p i) (p j)).trans (hw.2 i j)⟩
  · rename_i p hp
    exfalso
    apply hbad
    refine ⟨p ∘ f.symm, f 0, f 0, fun x y hxy hsame => ?_⟩
    have hxy' : Q.Adj (f.symm x) (f.symm y) := by simpa [Q] using hxy
    exact (hw _ _ ((hm _ _).mp hxy') hsame).elim


end DegreeEight

end CubicWagnerSource


section CoreLinkBridgeSource

open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

/-- A minimal edge-arrowing core cannot have a near-bipartite link. -/
theorem core_link_not_near {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : 0 < C.degree v) :
    ¬ NearBipartite (C.induce (C.neighborSet v)) := by
  classical
  intro hnear
  obtain ⟨u0,hu0⟩ := (C.degree_pos_iff_exists_adj v).mp hv
  obtain ⟨c,hc0⟩ := hdel s(v,u0) hu0
  have hc : FullNeighborhood.Good (C.deleteIncidenceSet v) c := by
    intro t ht
    apply hc0 t
    refine ⟨?_,ht.2⟩
    intro a ha b hb hab
    have h := SimpleGraph.deleteIncidenceSet_adj.mp (ht.1 ha hb hab)
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨h.1, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact h.2.1 rfl
    · exact h.2.2 rfl
  let N := C.neighborFinset v
  let L := C.induce (C.neighborSet v)
  let colEdge (i j : C.neighborSet v) : Bool := c s(i.val,j.val)
  have hsym : ∀ i j, colEdge i j = colEdge j i := fun i j => by
    simp [colEdge,Sym2.eq_swap]
  obtain ⟨d,hd⟩ := nearBipartite_adapted L hnear colEdge hsym
  let colOf (x : Fin n) : Bool := if hx : C.Adj v x then d ⟨x,hx⟩ else false
  let c' : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y =>
    if x = v then colOf y else if y = v then colOf x else c s(x, y), by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy, Sym2.eq_swap]⟩
  apply hbad
  refine ⟨c', fun t ht => ?_⟩
  by_cases hvt : v ∈ t
  · have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.2]
    obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
    have hav_ne : a ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
    have hbv_ne : b ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
    have htab : t = {v, a, b} := by rw [← insert_erase hvt, heq]
    subst htab
    have hva : C.Adj v a := ht.1 (by simp) (by simp) hav_ne.symm
    have hvb : C.Adj v b := ht.1 (by simp) (by simp) hbv_ne.symm
    have hab' : C.Adj a b := ht.1 (by simp) (by simp) hab
    have haN : a ∈ N := (C.mem_neighborFinset v a).mpr hva
    have hbN : b ∈ N := (C.mem_neighborFinset v b).mpr hvb
    let i : C.neighborSet v := ⟨a,hva⟩
    let j : C.neighborSet v := ⟨b,hvb⟩
    have heqvi : i.val = a := rfl
    have heqvj : j.val = b := rfl
    have hLij : L.Adj i j := by change C.Adj i.val j.val; rw [heqvi, heqvj]; exact hab'
    have hnot := hd i j hLij
    have hcva : c' s(v, a) = d i := by simp [c', colOf, hva, i]
    have hcvb : c' s(v, b) = d j := by simp [c', colOf, hvb, j]
    have hcab : c' s(a, b) = colEdge i j := by
      simp [c', hav_ne, hbv_ne, colEdge, heqvi, heqvj]
    cases h1 : d i <;> cases h2 : d j <;> cases h3 : colEdge i j
    · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
    · exact ⟨⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩,
             ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
    · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
             ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
    · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
             ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
    · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
             ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
    · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
             ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
    · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
             ⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩⟩
    · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
  · have hsurv : (C.deleteIncidenceSet v).IsNClique 3 t := by
      refine ⟨?_, ht.2⟩
      intro a ha b hb hab
      exact SimpleGraph.deleteIncidenceSet_adj.mpr
        ⟨ht.1 ha hb hab, fun h => hvt (h ▸ ha), fun h => hvt (h ▸ hb)⟩
    obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t hsurv
    have hav : a ≠ v := fun h => hvt (h ▸ ha)
    have hbv : b ≠ v := fun h => hvt (h ▸ hb)
    have hav' : a' ≠ v := fun h => hvt (h ▸ ha')
    have hbv' : b' ≠ v := fun h => hvt (h ▸ hb')
    exact ⟨⟨a, ha, b, hb, hab, by simp [c', hav, hbv, htrue]⟩,
           ⟨a', ha', b', hb', hab', by simp [c', hav', hbv', hfalse]⟩⟩
end DegreeEight

end CoreLinkBridgeSource


section CoreLinkCountsSource

/- Degree and edge counts for links in a finite graph. -/

namespace DegreeEight

open Finset SimpleGraph
open scoped Classical

theorem link_triangle_free {V : Type} {C : SimpleGraph V} (hC : C.CliqueFree 4) (v : V) :
    (C.induce (C.neighborSet v)).CliqueFree 3 := by
  intro t ht
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact FullNeighborhood.Case53Support.not_four_clique hC a.property b.property c.property hab hac hbc

theorem link_degree_eq_filter {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n)
    (u : C.neighborSet v) :
    (C.induce (C.neighborSet v)).degree u = ((C.neighborFinset v).filter (C.Adj u.val)).card := by
  let L := C.induce (C.neighborSet v)
  rw [← L.card_neighborFinset_eq_degree u]
  symm
  apply Finset.card_bij (fun x hx => (⟨x, (C.mem_neighborFinset v x).mp
    (mem_filter.mp hx).1⟩ : C.neighborSet v))
  · intro x hx
    exact (L.mem_neighborFinset u _).mpr (mem_filter.mp hx).2
  · intro x _ y _ h
    exact congrArg Subtype.val h
  · intro w hw
    exact ⟨w.val, mem_filter.mpr ⟨(C.mem_neighborFinset v w.val).mpr w.property,
      (L.mem_neighborFinset u w).mp hw⟩, Subtype.ext rfl⟩

theorem link_degree_symm {n : ℕ} (C : SimpleGraph (Fin n)) {u v : Fin n}
    (h : C.Adj v u) :
    (C.induce (C.neighborSet v)).degree ⟨u,h⟩ =
      (C.induce (C.neighborSet u)).degree ⟨v,h.symm⟩ := by
  rw [link_degree_eq_filter, link_degree_eq_filter]
  congr 1
  ext x
  simp [and_comm]

theorem link_edges_eq_incident_triangles {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n) :
    (C.induce (C.neighborSet v)).edgeFinset.card =
      ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
  let L := C.induce (C.neighborSet v)
  have hsum :
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        ∑ u : C.neighborSet v, L.degree u := by
    apply Finset.sum_bij (fun x hx => (⟨x, (C.mem_neighborFinset v x).mp hx⟩ : C.neighborSet v))
    · simp
    · intro x _ y _ h
      exact congrArg Subtype.val h
    · intro u _
      exact ⟨u.val, (C.mem_neighborFinset v u.val).mpr u.property, Subtype.ext rfl⟩
    · intro x hx
      symm
      exact link_degree_eq_filter C v ⟨x, (C.mem_neighborFinset v x).mp hx⟩
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  have hc := FullNeighborhood.Case53Support.link_eq_twice_tri C v
  change L.edgeFinset.card = _
  omega

theorem link_edges_le_twelve {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n)
    (hv : C.degree v = 8)
    (hdeg : ∀ w : C.neighborSet v, (C.induce (C.neighborSet v)).degree w ≤ 3) :
    (C.induce (C.neighborSet v)).edgeFinset.card ≤ 12 := by
  let L := C.induce (C.neighborSet v)
  have hc := (C.card_neighborSet_eq_degree v).trans hv
  have hsum : ∑ w : C.neighborSet v, L.degree w ≤ ∑ _ : C.neighborSet v, (3 : ℕ) :=
    Finset.sum_le_sum (fun w _ => hdeg w)
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  simp [hc] at hsum
  change L.edgeFinset.card ≤ 12
  omega

theorem link_cubic_of_twelve {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n)
    (hv : C.degree v = 8)
    (hdeg : ∀ w : C.neighborSet v, (C.induce (C.neighborSet v)).degree w ≤ 3)
    (ht : (C.induce (C.neighborSet v)).edgeFinset.card = 12) :
    ∀ w : C.neighborSet v, (C.induce (C.neighborSet v)).degree w = 3 := by
  let L := C.induce (C.neighborSet v)
  intro w
  change L.degree w = 3
  by_contra hne
  have hlt := lt_of_le_of_ne (hdeg w) hne
  have hc := (C.card_neighborSet_eq_degree v).trans hv
  have hsum : ∑ w : C.neighborSet v, L.degree w < ∑ _ : C.neighborSet v, (3 : ℕ) :=
    Finset.sum_lt_sum (fun u _ => hdeg u) ⟨w, Finset.mem_univ _, hlt⟩
  change L.edgeFinset.card = 12 at ht
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ht] at hsum
  simp [hc] at hsum


end DegreeEight

end CoreLinkCountsSource


section CoreEightFourSource

/- A non-Wagner twelve-triangle degree-eight core vertex has a four-port link vertex. -/

namespace DegreeEight
open Finset SimpleGraph
open scoped Classical

theorem bad_eight_twelve_noncubic_four {V : Type} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) (he : L.edgeFinset.card = 12)
    (hnoncubic : ¬ ∀ v, L.degree v = 3) : ∃ v, L.degree v = 4 := by
  classical
  by_contra hfour
  apply hnoncubic
  have hdeg (v : V) : L.degree v ≤ 3 := by
    have hm := max_degree_four hV L hL hbad v
    have hn : L.degree v ≠ 4 := fun h => hfour ⟨v,h⟩
    omega
  intro v
  by_contra hv
  have hlt := lt_of_le_of_ne (hdeg v) hv
  have hsum : ∑ w : V, L.degree w < ∑ _ : V, (3 : ℕ) :=
    sum_lt_sum (fun w _ => hdeg w) ⟨v,mem_univ _,hlt⟩
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges,he] at hsum
  simp [hV] at hsum

theorem core_wagner_of_link_cubic {n : ℕ} (C : SimpleGraph (Fin n))
    (hC : C.CliqueFree 4) (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : C.degree v = 8)
    (hc : ∀ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u = 3) :
    Nonempty (WagnerChart C v) := by
  have hcard := (C.card_neighborSet_eq_degree v).trans hv
  obtain ⟨label,hadj⟩ := cubic_eq_wagner hcard (C.induce (C.neighborSet v))
    (link_triangle_free hC v) (core_link_not_near C hbad hdel v (by omega)) hc
  exact ⟨⟨label,hadj⟩⟩

theorem core_nonwagner_eight_twelve_four {n : ℕ} (C : SimpleGraph (Fin n))
    (hC : C.CliqueFree 4) (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : C.degree v = 8)
    (he : (C.induce (C.neighborSet v)).edgeFinset.card = 12)
    (hnonW : ¬ Nonempty (WagnerChart C v)) :
    ∃ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u = 4 := by
  exact bad_eight_twelve_noncubic_four ((C.card_neighborSet_eq_degree v).trans hv)
    (C.induce (C.neighborSet v)) (link_triangle_free hC v)
    (core_link_not_near C hbad hdel v (by omega)) he
    (fun hc => hnonW (core_wagner_of_link_cubic C hC hbad hdel v hv hc))

theorem WagnerChart.core_degree {n : ℕ} {C : SimpleGraph (Fin n)} {v : Fin n}
    (chart : WagnerChart C v) : C.degree v = 8 := by
  have h := Fintype.card_congr chart.label
  rw [Fintype.card_fin,C.card_neighborSet_eq_degree] at h
  exact h.symm

theorem WagnerChart.link_cubic {n : ℕ} {C : SimpleGraph (Fin n)} {v : Fin n}
    (chart : WagnerChart C v) (u : C.neighborSet v) :
    (C.induce (C.neighborSet v)).degree u = 3 := by
  classical
  have finite : ∀ i : Fin 8, ((univ : Finset (Fin 8)).filter (WagnerAdj i)).card = 3 := by
    decide +kernel
  let i := chart.label.symm u
  rw [← (C.induce (C.neighborSet v)).card_neighborFinset_eq_degree]
  rw [← finite i]
  symm
  apply card_bij (fun j _ => chart.label j)
  · intro j hj
    apply ((C.induce (C.neighborSet v)).mem_neighborFinset _ _).mpr
    change C.Adj u.val (chart.label j).val
    have h := (chart.adj_iff i j).mpr (mem_filter.mp hj).2
    simpa [i] using h
  · intro j _ k _ h
    exact chart.label.injective h
  · intro w hw
    refine ⟨chart.label.symm w, ?_, by simp⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    apply (chart.adj_iff i (chart.label.symm w)).mp
    have h := ((C.induce (C.neighborSet v)).mem_neighborFinset _ _).mp hw
    simpa [i] using h

theorem WagnerChart.link_edges_twelve {n : ℕ} {C : SimpleGraph (Fin n)} {v : Fin n}
    (chart : WagnerChart C v) : (C.induce (C.neighborSet v)).edgeFinset.card = 12 := by
  classical
  have hsum := (C.induce (C.neighborSet v)).sum_degrees_eq_twice_card_edges
  have hcard := (C.card_neighborSet_eq_degree v).trans chart.core_degree
  simp_rw [chart.link_cubic] at hsum
  simp only [sum_const,card_univ,hcard,smul_eq_mul] at hsum
  omega

theorem WagnerChart.incident_triangles_twelve {n : ℕ} {C : SimpleGraph (Fin n)} {v : Fin n}
    (chart : WagnerChart C v) : ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card = 12 :=
  (link_edges_eq_incident_triangles C v).symm.trans chart.link_edges_twelve

end DegreeEight

end CoreEightFourSource


section Pair4CertSource

/- Simultaneous extension across two four-vertex boundary parts. -/

open Finset SimpleGraph

namespace Pair4Cert

def Balanced (p : Fin 4 → Bool) : Prop :=
  ∀ c : Bool, (univ.filter fun i => p i = c).card = 2

def toggleAt (p : Fin 4 → Bool) (leaf : Fin 4) (toggle : Bool) (j : Fin 4) : Bool :=
  if toggle && (j == leaf) then !(p j) else p j

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem boundaryChoice : ∀ (p q : Fin 4 → Bool) (leaf : Fin 4),
    Balanced p → Balanced q →
    ∃ toggle flip : Bool, ∀ j : Fin 4,
      ¬ (toggleAt p leaf toggle j = p leaf ∧ (flip ^^ q j) = p leaf) := by
  unfold Balanced
  decide +kernel

private theorem xor_ne (t x y : Bool) (h : x ≠ y) : (t ^^ x) ≠ (t ^^ y) := by
  cases t <;> cases x <;> cases y <;> simp_all

private theorem balanced_xor (p : Fin 4 → Bool) (t : Bool) (h : Balanced p) :
    Balanced (fun i => t ^^ p i) := by
  intro c
  cases t <;> cases c
  · simpa using h false
  · simpa using h true
  · simpa using h true
  · simpa using h false

/-- Adapt to arbitrary fixed edge labels on both link pieces, together with a
single freely chosen common label across all four boundary pairs. -/
theorem extends_pair4 {V W : Type} [DecidableEq V]
    (L : SimpleGraph V) (R : SimpleGraph W)
    (cL : V → V → Bool) (cR : W → W → Bool)
    (symL : ∀ x y, cL x y = cL y x)
    (f : Fin 4 ↪ V) (g : Fin 4 ↪ W) (p : V → Bool) (q : W → Bool)
    (properL : ∀ x y, L.Adj x y → p x ≠ p y)
    (properR : ∀ x y, R.Adj x y → q x ≠ q y)
    (balanceL : Balanced (p ∘ f)) (balanceR : Balanced (q ∘ g))
    (leaf : ∃ i : Fin 4, ∃ w : V, ∀ x, L.Adj (f i) x → x = w) :
    ∃ (dL : V → Bool) (dR : W → Bool) (common : Bool),
      (∀ x y, L.Adj x y → ¬ (dL x = cL x y ∧ dL y = cL x y)) ∧
      (∀ x y, R.Adj x y → ¬ (dR x = cR x y ∧ dR y = cR x y)) ∧
      (∀ i, ¬ (dL (f i) = common ∧ dR (g i) = common)) := by
  obtain ⟨i,w,hleaf⟩ := leaf
  let s : Bool := p w == cL (f i) w
  let left (x : V) := s ^^ p x
  have hleft : ∀ x y, L.Adj x y → left x ≠ left y :=
    fun x y h => xor_ne s _ _ (properL x y h)
  have freedom : left w ≠ cL (f i) w := by
    change ((p w == cL (f i) w) ^^ p w) ≠ cL (f i) w
    cases p w <;> cases cL (f i) w <;> decide
  have leftBal : Balanced (left ∘ f) := balanced_xor _ s balanceL
  obtain ⟨t,b,choose⟩ := boundaryChoice (left ∘ f) (q ∘ g) i leftBal balanceR
  let dL (x : V) := if t && decide (x = f i) then !(left x) else left x
  let dR (y : W) := b ^^ q y
  refine ⟨dL,dR,left (f i),?_,?_,?_⟩
  · intro x y hxy hbad
    by_cases hx : x = f i
    · subst x
      have hy : y = w := hleaf y hxy
      have hn : y ≠ f i := hxy.ne.symm
      have he : left y = cL (f i) y := by simpa [dL,hn] using hbad.2
      exact freedom (hy ▸ he)
    · by_cases hy : y = f i
      · subst y
        have hw : x = w := hleaf x hxy.symm
        have he : left x = cL (f i) x := by simpa [dL,hx,symL x (f i)] using hbad.1
        exact freedom (hw ▸ he)
      · apply hleft x y hxy
        exact (by simpa [dL,hx] using hbad.1 :
          left x = cL x y).trans (by simpa [dL,hy] using hbad.2 :
          left y = cL x y).symm
  · intro x y hxy hbad
    exact xor_ne b _ _ (properR x y hxy) (hbad.1.trans hbad.2.symm)
  · intro j
    simpa [toggleAt,dL,dR,Function.comp_apply,f.injective.eq_iff,beq_iff_eq] using choose j

end Pair4Cert

end Pair4CertSource


section Pair4BridgeSource

open Finset SimpleGraph

namespace Pair4Cert

def ClearTriangles {V : Type} (G : SimpleGraph V) (c : V → V → Bool) : Prop :=
  ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → ∀ k : Bool,
    ¬ (c a b = k ∧ c a d = k ∧ c b d = k)

def Fan {V : Type} (G : SimpleGraph V) (x y : V) :=
  {z : V // G.Adj x z ∧ z ≠ y}

theorem ambient_pair4 {V : Type}
    (G : SimpleGraph V) (x y : V) (hxy : G.Adj x y)
    (f : Fin 4 ↪ V) (boundary : ∀ z, G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f)
    (p : Fan G x y → Bool) (q : Fan G y x → Bool)
    (properL : ∀ a b : Fan G x y, G.Adj a.val b.val → p a ≠ p b)
    (properR : ∀ a b : Fan G y x, G.Adj a.val b.val → q a ≠ q b)
    (balanceL : Balanced fun i => p ⟨f i,
      ((boundary (f i)).mpr ⟨i,rfl⟩).1, ((boundary (f i)).mpr ⟨i,rfl⟩).2.ne.symm⟩)
    (balanceR : Balanced fun i => q ⟨f i,
      ((boundary (f i)).mpr ⟨i,rfl⟩).2, ((boundary (f i)).mpr ⟨i,rfl⟩).1.ne.symm⟩)
    (leaf : ∃ i : Fin 4, ∃ w : Fan G x y,
      ∀ z : Fan G x y, G.Adj (f i) z.val → z = w)
    (c : V → V → Bool) (cs : ∀ a b, c a b = c b a)
    (old : ∀ a b d : V, a ≠ x → b ≠ x → d ≠ x →
      a ≠ y → b ≠ y → d ≠ y →
      G.Adj a b → G.Adj a d → G.Adj b d → ∀ k : Bool,
        ¬ (c a b = k ∧ c a d = k ∧ c b d = k)) :
    ∃ d : V → V → Bool, (∀ a b, d a b = d b a) ∧ ClearTriangles G d := by
  classical
  let L := G.induce {z : V | G.Adj x z ∧ z ≠ y}
  let R := G.induce {z : V | G.Adj y z ∧ z ≠ x}
  let fl : Fin 4 ↪ Fan G x y :=
    ⟨fun i => ⟨f i, ((boundary (f i)).mpr ⟨i,rfl⟩).1,
        ((boundary (f i)).mpr ⟨i,rfl⟩).2.ne.symm⟩,
      fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  let fr : Fin 4 ↪ Fan G y x :=
    ⟨fun i => ⟨f i, ((boundary (f i)).mpr ⟨i,rfl⟩).2,
        ((boundary (f i)).mpr ⟨i,rfl⟩).1.ne.symm⟩,
      fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  obtain ⟨l,r,b,hl,hr,hb⟩ := extends_pair4 L R
    (fun a b => c a.val b.val) (fun a b => c a.val b.val) (fun a b => cs a.val b.val)
    fl fr p q properL properR balanceL balanceR leaf
  let ll (a : V) := if h : G.Adj x a ∧ a ≠ y then l ⟨a,h⟩ else false
  let rr (a : V) := if h : G.Adj y a ∧ a ≠ x then r ⟨a,h⟩ else false
  let d (a z : V) := if (a = x ∧ z = y) ∨ (a = y ∧ z = x) then b
    else if a = x then ll z else if z = x then ll a
    else if a = y then rr z else if z = y then rr a else c a z
  have dxy : d x y = b := by simp [d]
  have symm : ∀ a z, d a z = d z a := by
    intro a z
    by_cases h₁ : a = x <;> by_cases h₂ : a = y <;>
      by_cases h₃ : z = x <;> by_cases h₄ : z = y <;>
      simp [d,h₁,h₂,h₃,h₄,cs a z]
  have ll_eq {z : V} (hz : G.Adj x z) (hzy : z ≠ y) : d x z = l ⟨z,hz,hzy⟩ := by
    simp [d,ll,hzy, hxy.ne, hz.ne.symm, hz]
  have rr_eq {z : V} (hz : G.Adj y z) (hzx : z ≠ x) : d y z = r ⟨z,hz,hzx⟩ := by
    simp [d,rr,hzx,hxy.ne.symm,hz.ne.symm,hz]
  have outside {a z : V} (ax : a ≠ x) (ay : a ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
      d a z = c a z := by simp [d,ax,ay,zx,zy]
  have mixedBoth {z : V} (hxz : G.Adj x z) (hyz : G.Adj y z) (k : Bool) :
      ¬ (d x y = k ∧ d x z = k ∧ d y z = k) := by
    obtain ⟨i,rfl⟩ := (boundary z).mp ⟨hxz,hyz⟩
    rw [dxy,ll_eq hxz hyz.ne.symm,rr_eq hyz hxz.ne.symm]
    rintro ⟨rfl,hl',hr'⟩
    exact hb i ⟨hl',hr'⟩
  have mixedX {a z : V} (ha : G.Adj x a) (hz : G.Adj x z) (haz : G.Adj a z) (k : Bool) :
      ¬ (d x a = k ∧ d x z = k ∧ d a z = k) := by
    by_cases he : a = y
    · subst a
      exact mixedBoth hz haz k
    by_cases hf : z = y
    · subst z
      intro h
      exact mixedBoth ha haz.symm k ⟨h.2.1,h.1,(symm y a).trans h.2.2⟩
    rw [ll_eq ha he,ll_eq hz hf,outside ha.ne.symm he hz.ne.symm hf]
    intro h
    exact hl ⟨a,ha,he⟩ ⟨z,hz,hf⟩ haz ⟨h.1.trans h.2.2.symm,h.2.1.trans h.2.2.symm⟩
  have mixedY {a z : V} (ha : G.Adj y a) (hz : G.Adj y z) (haz : G.Adj a z) (k : Bool) :
      ¬ (d y a = k ∧ d y z = k ∧ d a z = k) := by
    by_cases he : a = x
    · subst a
      intro h
      exact mixedBoth haz hz k ⟨(symm x y).trans h.1,h.2.2,h.2.1⟩
    by_cases hf : z = x
    · subst z
      intro h
      exact mixedBoth haz.symm ha k ⟨(symm x y).trans h.2.1,(symm x a).trans h.2.2,h.1⟩
    rw [rr_eq ha he,rr_eq hz hf,outside he ha.ne.symm hf hz.ne.symm]
    intro h
    exact hr ⟨a,ha,he⟩ ⟨z,hz,hf⟩ haz ⟨h.1.trans h.2.2.symm,h.2.1.trans h.2.2.symm⟩
  refine ⟨d,symm,?_⟩
  intro a z w haz haw hzw k h
  by_cases ha : a = x
  · subst a
    exact mixedX haz haw hzw k h
  by_cases hz : z = x
  · subst z
    exact mixedX haz.symm hzw haw k ⟨(symm x a).trans h.1,h.2.2,h.2.1⟩
  by_cases hw : w = x
  · subst w
    exact mixedX haw.symm hzw.symm haz k ⟨(symm x a).trans h.2.1,(symm x z).trans h.2.2,h.1⟩
  by_cases ha' : a = y
  · subst a
    exact mixedY haz haw hzw k h
  by_cases hz' : z = y
  · subst z
    exact mixedY haz.symm hzw haw k ⟨(symm y a).trans h.1,h.2.2,h.2.1⟩
  by_cases hw' : w = y
  · subst w
    exact mixedY haw.symm hzw.symm haz k ⟨(symm y a).trans h.2.1,(symm y z).trans h.2.2,h.1⟩
  rw [outside ha ha' hz hz',outside ha ha' hw hw',outside hz hz' hw hw'] at h
  exact old a z w ha hz hw ha' hz' hw' haz haw hzw k h

end Pair4Cert

end Pair4BridgeSource


section WagnerTriangleCertSource

/- Finite local certificate for recoloring all stars of a triangle in a
locally-Wagner graph. All checks reduce in the kernel. -/

namespace WagnerTriangleCert

/-- The canonical link removes adjacent ring vertices 0,1 or chord vertices 0,4.
The remaining original labels are renumbered increasingly from zero. -/
def fanEdges : Bool → List (Fin 6 × Fin 6)
  | false => [(0,1),(0,4),(1,2),(1,5),(2,3),(3,4),(4,5)]
  | true => [(0,1),(0,3),(1,2),(1,4),(2,5),(3,4),(4,5)]

def boundary : Bool → Fin 4 → Fin 6
  | false, i => if i = 0 then 2 else if i = 1 then 5 else if i = 2 then 0 else 3
  | true, i => if i = 0 then 0 else if i = 1 then 5 else if i = 2 then 2 else 3

/-- An outside assignment is encoded by its six vertex color bits. -/
def vertexColor (assignment : Fin 64) (vertex : Fin 6) : Bool :=
  assignment.val.testBit vertex.val

def validOutside (chord : Bool) (labels : Fin 128) (assignment : Fin 64) : Bool :=
  (fanEdges chord).zipIdx.all fun ((u, v), index) =>
    !((vertexColor assignment u == labels.val.testBit index) &&
      (vertexColor assignment v == labels.val.testBit index))

/-- Boundary pattern stores the two bits of each of the two shared vertex pairs
in consecutively ordered positions. -/
def boundaryPattern (chord : Bool) (assignment : Fin 64) : ℕ :=
  (vertexColor assignment (boundary chord 0)).toNat +
  2 * (vertexColor assignment (boundary chord 1)).toNat +
  4 * (vertexColor assignment (boundary chord 2)).toNat +
  8 * (vertexColor assignment (boundary chord 3)).toNat

/-- Inclusion-minimal sets of compatible boundary patterns suffice. -/
def families : Bool → List (List ℕ)
  | false => [[0,8,1],[0,8,14],[0,1,7],[0,6,14,7],[8,1,9,15],[8,14,15],[1,7,15],[14,7,15]]
  | true => [[5,10]]

def ofNatAssignments : List (Fin 64) := List.finRange 64

def familyWitness (chord : Bool) (labels : Fin 128) (family : List ℕ) : Bool :=
  family.all fun p => ofNatAssignments.any fun x =>
    validOutside chord labels x && (boundaryPattern chord x == p)


private def fanWitnessTable : Bool → List (ℕ × List (Fin 64))
  | false => [(4, [26, 22, 30, 45]), (4, [26, 22, 30, 45]), (4, [26, 22, 30, 45]), (4, [26, 22, 30, 45]),
        (5, [26, 41, 45]), (5, [26, 41, 45]), (5, [26, 41, 45]), (5, [26, 41, 45]),
        (4, [26, 22, 30, 45]), (4, [26, 20, 28, 45]), (4, [26, 22, 30, 45]), (4, [26, 20, 28, 45]),
        (5, [26, 41, 45]), (4, [24, 20, 28, 45]), (5, [26, 41, 45]), (4, [24, 20, 28, 45]),
        (0, [18, 26, 22]), (0, [18, 26, 22]), (0, [18, 26, 22]), (0, [18, 26, 22]),
        (1, [18, 26, 41]), (1, [18, 26, 41]), (1, [18, 26, 41]), (1, [18, 26, 41]),
        (0, [18, 26, 22]), (0, [18, 26, 20]), (0, [18, 26, 22]), (0, [18, 26, 20]),
        (1, [18, 26, 41]), (0, [16, 24, 20]), (1, [18, 26, 41]), (0, [16, 24, 20]),
        (6, [22, 37, 45]), (6, [22, 37, 45]), (6, [22, 37, 45]), (6, [22, 37, 45]),
        (7, [41, 37, 45]), (7, [41, 37, 45]), (7, [41, 37, 45]), (7, [41, 37, 45]),
        (6, [22, 37, 45]), (6, [20, 37, 45]), (6, [22, 37, 45]), (6, [20, 37, 45]),
        (7, [41, 37, 45]), (6, [20, 37, 45]), (7, [41, 37, 45]), (6, [20, 37, 45]),
        (2, [18, 22, 37]), (2, [18, 22, 37]), (2, [18, 22, 37]), (2, [18, 22, 37]),
        (3, [18, 33, 41, 37]), (3, [18, 33, 41, 37]), (3, [18, 33, 41, 37]), (3, [18, 33, 41, 37]),
        (2, [18, 22, 37]), (2, [18, 20, 37]), (2, [18, 22, 37]), (2, [18, 20, 37]),
        (3, [18, 33, 41, 37]), (2, [16, 20, 37]), (3, [18, 33, 41, 37]), (2, [16, 20, 37]),
        (4, [26, 22, 30, 45]), (4, [26, 22, 30, 45]), (4, [10, 22, 14, 45]), (4, [10, 22, 14, 45]),
        (5, [26, 41, 45]), (5, [26, 41, 45]), (5, [10, 41, 45]), (5, [10, 41, 45]),
        (4, [26, 22, 30, 45]), (4, [26, 20, 28, 45]), (4, [10, 22, 14, 45]), (4, [10, 20, 12, 45]),
        (5, [26, 41, 45]), (4, [24, 20, 28, 45]), (5, [10, 41, 45]), (4, [8, 20, 12, 45]),
        (0, [18, 26, 22]), (0, [18, 26, 22]), (0, [18, 10, 22]), (0, [18, 10, 22]),
        (1, [18, 26, 41]), (1, [18, 26, 41]), (1, [18, 10, 41]), (1, [18, 10, 41]),
        (0, [18, 26, 22]), (0, [18, 26, 20]), (0, [18, 10, 22]), (0, [18, 10, 20]),
        (1, [18, 26, 41]), (0, [16, 24, 20]), (1, [18, 10, 41]), (0, [16, 8, 20]),
        (6, [22, 37, 45]), (6, [22, 37, 45]), (4, [10, 6, 14, 45]), (4, [10, 6, 14, 45]),
        (7, [41, 37, 45]), (7, [41, 37, 45]), (5, [10, 41, 45]), (5, [10, 41, 45]),
        (6, [22, 37, 45]), (6, [20, 37, 45]), (4, [10, 6, 14, 45]), (4, [10, 4, 12, 45]),
        (7, [41, 37, 45]), (6, [20, 37, 45]), (5, [10, 41, 45]), (4, [8, 4, 12, 45]),
        (2, [18, 22, 37]), (2, [18, 22, 37]), (0, [2, 10, 6]), (0, [2, 10, 6]),
        (3, [18, 33, 41, 37]), (3, [18, 33, 41, 37]), (1, [2, 10, 41]), (1, [2, 10, 41]),
        (2, [18, 22, 37]), (2, [18, 20, 37]), (0, [2, 10, 6]), (0, [2, 10, 4]),
        (3, [18, 33, 41, 37]), (2, [16, 20, 37]), (1, [2, 10, 41]), (0, [0, 8, 4])]
  | true => [(0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 40]), (0, [21, 42]), (0, [21, 40]),
        (0, [7, 42]), (0, [21, 42]), (0, [7, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [5, 42]), (0, [5, 42]), (0, [5, 42]), (0, [5, 42]),
        (0, [5, 42]), (0, [5, 40]), (0, [5, 42]), (0, [5, 40]),
        (0, [7, 42]), (0, [21, 42]), (0, [7, 42]), (0, [21, 42]),
        (0, [21, 42]), (0, [21, 42]), (0, [21, 42]), (0, [21, 42]),
        (0, [5, 42]), (0, [5, 42]), (0, [5, 42]), (0, [5, 42]),
        (0, [5, 42]), (0, [5, 40]), (0, [5, 42]), (0, [5, 40])]

private def verifyFanRow (k : Bool) (l : Fin 128) :
    List ℕ → List (Fin 64) → Bool
  | [], [] => true
  | p :: ps, d :: ds =>
    (validOutside k l d && (boundaryPattern k d == p)) && verifyFanRow k l ps ds
  | _, _ => false

private def verifiedFanLabel (k : Bool) (l : Fin 128) : Bool :=
  let (i, ds) := ((fanWitnessTable k)[l.val]?).getD (0,[])
  match (families k)[i]? with
  | some family => verifyFanRow k l family ds
  | none => false

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem allFanLabelsVerified : ∀ (k : Bool) (l : Fin 128),
    verifiedFanLabel k l = true := by decide +kernel

private theorem verifyFanRow_complete (k : Bool) (l : Fin 128) (f : List ℕ)
    (ds : List (Fin 64)) (h : verifyFanRow k l f ds = true) :
    familyWitness k l f = true := by
  induction f generalizing ds with
  | nil => rfl
  | cons p ps ih =>
    cases ds with
    | nil => simp [verifyFanRow] at h
    | cons d ds =>
      have both := Bool.and_eq_true_iff.mp h
      change ((ofNatAssignments.any fun x => validOutside k l x && (boundaryPattern k x == p)) &&
        familyWitness k l ps) = true
      apply Bool.and_eq_true_iff.mpr
      exact ⟨List.any_eq_true.mpr ⟨d, by simp [ofNatAssignments], both.1⟩, ih ds both.2⟩

theorem everyFan (chord : Bool) (labels : Fin 128) :
    (families chord).any (familyWitness chord labels) = true := by
  have checked := allFanLabelsVerified chord labels
  let row := ((fanWitnessTable chord)[labels.val]?).getD (0,[])
  change (match (families chord)[row.1]? with
    | some family => verifyFanRow chord labels family row.2
    | none => false) = true at checked
  cases hfamily : (families chord)[row.1]? with
  | none => simp [hfamily] at checked
  | some f =>
    have hf := List.mem_of_getElem? hfamily
    rw [hfamily] at checked
    exact List.any_eq_true.mpr ⟨f, hf, verifyFanRow_complete chord labels f row.2 checked⟩

/-- Reverse a pair's bit positions when its two local orders disagree. -/
def reversePair (p : ℕ) : ℕ := p / 2 + 2 * (p % 2)

def allowed (flip edgeColor : Bool) (p q : ℕ) : Bool :=
  let q := if flip then reversePair q else q
  if edgeColor then (p &&& q) == 0 else (p ||| q) == 3

def edgeColors : List (Bool × Bool × Bool) :=
  [(false,false,true),(false,true,false),(true,false,false),
   (true,true,false),(true,false,true),(false,true,true)]

/-- Local pair order convention at centers a,b,c is respectively (b,c),
(a,c), (a,b). /2 and /4 act on the natural bit encoding. -/
def gluable (ab ac bc : Bool) (pa pb pc : ℕ) : Bool :=
  edgeColors.any fun (x,y,z) =>
    allowed ab x (pa % 4) (pb % 4) &&
    allowed ac y (pa / 4) (pc % 4) &&
    allowed bc z (pb / 4) (pc / 4)

def extensionCheck (a b c ab ac bc : Bool) : Bool :=
  (families a).all fun fa => (families b).all fun fb => (families c).all fun fc =>
    fa.any fun pa => fb.any fun pb => fc.any fun pc => gluable ab ac bc pa pb pc

/- Mixed local edge types always extend; three chord types extend when the
product of the three identifications has odd flip parity. The canonical chord
boundary matching reverses order at each of the three fans, making this exactly
the case of two outside triangles. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem everyTriangle (a b c ab ac bc : Bool)
    (h : (a ≠ b ∨ b ≠ c) ∨ (a = true ∧ b = true ∧ c = true ∧
      (ab ^^ ac ^^ bc) = true)) : extensionCheck a b c ab ac bc = true := by
  have checked : ∀ (a b c ab ac bc : Bool),
      ((a ≠ b ∨ b ≠ c) ∨ (a = true ∧ b = true ∧ c = true ∧
        (ab ^^ ac ^^ bc) = true)) → extensionCheck a b c ab ac bc = true := by
    decide +kernel
  exact checked a b c ab ac bc h


def pairVertex (kind right index : Bool) : Fin 6 :=
  boundary kind ⟨(if right then 2 else 0) + index.toNat, by
    cases right <;> cases index <;> decide⟩

def OutsideValid (kind : Bool) (labels : Fin 128) (assignment : Fin 64) : Prop :=
  ∀ p q index, ((p,q),index) ∈ (fanEdges kind).zipIdx →
    ¬ (vertexColor assignment p = labels.val.testBit index ∧
       vertexColor assignment q = labels.val.testBit index)

def PairValid (kind₁ side₁ kind₂ side₂ flip color : Bool) (u v : Fin 64) : Prop :=
  ∀ i : Bool, ¬ (vertexColor u (pairVertex kind₁ side₁ i) = color ∧
    vertexColor v (pairVertex kind₂ side₂ (flip ^^ i)) = color)

private def pairCode (k right : Bool) (x : Fin 64) : Fin 4 :=
  Fin.ofNat 4 ((vertexColor x (pairVertex k right false)).toNat +
    2 * (vertexColor x (pairVertex k right true)).toNat)

set_option maxRecDepth 12000 in
private theorem pairCodeVal : ∀ (k right : Bool) (x : Fin 64),
    (pairCode k right x).val =
      if right then boundaryPattern k x / 4 else boundaryPattern k x % 4 := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem pairCodeBit : ∀ (k right : Bool) (x : Fin 64) (i : Bool),
    (pairCode k right x).val.testBit i.toNat = vertexColor x (pairVertex k right i) := by
  decide +kernel

private theorem allowedBits : ∀ (flip color : Bool) (p q : Fin 4),
    allowed flip color p.val q.val = true →
    ∀ i : Bool, ¬ (p.val.testBit i.toNat = color ∧ q.val.testBit (flip ^^ i).toNat = color) := by
  decide +kernel

private theorem allowedPair {k₁ s₁ k₂ s₂ flip color : Bool} {u v : Fin 64}
    (h : allowed flip color
      (if s₁ then boundaryPattern k₁ u / 4 else boundaryPattern k₁ u % 4)
      (if s₂ then boundaryPattern k₂ v / 4 else boundaryPattern k₂ v % 4) = true) :
    PairValid k₁ s₁ k₂ s₂ flip color u v := by
  rw [← pairCodeVal k₁ s₁ u, ← pairCodeVal k₂ s₂ v] at h
  intro i
  simpa only [pairCodeBit] using allowedBits flip color (pairCode k₁ s₁ u) (pairCode k₂ s₂ v) h i

private theorem outsideValid_of_check {k : Bool} {l : Fin 128} {x : Fin 64}
    (h : validOutside k l x = true) : OutsideValid k l x := by
  intro p q i hmem hbad
  have checked := List.all_eq_true.mp h ((p,q),i) hmem
  simp [hbad.1,hbad.2] at checked

private theorem edgeColors_mixed : ∀ (xy xz yz : Bool), (xy,xz,yz) ∈ edgeColors →
    ¬ (xy = xz ∧ xy = yz) := by decide +kernel

/-- Construct assignments that recolor the three stars, including the three
interior triangle edges. PairValid checks the two other triangles on each
interior edge, and OutsideValid checks the one-center triangles. -/
theorem triangleAssignments (a b c ab ac bc : Bool) (ha hb hc : Fin 128)
    (h : (a ≠ b ∨ b ≠ c) ∨ (a = true ∧ b = true ∧ c = true ∧
      (ab ^^ ac ^^ bc) = true)) :
    ∃ (da db dc : Fin 64) (xab xac xbc : Bool),
      OutsideValid a ha da ∧ OutsideValid b hb db ∧ OutsideValid c hc dc ∧
      ¬ (xab = xac ∧ xab = xbc) ∧
      PairValid a false b false ab xab da db ∧
      PairValid a true c false ac xac da dc ∧
      PairValid b true c true bc xbc db dc := by
  obtain ⟨fa,hfa,wa⟩ := List.any_eq_true.mp (everyFan a ha)
  obtain ⟨fb,hfb,wb⟩ := List.any_eq_true.mp (everyFan b hb)
  obtain ⟨fc,hfc,wc⟩ := List.any_eq_true.mp (everyFan c hc)
  have all := everyTriangle a b c ab ac bc h
  have ga := List.all_eq_true.mp all fa hfa
  have gb := List.all_eq_true.mp ga fb hfb
  have gc := List.all_eq_true.mp gb fc hfc
  obtain ⟨pa,hpa,resta⟩ := List.any_eq_true.mp gc
  obtain ⟨pb,hpb,restb⟩ := List.any_eq_true.mp resta
  obtain ⟨pc,hpc,glue⟩ := List.any_eq_true.mp restb
  obtain ⟨da,_,za⟩ := List.any_eq_true.mp (List.all_eq_true.mp wa pa hpa)
  obtain ⟨db,_,zb⟩ := List.any_eq_true.mp (List.all_eq_true.mp wb pb hpb)
  obtain ⟨dc,_,zc⟩ := List.any_eq_true.mp (List.all_eq_true.mp wc pc hpc)
  obtain ⟨va,ea⟩ := Bool.and_eq_true_iff.mp za
  obtain ⟨vb,eb⟩ := Bool.and_eq_true_iff.mp zb
  obtain ⟨vc,ec⟩ := Bool.and_eq_true_iff.mp zc
  obtain ⟨⟨xab,xac,xbc⟩,hcd,cuts⟩ := List.any_eq_true.mp glue
  rw [← beq_iff_eq.mp ea, ← beq_iff_eq.mp eb, ← beq_iff_eq.mp ec] at cuts
  have hab := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cuts).1).1
  have hac := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cuts).1).2
  have hbc := (Bool.and_eq_true_iff.mp cuts).2
  refine ⟨da,db,dc,xab,xac,xbc,outsideValid_of_check va,outsideValid_of_check vb,
    outsideValid_of_check vc,edgeColors_mixed xab xac xbc hcd,?_,?_,?_⟩
  · exact allowedPair (by simpa using hab)
  · exact allowedPair (by simpa using hac)
  · exact allowedPair (by simpa using hbc)

def encodeLabels (edgeColor : Fin 7 → Bool) : Fin 128 :=
  Fin.ofNat 128 ((edgeColor 0).toNat + 2 * (edgeColor 1).toNat +
    4 * (edgeColor 2).toNat + 8 * (edgeColor 3).toNat +
    16 * (edgeColor 4).toNat + 32 * (edgeColor 5).toNat + 64 * (edgeColor 6).toNat)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem encodeLabels_agrees : ∀ (edgeColor : Fin 7 → Bool) (i : Fin 7),
    (encodeLabels edgeColor).val.testBit i.val = edgeColor i := by
  decide +kernel

end WagnerTriangleCert

end WagnerTriangleCertSource


section WagnerFansSource

/- Identification of the common-neighbor pairs of adjacent Wagner fans. -/

namespace DegreeEight

open SimpleGraph
open WagnerTriangleCert
noncomputable section

def outsideIndex (k : Bool) (p : Fin 6) : Fin 8 :=
  ⟨if k && (p.val < 3) then p.val + 1 else p.val + 2, by
    have hp := p.isLt
    split <;> omega⟩

theorem outsideIndex_inj : ∀ k : Bool, ∀ p q : Fin 6,
    outsideIndex k p = outsideIndex k q → p = q := by decide +kernel

theorem outsideIndex_first : ∀ (k : Bool) (p : Fin 6), outsideIndex k p ≠ 0 := by
  decide +kernel

theorem outsideIndex_second : ∀ (k : Bool) (p : Fin 6),
    outsideIndex k p ≠ normalizedSecond k := by decide +kernel

theorem outsideIndex_cover : ∀ (k : Bool) (p : Fin 8), p ≠ 0 →
    p ≠ normalizedSecond k → ∃ q : Fin 6, outsideIndex k q = p := by decide +kernel

def fanEdgeAt (k : Bool) (i : Fin 7) : Fin 6 × Fin 6 :=
  (fanEdges k)[i.val]'(by cases k <;> exact i.isLt)

theorem fanEdgeAt_zip : ∀ (k : Bool) (i : Fin 7),
    (fanEdgeAt k i, i.val) ∈ (fanEdges k).zipIdx := by decide +kernel

theorem fanEdgeAt_cover : ∀ (k : Bool) (p q : Fin 6),
    WagnerAdj (outsideIndex k p) (outsideIndex k q) →
    ∃ i : Fin 7, fanEdgeAt k i = (p,q) ∨ fanEdgeAt k i = (q,p) := by decide +kernel

def sideIndex (k side : Bool) : Fin 8 := if side then normalizedSecond k else 0

def portIndex (k side i : Bool) : Fin 8 := outsideIndex k (pairVertex k side i)

theorem portIndex_inj : ∀ k s i j : Bool, portIndex k s i = portIndex k s j → i = j := by
  decide +kernel

theorem portIndex_adj : ∀ k s i : Bool, WagnerAdj (sideIndex k s) (portIndex k s i) := by
  decide +kernel

theorem portIndex_cover : ∀ (k s : Bool) (p : Fin 8),
    WagnerAdj (sideIndex k s) p → p ≠ sideIndex k (!s) →
    ∃ i : Bool, portIndex k s i = p := by decide +kernel

theorem chordPorts : ∀ i : Bool,
    WagnerChord (portIndex true false i) (portIndex true true (!i)) = true := by
  decide +kernel

theorem chordPorts_adj : ∀ i j : Bool,
    WagnerAdj (portIndex true false i) (portIndex true true j) → i ≠ j := by decide +kernel

theorem oddFlip : ∀ ab ac bc : Bool, (ac ^^ true) ≠ (bc ^^ (!ab)) →
    (ab ^^ ac ^^ bc) = true := by decide +kernel

variable {V : Type} {G : SimpleGraph V} {a b c : V}

structure WagnerFan (G : SimpleGraph V) (a b c : V) where
  root : WagnerChart G a
  firstAdj : G.Adj a b
  secondAdj : G.Adj a c
  innerAdj : G.Adj b c

namespace WagnerFan

def kind (F : WagnerFan G a b c) : Bool := F.root.chord F.firstAdj F.secondAdj

def chart (F : WagnerFan G a b c) : WagnerChart G a := F.root.normalize F.firstAdj F.secondAdj

@[simp] theorem chart_first (F : WagnerFan G a b c) : F.chart.vertex 0 = b :=
  F.root.normalize_first F.firstAdj F.secondAdj

@[simp] theorem chart_second (F : WagnerFan G a b c) :
    F.chart.vertex (normalizedSecond F.kind) = c :=
  F.root.normalize_second F.firstAdj F.secondAdj F.innerAdj

def outside (F : WagnerFan G a b c) (p : Fin 6) : V := F.chart.vertex (outsideIndex F.kind p)

theorem outside_adj (F : WagnerFan G a b c) (p : Fin 6) : G.Adj a (F.outside p) :=
  F.chart.adj_vertex _

theorem outside_inj (F : WagnerFan G a b c) : Function.Injective F.outside :=
  fun _ _ h => outsideIndex_inj F.kind _ _ (F.chart.vertex_inj h)

theorem outside_ne_first (F : WagnerFan G a b c) (p : Fin 6) : F.outside p ≠ b := by
  intro h
  apply outsideIndex_first F.kind p
  apply F.chart.vertex_inj
  simpa [outside] using h

theorem outside_ne_second (F : WagnerFan G a b c) (p : Fin 6) : F.outside p ≠ c := by
  intro h
  apply outsideIndex_second F.kind p
  apply F.chart.vertex_inj
  simpa [outside] using h

theorem outside_cover (F : WagnerFan G a b c) {x : V}
    (hax : G.Adj a x) (hxb : x ≠ b) (hxc : x ≠ c) :
    ∃ p : Fin 6, F.outside p = x := by
  obtain ⟨p, hp⟩ := outsideIndex_cover F.kind (F.chart.index hax)
    (fun h => hxb (by rw [← F.chart.vertex_index hax, h, F.chart_first]))
    (fun h => hxc (by rw [← F.chart.vertex_index hax, h, F.chart_second]))
  exact ⟨p, by rw [outside, hp, F.chart.vertex_index]⟩

theorem outside_edge (F : WagnerFan G a b c) {p q : Fin 6}
    (h : G.Adj (F.outside p) (F.outside q)) :
    ∃ i : Fin 7, fanEdgeAt F.kind i = (p,q) ∨ fanEdgeAt F.kind i = (q,p) :=
  fanEdgeAt_cover F.kind p q ((F.chart.adj_vertex_iff _ _).mp h)

def side (_F : WagnerFan G a b c) (s : Bool) : V := if s then c else b

theorem chart_side (F : WagnerFan G a b c) (s : Bool) :
    F.chart.vertex (sideIndex F.kind s) = F.side s := by
  cases s <;> simp [sideIndex, side]

def port (F : WagnerFan G a b c) (s i : Bool) : V := F.outside (pairVertex F.kind s i)

theorem port_inj (F : WagnerFan G a b c) (s : Bool) : Function.Injective (F.port s) :=
  fun _ _ h => portIndex_inj F.kind s _ _ (F.chart.vertex_inj h)

theorem port_adj (F : WagnerFan G a b c) (s i : Bool) : G.Adj a (F.port s i) :=
  F.outside_adj _

theorem port_adj_side (F : WagnerFan G a b c) (s i : Bool) : G.Adj (F.side s) (F.port s i) := by
  rw [← F.chart_side s]
  exact (F.chart.adj_vertex_iff _ _).mpr (portIndex_adj F.kind s i)

theorem port_ne_other (F : WagnerFan G a b c) (s i : Bool) : F.port s i ≠ F.side (!s) := by
  cases s
  · exact F.outside_ne_second _
  · exact F.outside_ne_first _

theorem port_cover (F : WagnerFan G a b c) (s : Bool) {x : V}
    (hax : G.Adj a x) (hsx : G.Adj (F.side s) x) (hxo : x ≠ F.side (!s)) :
    ∃ i : Bool, F.port s i = x := by
  have hlink : WagnerAdj (sideIndex F.kind s) (F.chart.index hax) :=
    (F.chart.adj_vertex_iff _ _).mp (by rw [F.chart_side, F.chart.vertex_index]; exact hsx)
  obtain ⟨i, hi⟩ := portIndex_cover F.kind s (F.chart.index hax) hlink
    (fun h => hxo (by rw [← F.chart.vertex_index hax, h, F.chart_side]))
  exact ⟨i, (congrArg F.chart.vertex hi).trans (F.chart.vertex_index hax)⟩

theorem port_chord (F : WagnerFan G a b c) (hk : F.kind = true) (i : Bool) :
    F.root.chord (F.port_adj false i) (F.port_adj true (!i)) = true := by
  change F.root.chord
    ((F.root.normalize F.firstAdj F.secondAdj).adj_vertex (portIndex F.kind false i))
    ((F.root.normalize F.firstAdj F.secondAdj).adj_vertex (portIndex F.kind true (!i))) = true
  rw [WagnerChart.normalize_chord, hk]
  exact chordPorts i

theorem port_chord_adj (F : WagnerFan G a b c) (hk : F.kind = true) {i j : Bool}
    (h : G.Adj (F.port false i) (F.port true j)) : i ≠ j := by
  have hlink : WagnerAdj (portIndex F.kind false i) (portIndex F.kind true j) :=
    (F.chart.adj_vertex_iff _ _).mp h
  exact chordPorts_adj i j (by simpa only [hk] using hlink)

end WagnerFan

private theorem identifyPair {f g : Bool → V}
    (hf : Function.Injective f) (hcover : ∀ i : Bool, ∃ j : Bool, f i = g j) :
    ∃ flip : Bool, ∀ i : Bool, f i = g (flip ^^ i) := by
  obtain ⟨flip, hflip⟩ := hcover false
  obtain ⟨j, hj⟩ := hcover true
  have hne : j ≠ flip := by
    intro h
    exact Bool.false_ne_true (hf (hflip.trans (h.symm ▸ hj.symm)))
  refine ⟨flip, fun i => ?_⟩
  cases i
  · simpa using hflip
  · have heq : j = (flip ^^ true) := by cases j <;> cases flip <;> simp_all
    exact hj.trans (congrArg g heq)

theorem fan_align {d e f : V} (F : WagnerFan G a b c) (F' : WagnerFan G d e f)
    (s t : Bool) (hs : F.side s = d) (ht : F'.side t = a)
    (ho : F.side (!s) = F'.side (!t)) :
    ∃ flip : Bool, ∀ i : Bool, F.port s i = F'.port t (flip ^^ i) := by
  apply identifyPair (F.port_inj s)
  intro i
  obtain ⟨j, hj⟩ := F'.port_cover t
    (hs ▸ F.port_adj_side s i) (ht.symm ▸ F.port_adj s i)
    (ho ▸ F.port_ne_other s i)
  exact ⟨j, hj.symm⟩

end

end DegreeEight

end WagnerFansSource


section WagnerParitySource

/- The chord matchings around a chord triangle have odd flip parity. -/

namespace DegreeEight

open SimpleGraph
noncomputable section

variable {V : Type} {G : SimpleGraph V} {a b c x y z : V}

def LocallyWagner.cl (W : LocallyWagner G) (hab : G.Adj a b) : WagnerChart G a :=
  Classical.choice (W a ⟨b, hab⟩)

def LocallyWagner.chord (W : LocallyWagner G) (hab : G.Adj a b) (hac : G.Adj a c) : Bool :=
  (W.cl hab).chord hab hac

def LocallyWagner.fan (W : LocallyWagner G) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) : WagnerFan G a b c :=
  ⟨W.cl hab, hab, hac, hbc⟩

def LocallyWagner.uniform (W : LocallyWagner G) : Prop :=
  ∀ (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c),
    W.chord hab hac = W.chord hab.symm hbc ∧
    W.chord hab hac = W.chord hac.symm hbc.symm

def LocallyWagner.chordAt (W : LocallyWagner G) (a b c : V) : Prop :=
  ∃ (hab : G.Adj a b) (hac : G.Adj a c), W.chord hab hac = true

theorem LocallyWagner.chordAt_iff (W : LocallyWagner G)
    (hab : G.Adj a b) (hac : G.Adj a c) : W.chordAt a b c ↔ W.chord hab hac = true := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · exact fun h => ⟨hab, hac, h⟩

theorem LocallyWagner.chordAt_switch (W : LocallyWagner G) (hU : W.uniform)
    (h : W.chordAt a b c) : W.chordAt b a c := by
  obtain ⟨hab, hac, hch⟩ := h
  let L := W.cl hab
  have hbc : G.Adj b c := (L.adj_vertex_iff _ _).mpr
    (wagnerAdj_of_chord (show L.chord hab hac = true from hch)) |> fun h => by
      simpa using h
  exact ⟨hab.symm, hbc, (hU a b c hab hac hbc).1.symm.trans hch⟩

theorem LocallyWagner.chordAt_adj (W : LocallyWagner G) (hab : G.Adj a b)
    (h₁ : W.chordAt x a y) (h₂ : W.chordAt x b z) : G.Adj y z := by
  obtain ⟨hxa, hxy, hy⟩ := h₁
  obtain ⟨hxb, hxz, hz⟩ := h₂
  let L := W.cl hxa
  have hy' : L.index hxy = L.index hxa + 4 := of_decide_eq_true hy
  have hz' : L.index hxz = L.index hxb + 4 := of_decide_eq_true hz
  have hab' : WagnerAdj (L.index hxa) (L.index hxb) :=
    (L.adj_vertex_iff _ _).mp (by simpa using hab)
  have h := wagner_shift _ _ hab'
  rw [← hy', ← hz'] at h
  simpa using (L.adj_vertex_iff _ _).mpr h

theorem WagnerFan.port_adjacencies
    (A : WagnerFan G a b c) (B : WagnerFan G b a c) (C : WagnerFan G c a b) :
    ∃ ab ac bc : Bool,
      (∀ i, A.port false i = B.port false (ab ^^ i)) ∧
      (∀ i, A.port true i = C.port false (ac ^^ i)) ∧
      (∀ i, B.port true i = C.port true (bc ^^ i)) := by
  obtain ⟨ab,jab⟩ := fan_align A B false false rfl rfl rfl
  obtain ⟨ac,jac⟩ := fan_align A C true false rfl rfl rfl
  obtain ⟨bc,jbc⟩ := fan_align B C true true rfl rfl rfl
  exact ⟨ab, ac, bc, jab, jac, jbc⟩

theorem LocallyWagner.odd_parity (W : LocallyWagner G) (hU : W.uniform)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    {ab ac bc : Bool}
    (jab : ∀ i, (W.fan hab hac hbc).port false i =
      (W.fan hab.symm hbc hac).port false (ab ^^ i))
    (jac : ∀ i, (W.fan hab hac hbc).port true i =
      (W.fan hac.symm hbc.symm hab).port false (ac ^^ i))
    (jbc : ∀ i, (W.fan hab.symm hbc hac).port true i =
      (W.fan hac.symm hbc.symm hab).port true (bc ^^ i))
    (ha : W.chord hab hac = true) (hb : W.chord hab.symm hbc = true)
    (hc : W.chord hac.symm hbc.symm = true) : (ab ^^ ac ^^ bc) = true := by
  let A := W.fan hab hac hbc
  let B := W.fan hab.symm hbc hac
  let C := W.fan hac.symm hbc.symm hab
  let x := A.port false false
  let y := A.port true true
  let z := B.port true (!ab)
  have hx : x = B.port false ab := by simpa [x, A, B] using jab false
  have hchA : W.chordAt a x y :=
    ⟨A.port_adj false false, A.port_adj true true, A.port_chord ha false⟩
  have hchB : W.chordAt b x z := by
    rw [hx]
    exact ⟨B.port_adj false ab, B.port_adj true (!ab), B.port_chord hb ab⟩
  have hyz := W.chordAt_adj hab (W.chordAt_switch hU hchA) (W.chordAt_switch hU hchB)
  have hy : y = C.port false (ac ^^ true) := jac true
  have hz : z = C.port true (bc ^^ (!ab)) := jbc (!ab)
  rw [hy, hz] at hyz
  exact oddFlip ab ac bc (C.port_chord_adj hc hyz)


end

end DegreeEight

end WagnerParitySource


section WagnerRecolorSource

/- Lift the finite fan certificate to arbitrary ambient graphs. -/

namespace DegreeEight

open SimpleGraph
open WagnerTriangleCert
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {a b c x y z : V}

/-- A monochromatic triangle with a specified color. -/
structure Mono (G : SimpleGraph V) (col : Sym2 V → Bool) (x y z : V) (k : Bool) : Prop where
  xy : G.Adj x y
  xz : G.Adj x z
  yz : G.Adj y z
  colXY : col s(x,y) = k
  colXZ : col s(x,z) = k
  colYZ : col s(y,z) = k

def Proper (G : SimpleGraph V) (col : Sym2 V → Bool) : Prop :=
  ∀ ⦃x y z : V⦄ ⦃k : Bool⦄, ¬ Mono G col x y z k

namespace Mono

variable {col : Sym2 V → Bool} {k : Bool}

theorem swap₁₂ (h : Mono G col x y z k) : Mono G col y x z k :=
  ⟨h.xy.symm, h.yz, h.xz, by rw [Sym2.eq_swap]; exact h.colXY, h.colYZ, h.colXZ⟩

theorem swap₂₃ (h : Mono G col x y z k) : Mono G col x z y k :=
  ⟨h.xz, h.xy, h.yz.symm, h.colXZ, h.colXY, by rw [Sym2.eq_swap]; exact h.colYZ⟩

theorem rotate (h : Mono G col x y z k) : Mono G col y z x k :=
  h.swap₁₂.swap₂₃

end Mono

private theorem otherLeft [DecidableEq V] (a x : V) (h : a ∈ s(a,x)) : Sym2.Mem.other' h = x := by
  rcases Sym2.eq_iff.mp (Sym2.other_spec' h) with ⟨_,h⟩ | ⟨h₁,h₂⟩
  · exact h
  · exact h₂.trans h₁

/-- Leave all outside edges unchanged and recolor the three incident stars. -/
def splice (a b c : V) (old : Sym2 V → Bool) (fa fb fc : V → Bool)
    (ab ac bc : Bool) (e : Sym2 V) : Bool :=
  if ha : a ∈ e then
    let x := Sym2.Mem.other' ha
    if x = b then ab else if x = c then ac else fa x
  else if hb : b ∈ e then
    let x := Sym2.Mem.other' hb
    if x = c then bc else fb x
  else if hc : c ∈ e then fc (Sym2.Mem.other' hc)
  else old e

section Splice
variable (old : Sym2 V → Bool) (fa fb fc : V → Bool) (ab ac bc : Bool)
variable (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
include hab hbc hac

omit hab hbc hac in
private theorem splice_ab : splice a b c old fa fb fc ab ac bc s(a,b) = ab := by simp [splice, otherLeft]

omit hab hac in
private theorem splice_ac : splice a b c old fa fb fc ab ac bc s(a,c) = ac := by simp [splice, otherLeft, hbc.symm]

omit hbc in
private theorem splice_bc : splice a b c old fa fb fc ab ac bc s(b,c) = bc := by
  simp [splice, otherLeft, Sym2.mem_iff, hab, hac]

omit hab hbc hac in
private theorem splice_ax (hxb : x ≠ b) (hxc : x ≠ c) : splice a b c old fa fb fc ab ac bc s(a,x) = fa x := by
  simp [splice, otherLeft, hxb, hxc]

omit hbc hac in
private theorem splice_bx (hxa : x ≠ a) (hxc : x ≠ c) : splice a b c old fa fb fc ab ac bc s(b,x) = fb x := by
  simp [splice, otherLeft, Sym2.mem_iff, hab, hxa.symm, hxc]

omit hab in
private theorem splice_cx (hxa : x ≠ a) (hxb : x ≠ b) : splice a b c old fa fb fc ab ac bc s(c,x) = fc x := by
  simp [splice, otherLeft, Sym2.mem_iff, hac, hbc, hxa.symm, hxb.symm]

omit hab hbc hac in
private theorem splice_out {x y : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c) : splice a b c old fa fb fc ab ac bc s(x,y) = old s(x,y) := by
  simp [splice, Sym2.mem_iff, hxa.symm, hxb.symm, hxc.symm, hya.symm, hyb.symm, hyc.symm]

end Splice

def off (a b c x : V) : Prop := x ≠ a ∧ x ≠ b ∧ x ≠ c

private theorem splice_proper (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (old : Sym2 V → Bool) (fa fb fc : V → Bool) (ab ac bc : Bool)
    (hout : ∀ x y z : V, off a b c x → off a b c y → off a b c z →
      ∀ k : Bool, ¬ Mono G old x y z k)
    (hin : ¬ (ab = ac ∧ ab = bc))
    (ha : ∀ x y, off a b c x → off a b c y → G.Adj a x → G.Adj a y → G.Adj x y →
      ¬ (fa x = old s(x,y) ∧ fa y = old s(x,y)))
    (hb : ∀ x y, off a b c x → off a b c y → G.Adj b x → G.Adj b y → G.Adj x y →
      ¬ (fb x = old s(x,y) ∧ fb y = old s(x,y)))
    (hc : ∀ x y, off a b c x → off a b c y → G.Adj c x → G.Adj c y → G.Adj x y →
      ¬ (fc x = old s(x,y) ∧ fc y = old s(x,y)))
    (habx : ∀ x, off a b c x → G.Adj a x → G.Adj b x → ¬ (fa x = ab ∧ fb x = ab))
    (hacx : ∀ x, off a b c x → G.Adj a x → G.Adj c x → ¬ (fa x = ac ∧ fc x = ac))
    (hbcx : ∀ x, off a b c x → G.Adj b x → G.Adj c x → ¬ (fb x = bc ∧ fc x = bc)) :
    Proper G (splice a b c old fa fb fc ab ac bc) := by
  let new := splice a b c old fa fb fc ab ac bc
  have cab : new s(a,b) = ab := splice_ab old fa fb fc ab ac bc
  have cac : new s(a,c) = ac := splice_ac old fa fb fc ab ac bc hbc.ne
  have cbc : new s(b,c) = bc := splice_bc old fa fb fc ab ac bc hab.ne hac.ne
  have cax : ∀ x, off a b c x → new s(a,x) = fa x :=
    fun _ hx => splice_ax old fa fb fc ab ac bc hx.2.1 hx.2.2
  have cbx : ∀ x, off a b c x → new s(b,x) = fb x :=
    fun _ hx => splice_bx old fa fb fc ab ac bc hab.ne hx.1 hx.2.2
  have ccx : ∀ x, off a b c x → new s(c,x) = fc x :=
    fun _ hx => splice_cx old fa fb fc ab ac bc hbc.ne hac.ne hx.1 hx.2.1
  have cxx : ∀ x y, off a b c x → off a b c y → new s(x,y) = old s(x,y) :=
    fun _ _ hx hy => splice_out old fa fb fc ab ac bc hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2
  have h3 {k} (m : Mono G new a b c k) : False := by
    apply hin
    exact ⟨(cab.symm.trans m.colXY).trans (cac.symm.trans m.colXZ).symm,
      (cab.symm.trans m.colXY).trans (cbc.symm.trans m.colYZ).symm⟩
  have h2ab {x k} (hx : off a b c x) (m : Mono G new a b x k) : False := by
    have hk := cab.symm.trans m.colXY
    exact habx x hx m.xz m.yz ⟨(cax x hx).symm.trans (m.colXZ.trans hk.symm),
      (cbx x hx).symm.trans (m.colYZ.trans hk.symm)⟩
  have h2ac {x k} (hx : off a b c x) (m : Mono G new a c x k) : False := by
    have hk := cac.symm.trans m.colXY
    exact hacx x hx m.xz m.yz ⟨(cax x hx).symm.trans (m.colXZ.trans hk.symm),
      (ccx x hx).symm.trans (m.colYZ.trans hk.symm)⟩
  have h2bc {x k} (hx : off a b c x) (m : Mono G new b c x k) : False := by
    have hk := cbc.symm.trans m.colXY
    exact hbcx x hx m.xz m.yz ⟨(cbx x hx).symm.trans (m.colXZ.trans hk.symm),
      (ccx x hx).symm.trans (m.colYZ.trans hk.symm)⟩
  have h1 (v : V) (f : V → Bool)
      (hv : ∀ x y, off a b c x → off a b c y → G.Adj v x → G.Adj v y → G.Adj x y →
        ¬ (f x = old s(x,y) ∧ f y = old s(x,y)))
      (cv : ∀ x, off a b c x → new s(v,x) = f x)
      {x y k} (hx : off a b c x) (hy : off a b c y) (m : Mono G new v x y k) : False := by
    have hk := (cxx x y hx hy).symm.trans m.colYZ
    exact hv x y hx hy m.xy m.xz m.yz ⟨(cv x hx).symm.trans (m.colXY.trans hk.symm),
      (cv y hy).symm.trans (m.colXZ.trans hk.symm)⟩
  have onlyA {x y k} (m : Mono G new a x y k) : False := by
    have hxa := m.xy.ne.symm
    have hya := m.xz.ne.symm
    by_cases hxb : x = b
    · subst x
      by_cases hyc : y = c
      · subst y
        exact h3 m
      · exact h2ab ⟨hya, m.yz.ne.symm, hyc⟩ m
    by_cases hxc : x = c
    · subst x
      by_cases hyb : y = b
      · subst y
        exact h3 m.swap₂₃
      · exact h2ac ⟨hya, hyb, m.yz.ne.symm⟩ m
    have hx : off a b c x := ⟨hxa,hxb,hxc⟩
    by_cases hyb : y = b
    · subst y
      exact h2ab hx m.swap₂₃
    by_cases hyc : y = c
    · subst y
      exact h2ac hx m.swap₂₃
    exact h1 a fa ha cax hx ⟨hya,hyb,hyc⟩ m
  have onlyB {x y k} (hxa : x ≠ a) (hya : y ≠ a) (m : Mono G new b x y k) : False := by
    have hxb := m.xy.ne.symm
    have hyb := m.xz.ne.symm
    by_cases hxc : x = c
    · subst x
      exact h2bc ⟨hya,hyb,m.yz.ne.symm⟩ m
    by_cases hyc : y = c
    · subst y
      exact h2bc ⟨hxa,hxb,hxc⟩ m.swap₂₃
    exact h1 b fb hb cbx ⟨hxa,hxb,hxc⟩ ⟨hya,hyb,hyc⟩ m
  intro x y z k (m : Mono G new x y z k)
  by_cases hxa : x = a
  · subst x
    exact onlyA m
  by_cases hya : y = a
  · subst y
    exact onlyA m.rotate
  by_cases hza : z = a
  · subst z
    exact onlyA m.rotate.rotate
  by_cases hxb : x = b
  · subst x
    exact onlyB hya hza m
  by_cases hyb : y = b
  · subst y
    exact onlyB hza hxa m.rotate
  by_cases hzb : z = b
  · subst z
    exact onlyB hxa hya m.rotate.rotate
  by_cases hxc : x = c
  · subst x
    exact h1 c fc hc ccx ⟨hya,hyb,m.xy.ne.symm⟩ ⟨hza,hzb,m.xz.ne.symm⟩ m
  by_cases hyc : y = c
  · subst y
    exact h1 c fc hc ccx ⟨hza,hzb,m.yz.ne.symm⟩ ⟨hxa,hxb,hxc⟩ m.rotate
  by_cases hzc : z = c
  · subst z
    exact h1 c fc hc ccx ⟨hxa,hxb,hxc⟩ ⟨hya,hyb,hyc⟩ m.rotate.rotate
  have hx : off a b c x := ⟨hxa,hxb,hxc⟩
  have hy : off a b c y := ⟨hya,hyb,hyc⟩
  have hz : off a b c z := ⟨hza,hzb,hzc⟩
  exact hout x y z hx hy hz k
    ⟨m.xy,m.xz,m.yz,(cxx x y hx hy).symm.trans m.colXY,
      (cxx x z hx hz).symm.trans m.colXZ,(cxx y z hy hz).symm.trans m.colYZ⟩

namespace WagnerFan

def color (F : WagnerFan G a b c) (assign : Fin 64) (x : V) : Bool :=
  if hx : ∃ i : Fin 6, F.outside i = x then vertexColor assign (Classical.choose hx) else false

theorem color_outside (F : WagnerFan G a b c) (assign : Fin 64) (p : Fin 6) :
    F.color assign (F.outside p) = vertexColor assign p := by
  have hx : ∃ i : Fin 6, F.outside i = F.outside p := ⟨p, rfl⟩
  have hi := F.outside_inj (Classical.choose_spec hx)
  simp [color, hi]

def oldColors (F : WagnerFan G a b c) (old : Sym2 V → Bool) (i : Fin 7) : Bool :=
  let (p,q) := fanEdgeAt F.kind i
  old s(F.outside p,F.outside q)

theorem outside_colors (F : WagnerFan G a b c) {old : Sym2 V → Bool} {assign : Fin 64}
    (hv : OutsideValid F.kind (encodeLabels (F.oldColors old)) assign)
    {x y : V} (hxb : x ≠ b) (hxc : x ≠ c) (hyb : y ≠ b) (hyc : y ≠ c)
    (hax : G.Adj a x) (hay : G.Adj a y) (hxy : G.Adj x y) :
    ¬ (F.color assign x = old s(x,y) ∧ F.color assign y = old s(x,y)) := by
  obtain ⟨p,rfl⟩ := F.outside_cover hax hxb hxc
  obtain ⟨q,rfl⟩ := F.outside_cover hay hyb hyc
  obtain ⟨i, hi | hi⟩ := F.outside_edge hxy
  · have hm := fanEdgeAt_zip F.kind i
    rw [hi] at hm
    simpa [color_outside, encodeLabels_agrees, oldColors, hi] using hv p q i.val hm
  · have hm := fanEdgeAt_zip F.kind i
    rw [hi] at hm
    have hh := hv q p i.val hm
    simp only [encodeLabels_agrees, oldColors, hi] at hh
    rw [Sym2.eq_swap] at hh
    simpa [color_outside, and_comm] using hh

end WagnerFan

private theorem ports_colors
    {d e f : V} (F : WagnerFan G a b c) (F' : WagnerFan G d e f)
    (s t flip bit : Bool) (da db : Fin 64)
    (hj : ∀ i, F.port s i = F'.port t (flip ^^ i))
    (hv : PairValid F.kind s F'.kind t flip bit da db)
    {x : V} (hax : G.Adj a x) (hsx : G.Adj (F.side s) x) (hxo : x ≠ F.side (!s)) :
    ¬ (F.color da x = bit ∧ F'.color db x = bit) := by
  obtain ⟨i, hi⟩ := F.port_cover s hax hsx hxo
  have h₁ : F.color da x = vertexColor da (pairVertex F.kind s i) := by
    rw [← hi]
    exact F.color_outside _ _
  have h₂ : F'.color db x = vertexColor db (pairVertex F'.kind t (flip ^^ i)) := by
    rw [← hi, hj i]
    exact F'.color_outside _ _
  rw [h₁, h₂]
  exact hv i

theorem wagner_triangle_extends
    (A : WagnerFan G a b c) (B : WagnerFan G b a c) (C : WagnerFan G c a b)
    {ab ac bc : Bool}
    (jab : ∀ i, A.port false i = B.port false (ab ^^ i))
    (jac : ∀ i, A.port true i = C.port false (ac ^^ i))
    (jbc : ∀ i, B.port true i = C.port true (bc ^^ i))
    (hkind : (A.kind ≠ B.kind ∨ B.kind ≠ C.kind) ∨
      (A.kind = true ∧ B.kind = true ∧ C.kind = true ∧ (ab ^^ ac ^^ bc) = true))
    {old : Sym2 V → Bool} (hold : Proper (G.deleteEdges {s(a,b)}) old) :
    ∃ col : Sym2 V → Bool, Proper G col := by
  obtain ⟨da,db,dc,ca,cb,cc,ha,hb,hc,hin,hab,hac,hbc⟩ :=
    triangleAssignments A.kind B.kind C.kind ab ac bc
      (encodeLabels (A.oldColors old)) (encodeLabels (B.oldColors old))
      (encodeLabels (C.oldColors old)) hkind
  refine ⟨splice a b c old (A.color da) (B.color db) (C.color dc) ca cb cc,
    splice_proper A.firstAdj A.secondAdj A.innerAdj old _ _ _ _ _ _ ?_ hin ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y z hx hy hz bit m
    have adj {p q : V} (hp : p ≠ a) (hq : q ≠ a) (h : G.Adj p q) :
        (G.deleteEdges {s(a,b)}).Adj p q := by
      exact deleteEdges_adj.mpr ⟨h, by simp [hp, hq]⟩
    exact hold ⟨adj hx.1 hy.1 m.xy, adj hx.1 hz.1 m.xz,
      adj hy.1 hz.1 m.yz, m.colXY, m.colXZ, m.colYZ⟩
  · exact fun _ _ hx hy => A.outside_colors ha hx.2.1 hx.2.2 hy.2.1 hy.2.2
  · exact fun _ _ hx hy => B.outside_colors hb hx.1 hx.2.2 hy.1 hy.2.2
  · exact fun _ _ hx hy => C.outside_colors hc hx.1 hx.2.1 hy.1 hy.2.1
  · exact fun _ hx hax hbx => ports_colors A B false false ab ca da db jab hab hax hbx hx.2.2
  · exact fun _ hx hax hcx => ports_colors A C true false ac cb da dc jac hac hax hcx hx.2.1
  · exact fun _ hx hbx hcx => ports_colors B C true true bc cc db dc jbc hbc hbx hcx hx.1


end

end DegreeEight

end WagnerRecolorSource


section WagnerCoreSource

/- An edge-minimal triangle-Ramsey graph cannot be locally Wagner. -/

namespace DegreeEight

open SimpleGraph
open scoped Classical

theorem locallyWagner_colorable_of_deletions {V : Type} {G : SimpleGraph V}
    (W : LocallyWagner G)
    (hdel : ∀ e ∈ G.edgeSet, ∃ col : Sym2 V → Bool, Proper (G.deleteEdges {e}) col) :
    ∃ col : Sym2 V → Bool, Proper G col := by
  by_contra hram
  have hU : W.uniform := by
    intro a b c hab hac hbc
    let A := W.fan hab hac hbc
    let B := W.fan hab.symm hbc hac
    let C := W.fan hac.symm hbc.symm hab
    change A.kind = B.kind ∧ A.kind = C.kind
    by_contra hnon
    have hm : A.kind ≠ B.kind ∨ B.kind ≠ C.kind := by
      by_contra! h
      exact hnon ⟨h.1, h.1.trans h.2⟩
    obtain ⟨ab,ac,bc,jab,jac,jbc⟩ := A.port_adjacencies B C
    obtain ⟨old,hold⟩ := hdel s(a,b) hab
    exact hram (wagner_triangle_extends A B C jab jac jbc (Or.inl hm) hold)
  obtain ⟨a,b,hab⟩ : ∃ a b : V, G.Adj a b := by
    by_contra! hno
    exact hram ⟨fun _ => false, by
      intro x y z k m
      exact hno x y m.xy⟩
  obtain ⟨c,hac,hbc,ha⟩ := (W.cl hab).chord_partner hab
  have hu := hU a b c hab hac hbc
  have hb := hu.1.symm.trans ha
  have hc := hu.2.symm.trans ha
  let A := W.fan hab hac hbc
  let B := W.fan hab.symm hbc hac
  let C := W.fan hac.symm hbc.symm hab
  obtain ⟨ab,ac,bc,jab,jac,jbc⟩ := A.port_adjacencies B C
  have hodd := W.odd_parity hU hab hac hbc jab jac jbc ha hb hc
  obtain ⟨old,hold⟩ := hdel s(a,b) hab
  exact hram (wagner_triangle_extends A B C jab jac jbc
    (Or.inr ⟨ha,hb,hc,hodd⟩) hold)

theorem triangleEdgeColorable_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.TriangleEdgeColorable G ↔ ∃ col, Proper G col := by
  constructor
  · rintro ⟨col,hcol⟩
    refine ⟨col, ?_⟩
    intro a b c k m
    have ht : G.IsNClique 3 {a,b,c} := is3Clique_triple_iff.mpr ⟨m.xy,m.xz,m.yz⟩
    have all (u v : Fin n) (hu : u ∈ ({a,b,c} : Finset (Fin n)))
        (hv : v ∈ ({a,b,c} : Finset (Fin n))) (hne : u ≠ v) :
        col s(u,v) = k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | contradiction | exact m.colXY | exact m.colXZ | exact m.colYZ |
          (rw [Sym2.eq_swap]; first | exact m.colXY | exact m.colXZ | exact m.colYZ)
    have hct := hcol _ ht
    cases k
    · obtain ⟨u,hu,v,hv,hne,hk⟩ := hct.1
      exact Bool.false_ne_true ((all u v hu hv hne).symm.trans hk)
    · obtain ⟨u,hu,v,hv,hne,hk⟩ := hct.2
      exact Bool.false_ne_true (hk.symm.trans (all u v hu hv hne))
  · rintro ⟨col,hcol⟩
    refine ⟨col, fun t ht => ?_⟩
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp ht
    have ha : a ∈ ({a,b,c} : Finset (Fin n)) := by simp
    have hb : b ∈ ({a,b,c} : Finset (Fin n)) := by simp
    have hc : c ∈ ({a,b,c} : Finset (Fin n)) := by simp
    have witness (k : Bool) : ∃ u ∈ ({a,b,c} : Finset (Fin n)),
        ∃ v ∈ ({a,b,c} : Finset (Fin n)), u ≠ v ∧ col s(u,v) = k := by
      by_contra hnone
      have same (u v : Fin n) (hu : u ∈ ({a,b,c} : Finset (Fin n)))
          (hv : v ∈ ({a,b,c} : Finset (Fin n))) (hne : u ≠ v) : col s(u,v) = !k :=
        Bool.eq_not_of_ne (fun he => hnone ⟨u,hu,v,hv,hne,he⟩)
      exact hcol ⟨hab,hac,hbc,same a b ha hb hab.ne,same a c ha hc hac.ne,same b c hb hc hbc.ne⟩
    exact ⟨witness true,witness false⟩

theorem locallyWagner_triangleEdgeColorable_of_deletions {n : ℕ} {G : SimpleGraph (Fin n)}
    (W : LocallyWagner G)
    (hdel : ∀ e ∈ G.edgeSet, OMA.TriangleEdgeColorable (G.deleteEdges {e})) :
    OMA.TriangleEdgeColorable G :=
  (triangleEdgeColorable_iff G).mpr (locallyWagner_colorable_of_deletions W
    (fun e he => (triangleEdgeColorable_iff _).mp (hdel e he)))


end DegreeEight

end WagnerCoreSource


section Pair4CoreSource

/- Lift degree-four link profiles to an obstruction in an edge-minimal Ramsey core. -/

open Finset SimpleGraph
open scoped Classical

namespace Pair4Cert

noncomputable def FourProfile {V : Type} [Fintype V] (L : SimpleGraph V) (v : V) : Prop := by
  classical
  exact ∃ p : V → Bool,
    (∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∧
    (∀ b : Bool, ((L.neighborFinset v).filter fun x => p x = b).card = 2) ∧
    ∃ leaf w, L.Adj v leaf ∧ w ≠ v ∧
      (∀ z, z ≠ v → L.Adj leaf z → z = w)

theorem no_q4_of_profiles {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n} (hxy : G.Adj x y)
    (common : ((G.neighborFinset x).filter (G.Adj y)).card = 4)
    (px : FourProfile (G.induce (G.neighborSet x)) ⟨y,hxy⟩)
    (py : FourProfile (G.induce (G.neighborSet y)) ⟨x,hxy.symm⟩)
    (hbad : ¬ OMA.TriangleEdgeColorable G)
    (hdel : OMA.TriangleEdgeColorable (G.deleteEdges {s(x,y)})) : False := by
  classical
  let K := (G.neighborFinset x).filter (G.Adj y)
  have Kcard : Fintype.card K = 4 := by
    rw [Fintype.card_coe]
    exact common
  let e := Fintype.equivFinOfCardEq Kcard
  let f : Fin 4 ↪ Fin n := e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have fK (i : Fin 4) : f i ∈ K := (e.symm i).property
  have fmem (i : Fin 4) : G.Adj x (f i) ∧ G.Adj y (f i) := by
    have h := mem_filter.mp (fK i)
    exact ⟨(G.mem_neighborFinset _ _).mp h.1,h.2⟩
  have boundary (z : Fin n) : G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f := by
    constructor
    · intro h
      have hz : z ∈ K := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.1,h.2⟩
      refine ⟨e ⟨z,hz⟩, ?_⟩
      change (e.symm (e ⟨z,hz⟩)).val = z
      rw [Equiv.symm_apply_apply]
    · rintro ⟨i,rfl⟩
      exact fmem i
  obtain ⟨p,pok,pbal,a,w,ha,hw,hleaf⟩ := px
  obtain ⟨q,qok,qbal,_,_,_,_,_⟩ := py
  let P (a : Fan G x y) := p ⟨a.val,a.property.1⟩
  let Q (a : Fan G y x) := q ⟨a.val,a.property.1⟩
  have properL (a b : Fan G x y) (hab : G.Adj a.val b.val) : P a ≠ P b :=
    pok _ _ (fun h => a.property.2 (congrArg Subtype.val h))
      (fun h => b.property.2 (congrArg Subtype.val h)) hab
  have properR (a b : Fan G y x) (hab : G.Adj a.val b.val) : Q a ≠ Q b :=
    qok _ _ (fun h => a.property.2 (congrArg Subtype.val h))
      (fun h => b.property.2 (congrArg Subtype.val h)) hab
  have cardTransfer (x y : Fin n) (hxy : G.Adj x y) (p : G.neighborSet x → Bool)
      (fmem : ∀ i, G.Adj x (f i) ∧ G.Adj y (f i))
      (boundary : ∀ z, G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f)
      (k : Bool) :
      ((univ : Finset (Fin 4)).filter fun i => p ⟨f i,(fmem i).1⟩ = k).card =
        (((G.induce (G.neighborSet x)).neighborFinset ⟨y,hxy⟩).filter
          fun z => p z = k).card := by
    refine card_bij (fun i _ => ⟨f i,(fmem i).1⟩) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨((G.induce (G.neighborSet x)).mem_neighborFinset _ _).mpr
        (fmem i).2, (mem_filter.mp hi).2⟩
    · intro i hi j hj hij
      exact f.injective (congrArg (fun z : G.neighborSet x => z.val) hij)
    · intro z hz
      have hyz := ((G.induce (G.neighborSet x)).mem_neighborFinset _ _).mp
        (mem_filter.mp hz).1
      obtain ⟨i,hi⟩ := (boundary z.val).mp ⟨z.property,hyz⟩
      have hz' : (⟨f i,(fmem i).1⟩ : G.neighborSet x) = z := Subtype.ext hi
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hz']; exact (mem_filter.mp hz).2⟩,hz'⟩
  have balanceL : Balanced fun i => P ⟨f i, (fmem i).1,(fmem i).2.ne.symm⟩ := by
    intro k
    change ((univ : Finset (Fin 4)).filter fun i => p ⟨f i,(fmem i).1⟩ = k).card = 2
    exact (cardTransfer x y hxy p fmem boundary k).trans (pbal k)
  have balanceR : Balanced fun i => Q ⟨f i, (fmem i).2,(fmem i).1.ne.symm⟩ := by
    intro k
    change ((univ : Finset (Fin 4)).filter fun i => q ⟨f i,(fmem i).2⟩ = k).card = 2
    exact (cardTransfer y x hxy.symm q (fun i => (fmem i).symm)
      (fun _ => and_comm.trans (boundary _)) k).trans (qbal k)
  have leaf : ∃ i : Fin 4, ∃ w : Fan G x y,
      ∀ z : Fan G x y, G.Adj (f i) z.val → z = w := by
    obtain ⟨i,hi⟩ := (boundary a.val).mp ⟨a.property,ha⟩
    refine ⟨i,⟨w.val,w.property,fun h => hw (Subtype.ext h)⟩,?_⟩
    intro z hz
    apply Subtype.ext
    have fixed := hleaf ⟨z.val,z.property.1⟩
      (fun h => z.property.2 (congrArg Subtype.val h))
      (by rw [hi] at hz; exact hz)
    exact congrArg (fun z : G.neighborSet x => z.val) fixed
  obtain ⟨c,hcolor⟩ := (DegreeEight.triangleEdgeColorable_iff _).mp hdel
  let colors (a b : Fin n) := c s(a,b)
  have symmetric : ∀ a b, colors a b = colors b a := fun a b => by simp [colors,Sym2.eq_swap]
  have old (a b d : Fin n) (ax : a ≠ x) (bx : b ≠ x) (dx : d ≠ x)
      (ay : a ≠ y) (byy : b ≠ y) (dy : d ≠ y)
      (ab : G.Adj a b) (ad : G.Adj a d) (bd : G.Adj b d) (k : Bool) :
      ¬ (colors a b = k ∧ colors a d = k ∧ colors b d = k) := by
    have lift {u v : Fin n} (uX : u ≠ x) (uY : u ≠ y) (uv : G.Adj u v) :
        (G.deleteEdges {s(x,y)}).Adj u v := by
      apply deleteEdges_adj.mpr
      refine ⟨uv, ?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact uX rfl
      · exact uY rfl
    rintro ⟨cab,cad,cbd⟩
    exact hcolor ⟨lift ax ay ab,lift ax ay ad,lift bx byy bd,cab,cad,cbd⟩
  obtain ⟨d,ds,dgood⟩ := ambient_pair4 G x y hxy f boundary P Q properL properR
    balanceL balanceR leaf colors symmetric old
  apply hbad
  apply (DegreeEight.triangleEdgeColorable_iff _).mpr
  refine ⟨Sym2.lift ⟨d,ds⟩, ?_⟩
  intro a b z k m
  exact dgood a b z m.xy m.xz m.yz k ⟨m.colXY,m.colXZ,m.colYZ⟩

end Pair4Cert

end Pair4CoreSource


section Pair4ExcludeSource

/- No degree-four link pivot can join two degree-eight core vertices. -/

open Finset SimpleGraph
open scoped Classical

namespace DegreeEight

theorem no_codegree_four_core8 {n : ℕ} (C : SimpleGraph (Fin n)) (hC : C.CliqueFree 4)
    (bad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    {x y : Fin n} (hxy : C.Adj x y) (cx : C.degree x = 8) (cy : C.degree y = 8) :
    (C.induce (C.neighborSet x)).degree ⟨y,hxy⟩ ≠ 4 := by
  intro qx
  have qy : (C.induce (C.neighborSet y)).degree ⟨x,hxy.symm⟩ = 4 :=
    (link_degree_symm C hxy).symm.trans qx
  have common := (link_degree_eq_filter C x ⟨y,hxy⟩).symm.trans qx
  have notx := core_link_not_near C bad hdel x (by omega)
  have noty := core_link_not_near C bad hdel y (by omega)
  have px : Pair4Cert.FourProfile (C.induce (C.neighborSet x)) ⟨y,hxy⟩ :=
    degree_four_profile ((C.card_neighborSet_eq_degree x).trans cx) _
      (link_triangle_free hC x) notx _ qx
  have py : Pair4Cert.FourProfile (C.induce (C.neighborSet y)) ⟨x,hxy.symm⟩ :=
    degree_four_profile ((C.card_neighborSet_eq_degree y).trans cy) _
      (link_triangle_free hC y) noty _ qy
  exact Pair4Cert.no_q4_of_profiles C hxy common px py bad (hdel _ hxy)

end DegreeEight

end Pair4ExcludeSource


section EightLinkEdgeBoundSource

/- A short edge bound for non-near-bipartite triangle-free eight-vertex links. -/
open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

theorem degree_four_edges_le_twelve {V : Type} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) (v : V) (hv : L.degree v = 4) :
    L.edgeFinset.card ≤ 12 := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩ := degree_four_complement_path hV L hL hbad v hv
  obtain ⟨p,hp,hcenter,hleaf⟩ := path_complement_coloring L hL v a b c hab hac hbc hT eab eac ebc
  have hbal := balanced_of_not_near L hbad v hv p hp
  let N := L.neighborFinset v
  let N0 := N.filter (fun z => p z = false)
  let N1 := N.filter (fun z => p z = true)
  let E0 := N.image (fun z => s(v,z))
  let E1 := N0.image (fun z => s(a,z))
  let E2 := N1.image (fun z => s(b,z))
  let E3 := N1.image (fun z => s(c,z))
  let E4 : Finset (Sym2 V) := {s(a,b),s(a,c)}
  let E := E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4
  have into0 : E0 ⊆ E := fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
  have into1 : E1 ⊆ E := fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
  have into2 : E2 ⊆ E := fun _ h => mem_union_left _ (mem_union_left _ (mem_union_right _ h))
  have into3 : E3 ⊆ E := fun _ h => mem_union_left _ (mem_union_right _ h)
  have into4 : E4 ⊆ E := fun _ h => mem_union_right _ h
  have outside (z : V) (hz : z ∈ ({a,b,c} : Finset V)) : z ≠ v ∧ ¬ L.Adj v z := by
    have h : z ∈ (insert v (L.neighborFinset v))ᶜ := by rw [hT]; exact hz
    simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using h
  have oa := outside a (by simp)
  have ob := outside b (by simp)
  have oc := outside c (by simp)
  have casesT (z : V) (hzv : z ≠ v) (hzn : ¬ L.Adj v z) : z = a ∨ z = b ∨ z = c := by
    have hz : z ∈ (insert v (L.neighborFinset v))ᶜ := by
      simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using And.intro hzv hzn
    rw [hT] at hz
    simpa only [mem_insert,mem_singleton] using hz
  have root_mem (z : V) (hz : L.Adj v z) : s(v,z) ∈ E :=
    into0 (mem_image.mpr ⟨z,(L.mem_neighborFinset v z).mpr hz,rfl⟩)
  have n_mem (x y : V) (hx : L.Adj v x) (hxy : L.Adj x y) : s(x,y) ∈ E := by
    by_cases hyv : y = v
    · subst y
      simpa only [Sym2.eq_swap] using root_mem x hx
    have hyn : ¬ L.Adj v y := fun hy => triangle_false L hL hx hxy hy
    have hxN : x ∈ N := (L.mem_neighborFinset v x).mpr hx
    rcases casesT y hyv hyn with rfl | rfl | rfl
    · have hx0 : x ∈ N0 := mem_filter.mpr ⟨hxN,hcenter x hx hxy.symm⟩
      have h := into1 (mem_image.mpr ⟨x,hx0,rfl⟩)
      simpa only [Sym2.eq_swap] using h
    · have hx1 : p x = true := by
        cases hpx : p x
        · exact (hab ((hleaf x hx hpx _ ob.1 hxy).symm)).elim
        · rfl
      have h := into2 (mem_image.mpr ⟨x,mem_filter.mpr ⟨hxN,hx1⟩,rfl⟩)
      simpa only [Sym2.eq_swap] using h
    · have hx1 : p x = true := by
        cases hpx : p x
        · exact (hac ((hleaf x hx hpx _ oc.1 hxy).symm)).elim
        · rfl
      have h := into3 (mem_image.mpr ⟨x,mem_filter.mpr ⟨hxN,hx1⟩,rfl⟩)
      simpa only [Sym2.eq_swap] using h
  have hsub : L.edgeFinset ⊆ E := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy := L.mem_edgeFinset.mp he
      by_cases hx : L.Adj v x
      · exact n_mem x y hx hxy
      by_cases hy : L.Adj v y
      · simpa only [Sym2.eq_swap] using n_mem y x hy hxy.symm
      have hxv : x ≠ v := fun h => hy (h ▸ hxy)
      have hyv : y ≠ v := fun h => hx (by simpa [h] using hxy.symm)
      rcases casesT x hxv hx with rfl | rfl | rfl <;>
        rcases casesT y hyv hy with rfl | rfl | rfl
      all_goals first | exact (L.irrefl hxy).elim | exact (ebc hxy).elim |
        exact (ebc hxy.symm).elim |
        exact into4 (by simp [E4,Sym2.eq_swap])
  have h0 : E0.card ≤ 4 := (card_image_le).trans (by simpa [N] using hv.le)
  have h1 : E1.card ≤ 2 := (card_image_le).trans (by simpa only [N0,N] using (hbal false).le)
  have h2 : E2.card ≤ 2 := (card_image_le).trans (by simpa only [N1,N] using (hbal true).le)
  have h3 : E3.card ≤ 2 := (card_image_le).trans (by simpa only [N1,N] using (hbal true).le)
  have h4 : E4.card ≤ 2 := Finset.card_le_two
  have h01 := card_union_le E0 E1
  have h012 := card_union_le (E0 ∪ E1) E2
  have h0123 := card_union_le (E0 ∪ E1 ∪ E2) E3
  have h01234 := card_union_le (E0 ∪ E1 ∪ E2 ∪ E3) E4
  have hh := card_le_card hsub
  change L.edgeFinset.card ≤ (E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4).card at hh
  omega

theorem bad_eight_edges_le_twelve {V : Type} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) : L.edgeFinset.card ≤ 12 := by
  classical
  by_cases hfour : ∃ v, L.degree v = 4
  · obtain ⟨v,hv⟩ := hfour
    exact degree_four_edges_le_twelve hV L hL hbad v hv
  · have hdeg (v : V) : L.degree v ≤ 3 := by
      have := max_degree_four hV L hL hbad v
      have hn : L.degree v ≠ 4 := fun h => hfour ⟨v,h⟩
      omega
    have hsum : ∑ v : V, L.degree v ≤ ∑ _ : V, (3 : ℕ) := sum_le_sum (fun v _ => hdeg v)
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
    simp only [sum_const,card_univ,hV,smul_eq_mul] at hsum
    omega

end DegreeEight

end EightLinkEdgeBoundSource


section EightTwoFour12Source

/- Saturation of the twelve-edge bound supplies a second degree-four
vertex. This is the missing quantitative interface for the order-64 counts. -/
open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

theorem degree_four_twelve_second {V : Type} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬ NearBipartite L) (v : V) (hv : L.degree v = 4) (he12 : L.edgeFinset.card = 12) :
    ∃ w : V, w ≠ v ∧ L.degree w = 4 := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩ := degree_four_complement_path hV L hL hbad v hv
  obtain ⟨p,hp,hcenter,hleaf⟩ := path_complement_coloring L hL v a b c hab hac hbc hT eab eac ebc
  have hbal := balanced_of_not_near L hbad v hv p hp
  let N := L.neighborFinset v
  let N0 := N.filter (fun z => p z = false)
  let N1 := N.filter (fun z => p z = true)
  let E0 := N.image (fun z => s(v,z))
  let E1 := N0.image (fun z => s(a,z))
  let E2 := N1.image (fun z => s(b,z))
  let E3 := N1.image (fun z => s(c,z))
  let E4 : Finset (Sym2 V) := {s(a,b),s(a,c)}
  let E := E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4
  have into0 : E0 ⊆ E := fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
  have into1 : E1 ⊆ E := fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
  have into2 : E2 ⊆ E := fun _ h => mem_union_left _ (mem_union_left _ (mem_union_right _ h))
  have into3 : E3 ⊆ E := fun _ h => mem_union_left _ (mem_union_right _ h)
  have into4 : E4 ⊆ E := fun _ h => mem_union_right _ h
  have outside (z : V) (hz : z ∈ ({a,b,c} : Finset V)) : z ≠ v ∧ ¬ L.Adj v z := by
    have h : z ∈ (insert v (L.neighborFinset v))ᶜ := by rw [hT]; exact hz
    simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using h
  have oa := outside a (by simp)
  have ob := outside b (by simp)
  have oc := outside c (by simp)
  have casesT (z : V) (hzv : z ≠ v) (hzn : ¬ L.Adj v z) : z = a ∨ z = b ∨ z = c := by
    have hz : z ∈ (insert v (L.neighborFinset v))ᶜ := by
      simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using And.intro hzv hzn
    rw [hT] at hz
    simpa only [mem_insert,mem_singleton] using hz
  have root_mem (z : V) (hz : L.Adj v z) : s(v,z) ∈ E :=
    into0 (mem_image.mpr ⟨z,(L.mem_neighborFinset v z).mpr hz,rfl⟩)
  have n_mem (x y : V) (hx : L.Adj v x) (hxy : L.Adj x y) : s(x,y) ∈ E := by
    by_cases hyv : y = v
    · subst y
      simpa only [Sym2.eq_swap] using root_mem x hx
    have hyn : ¬ L.Adj v y := fun hy => triangle_false L hL hx hxy hy
    have hxN : x ∈ N := (L.mem_neighborFinset v x).mpr hx
    rcases casesT y hyv hyn with rfl | rfl | rfl
    · have hx0 : x ∈ N0 := mem_filter.mpr ⟨hxN,hcenter x hx hxy.symm⟩
      have h := into1 (mem_image.mpr ⟨x,hx0,rfl⟩)
      simpa only [Sym2.eq_swap] using h
    · have hx1 : p x = true := by
        cases hpx : p x
        · exact (hab ((hleaf x hx hpx _ ob.1 hxy).symm)).elim
        · rfl
      have h := into2 (mem_image.mpr ⟨x,mem_filter.mpr ⟨hxN,hx1⟩,rfl⟩)
      simpa only [Sym2.eq_swap] using h
    · have hx1 : p x = true := by
        cases hpx : p x
        · exact (hac ((hleaf x hx hpx _ oc.1 hxy).symm)).elim
        · rfl
      have h := into3 (mem_image.mpr ⟨x,mem_filter.mpr ⟨hxN,hx1⟩,rfl⟩)
      simpa only [Sym2.eq_swap] using h
  have hsub : L.edgeFinset ⊆ E := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy := L.mem_edgeFinset.mp he
      by_cases hx : L.Adj v x
      · exact n_mem x y hx hxy
      by_cases hy : L.Adj v y
      · simpa only [Sym2.eq_swap] using n_mem y x hy hxy.symm
      have hxv : x ≠ v := fun h => hy (h ▸ hxy)
      have hyv : y ≠ v := fun h => hx (by simpa [h] using hxy.symm)
      rcases casesT x hxv hx with rfl | rfl | rfl <;>
        rcases casesT y hyv hy with rfl | rfl | rfl
      all_goals first | exact (L.irrefl hxy).elim | exact (ebc hxy).elim |
        exact (ebc hxy.symm).elim |
        exact into4 (by simp [E4,Sym2.eq_swap])
  have h0 : E0.card ≤ 4 := (card_image_le).trans (by simpa [N] using hv.le)
  have h1 : E1.card ≤ 2 := (card_image_le).trans (by simpa only [N0,N] using (hbal false).le)
  have h2 : E2.card ≤ 2 := (card_image_le).trans (by simpa only [N1,N] using (hbal true).le)
  have h3 : E3.card ≤ 2 := (card_image_le).trans (by simpa only [N1,N] using (hbal true).le)
  have h4 : E4.card ≤ 2 := Finset.card_le_two
  have h01 := card_union_le E0 E1
  have h012 := card_union_le (E0 ∪ E1) E2
  have h0123 := card_union_le (E0 ∪ E1 ∪ E2) E3
  have h01234 := card_union_le (E0 ∪ E1 ∪ E2 ∪ E3) E4
  have hh := card_le_card hsub
  have hEle : E.card ≤ 12 := by
    dsimp only [E]
    omega
  have hEeq : L.edgeFinset = E := eq_of_subset_of_card_le hsub (by omega)
  have haN (z : V) (hz : z ∈ N0) : L.Adj a z := by
    change s(a,z) ∈ L.edgeSet
    apply L.mem_edgeFinset.mp
    rw [hEeq]
    exact into1 (mem_image.mpr ⟨z,hz,rfl⟩)
  have hN0 : N0.card = 2 := hbal false
  obtain ⟨x,y,hxy,hN0eq⟩ := card_eq_two.mp hN0
  have hx0 : x ∈ N0 := by rw [hN0eq]; simp
  have hy0 : y ∈ N0 := by rw [hN0eq]; simp
  have hvx : L.Adj v x := (L.mem_neighborFinset v x).mp (mem_filter.mp hx0).1
  have hvy : L.Adj v y := (L.mem_neighborFinset v y).mp (mem_filter.mp hy0).1
  have hxb : x ≠ b := fun he => ob.2 (he ▸ hvx)
  have hxc : x ≠ c := fun he => oc.2 (he ▸ hvx)
  have hyb : y ≠ b := fun he => ob.2 (he ▸ hvy)
  have hyc : y ≠ c := fun he => oc.2 (he ▸ hvy)
  have hsub4 : ({b,c,x,y} : Finset V) ⊆ L.neighborFinset a := by
    intro z hz
    apply (L.mem_neighborFinset a z).mpr
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact eab
    · exact eac
    · exact haN _ hx0
    · exact haN _ hy0
  have hcard4 : ({b,c,x,y} : Finset V).card = 4 := by
    simp [hbc,hxy,hxb.symm,hxc.symm,hyb.symm,hyc.symm]
  have ha4 : 4 ≤ L.degree a := by
    have h := card_le_card hsub4
    rwa [hcard4,L.card_neighborFinset_eq_degree] at h
  exact ⟨a,oa.1,le_antisymm (max_degree_four hV L hL hbad a) ha4⟩

end DegreeEight

end EightTwoFour12Source


section NoFullNumeric64Source

/- Arithmetic interfaces for the proposed order-64 branch with no active
ambient-degree-twelve vertex. Graph-counting hypotheses remain explicit. -/
open Finset

theorem nofull64_count_contradiction (W X L b9 b10 b11 : ℕ)
    (hactive : 0 < W + X + L + b9 + b10 + b11)
    (haverage : 8*b9 + 15*b10 + 23*b11 ≤ W + 2*X + 2*L)
    (hrank : 2*L ≤ b9 + 4*b10 + 9*b11)
    (hports : X ≤ b9)
    (hwagner : 4*W ≤ 4*X + 8*L + 9*b9 + 10*b10 + 11*b11) : False := by
  omega

theorem two_high_neighbors_are_nine {V : Type} [DecidableEq V]
    (S : Finset V) (d : V → ℕ) (hmin : ∀ x ∈ S, 8 ≤ d x)
    (hs : (∑ x ∈ S, (d x - 8)) ≤ 2)
    (u w : V) (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w)
    (hu9 : 9 ≤ d u) (hw9 : 9 ≤ d w) :
    d u = 9 ∧ d w = 9 ∧ ∀ x ∈ S, x ≠ u → x ≠ w → d x = 8 := by
  have hp : ({u,w} : Finset V) ⊆ S := insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hw⟩
  have hpair := sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => Nat.zero_le _)
    (f := fun x => d x - 8)
  rw [sum_pair huw] at hpair
  have huEq : d u = 9 := by omega
  have hwEq : d w = 9 := by omega
  refine ⟨huEq,hwEq,?_⟩
  intro x hx hxu hxw
  have htr : ({u,w,x} : Finset V) ⊆ S := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have ht := sum_le_sum_of_subset_of_nonneg htr (fun _ _ _ => Nat.zero_le _)
    (f := fun x => d x - 8)
  have hnot : u ∉ ({w,x} : Finset V) := by
    simp only [mem_insert,mem_singleton]
    exact not_or.mpr ⟨huw,hxu.symm⟩
  rw [sum_insert hnot,sum_pair hxw.symm,huEq,hwEq] at ht
  have hx8 := hmin x hx
  omega

end NoFullNumeric64Source


section CorePorts64Source

/- Exact rigidity of a non-Wagner twelve-triangle eight-core vertex. -/
open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

theorem nonwagner_twelve_two_core9 {n : ℕ} (C : SimpleGraph (Fin n))
    (hC : C.CliqueFree 4) (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hCdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (v : Fin n) (hv : C.degree v=8)
    (he : (C.induce (C.neighborSet v)).edgeFinset.card=12)
    (hnonW : ¬ Nonempty (WagnerChart C v))
    (hexcess : (∑ u ∈ C.neighborFinset v, (C.degree u-8)) ≤ 2) :
    ∃ u w : Fin n, u ≠ w ∧ C.Adj v u ∧ C.Adj v w ∧
      C.degree u=9 ∧ C.degree w=9 ∧
      ((C.neighborFinset u).filter (C.Adj v)).card=4 ∧
      ((C.neighborFinset w).filter (C.Adj v)).card=4 ∧
      (∀ x ∈ C.neighborFinset v, x≠u → x≠w → C.degree x=8) := by
  classical
  let L := C.induce (C.neighborSet v)
  obtain ⟨u,hu⟩ := core_nonwagner_eight_twelve_four C hC hbad hdel v hv he hnonW
  obtain ⟨w,hwu,hw⟩ := degree_four_twelve_second
    ((C.card_neighborSet_eq_degree v).trans hv) L (link_triangle_free hC v)
    (core_link_not_near C hbad hdel v (by omega)) u hu he
  have huw : u.val ≠ w.val := fun h => hwu (Subtype.ext h.symm)
  have huS := (C.mem_neighborFinset v u.val).mpr u.property
  have hwS := (C.mem_neighborFinset v w.val).mpr w.property
  have hmin (x : Fin n) (hx : x ∈ C.neighborFinset v) : 8 ≤ C.degree x :=
    hCdeg x ((C.degree_pos_iff_exists_adj x).mpr ⟨v,((C.mem_neighborFinset v x).mp hx).symm⟩)
  have hu9 : 9 ≤ C.degree u.val := by
    have h8 := hmin u.val huS
    have hn := no_codegree_four_core8 C hC hbad hdel u.property hv
    by_contra! hlt
    exact hn (by omega) hu
  have hw9 : 9 ≤ C.degree w.val := by
    have h8 := hmin w.val hwS
    have hn := no_codegree_four_core8 C hC hbad hdel w.property hv
    by_contra! hlt
    exact hn (by omega) hw
  obtain ⟨hue,hwe,hrest⟩ := two_high_neighbors_are_nine
    (C.neighborFinset v) (fun x => C.degree x) hmin hexcess u.val w.val huS hwS huw hu9 hw9
  have qu := (link_degree_eq_filter C u.val ⟨v,u.property.symm⟩).symm.trans
    ((link_degree_symm C u.property).symm.trans hu)
  have qw := (link_degree_eq_filter C w.val ⟨v,w.property.symm⟩).symm.trans
    ((link_degree_symm C w.property).symm.trans hw)
  exact ⟨u.val,w.val,huw,u.property,w.property,hue,hwe,qu,qw,hrest⟩

end DegreeEight

end CorePorts64Source


section Link9ModelSource

/- Rooted nine-vertex models for an independent set of four pivot neighbors. -/

namespace Link9Certificate
open Finset SimpleGraph

abbrev Masks := Fin 16 × Fin 16 × Fin 16 × Fin 16

def maskAt (m : Masks) (i : Fin 4) : Fin 16 :=
  if i = 0 then m.1 else if i = 1 then m.2.1 else if i = 2 then m.2.2.1 else m.2.2.2

def inner (i : Fin 4) : Fin 9 := ⟨i.val+1,by have := i.isLt; omega⟩
def outer (i : Fin 4) : Fin 9 := ⟨i.val+5,by have := i.isLt; omega⟩

def baseEdges : Fin 7 → List (Fin 4 × Fin 4)
  | 0 => []
  | 1 => [(0,3)]
  | 2 => [(0,3),(1,3)]
  | 3 => [(0,3),(1,3),(2,3)]
  | 4 => [(0,2),(1,3)]
  | 5 => [(0,2),(0,3),(1,3)]
  | _ => [(0,2),(0,3),(1,2),(1,3)]

def baseAdj (b : Fin 7) (i j : Fin 4) : Prop :=
  (i,j) ∈ baseEdges b ∨ (j,i) ∈ baseEdges b

def outsideFlag (m : Masks) (i j : Fin 4) : Bool :=
  (maskAt m i).val.testBit j.val

def graphEdges (b : Fin 7) (m : Masks) : List (Fin 9 × Fin 9) :=
  ((List.finRange 4).map fun i => (0,inner i)) ++
  ((baseEdges b).map fun (i,j) => (outer i,outer j)) ++
  ((List.finRange 4).flatMap fun i =>
    ((List.finRange 4).filter (outsideFlag m i)).map fun j => (inner i,outer j))

def modelAdj (b : Fin 7) (m : Masks) (x y : Fin 9) : Prop :=
  (x,y) ∈ graphEdges b m ∨ (y,x) ∈ graphEdges b m

instance (b m x y) : Decidable (modelAdj b m x y) := by unfold modelAdj; infer_instance

theorem graphEdges_ordered (b : Fin 7) (m : Masks) {e : Fin 9 × Fin 9}
    (h : e ∈ graphEdges b m) : e.1 < e.2 := by
  have hbase : ∀ (b : Fin 7) (i j : Fin 4), (i,j) ∈ baseEdges b → i < j := by
    decide +kernel
  simp only [graphEdges, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with (⟨i,_,rfl⟩|⟨⟨i,j⟩,hi,rfl⟩)|⟨i,_,j,_,rfl⟩
  · change 0 < i.val+1
    omega
  · have lt : i.val < j.val := hbase b i j hi
    change i.val+5 < j.val+5
    omega
  · have hi := i.isLt
    change i.val+1 < j.val+5
    omega

def model (b : Fin 7) (m : Masks) : SimpleGraph (Fin 9) where
  Adj := modelAdj b m
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => (Nat.lt_irrefl i.val) (graphEdges_ordered b m (h.elim id id))⟩

instance (b m) : DecidableRel (model b m).Adj := fun _ _ => inferInstanceAs (Decidable (modelAdj b m _ _))

theorem inner_inj : Function.Injective inner := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  change i.val+1 = j.val+1 at e
  omega

theorem outer_inj : Function.Injective outer := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  change i.val+5 = j.val+5 at e
  omega

theorem all_vertices : ∀ i : Fin 9, i=0 ∨ (∃ j, i=inner j) ∨ (∃ j, i=outer j) := by
  decide +kernel

theorem root_inner (b : Fin 7) (m : Masks) (i : Fin 4) : (model b m).Adj 0 (inner i) :=
  Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
    (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)))))

theorem root_not_outer (b : Fin 7) (m : Masks) (i : Fin 4) :
    ¬ (model b m).Adj 0 (outer i) := by
  intro h
  rcases h with h|h
  · simp only [graphEdges,List.mem_append,List.mem_map,List.mem_flatMap] at h
    rcases h with (⟨j,_,e⟩|⟨⟨j,k⟩,_,e⟩)|⟨j,_,k,_,e⟩
    · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.2.val) e
      change j.val+1 = i.val+5 at eq
      have hj := j.isLt
      omega
    · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) e
      change j.val+5=0 at eq
      omega
    · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) e
      change j.val+1=0 at eq
      omega
  · have lt : (outer i).val < 0 := graphEdges_ordered b m h
    omega

theorem inner_not_inner (b : Fin 7) (m : Masks) (i j : Fin 4) :
    ¬ (model b m).Adj (inner i) (inner j) := by
  have no (i j : Fin 4) : (inner i,inner j) ∉ graphEdges b m := by
    intro h
    simp only [graphEdges,List.mem_append,List.mem_map,List.mem_flatMap] at h
    rcases h with (⟨k,_,e⟩|⟨⟨k,l⟩,_,e⟩)|⟨k,_,l,_,e⟩
    · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) e
      change 0=i.val+1 at eq
      omega
    · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) e
      change k.val+5=i.val+1 at eq
      have hi := i.isLt
      omega
    · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.2.val) e
      change l.val+5=j.val+1 at eq
      have hj := j.isLt
      omega
  exact fun h => h.elim (no i j) (no j i)

theorem inner_outer (b : Fin 7) (m : Masks) (i j : Fin 4) :
    (model b m).Adj (inner i) (outer j) ↔ outsideFlag m i j = true := by
  constructor
  · intro hh
    rcases hh with h|h
    · simp only [graphEdges,List.mem_append,List.mem_map,List.mem_flatMap] at h
      rcases h with (⟨k,_,e⟩|⟨⟨k,l⟩,_,e⟩)|⟨k,_,l,hl,e⟩
      · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) e
        change 0=i.val+1 at eq
        omega
      · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) e
        change k.val+5=i.val+1 at eq
        have hi := i.isLt
        omega
      · have ek := inner_inj (congrArg Prod.fst e)
        have el := outer_inj (congrArg Prod.snd e)
        subst k
        subst l
        exact (List.mem_filter.mp hl).2
    · have hlt := graphEdges_ordered b m h
      change (j.val + 5) < (i.val + 1) at hlt
      have hi := i.isLt
      omega
  · intro h
    apply Or.inl
    refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩))
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,h⟩,rfl⟩

theorem outer_outer (b : Fin 7) (m : Masks) (i j : Fin 4) :
    (model b m).Adj (outer i) (outer j) ↔ baseAdj b i j := by
  have one (i j : Fin 4) (h : (outer i,outer j) ∈ graphEdges b m) : (i,j) ∈ baseEdges b := by
    simp only [graphEdges,List.mem_append,List.mem_map,List.mem_flatMap] at h
    rcases h with (⟨k,_,e⟩|⟨⟨k,l⟩,hk,e⟩)|⟨k,_,l,_,e⟩
    · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) e
      change 0=i.val+5 at eq
      omega
    · have ek := outer_inj (congrArg Prod.fst e)
      have el := outer_inj (congrArg Prod.snd e)
      change k=i at ek
      change l=j at el
      subst k
      subst l
      exact hk
    · have eq := congrArg (fun p : Fin 9 × Fin 9 => p.1.val) e
      change k.val+1=i.val+5 at eq
      have hk := k.isLt
      omega
  have back (i j : Fin 4) (h : (i,j) ∈ baseEdges b) : (outer i,outer j) ∈ graphEdges b m :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(i,j),h,rfl⟩))))
  exact ⟨fun h => h.elim (fun h => Or.inl (one i j h)) (fun h => Or.inr (one j i h)),
    fun h => h.elim (fun h => Or.inl (back i j h)) (fun h => Or.inr (back j i h))⟩

end Link9Certificate

end Link9ModelSource


section Link9CountsSource

/- Relate the finite normalized link lists to the actual graph counts. -/

namespace Link9Certificate
open Finset SimpleGraph

theorem graphEdges_nodup (b : Fin 7) (m : Masks) : (graphEdges b m).Nodup := by
  let star := (List.finRange 4).map fun i => ((0 : Fin 9),inner i)
  let base := (baseEdges b).map fun p => (outer p.1,outer p.2)
  let block (i : Fin 4) := ((List.finRange 4).filter (outsideFlag m i)).map fun j => (inner i,outer j)
  have starN : star.Nodup := by
    apply List.Nodup.map _ (List.nodup_finRange _)
    intro i j h
    exact inner_inj (congrArg Prod.snd h)
  have baseN : base.Nodup := by
    have h : ∀ b : Fin 7, (baseEdges b).Nodup := by decide +kernel
    apply List.Nodup.map _ (h b)
    intro i j hij
    exact Prod.ext (outer_inj (congrArg Prod.fst hij)) (outer_inj (congrArg Prod.snd hij))
  have blockN (i : Fin 4) : (block i).Nodup := by
    dsimp [block]
    apply List.Nodup.map _ ((List.nodup_finRange 4).filter _)
    intro j k h
    exact outer_inj (congrArg Prod.snd h)
  have flatN : ((List.finRange 4).flatMap block).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · exact fun i _ => blockN i
    · apply (List.nodup_finRange 4).imp
      intro i j hne
      rw [Function.onFun, List.disjoint_left]
      intro p hp hq
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨k,_,eq⟩ := List.mem_map.mp hq
      exact hne ((inner_inj (congrArg Prod.fst eq)).symm)
  have tagStar (p) (h : p ∈ star) : p.1.val = 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl
  have tagBase (p) (h : p ∈ base) : 5 ≤ p.1.val := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp h
    change 5 ≤ i.val+5
    omega
  have tagBlock (p) (h : p ∈ (List.finRange 4).flatMap block) :
      1 ≤ p.1.val ∧ p.1.val ≤ 4 := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    have h := i.isLt
    change 1 ≤ i.val+1 ∧ i.val+1 ≤ 4
    omega
  change (star ++ base ++ (List.finRange 4).flatMap block).Nodup
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨starN,baseN,?_⟩,flatN,?_⟩
  · intro p hp q hq hpq
    subst q
    have a := tagStar p hp
    have b := tagBase p hq
    omega
  · intro p hp q hq hpq
    subst q
    have h := tagBlock p hq
    rcases List.mem_append.mp hp with hp|hp
    · have e := tagStar p hp
      omega
    · have e := tagBase p hp
      omega

theorem edge_count (b : Fin 7) (m : Masks) :
    (model b m).edgeFinset.card = (graphEdges b m).length := by
  have hcard : (graphEdges b m).toFinset.card = (graphEdges b m).length :=
    List.toFinset_card_of_nodup (graphEdges_nodup b m)
  rw [← hcard]
  symm
  apply card_bij (fun e _ => s(e.1,e.2))
  · intro e he
    exact mem_edgeFinset.mpr (Or.inl (List.mem_toFinset.mp he))
  · intro e he f hf eq
    rcases Sym2.eq_iff.mp eq with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Prod.ext ha hb
    · have hl := graphEdges_ordered b m (List.mem_toFinset.mp he)
      have hr := graphEdges_ordered b m (List.mem_toFinset.mp hf)
      rw [←ha,←hb] at hr
      exact (not_lt_of_ge hl.le hr).elim
  · intro e he
    induction e using Sym2.ind with
    | h i j =>
      have hp := mem_edgeFinset.mp he
      rcases hp with hp|hp
      · exact ⟨(i,j),List.mem_toFinset.mpr hp,rfl⟩
      · exact ⟨(j,i),List.mem_toFinset.mpr hp,Sym2.eq_swap⟩

/-- A direct degree computation used to check candidate masks. -/
def degreeCode (b : Fin 7) (m : Masks) (u : Fin 9) : ℕ :=
  ((graphEdges b m).filter fun e => (e.1 == u) || (e.2 == u)).length

theorem degree_code_eq (b : Fin 7) (m : Masks) (u : Fin 9) :
    degreeCode b m u = (model b m).degree u := by
  let xs := (graphEdges b m).filter fun e => (e.1 == u) || (e.2 == u)
  have nd : xs.Nodup := (graphEdges_nodup b m).filter _
  rw [← (model b m).card_neighborFinset_eq_degree u]
  change xs.length = _
  rw [← List.toFinset_card_of_nodup nd]
  apply card_bij (fun e _ => if e.1 = u then e.2 else e.1)
  · intro e he
    obtain ⟨he,hi⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    apply ((model b m).mem_neighborFinset u _).mpr
    dsimp only [model,modelAdj]
    by_cases hx : e.1 = u
    · rw [if_pos hx, ←hx]
      exact Or.inl (by simpa using he)
    · have hy : e.2 = u := by
        simpa [hx] using hi
      rw [if_neg hx, ←hy]
      exact Or.inr (by simpa using he)
  · intro e he f hf eq
    obtain ⟨he,hi⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    obtain ⟨hf,hj⟩ := List.mem_filter.mp (List.mem_toFinset.mp hf)
    have hl := graphEdges_ordered b m he
    have hr := graphEdges_ordered b m hf
    by_cases h1 : e.1 = u <;> by_cases h2 : f.1 = u
    · exact Prod.ext (h1.trans h2.symm) (by simpa [h1,h2] using eq)
    · have hy : f.2 = u := by simpa [h2] using hj
      have eab : e.2 = f.1 := by simpa [h1,h2] using eq
      rw [h1,eab] at hl
      rw [hy] at hr
      exact (not_lt_of_ge hl.le hr).elim
    · have hx : e.2 = u := by simpa [h1] using hi
      have eab : e.1 = f.2 := by simpa [h1,h2] using eq
      rw [hx,eab] at hl
      rw [h2] at hr
      exact (not_lt_of_ge hl.le hr).elim
    · exact Prod.ext (by simpa [h1,h2] using eq)
        ((by simpa [h1] using hi : e.2 = u).trans (by simpa [h2] using hj : f.2=u).symm)
  · intro v hv
    have h := ((model b m).mem_neighborFinset u v).mp hv
    rcases h with h|h
    · exact ⟨(u,v),List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h,by simp⟩),by simp⟩
    · have hvu : v ≠ u := ((model b m).mem_neighborFinset u v).mp hv |>.ne.symm
      exact ⟨(v,u),List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h,by simp⟩),by simp [hvu]⟩

end Link9Certificate

end Link9CountsSource


section Link9DataSource

/- Generated certificates. Link9Checked verifies every entry in the kernel. -/
namespace Link9Certificate
inductive Witness
  | near : Fin 512 → Witness
  | ordinary : List (Fin 9 × Fin 512) → Witness
  | exception : List (Fin 9) → Witness
def witnessData : Fin 7 → List Witness
  | 0 => [
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30]
  | 1 => [
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30, .near 30, .near 30, .near 30, .near 30,
      .near 30, .near 30]
  | 2 => [
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .ordinary [(0,120),(8,30)],
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .ordinary [(0,120),(8,30)], .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .ordinary [(8,30)], .ordinary [(8,30)], .near 225,
      .ordinary [(8,30)], .ordinary [(8,30)], .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .ordinary [(0,120),(8,30)], .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .ordinary [(8,30)],
      .ordinary [(8,30)], .near 225, .near 225, .near 225, .near 225, .ordinary [(8,30)],
      .ordinary [(8,30)], .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .ordinary [(0,120),(8,30)],
      .near 124, .near 225, .near 225, .near 225, .near 124, .near 124,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 124,
      .near 124, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .ordinary [(8,30)], .ordinary [(8,30)], .near 225,
      .near 225, .near 225, .near 225, .ordinary [(8,30)], .ordinary [(8,30)], .ordinary [(8,30)],
      .near 124, .near 124, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .ordinary [(0,248),(2,122),(8,30)], .ordinary [(2,122),(8,30)], .ordinary [(2,122),(8,30)],
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .ordinary [(0,248),(8,30)], .ordinary [(8,30)], .ordinary [(8,30)],
      .ordinary [(0,248),(8,30)], .ordinary [(8,30)], .near 225, .ordinary [(0,248),(8,30)], .ordinary [(8,30)], .ordinary [(0,248),(8,30)],
      .ordinary [(1,124)], .ordinary [(1,124)]]
  | 3 => [
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .ordinary [(0,248)], .ordinary [(0,248)], .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .ordinary [(0,248)], .near 225,
      .ordinary [(0,248)], .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .near 225, .ordinary [(0,248)], .near 225, .near 225, .ordinary [(0,248)], .near 225,
      .ordinary [(0,248)], .ordinary [(0,248)], .near 225, .near 225, .near 225, .near 225,
      .near 225, .near 225, .near 225, .near 225, .near 225, .near 225,
      .ordinary [(0,248)], .near 225, .near 225, .ordinary [(0,248)], .ordinary [(0,248)], .ordinary [(0,248)],
      .near 252]
  | 4 => [
      .near 113, .near 113, .near 214, .near 214, .ordinary [], .near 113,
      .near 113, .ordinary [(0,120)], .ordinary [(0,210)], .ordinary [(0,120)], .ordinary [(0,210)], .ordinary [(0,210)],
      .ordinary [], .ordinary [(0,120)], .ordinary [], .ordinary [(0,120)], .near 113, .ordinary [(0,120)],
      .ordinary [], .ordinary [(0,120)], .ordinary [], .ordinary [], .ordinary [], .ordinary [(0,120)],
      .ordinary [], .ordinary [(0,120)], .ordinary [(0,210)], .ordinary [(0,210)], .ordinary [], .ordinary [(0,210)],
      .ordinary [(0,210)], .ordinary [], .near 218, .near 218, .ordinary [], .near 218,
      .ordinary [], .ordinary [], .near 113, .near 209, .near 209, .ordinary [],
      .near 113, .ordinary [(0,120)], .ordinary [], .ordinary [(0,120)], .ordinary [], .ordinary [],
      .ordinary [], .ordinary [(0,120)], .ordinary [], .ordinary [(0,120)], .near 209, .near 209,
      .ordinary [(0,216)], .ordinary [(0,216)], .ordinary [], .near 209, .ordinary [(0,216)], .ordinary [(0,216)],
      .ordinary [], .ordinary [], .ordinary [], .ordinary [], .near 113, .ordinary [(0,120)],
      .ordinary [], .ordinary [(0,120)], .ordinary [], .exception [6,2,3,0,1,7,8,4,5], .ordinary [], .ordinary [(0,120)],
      .ordinary [], .ordinary [(0,120)], .near 124, .ordinary [], .near 124, .ordinary [],
      .ordinary [], .ordinary [], .near 124, .ordinary [], .near 124, .ordinary [],
      .ordinary [], .near 124, .ordinary [], .ordinary [], .exception [6,0,2,3,1,4,8,7,5], .ordinary [],
      .ordinary [], .ordinary [], .ordinary [], .ordinary [], .ordinary [], .near 124,
      .ordinary [], .near 124, .exception [6,0,2,3,1,8,4,5,7], .ordinary [], .near 124, .near 209,
      .near 209, .ordinary [(0,216)], .ordinary [(0,216)], .ordinary [], .near 209, .ordinary [(0,216)],
      .ordinary [(0,216)], .ordinary [], .near 220, .near 220, .ordinary [], .near 220,
      .ordinary [], .exception [6,1,0,2,3,4,5,7,8]]
  | 5 => [
      .near 97, .near 97, .near 97, .near 113, .near 97, .near 97,
      .near 113, .near 225, .near 225, .ordinary [], .ordinary [], .near 97,
      .near 97, .near 113, .near 97, .near 97, .near 113, .near 225,
      .near 225, .ordinary [(0,120)], .ordinary [(0,120)], .near 225, .ordinary [], .ordinary [],
      .ordinary [(0,120)], .ordinary [(0,120)], .near 97, .near 97, .near 113, .near 225,
      .near 225, .ordinary [(0,120)], .ordinary [(0,120)], .near 225, .ordinary [], .ordinary [],
      .ordinary [(0,120)], .ordinary [(0,120)], .near 225, .near 225, .ordinary [], .ordinary [],
      .near 225, .ordinary [], .ordinary [], .ordinary [], .ordinary [], .exception [7,4,1,2,3,0,5,6,8],
      .near 62, .near 62, .near 62, .near 97, .near 97, .near 113,
      .near 62, .near 62, .near 62, .near 62, .near 62, .near 62,
      .near 62, .near 62, .near 62, .near 97, .near 97, .near 113,
      .near 225, .near 225, .ordinary [(0,120)], .ordinary [(0,120)], .near 225, .ordinary [],
      .ordinary [], .ordinary [(0,120)], .ordinary [(0,120)], .near 62, .near 62, .near 62,
      .near 62, .near 62, .near 62, .near 62, .near 62, .near 62,
      .near 62, .near 62, .near 62, .near 62, .near 62, .near 62,
      .near 62, .near 62, .near 62, .near 62, .near 97, .near 225,
      .near 225, .ordinary [(0,120)], .ordinary [(0,120)], .exception [7,2,3,1,4,8,6,5,0], .ordinary [(0,120)], .near 124,
      .near 225, .near 124, .near 124, .near 225, .ordinary [], .ordinary [],
      .near 124, .near 124, .near 124, .ordinary [], .ordinary [], .ordinary [],
      .near 124, .near 124, .near 62, .near 62, .near 62, .near 62,
      .near 62, .near 62, .near 62, .near 62, .near 62, .near 62,
      .near 62, .near 62, .near 62, .near 62, .near 62, .near 62]
  | _ => [
      .near 97, .near 97, .near 97, .near 97, .near 97, .near 113,
      .near 97, .near 97, .near 97, .near 97, .near 113, .near 97,
      .near 97, .near 97, .near 113, .ordinary [(0,120),(5,94),(7,97)], .ordinary [(0,120),(5,94)], .ordinary [(0,120),(5,94)],
      .ordinary [(0,120),(5,94),(8,97)], .ordinary [(0,120),(5,94)], .ordinary [(0,120),(5,94)], .near 97, .near 97, .near 97,
      .near 97, .near 113, .near 97, .near 97, .near 97, .near 113,
      .ordinary [(0,120),(7,97)], .ordinary [(0,120)], .ordinary [(0,120)], .ordinary [(0,120),(8,97)], .ordinary [(0,120)], .ordinary [(0,120)],
      .near 97, .near 97, .ordinary [(0,120),(7,97)], .ordinary [(0,120)], .ordinary [(0,120)], .ordinary [(0,120),(8,97)],
      .ordinary [(0,120)], .near 124, .near 124, .near 124, .near 124, .near 124,
      .near 124, .near 124, .near 124, .near 124, .near 97, .near 97,
      .near 97, .near 97, .near 113, .near 97, .near 97, .near 97,
      .near 113, .ordinary [(0,120),(6,62),(7,97)], .ordinary [(0,120),(6,62)], .ordinary [(0,120),(6,62)], .ordinary [(0,120),(6,62),(8,97)], .ordinary [(0,120),(6,62)],
      .ordinary [(0,120),(6,62)], .near 97, .near 97, .ordinary [(0,120),(7,97)], .ordinary [(0,120)], .ordinary [(0,120)],
      .ordinary [(0,120),(8,97)], .ordinary [(0,120)], .near 124, .near 124, .near 124, .near 124,
      .near 124, .near 124, .near 124, .near 124, .near 124, .ordinary [(0,120),(7,97)],
      .ordinary [(0,120)], .ordinary [(0,120),(8,97)], .near 124, .near 124, .near 124, .near 124,
      .near 124, .near 124, .near 124, .near 126, .near 126, .near 126,
      .near 126, .near 126, .near 126, .near 126, .near 126, .near 126,
      .near 126, .near 126, .near 126]
end Link9Certificate

end Link9DataSource


section Link9CheckedSource

/- Kernel checker for the normalized nine-vertex link certificate. -/

namespace Link9Certificate
open Finset SimpleGraph

abbrev EdgeList := List (Fin 9 × Fin 9)

def permitted (b : Fin 7) (m : Fin 16) : Bool :=
  (m != 0) && (baseEdges b).all fun (i,j) =>
    !(m.val.testBit i.val && m.val.testBit j.val)

def sortedMasks (m : Masks) : Prop :=
  m.1.val ≤ m.2.1.val ∧ m.2.1.val ≤ m.2.2.1.val ∧ m.2.2.1.val ≤ m.2.2.2.val

def hasMinimumDegree (b : Fin 7) (m : Masks) : Bool :=
  (List.finRange 9).all fun p => decide (2 ≤ degreeCode b m p)

def candidates (b : Fin 7) : List Masks := do
  let masks := (List.finRange 16).filter (permitted b)
  let x ← masks
  let y ← masks.filter fun y => decide (x.val ≤ y.val)
  let z ← masks.filter fun z => decide (y.val ≤ z.val)
  let w ← masks.filter fun w => decide (z.val ≤ w.val)
  let m := (x,y,z,w)
  if (graphEdges b m).length ≤ 14 ∧ hasMinimumDegree b m = true then [m] else []

def sameBit (c : Fin 512) (e : Fin 9 × Fin 9) : Bool :=
  c.val.testBit e.1.val == c.val.testBit e.2.val

def nearCheck (es : EdgeList) (c : Fin 512) : Bool :=
  decide ((es.filter (sameBit c)).length ≤ 1)

def deletedBip (es : EdgeList) (v : Fin 9) (c : Fin 512) : Bool :=
  es.all fun e => (e.1 == v) || (e.2 == v) || !(sameBit c e)

def fourPorts (b : Fin 7) (m : Masks) : List (Fin 9) :=
  (List.finRange 9).filter fun q => degreeCode b m q == 4

def ordinaryCheck (b : Fin 7) (m : Masks) (proofs : List (Fin 9 × Fin 512)) : Bool :=
  decide ((fourPorts b m).length ≤ proofs.length + 2) &&
  decide ((proofs.map Prod.fst).Nodup) &&
  proofs.all (fun (v,c) => (degreeCode b m v == 4) && deletedBip (graphEdges b m) v c)

def specialEdges : EdgeList :=
  [(0,4),(0,6),(0,8),(1,5),(1,6),(1,7),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(4,7),(5,8)]

def hasEdge (es : EdgeList) (u v : Fin 9) : Bool :=
  es.contains (u,v) || es.contains (v,u)

def permutationAt (p : List (Fin 9)) (i : Fin 9) : Fin 9 := p[i.val]?.getD 0

def exceptionCheck (es : EdgeList) (p : List (Fin 9)) : Bool :=
  (List.finRange 9).all fun i => (List.finRange 9).all fun j =>
    ((permutationAt p i != permutationAt p j) || (i == j)) &&
    (hasEdge es i j == hasEdge specialEdges (permutationAt p i) (permutationAt p j))

def pass (b : Fin 7) (m : Masks) : Witness → Bool
  | .near c => nearCheck (graphEdges b m) c
  | .ordinary proofs => ordinaryCheck b m proofs
  | .exception p => exceptionCheck (graphEdges b m) p

def certificateCheck (b : Fin 7) : Bool :=
  ((candidates b).length == (witnessData b).length) &&
  ((candidates b).zip (witnessData b)).all fun (m,w) => pass b m w

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked (b : Fin 7) : certificateCheck b = true := by
  fin_cases b <;> rfl

end Link9Certificate

end Link9CheckedSource


section Link9EligibleSource

namespace Link9Certificate
open Finset SimpleGraph

theorem permitted_mask (b : Fin 7) (m : Masks)
    (ht : (model b m).CliqueFree 3)
    (hm : ∀ v, 2 ≤ (model b m).degree v) (i : Fin 4) :
    permitted b (maskAt m i) = true := by
  rw [permitted, Bool.and_eq_true]
  constructor
  · apply bne_iff_ne.mpr
    intro hz
    have hs : (model b m).neighborFinset (inner i) ⊆ {0} := by
      intro a ha
      have ha := (mem_neighborFinset _ _ _).mp ha
      rcases all_vertices a with rfl|⟨j,rfl⟩|⟨j,rfl⟩
      · simp
      · exact False.elim (inner_not_inner b m i j ha)
      · have hf := (inner_outer b m i j).mp ha
        simp [outsideFlag, hz] at hf
    have he := Finset.card_le_card hs
    rw [card_neighborFinset_eq_degree, Finset.card_singleton] at he
    have hi := hm (inner i)
    omega
  · apply List.all_eq_true.mpr
    rintro ⟨j,k⟩ hjk
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_contra! h
    obtain ⟨hj,hk⟩ := h
    have e₁ := (inner_outer b m i j).mpr (by simpa [outsideFlag] using hj)
    have e₂ := (inner_outer b m i k).mpr (by simpa [outsideFlag] using hk)
    have e₃ := (outer_outer b m j k).mpr (Or.inl hjk)
    exact ht _ (is3Clique_triple_iff.mpr ⟨e₁,e₂,e₃⟩)

theorem eligible (b : Fin 7) (m : Masks)
    (hs : sortedMasks m) (ht : (model b m).CliqueFree 3)
    (hm : ∀ v, 2 ≤ (model b m).degree v) (he : (model b m).edgeFinset.card ≤ 14) :
    m ∈ candidates b := by
  rcases m with ⟨x,y,z,w⟩
  rcases hs with ⟨hxy,hyz,hzw⟩
  have hmin : hasMinimumDegree b (x,y,z,w) = true := by
    apply List.all_eq_true.mpr
    intro p _
    simpa only [decide_eq_true_eq, degree_code_eq] using hm p
  have hlen := (edge_count b (x,y,z,w)).symm.le.trans he
  have per := permitted_mask b (x,y,z,w) ht hm
  let masks := (List.finRange 16).filter (permitted b)
  have px : x ∈ masks := List.mem_filter.mpr ⟨List.mem_finRange _, per 0⟩
  have py : y ∈ masks := List.mem_filter.mpr ⟨List.mem_finRange _, per 1⟩
  have pz : z ∈ masks := List.mem_filter.mpr ⟨List.mem_finRange _, per 2⟩
  have pw : w ∈ masks := List.mem_filter.mpr ⟨List.mem_finRange _, per 3⟩
  unfold candidates
  exact List.mem_flatMap.mpr ⟨x,px,List.mem_flatMap.mpr
    ⟨y,List.mem_filter.mpr ⟨py,decide_eq_true hxy⟩,List.mem_flatMap.mpr
    ⟨z,List.mem_filter.mpr ⟨pz,decide_eq_true hyz⟩,List.mem_flatMap.mpr
    ⟨w,List.mem_filter.mpr ⟨pw,decide_eq_true hzw⟩,by simp [hlen,hmin]⟩⟩⟩⟩

private theorem zip_covers {A B : Type} {xs : List A} {ys : List B} {x : A}
    (hlen : xs.length = ys.length) (hx : x ∈ xs) :
    ∃ y, (x,y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,by simp⟩
      · obtain ⟨y,hy⟩ := ih hlen hx
        exact ⟨y, List.mem_cons_of_mem _ hy⟩

theorem exists_checked_witness (b : Fin 7) (m : Masks) (h : m ∈ candidates b) :
    ∃ w, pass b m w = true := by
  have hc := checked b
  unfold certificateCheck at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hl,ha⟩ := hc
  obtain ⟨w,hw⟩ := zip_covers (beq_iff_eq.mp hl) h
  exact ⟨w, List.all_eq_true.mp ha _ hw⟩

end Link9Certificate

end Link9EligibleSource


section RightOKSource

/- The right-hand local property sufficient to join a balanced four-port fan. -/
open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

noncomputable def RightOK {V : Type} [Fintype V] (L : SimpleGraph V) (v : V) : Prop := by
  classical
  exact
    (∃ p : V → Bool, ∀ x y, x ≠ v → y ≠ v → L.Adj x y → p x ≠ p y) ∨
    (∀ c : V → V → Bool, (∀ x y, c x y = c y x) →
      ∃ p : V → Bool,
        (∀ x y, x ≠ v → y ≠ v → L.Adj x y → ¬ (p x = c x y ∧ p y = c x y)) ∧
        ((L.neighborFinset v).filter (fun x => p x = true)).card ≠ 2)

theorem four_balanced_of_true_card : ∀ p : Fin 4 → Bool,
    ((univ : Finset (Fin 4)).filter (fun i => p i = true)).card = 2 → Pair4Cert.Balanced p := by
  unfold Pair4Cert.Balanced
  decide +kernel

theorem unbalanced_choice : ∀ p q : Fin 4 → Bool,
    Pair4Cert.Balanced p → ((univ : Finset (Fin 4)).filter (fun i => q i = true)).card ≠ 2 →
    ∃ flip common : Bool, ∀ i, ¬ ((flip ^^ p i) = common ∧ q i = common) := by
  unfold Pair4Cert.Balanced
  decide +kernel

theorem left_proper_against_unbalanced {V W : Type}
    (L : SimpleGraph V) (p : V → Bool) (q : W → Bool)
    (f : Fin 4 ↪ V) (g : Fin 4 ↪ W)
    (proper : ∀ x y, L.Adj x y → p x ≠ p y)
    (balance : Pair4Cert.Balanced (p ∘ f))
    (unbalanced : ((univ : Finset (Fin 4)).filter (fun i => q (g i) = true)).card ≠ 2) :
    ∃ d : V → Bool, ∃ common : Bool,
      (∀ x y, L.Adj x y → d x ≠ d y) ∧
      (∀ i, ¬ (d (f i) = common ∧ q (g i) = common)) := by
  obtain ⟨flip,common,h⟩ := unbalanced_choice (p ∘ f) (q ∘ g) balance unbalanced
  refine ⟨fun x => flip ^^ p x,common,?_,h⟩
  intro x y hxy he
  apply proper x y hxy
  cases flip <;> simpa using he

end DegreeEight

end RightOKSource


section Link9WitnessSource

namespace Link9Certificate
open Finset SimpleGraph
open scoped Classical

theorem near_sound (b : Fin 7) (m : Masks) (c : Fin 512)
    (h : nearCheck (graphEdges b m) c = true) :
    DegreeEight.NearBipartite (model b m) := by
  let side (x : Fin 9) := c.val.testBit x.val
  let es := (graphEdges b m).filter (sameBit c)
  have hlen : es.length ≤ 1 := of_decide_eq_true h
  have hmem (x y : Fin 9) (ha : (x,y) ∈ graphEdges b m) (hs : side x = side y) :
      (x,y) ∈ es := List.mem_filter.mpr ⟨ha, beq_iff_eq.mpr hs⟩
  cases hf : es with
  | nil =>
    refine ⟨side,0,0,?_⟩
    intro x y ha hs
    change (x,y) ∈ graphEdges b m ∨ (y,x) ∈ graphEdges b m at ha
    rcases ha with ha|ha
    · simpa [hf] using hmem x y ha hs
    · simpa [hf] using hmem y x ha hs.symm
  | cons e rest =>
    have hl : (e :: rest).length ≤ 1 := hf ▸ hlen
    simp only [List.length_cons] at hl
    have hn : rest.length = 0 := by omega
    have hr := List.length_eq_zero_iff.mp hn
    have hsingle : es = [e] := by simpa only [hr] using hf
    refine ⟨side,e.1,e.2,?_⟩
    intro x y ha hs
    change (x,y) ∈ graphEdges b m ∨ (y,x) ∈ graphEdges b m at ha
    rcases ha with ha|ha
    · have h := List.mem_singleton.mp (hsingle ▸ hmem x y ha hs)
      exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · have h := List.mem_singleton.mp (hsingle ▸ hmem y x ha hs.symm)
      exact Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩

theorem deletedBip_sound (b : Fin 7) (m : Masks) (v : Fin 9) (c : Fin 512)
    (h : deletedBip (graphEdges b m) v c = true) :
    DegreeEight.RightOK (model b m) v := by
  left
  let side (x : Fin 9) := c.val.testBit x.val
  refine ⟨side,?_⟩
  have hmem (x y : Fin 9) (hx : x ≠ v) (hy : y ≠ v)
      (ha : (x,y) ∈ graphEdges b m) : side x ≠ side y := by
    have hc := List.all_eq_true.mp h (x,y) ha
    intro hs
    have hsame : sameBit c (x,y) = true := beq_iff_eq.mpr hs
    simp [hx,hy,hsame] at hc
  intro x y hx hy ha
  change (x,y) ∈ graphEdges b m ∨ (y,x) ∈ graphEdges b m at ha
  exact ha.elim (hmem x y hx hy) (fun h => Ne.symm (hmem y x hy hx h))

theorem ordinary_sound (b : Fin 7) (m : Masks) (ws : List (Fin 9 × Fin 512))
    (h : ordinaryCheck b m ws = true) :
    ((univ : Finset (Fin 9)).filter fun q =>
      (model b m).degree q = 4 ∧ ¬ DegreeEight.RightOK (model b m) q).card ≤ 2 := by
  unfold ordinaryCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hnodup⟩, hall⟩ := h
  let allQ := (fourPorts b m).toFinset
  let good := (ws.map Prod.fst).toFinset
  have hallQ (q : Fin 9) : q ∈ allQ ↔ (model b m).degree q = 4 := by
    simp [allQ,fourPorts,degree_code_eq]
  have hgood (q : Fin 9) (hq : q ∈ good) :
      q ∈ allQ ∧ DegreeEight.RightOK (model b m) q := by
    simp only [good,List.mem_toFinset,List.mem_map] at hq
    obtain ⟨⟨p,c⟩,hw,he⟩ := hq
    change p=q at he
    subst p
    have hh := List.all_eq_true.mp hall _ hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact ⟨(hallQ q).mpr (by simpa [degree_code_eq] using hh.1),
      deletedBip_sound b m q c hh.2⟩
  have hd : (fourPorts b m).Nodup := (List.nodup_finRange 9).filter _
  have hc1 : allQ.card = (fourPorts b m).length := List.toFinset_card_of_nodup hd
  have hc2 : good.card = ws.length := (List.toFinset_card_of_nodup hnodup).trans (List.length_map _)
  have hsub : good ⊆ allQ := fun q hq => (hgood q hq).1
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  apply le_trans (Finset.card_le_card (t := allQ \ good) ?_)
  · omega
  intro q hq
  obtain ⟨hd,hbad⟩ := (Finset.mem_filter.mp hq).2
  exact Finset.mem_sdiff.mpr ⟨(hallQ q).mpr hd, fun hp => hbad (hgood q hp).2⟩

end Link9Certificate

end Link9WitnessSource


section Link9NormalizeSource

/- Normalize a triangle-free nine-vertex link at a prescribed degree-four vertex. -/

namespace Link9Certificate

open SimpleGraph Finset
open scoped Classical

private theorem sorted_permutation (score : Fin 4 → ℕ) :
    ∃ p : Equiv.Perm (Fin 4), Monotone (score ∘ p) := by
  let comp (i j : Fin 4) : Bool := decide (score i ≤ score j)
  let ordered := (List.finRange 4).mergeSort comp
  have hp : List.Perm ordered (List.finRange 4) := List.mergeSort_perm _ _
  have hn : ordered.Nodup := hp.nodup_iff.mpr (List.nodup_finRange 4)
  have hlen : ordered.length = 4 := hp.length_eq.trans (by simp)
  let f (i : Fin 4) : Fin 4 := ordered.get (Fin.cast hlen.symm i)
  have hf : Function.Injective f := hn.injective_get.comp (Fin.cast_injective _)
  let p := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  have htrans (i j k : Fin 4) (hij : comp i j) (hjk : comp j k) : comp i k := by
    exact decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))
  have htotal (i j : Fin 4) : comp i j || comp j i := by
    simpa [comp] using le_total (score i) (score j)
  have hsort : ordered.Pairwise (fun i j => comp i j) :=
    List.pairwise_mergeSort htrans htotal _
  refine ⟨p, fun i j hij => ?_⟩
  rcases lt_or_eq_of_le hij with hij | rfl
  · exact of_decide_eq_true (List.pairwise_iff_get.mp hsort _ _ hij)
  · exact le_rfl

private def encodeFour (f : Fin 4 → Bool) : Fin 16 :=
  Fin.ofNat 16 ((f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat)

private theorem encodeFour_bit : ∀ (f : Fin 4 → Bool) (i : Fin 4),
    (encodeFour f).val.testBit i.val = f i := by decide +kernel

private def edgeAt (i : Fin 6) : Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] i

private def encodeSix (f : Fin 6 → Bool) : Fin 64 :=
  Fin.ofNat 64 ((List.finRange 6).foldl (fun n i => n + if f i then 2 ^ i.val else 0) 0)

private theorem encodeSix_bit : ∀ (f : Fin 6 → Bool) (i : Fin 6),
    (encodeSix f).val.testBit i.val = f i := by decide +kernel

private theorem edgeAt_cover : ∀ i j : Fin 4, i ≠ j →
    ∃ k : Fin 6, edgeAt k = (i,j) ∨ edgeAt k = (j,i) := by decide +kernel

private def bitAdj (m : Fin 64) (i j : Fin 4) : Bool :=
  (List.finRange 6).any fun k => ((edgeAt k == (i,j)) || (edgeAt k == (j,i))) &&
    m.val.testBit k.val

private instance (b : Fin 7) (i j : Fin 4) : Decidable (baseAdj b i j) := by
  unfold baseAdj
  infer_instance

private def baseWitness : ℕ → Option (Fin 7 × (Fin 4 → Fin 4))
  | 0 => some (0, ![0,1,2,3])
  | 1 => some (1, ![0,2,3,1])
  | 2 => some (1, ![0,1,3,2])
  | 3 => some (2, ![1,2,3,0])
  | 4 => some (1, ![0,1,2,3])
  | 5 => some (2, ![1,3,2,0])
  | 6 => some (2, ![2,3,1,0])
  | 7 => some (3, ![1,2,3,0])
  | 8 => some (1, ![1,0,3,2])
  | 9 => some (2, ![0,2,3,1])
  | 10 => some (2, ![0,1,3,2])
  | 12 => some (4, ![0,1,3,2])
  | 13 => some (5, ![0,2,3,1])
  | 14 => some (5, ![0,1,3,2])
  | 16 => some (1, ![1,0,2,3])
  | 17 => some (2, ![0,3,2,1])
  | 18 => some (4, ![0,1,2,3])
  | 19 => some (5, ![0,3,2,1])
  | 20 => some (2, ![0,1,2,3])
  | 22 => some (5, ![0,1,2,3])
  | 24 => some (2, ![2,3,0,1])
  | 25 => some (3, ![0,2,3,1])
  | 26 => some (5, ![1,0,3,2])
  | 28 => some (5, ![1,0,2,3])
  | 30 => some (6, ![0,1,2,3])
  | 32 => some (1, ![2,0,1,3])
  | 33 => some (4, ![0,2,1,3])
  | 34 => some (2, ![0,3,1,2])
  | 35 => some (5, ![0,3,1,2])
  | 36 => some (2, ![0,2,1,3])
  | 37 => some (5, ![0,2,1,3])
  | 40 => some (2, ![1,3,0,2])
  | 41 => some (5, ![1,3,0,2])
  | 42 => some (3, ![0,1,3,2])
  | 44 => some (5, ![2,0,1,3])
  | 45 => some (6, ![0,2,1,3])
  | 48 => some (2, ![1,2,0,3])
  | 49 => some (5, ![1,2,0,3])
  | 50 => some (5, ![2,1,0,3])
  | 51 => some (6, ![0,3,1,2])
  | 52 => some (3, ![0,1,2,3])
  | _ => none

private def validBaseWitness (m : Fin 64) : Prop :=
  match baseWitness m.val with
  | none => False
  | some (b,p) =>
    (∀ i j : Fin 4, p i = p j → i = j) ∧
    ∀ i j : Fin 4, bitAdj m (p i) (p j) = true ↔ baseAdj b i j

private instance (m : Fin 64) : Decidable (validBaseWitness m) := by
  unfold validBaseWitness
  split <;> infer_instance

private theorem baseWitness_checked :
    ∀ m : Fin 64, (∀ i j k : Fin 4,
      ¬ (bitAdj m i j = true ∧ bitAdj m i k = true ∧ bitAdj m j k = true)) →
      validBaseWitness m := by decide +kernel

private theorem triangle_exclusion {V : Type} {L : SimpleGraph V}
    (hL : L.CliqueFree 3) {a b c : V}
    (hab : L.Adj a b) (hac : L.Adj a c) (hbc : L.Adj b c) : False :=
  hL {a,b,c} (is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)

private theorem base_classification {V : Type} [Fintype V] (hV : Fintype.card V = 4)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) :
    ∃ (b : Fin 7) (p : Fin 4 ≃ V), ∀ i j, L.Adj (p i) (p j) ↔ baseAdj b i j := by
  let e := (Fintype.equivFinOfCardEq hV).symm
  let bits (k : Fin 6) : Bool := decide (L.Adj (e (edgeAt k).1) (e (edgeAt k).2))
  let m := encodeSix bits
  have adj' (i j : Fin 4) : bitAdj m i j = true ↔ L.Adj (e i) (e j) := by
    simp only [bitAdj, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, m, encodeSix_bit, bits, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk | hk, hadj⟩
      · simpa only [hk] using hadj
      · exact (show L.Adj (e j) (e i) by simpa only [hk] using hadj).symm
    · intro h
      obtain ⟨k,hk | hk⟩ := edgeAt_cover i j (fun hi => h.ne (congrArg e hi))
      · exact ⟨k,Or.inl hk,by simpa only [hk] using h⟩
      · exact ⟨k,Or.inr hk,by simpa only [hk] using h.symm⟩
  have cert := baseWitness_checked m fun i j k h =>
    triangle_exclusion hL ((adj' i j).mp h.1) ((adj' i k).mp h.2.1) ((adj' j k).mp h.2.2)
  unfold validBaseWitness at cert
  split at cert
  · exact cert.elim
  · rename_i b p hcode
    have ⟨hinj, hadj⟩ := cert
    let p' := Equiv.ofBijective p ⟨hinj, Finite.surjective_of_injective hinj⟩
    exact ⟨b,p'.trans e,fun i j => (adj' (p i) (p j)).symm.trans (hadj i j)⟩

private def chartLabel {V : Type} (v : V) (near far : Fin 4 → V) (i : Fin 9) : V :=
  if i = 0 then v
  else if h : i.val < 5 then near ⟨i.val - 1, by omega⟩
  else far ⟨i.val - 5, by have := i.isLt; omega⟩

@[simp] private theorem chartLabel_root {V : Type} (v : V) (a b : Fin 4 → V) :
    chartLabel v a b 0 = v := by simp [chartLabel]

@[simp] private theorem chartLabel_inner {V : Type} (v : V) (a b : Fin 4 → V) (i : Fin 4) :
    chartLabel v a b (inner i) = a i := by
  have hn : inner i ≠ 0 := fun h => by
    have he := congrArg Fin.val h
    change i.val + 1 = 0 at he
    omega
  have hlt : (inner i).val < 5 := by
    change i.val + 1 < 5
    have := i.isLt
    omega
  rw [chartLabel, if_neg hn, dif_pos hlt]
  congr 1

@[simp] private theorem chartLabel_outer {V : Type} (v : V) (a b : Fin 4 → V) (i : Fin 4) :
    chartLabel v a b (outer i) = b i := by
  have hn : outer i ≠ 0 := fun h => by
    have he := congrArg Fin.val h
    change i.val + 5 = 0 at he
    omega
  have hlt : ¬ (outer i).val < 5 := by
    change ¬ (i.val + 5 < 5)
    omega
  rw [chartLabel, if_neg hn, dif_neg hlt]
  congr 1

theorem normalize_link9_at {V : Type} [Fintype V] (hV : Fintype.card V = 9)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v : V) (hv : L.degree v = 4) :
    ∃ (b : Fin 7) (m : Masks),
      (m.1.val ≤ m.2.1.val ∧ m.2.1.val ≤ m.2.2.1.val ∧ m.2.2.1.val ≤ m.2.2.2.val) ∧
      ∃ e : L ≃g model b m, e v = 0 := by
  let B := (insert v (L.neighborFinset v))ᶜ
  have farSpec (w : V) : w ∈ B ↔ w ≠ v ∧ ¬ L.Adj v w := by
    simp [B, L.mem_neighborFinset]
  have hB : B.card = 4 := by
    rw [card_compl, card_insert_of_notMem (L.notMem_neighborFinset_self v),
      L.card_neighborFinset_eq_degree, hV, hv]
  have hTFB : (L.induce (B : Set V)).CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp ht
    exact triangle_exclusion hL hab hac hbc
  obtain ⟨t,b,hb⟩ := base_classification ((Fintype.card_coe B).trans hB) (L.induce (B : Set V)) hTFB
  let a₀ := (Fintype.equivFinOfCardEq ((L.card_neighborSet_eq_degree v).trans hv)).symm
  let w (i : Fin 4) : Fin 16 := encodeFour (fun j => decide (L.Adj (a₀ i).val (b j).val))
  obtain ⟨σ,hσ⟩ := sorted_permutation (fun i => (w i).val)
  let a := σ.trans a₀
  let m : Masks := (w (σ 0), w (σ 1), w (σ 2), w (σ 3))
  have order : m.1.val ≤ m.2.1.val ∧ m.2.1.val ≤ m.2.2.1.val ∧ m.2.2.1.val ≤ m.2.2.2.val :=
    ⟨hσ (by decide : (0 : Fin 4) ≤ 1), hσ (by decide : (1 : Fin 4) ≤ 2),
      hσ (by decide : (2 : Fin 4) ≤ 3)⟩
  have mask (i : Fin 4) : maskAt m i = w (σ i) := by
    fin_cases i <;> rfl
  have mixed (i j : Fin 4) : (model t m).Adj (inner i) (outer j) ↔
      L.Adj (a i).val (b j).val := by
    simp only [inner_outer, outsideFlag, mask, w, encodeFour_bit, decide_eq_true_eq,
      a, Equiv.trans_apply]
  have vA (i : Fin 4) : L.Adj v (a i).val := (a i).property
  have notB (j : Fin 4) : (b j).val ≠ v ∧ ¬ L.Adj v (b j).val := (farSpec _).mp (b j).property
  have ab_ne (i j : Fin 4) : (a i).val ≠ (b j).val := fun h => (notB j).2 (h ▸ vA i)
  let f := chartLabel v (fun i => (a i).val) (fun j => (b j).val)
  have hf : Function.Injective f := by
    intro x y h
    rcases all_vertices x with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases all_vertices y with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    all_goals simp only [f, chartLabel_root, chartLabel_inner, chartLabel_outer] at h
    · rfl
    · exact ((vA j).ne h).elim
    · exact ((notB j).1 h.symm).elim
    · exact ((vA i).ne h.symm).elim
    · exact congrArg inner (a.injective (Subtype.ext h))
    · exact (ab_ne i j h).elim
    · exact ((notB i).1 h).elim
    · exact (ab_ne j i h.symm).elim
    · exact congrArg outer (b.injective (Subtype.ext h))
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [hV]⟩).2
  let e := Equiv.ofBijective f ⟨hf,hsurj⟩
  let iso : model t m ≃g L :=
    {toEquiv := e, map_rel_iff' := by
      intro x y
      change L.Adj (f x) (f y) ↔ (model t m).Adj x y
      rcases all_vertices x with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
        rcases all_vertices y with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
      all_goals simp only [f, chartLabel_root, chartLabel_inner, chartLabel_outer]
      · exact ⟨fun h => (L.irrefl h).elim, fun h => ((model t m).irrefl h).elim⟩
      · exact ⟨fun _ => root_inner t m j, fun _ => vA j⟩
      · exact ⟨fun h => ((notB j).2 h).elim, fun h => (root_not_outer t m j h).elim⟩
      · exact ⟨fun _ => (root_inner t m i).symm, fun _ => (vA i).symm⟩
      · exact ⟨fun h => (triangle_exclusion hL (vA i) (vA j) h).elim,
          fun h => (inner_not_inner t m i j h).elim⟩
      · exact (mixed i j).symm
      · exact ⟨fun h => ((notB i).2 h.symm).elim, fun h => (root_not_outer t m i h.symm).elim⟩
      · exact ⟨fun h => ((mixed j i).mpr h.symm).symm, fun h => ((mixed j i).mp h.symm).symm⟩
      · exact (hb i j).trans (outer_outer t m i j).symm}
  refine ⟨t,m,order,iso.symm,?_⟩
  change e.symm v = 0
  apply e.symm_apply_eq.mpr
  change v = f 0
  simp [f]

theorem normalize_link9 {V : Type} [Fintype V] (hV : Fintype.card V = 9)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) (v : V) (hv : L.degree v = 4) :
    ∃ (b : Fin 7) (m : Masks),
      (m.1.val ≤ m.2.1.val ∧ m.2.1.val ≤ m.2.2.1.val ∧ m.2.2.1.val ≤ m.2.2.2.val) ∧
      Nonempty (L ≃g model b m) := by
  obtain ⟨b,m,hs,e,_⟩ := normalize_link9_at hV L hL v hv
  exact ⟨b,m,hs,⟨e⟩⟩


end Link9Certificate

end Link9NormalizeSource


section Link9TransportSource

/- Isomorphism transport for the local four-port extension properties. -/

open Finset SimpleGraph
open scoped Classical

namespace DegreeEight

theorem neighbor_filter_card_iso {V W : Type} [Fintype V] [Fintype W]
    {L : SimpleGraph V} {K : SimpleGraph W} (f : L ≃g K) (v : V) (p : V → Prop) [DecidablePred p] :
    ((L.neighborFinset v).filter p).card =
      ((K.neighborFinset (f v)).filter (fun y => p (f.symm y))).card := by
  classical
  apply card_bij (fun x _ => f x)
  · intro x hx
    simp only [mem_filter, mem_neighborFinset] at hx ⊢
    exact ⟨f.map_adj_iff.mpr hx.1, by simpa using hx.2⟩
  · intro x _ y _ h
    exact f.injective h
  · intro y hy
    simp only [mem_filter, mem_neighborFinset] at hy
    refine ⟨f.symm y, ?_, by simp⟩
    simp only [mem_filter, mem_neighborFinset]
    exact ⟨by simpa using f.symm.map_adj_iff.mpr hy.1, hy.2⟩

theorem rightOK_iso {V W : Type} [Fintype V] [Fintype W]
    {L : SimpleGraph V} {K : SimpleGraph W} (f : L ≃g K) (v : V)
    (h : RightOK L v) : RightOK K (f v) := by
  classical
  rcases h with ⟨p,hp⟩ | h
  · left
    refine ⟨fun y => p (f.symm y), ?_⟩
    intro x y hx hy hxy
    apply hp (f.symm x) (f.symm y)
    · exact fun e => hx (by simpa using congrArg f e)
    · exact fun e => hy (by simpa using congrArg f e)
    · exact f.symm.map_adj_iff.mpr hxy
  · right
    intro c hc
    obtain ⟨p,hp,hn⟩ := h (fun x y => c (f x) (f y)) (fun x y => hc (f x) (f y))
    refine ⟨fun y => p (f.symm y), ?_, ?_⟩
    · intro x y hx hy hxy hh
      apply hp (f.symm x) (f.symm y)
      · exact fun e => hx (by simpa using congrArg f e)
      · exact fun e => hy (by simpa using congrArg f e)
      · exact f.symm.map_adj_iff.mpr hxy
      · simpa using hh
    · intro he
      apply hn
      calc
        _ = ((K.neighborFinset (f v)).filter (fun y => p (f.symm y) = true)).card :=
          by simpa using neighbor_filter_card_iso f v (fun x => p x = true)
        _ = 2 := by simpa using he

theorem rightOK_iso_iff {V W : Type} [Fintype V] [Fintype W]
    {L : SimpleGraph V} {K : SimpleGraph W} (f : L ≃g K) (v : V) :
    RightOK K (f v) ↔ RightOK L v := by
  constructor
  · intro h
    simpa using rightOK_iso f.symm (f v) h
  · exact rightOK_iso f v

theorem nearBipartite_iso {V W : Type}
    {L : SimpleGraph V} {K : SimpleGraph W} (f : L ≃g K)
    (h : NearBipartite L) : NearBipartite K := by
  obtain ⟨p,a,b,hp⟩ := h
  refine ⟨fun y => p (f.symm y), f a, f b, ?_⟩
  intro x y hxy hsame
  rcases hp (f.symm x) (f.symm y) (f.symm.map_adj_iff.mpr hxy) hsame with
    ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ⟨by simpa using congrArg f ha, by simpa using congrArg f hb⟩
  · exact Or.inr ⟨by simpa using congrArg f ha, by simpa using congrArg f hb⟩

theorem nearBipartite_iso_iff {V W : Type}
    {L : SimpleGraph V} {K : SimpleGraph W} (f : L ≃g K) :
    NearBipartite K ↔ NearBipartite L :=
  ⟨nearBipartite_iso f.symm, nearBipartite_iso f⟩

theorem bad_ports_card_iso {V W : Type} [Fintype V] [Fintype W]
    {L : SimpleGraph V} {K : SimpleGraph W} (f : L ≃g K) (d : ℕ) :
    ((univ : Finset V).filter (fun v => L.degree v = d ∧ ¬ RightOK L v)).card =
      ((univ : Finset W).filter (fun w => K.degree w = d ∧ ¬ RightOK K w)).card := by
  classical
  apply card_bij (fun x _ => f x)
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and, f.degree_eq,
      rightOK_iso_iff f x] using hx
  · intro x _ y _ h
    exact f.injective h
  · intro y hy
    refine ⟨f.symm y, ?_, by simp⟩
    simpa only [mem_filter, mem_univ, true_and, f.symm.degree_eq,
      rightOK_iso_iff f.symm y] using hy

/-- The same transport with explicit adjacency instances, so finite computable
models do not need their neighbor-set Fintype instances rewritten. -/
theorem bad_ports_card_iso_decidable {V W : Type} [Fintype V] [Fintype W]
    {L : SimpleGraph V} {K : SimpleGraph W}
    [DecidableRel L.Adj] [DecidableRel K.Adj] (f : L ≃g K) (d : ℕ) :
    ((univ : Finset V).filter (fun v => L.degree v = d ∧ ¬ RightOK L v)).card =
      ((univ : Finset W).filter (fun w => K.degree w = d ∧ ¬ RightOK K w)).card := by
  classical
  apply card_bij (fun x _ => f x)
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and, f.degree_eq,
      rightOK_iso_iff f x] using hx
  · intro x _ y _ h
    exact f.injective h
  · intro y hy
    refine ⟨f.symm y, ?_, by simp⟩
    simpa only [mem_filter, mem_univ, true_and, f.symm.degree_eq,
      rightOK_iso_iff f.symm y] using hy

end DegreeEight

end Link9TransportSource


section ExceptionalRightOKSource

/- The cut {0,1,2,3} is proper after deleting port7 or8 except on one
edge. Orienting this cut against that edge gives an adapted coloring whose
four boundary vertices split three to one. -/
namespace Link9Certificate
open Finset SimpleGraph

def special : SimpleGraph (Fin 9) where
  Adj u v := hasEdge specialEdges u v = true
  symm := ⟨by intro u v h; simpa only [hasEdge, Bool.or_comm] using h⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel special.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

def specialPort (kind : Bool) : Fin 9 := if kind then 8 else 7

def exceptionalEdge (kind : Bool) : Fin 9 × Fin 9 := if kind then (4,7) else (5,8)

def specialColor (sign : Bool) (x : Fin 9) : Bool :=
  if sign then decide (x.val < 4) else !(decide (x.val < 4))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem special_cut : ∀ (kind sign : Bool) (x y : Fin 9),
    x ≠ specialPort kind → y ≠ specialPort kind → special.Adj x y →
      specialColor sign x ≠ specialColor sign y ∨
      (((x,y) = exceptionalEdge kind ∨ (y,x) = exceptionalEdge kind) ∧
        specialColor sign x = !sign ∧ specialColor sign y = !sign) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem special_cut_unbalanced : ∀ (kind sign : Bool),
    ((special.neighborFinset (specialPort kind)).filter
      (fun x => specialColor sign x = true)).card ≠ 2 := by
  decide +kernel

theorem special_rightOK (kind : Bool) : DegreeEight.RightOK special (specialPort kind) := by
  classical
  right
  intro c hc
  let sign := c (exceptionalEdge kind).1 (exceptionalEdge kind).2
  refine ⟨specialColor sign, ?_, ?_⟩
  swap
  · convert special_cut_unbalanced kind sign using 2
    ext x
    simp only [mem_filter, mem_neighborFinset]
  intro x y hx hy hxy hbad
  rcases special_cut kind sign x y hx hy hxy with hne | ⟨heq,hxcol,hycol⟩
  · exact hne (hbad.1.trans hbad.2.symm)
  · have hsign : c x y = sign := by
      rcases heq with heq | heq
      · exact congrArg (fun e : Fin 9 × Fin 9 => c e.1 e.2) heq
      · exact (hc x y).trans (congrArg (fun e : Fin 9 × Fin 9 => c e.1 e.2) heq)
    have h := hxcol.symm.trans (hbad.1.trans hsign)
    have hn : ∀ b : Bool, (!b) ≠ b := by decide
    exact hn sign h

theorem special_rightOK_7 : DegreeEight.RightOK special 7 := special_rightOK false
theorem special_rightOK_8 : DegreeEight.RightOK special 8 := special_rightOK true

theorem special_degree_four : ∀ v : Fin 9, special.degree v = 4 → v = 6 ∨ v = 7 ∨ v = 8 := by
  decide +kernel

open scoped Classical in
theorem special_cap : ((univ : Finset (Fin 9)).filter
    fun v => special.degree v = 4 ∧ ¬ DegreeEight.RightOK special v).card ≤ 2 := by
  classical
  have hsub : ((univ : Finset (Fin 9)).filter
      fun v => special.degree v = 4 ∧ ¬ DegreeEight.RightOK special v) ⊆ {6} := by
    intro v hv
    obtain ⟨_,hd,hn⟩ := mem_filter.mp hv
    rcases special_degree_four v hd with rfl | rfl | rfl
    · simp
    · exact (hn special_rightOK_7).elim
    · exact (hn special_rightOK_8).elim
  have h := card_le_card hsub
  exact h.trans (by decide : ({6} : Finset (Fin 9)).card ≤ 2)

end Link9Certificate

end ExceptionalRightOKSource


section Link9PortCapSource

namespace Link9Certificate
open Finset SimpleGraph
open scoped Classical

theorem exception_iso (b : Fin 7) (m : Masks) (p : List (Fin 9))
    (h : exceptionCheck (graphEdges b m) p = true) :
    Nonempty (model b m ≃g special) := by
  have hpair (i j : Fin 9) := List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)
  have hinj : Function.Injective (permutationAt p) := by
    intro i j he
    have hp := hpair i j
    simp [he] at hp
    exact hp.1
  let e := Equiv.ofBijective (permutationAt p) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨{toEquiv := e, map_rel_iff' := ?_}⟩
  intro i j
  have hp := hpair i j
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  change (hasEdge specialEdges (permutationAt p i) (permutationAt p j) = true) ↔
    (i,j) ∈ graphEdges b m ∨ (j,i) ∈ graphEdges b m
  rw [← hp.2]
  simp [hasEdge]

theorem model_port_cap (b : Fin 7) (m : Masks)
    (hs : sortedMasks m) (ht : (model b m).CliqueFree 3)
    (hm : ∀ v, 2 ≤ (model b m).degree v)
    (he : (model b m).edgeFinset.card ≤ 14)
    (hn : ¬ DegreeEight.NearBipartite (model b m)) :
    ((univ : Finset (Fin 9)).filter fun q =>
      (model b m).degree q = 4 ∧ ¬ DegreeEight.RightOK (model b m) q).card ≤ 2 := by
  obtain ⟨w,hw⟩ := exists_checked_witness b m (eligible b m hs ht hm he)
  cases w with
  | near c => exact (hn (near_sound b m c hw)).elim
  | ordinary ws => exact ordinary_sound b m ws hw
  | exception p =>
    obtain ⟨e⟩ := exception_iso b m p hw
    have hc := DegreeEight.bad_ports_card_iso_decidable e 4
    exact hc.trans_le special_cap

theorem bad_four_ports_le_two {V : Type} [Fintype V]
    (hV : Fintype.card V = 9) (L : SimpleGraph V) (ht : L.CliqueFree 3)
    (hm : ∀ v, 2 ≤ L.degree v) (he : L.edgeFinset.card ≤ 14)
    (hn : ¬ DegreeEight.NearBipartite L) :
    ((univ : Finset V).filter fun q => L.degree q = 4 ∧ ¬ DegreeEight.RightOK L q).card ≤ 2 := by
  classical
  by_cases h : ∃ q, L.degree q = 4
  · obtain ⟨v,hv⟩ := h
    obtain ⟨b,m,hs,⟨f⟩⟩ := normalize_link9 hV L ht v hv
    rw [DegreeEight.bad_ports_card_iso_decidable f 4]
    apply model_port_cap b m hs
    · exact ht.comap f.symm.toEmbedding.toCopy.isContained
    · intro q
      obtain ⟨x,rfl⟩ := f.surjective q
      have hd : L.degree x = (model b m).degree (f x) := by
        rw [← L.card_neighborSet_eq_degree x, ← (model b m).card_neighborSet_eq_degree (f x)]
        exact Fintype.card_congr (f.mapNeighborSet x)
      exact hd ▸ hm x
    · rw [edgeFinset_card, ← Fintype.card_congr f.mapEdgeSet, ← edgeFinset_card]
      exact he
    · exact fun h => hn (DegreeEight.nearBipartite_iso f.symm h)
  · push Not at h
    simp [h]

end Link9Certificate

end Link9PortCapSource


section PairStarGlueSource

/- Assemble a two-star recoloring from consistent local assignments. -/

namespace DegreeEight
open SimpleGraph
open scoped Classical

theorem glue_pair_stars {V : Type} {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    (old : Sym2 V → Bool) (hold : Proper (G.deleteEdges {s(a,b)}) old)
    (l r : V → Bool) (common : Bool)
    (left : ∀ x y, G.Adj a x → G.Adj a y → x ≠ b → y ≠ b → G.Adj x y →
      ¬ (l x = old s(x,y) ∧ l y = old s(x,y)))
    (right : ∀ x y, G.Adj b x → G.Adj b y → x ≠ a → y ≠ a → G.Adj x y →
      ¬ (r x = old s(x,y) ∧ r y = old s(x,y)))
    (shared : ∀ x, G.Adj a x → G.Adj b x → ¬ (l x = common ∧ r x = common)) :
    ∃ c : Sym2 V → Bool, Proper G c := by
  classical
  let d (x y : V) := if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then common
    else if x = a then l y else if y = a then l x
    else if x = b then r y else if y = b then r x else old s(x,y)
  have sym : ∀ x y, d x y = d y x := by
    intro x y
    by_cases h₁ : x = a <;> by_cases h₂ : x = b <;>
      by_cases h₃ : y = a <;> by_cases h₄ : y = b <;>
      simp [d,h₁,h₂,h₃,h₄,Sym2.eq_swap]
  let c : Sym2 V → Bool := Sym2.lift ⟨d,sym⟩
  have hp : c s(a,b) = common := by change d a b = common; simp [d]
  have ls {x} (hax : G.Adj a x) (hxb : x ≠ b) : c s(a,x) = l x := by
    change d a x = l x
    simp [d,hxb,hab.ne,hax.ne.symm]
  have rs {x} (hbx : G.Adj b x) (hxa : x ≠ a) : c s(b,x) = r x := by
    change d b x = r x
    simp [d,hxa,hab.ne.symm,hbx.ne.symm]
  have os {x y} (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
      c s(x,y) = old s(x,y) := by change d x y = old s(x,y); simp [d,xa,xb,ya,yb]
  have both {x : V} {k : Bool} (h : Mono G c a b x k) : False := by
    have hk := hp.symm.trans h.colXY
    exact shared x h.xz h.yz ⟨(ls h.xz h.yz.ne.symm).symm.trans (h.colXZ.trans hk.symm),
      (rs h.yz h.xz.ne.symm).symm.trans (h.colYZ.trans hk.symm)⟩
  have atA {x y : V} {k : Bool} (h : Mono G c a x y k) : False := by
    by_cases xb : x = b
    · subst x
      exact both h
    by_cases yb : y = b
    · subst y
      exact both h.swap₂₃
    have e := os h.xy.ne.symm xb h.xz.ne.symm yb
    exact left x y h.xy h.xz xb yb h.yz
      ⟨(ls h.xy xb).symm.trans (h.colXY.trans (h.colYZ.symm.trans e)),
       (ls h.xz yb).symm.trans (h.colXZ.trans (h.colYZ.symm.trans e))⟩
  have atB {x y : V} {k : Bool} (h : Mono G c b x y k) : False := by
    by_cases xa : x = a
    · subst x
      exact both h.swap₁₂
    by_cases ya : y = a
    · subst y
      exact both h.swap₂₃.swap₁₂
    have e := os xa h.xy.ne.symm ya h.xz.ne.symm
    exact right x y h.xy h.xz xa ya h.yz
      ⟨(rs h.xy xa).symm.trans (h.colXY.trans (h.colYZ.symm.trans e)),
       (rs h.xz ya).symm.trans (h.colXZ.trans (h.colYZ.symm.trans e))⟩
  refine ⟨c, ?_⟩
  intro x y z k h
  by_cases xa : x = a
  · subst x; exact atA h
  by_cases ya : y = a
  · subst y; exact atA h.swap₁₂
  by_cases za : z = a
  · subst z; exact atA h.rotate.rotate
  by_cases xb : x = b
  · subst x; exact atB h
  by_cases yb : y = b
  · subst y; exact atB h.swap₁₂
  by_cases zb : z = b
  · subst z; exact atB h.rotate.rotate
  have survive {x y : V} (xa : x ≠ a) (xb : x ≠ b) (hxy : G.Adj x y) :
      (G.deleteEdges {s(a,b)}).Adj x y := by
    apply deleteEdges_adj.mpr
    refine ⟨hxy,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact xa rfl
    · exact xb rfl
  exact hold ⟨survive xa xb h.xy, survive xa xb h.xz, survive ya yb h.yz,
    (os xa xb ya yb).symm.trans h.colXY, (os xa xb za zb).symm.trans h.colXZ,
    (os ya yb za zb).symm.trans h.colYZ⟩

end DegreeEight

end PairStarGlueSource


section RightOKBridgeSource

/- A balanced four-port left fan joins any right fan satisfying RightOK. -/
open Finset SimpleGraph
open scoped Classical
namespace DegreeEight
open Pair4Cert

private theorem local_right_extension {V W : Type} [DecidableEq V]
    (L : SimpleGraph V) (R : SimpleGraph W)
    (cL : V → V → Bool) (cR : W → W → Bool)
    (symL : ∀ x y, cL x y = cL y x)
    (f : Fin 4 ↪ V) (g : Fin 4 ↪ W) (p : V → Bool)
    (properL : ∀ x y, L.Adj x y → p x ≠ p y)
    (balanceL : Balanced (p ∘ f))
    (leaf : ∃ i : Fin 4, ∃ w : V, ∀ x, L.Adj (f i) x → x = w)
    (right :
      (∃ q : W → Bool, (∀ x y, R.Adj x y → q x ≠ q y) ∧ Balanced (q ∘ g)) ∨
      (∃ q : W → Bool, (∀ x y, R.Adj x y → ¬ (q x = cR x y ∧ q y = cR x y)) ∧
        ((univ : Finset (Fin 4)).filter (fun i => q (g i) = true)).card ≠ 2)) :
    ∃ (dL : V → Bool) (dR : W → Bool) (common : Bool),
      (∀ x y, L.Adj x y → ¬ (dL x = cL x y ∧ dL y = cL x y)) ∧
      (∀ x y, R.Adj x y → ¬ (dR x = cR x y ∧ dR y = cR x y)) ∧
      (∀ i, ¬ (dL (f i) = common ∧ dR (g i) = common)) := by
  rcases right with ⟨q,hq,hbal⟩ | ⟨q,hq,hn⟩
  · exact extends_pair4 L R cL cR symL f g p q properL hq balanceL hbal leaf
  · obtain ⟨d,common,hd,hshared⟩ := left_proper_against_unbalanced L p q f g properL balanceL hn
    refine ⟨d,q,common,?_,hq,hshared⟩
    intro x y hxy hbad
    exact hd x y hxy (hbad.1.trans hbad.2.symm)

theorem no_q4_of_rightOK {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n} (hxy : G.Adj x y)
    (common : ((G.neighborFinset x).filter (G.Adj y)).card = 4)
    (px : FourProfile (G.induce (G.neighborSet x)) ⟨y,hxy⟩)
    (right : RightOK (G.induce (G.neighborSet y)) ⟨x,hxy.symm⟩)
    (hbad : ¬ OMA.TriangleEdgeColorable G)
    (hdel : OMA.TriangleEdgeColorable (G.deleteEdges {s(x,y)})) : False := by
  classical
  let K := (G.neighborFinset x).filter (G.Adj y)
  have Kcard : Fintype.card K = 4 := by
    rw [Fintype.card_coe]
    exact common
  let e := Fintype.equivFinOfCardEq Kcard
  let f : Fin 4 ↪ Fin n := e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have fK (i : Fin 4) : f i ∈ K := (e.symm i).property
  have fmem (i : Fin 4) : G.Adj x (f i) ∧ G.Adj y (f i) := by
    have h := mem_filter.mp (fK i)
    exact ⟨(G.mem_neighborFinset _ _).mp h.1,h.2⟩
  have boundary (z : Fin n) : G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f := by
    constructor
    · intro h
      have hz : z ∈ K := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.1,h.2⟩
      refine ⟨e ⟨z,hz⟩, ?_⟩
      change (e.symm (e ⟨z,hz⟩)).val = z
      rw [Equiv.symm_apply_apply]
    · rintro ⟨i,rfl⟩
      exact fmem i
  obtain ⟨p,pok,pbal,a,w,ha,hw,hleaf⟩ := px
  let P (a : Fan G x y) := p ⟨a.val,a.property.1⟩
  have properL (a b : Fan G x y) (hab : G.Adj a.val b.val) : P a ≠ P b :=
    pok _ _ (fun h => a.property.2 (congrArg Subtype.val h))
      (fun h => b.property.2 (congrArg Subtype.val h)) hab
  have cardTransfer (x y : Fin n) (hxy : G.Adj x y) (p : G.neighborSet x → Bool)
      (fmem : ∀ i, G.Adj x (f i) ∧ G.Adj y (f i))
      (boundary : ∀ z, G.Adj x z ∧ G.Adj y z ↔ z ∈ Set.range f)
      (k : Bool) :
      ((univ : Finset (Fin 4)).filter fun i => p ⟨f i,(fmem i).1⟩ = k).card =
        (((G.induce (G.neighborSet x)).neighborFinset ⟨y,hxy⟩).filter
          fun z => p z = k).card := by
    refine card_bij (fun i _ => ⟨f i,(fmem i).1⟩) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨((G.induce (G.neighborSet x)).mem_neighborFinset _ _).mpr
        (fmem i).2, (mem_filter.mp hi).2⟩
    · intro i hi j hj hij
      exact f.injective (congrArg (fun z : G.neighborSet x => z.val) hij)
    · intro z hz
      have hyz := ((G.induce (G.neighborSet x)).mem_neighborFinset _ _).mp
        (mem_filter.mp hz).1
      obtain ⟨i,hi⟩ := (boundary z.val).mp ⟨z.property,hyz⟩
      have hz' : (⟨f i,(fmem i).1⟩ : G.neighborSet x) = z := Subtype.ext hi
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hz']; exact (mem_filter.mp hz).2⟩,hz'⟩
  have balanceL : Balanced fun i => P ⟨f i, (fmem i).1,(fmem i).2.ne.symm⟩ := by
    intro k
    change ((univ : Finset (Fin 4)).filter fun i => p ⟨f i,(fmem i).1⟩ = k).card = 2
    exact (cardTransfer x y hxy p fmem boundary k).trans (pbal k)
  have leaf : ∃ i : Fin 4, ∃ w : Fan G x y,
      ∀ z : Fan G x y, G.Adj (f i) z.val → z = w := by
    obtain ⟨i,hi⟩ := (boundary a.val).mp ⟨a.property,ha⟩
    refine ⟨i,⟨w.val,w.property,fun h => hw (Subtype.ext h)⟩,?_⟩
    intro z hz
    apply Subtype.ext
    have fixed := hleaf ⟨z.val,z.property.1⟩
      (fun h => z.property.2 (congrArg Subtype.val h))
      (by rw [hi] at hz; exact hz)
    exact congrArg (fun z : G.neighborSet x => z.val) fixed
  let L := G.induce {z : Fin n | G.Adj x z ∧ z ≠ y}
  let R := G.induce {z : Fin n | G.Adj y z ∧ z ≠ x}
  let fl : Fin 4 ↪ Fan G x y :=
    ⟨fun i => ⟨f i,(fmem i).1,(fmem i).2.ne.symm⟩,
      fun _ _ h => f.injective (congrArg (fun z : Fan G x y => z.val) h)⟩
  let fr : Fin 4 ↪ Fan G y x :=
    ⟨fun i => ⟨f i,(fmem i).2,(fmem i).1.ne.symm⟩,
      fun _ _ h => f.injective (congrArg (fun z : Fan G y x => z.val) h)⟩
  obtain ⟨c,hcolor⟩ := (triangleEdgeColorable_iff _).mp hdel
  let cL (a b : Fan G x y) := c s(a.val,b.val)
  let cR (a b : Fan G y x) := c s(a.val,b.val)
  have symL (a b : Fan G x y) : cL a b = cL b a := by simp [cL,Sym2.eq_swap]
  have rightAlt :
      (∃ q : Fan G y x → Bool, (∀ a b, R.Adj a b → q a ≠ q b) ∧ Balanced (q ∘ fr)) ∨
      (∃ q : Fan G y x → Bool, (∀ a b, R.Adj a b → ¬ (q a = cR a b ∧ q b = cR a b)) ∧
        ((univ : Finset (Fin 4)).filter (fun i => q (fr i) = true)).card ≠ 2) := by
    rcases right with ⟨q,hq⟩ | hadapt
    · let Q (a : Fan G y x) := q ⟨a.val,a.property.1⟩
      have properR (a b : Fan G y x) (hab : R.Adj a b) : Q a ≠ Q b :=
        hq _ _ (fun h => a.property.2 (congrArg Subtype.val h))
          (fun h => b.property.2 (congrArg Subtype.val h)) hab
      by_cases hb : ((univ : Finset (Fin 4)).filter (fun i => Q (fr i) = true)).card = 2
      · exact Or.inl ⟨Q,properR,four_balanced_of_true_card (Q ∘ fr) hb⟩
      · refine Or.inr ⟨Q,?_,hb⟩
        intro a b hab hmono
        exact properR a b hab (hmono.1.trans hmono.2.symm)
    · let colors (a b : G.neighborSet y) := c s(a.val,b.val)
      have sym (a b : G.neighborSet y) : colors a b = colors b a := by simp [colors,Sym2.eq_swap]
      obtain ⟨q,hq,hn⟩ := hadapt colors sym
      let Q (a : Fan G y x) := q ⟨a.val,a.property.1⟩
      refine Or.inr ⟨Q,?_,?_⟩
      · intro a b hab
        exact hq ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩ (fun h => a.property.2 (congrArg Subtype.val h))
          (fun h => b.property.2 (congrArg Subtype.val h)) hab
      · intro hb
        apply hn
        have ht := cardTransfer y x hxy.symm q (fun i => (fmem i).symm)
          (fun _ => and_comm.trans (boundary _)) true
        exact ht.symm.trans hb
  obtain ⟨l,r,bit,hl,hr,hshared⟩ := local_right_extension L R cL cR symL fl fr P properL balanceL leaf rightAlt
  let ll (z : Fin n) := if h : G.Adj x z ∧ z ≠ y then l ⟨z,h⟩ else false
  let rr (z : Fin n) := if h : G.Adj y z ∧ z ≠ x then r ⟨z,h⟩ else false
  apply hbad
  apply (triangleEdgeColorable_iff _).mpr
  apply glue_pair_stars hxy c hcolor ll rr bit
  · intro a b hxa hxb hay hby hab
    simpa [ll,hxa,hxb,hay,hby,cL] using hl ⟨a,hxa,hay⟩ ⟨b,hxb,hby⟩ hab
  · intro a b hya hyb hax hbx hab
    simpa [rr,hya,hyb,hax,hbx,cR] using hr ⟨a,hya,hax⟩ ⟨b,hyb,hbx⟩ hab
  · intro z hxz hyz
    obtain ⟨i,rfl⟩ := (boundary z).mp ⟨hxz,hyz⟩
    have hs := hshared i
    change ¬ (l ⟨f i,hxz,hyz.ne.symm⟩ = bit ∧ r ⟨f i,hyz,hxz.ne.symm⟩ = bit) at hs
    simpa [ll,rr,hxz,hyz,hyz.ne.symm,hxz.ne.symm] using hs

end DegreeEight

end RightOKBridgeSource


section Link9CorePortsSource

/- Transfer a nonextendible four-port condition to incidences in the core. -/

namespace DegreeEight
open Finset SimpleGraph
open scoped Classical

/-- A codegree-four edge to a core-degree-eight vertex uses a non-extendible port. -/
theorem not_rightOK_of_codegree_four_to_eight {n : ℕ} (C : SimpleGraph (Fin n))
    (hC : C.CliqueFree 4) (bad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    {x y : Fin n} (hxy : C.Adj x y) (cx : C.degree x = 8)
    (q : (C.induce (C.neighborSet y)).degree ⟨x,hxy.symm⟩ = 4) :
    ¬ RightOK (C.induce (C.neighborSet y)) ⟨x,hxy.symm⟩ := by
  intro hr
  have qx := (link_degree_symm C hxy).trans q
  have common := (link_degree_eq_filter C x ⟨y,hxy⟩).symm.trans qx
  have notx := core_link_not_near C bad hdel x (by omega)
  have px : Pair4Cert.FourProfile (C.induce (C.neighborSet x)) ⟨y,hxy⟩ :=
    degree_four_profile ((C.card_neighborSet_eq_degree x).trans cx) _
      (link_triangle_free hC x) notx _ qx
  exact no_q4_of_rightOK C hxy common px hr bad (hdel _ hxy)

theorem core8_four_neighbors_le_bad_ports {n : ℕ} (C : SimpleGraph (Fin n))
    (hC : C.CliqueFree 4) (bad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (X : Finset (Fin n)) (hX : ∀ x ∈ X, C.degree x = 8) (y : Fin n) :
    (X.filter fun x => C.Adj x y ∧ ((C.neighborFinset y).filter (C.Adj x)).card = 4).card ≤
      ((univ : Finset (C.neighborSet y)).filter fun q =>
        (C.induce (C.neighborSet y)).degree q = 4 ∧
        ¬ RightOK (C.induce (C.neighborSet y)) q).card := by
  classical
  let B := (univ : Finset (C.neighborSet y)).filter fun q =>
    (C.induce (C.neighborSet y)).degree q = 4 ∧
    ¬ RightOK (C.induce (C.neighborSet y)) q
  apply le_trans _ (card_image_le (s := B) (f := Subtype.val))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hxy,hfour⟩ := mem_filter.mp hx
  have q : (C.induce (C.neighborSet y)).degree ⟨x,hxy.symm⟩ = 4 :=
    (link_degree_eq_filter C y ⟨x,hxy.symm⟩).trans hfour
  exact mem_image.mpr ⟨⟨x,hxy.symm⟩,mem_filter.mpr ⟨mem_univ _,q,
    not_rightOK_of_codegree_four_to_eight C hC bad hdel hxy (hX x hx) q⟩,rfl⟩

end DegreeEight

end Link9CorePortsSource


section PortIncidenceSource

/- Double-counting incidences between a pair of finite vertex sets. -/
namespace DegreeEight
open Finset
open scoped Classical

theorem card_le_of_two_ports {V : Type} (X Y : Finset V) (P : V → V → Prop)
    [dl : ∀ x, DecidablePred (P x)] [dr : ∀ y, DecidablePred (fun x => P x y)]
    (left : ∀ x ∈ X, 2 ≤ (Y.filter fun y => P x y).card)
    (right : ∀ y ∈ Y, (X.filter fun x => P x y).card ≤ 2) :
    X.card ≤ Y.card := by
  classical
  have hs : (∑ x ∈ X, (Y.filter fun y => P x y).card) =
      ∑ y ∈ Y, (X.filter fun x => P x y).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hl : 2 * X.card ≤ ∑ x ∈ X, (Y.filter fun y => P x y).card := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum left :
      (∑ _ ∈ X, (2 : ℕ)) ≤ ∑ x ∈ X, (Y.filter fun y => P x y).card)
  have hr : (∑ y ∈ Y, (X.filter fun x => P x y).card) ≤ 2 * Y.card := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum right :
      (∑ y ∈ Y, (X.filter fun x => P x y).card) ≤ ∑ _ ∈ Y, (2 : ℕ))
  omega

end DegreeEight

end PortIncidenceSource


section Link9IncidenceSource

/- A degree-nine vertex can receive at most two four-ports from degree-eight
vertices in an edge-critical core. -/
namespace DegreeEight
open Finset SimpleGraph
open scoped Classical

theorem core_link_min_two {n : ℕ} (C : SimpleGraph (Fin n))
    (bad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (u : C.neighborSet v) :
    2 ≤ (C.induce (C.neighborSet v)).degree u := by
  let L := C.induce (C.neighborSet v)
  obtain ⟨w,z,hwz,hwv,hwu,hzv,hzu⟩ := FullNeighborhood.double_common C bad hdel v u.val u.property
  let w' : C.neighborSet v := ⟨w,hwv.symm⟩
  let z' : C.neighborSet v := ⟨z,hzv.symm⟩
  have hw : w' ∈ L.neighborFinset u := (L.mem_neighborFinset u w').mpr hwu.symm
  have hz : z' ∈ L.neighborFinset u := (L.mem_neighborFinset u z').mpr hzu.symm
  exact Finset.one_lt_card.mpr ⟨w',hw,z',hz,fun h => hwz (congrArg Subtype.val h)⟩

theorem core8_card_le_core9_of_two_four_ports {n : ℕ} (C : SimpleGraph (Fin n))
    (hC : C.CliqueFree 4) (bad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (X Y : Finset (Fin n)) (hX : ∀ x ∈ X, C.degree x = 8)
    (hY : ∀ y ∈ Y, C.degree y = 9)
    (hE : ∀ y ∈ Y, (C.induce (C.neighborSet y)).edgeFinset.card ≤ 14)
    (hports : ∀ x ∈ X, 2 ≤
      (Y.filter fun y => C.Adj x y ∧ ((C.neighborFinset y).filter (C.Adj x)).card = 4).card) :
    X.card ≤ Y.card := by
  let P (x y : Fin n) := C.Adj x y ∧ ((C.neighborFinset y).filter (C.Adj x)).card = 4
  refine @card_le_of_two_ports _ X Y P
    (fun x y => inferInstanceAs (Decidable (C.Adj x y ∧
      ((C.neighborFinset y).filter (C.Adj x)).card = 4)))
    (fun y x => inferInstanceAs (Decidable (C.Adj x y ∧
      ((C.neighborFinset y).filter (C.Adj x)).card = 4))) hports ?_
  intro y hy
  have hCy := hY y hy
  have hcap := Link9Certificate.bad_four_ports_le_two ((C.card_neighborSet_eq_degree y).trans hCy)
    (C.induce (C.neighborSet y)) (link_triangle_free hC y)
    (core_link_min_two C bad hdel y) (hE y hy) (core_link_not_near C bad hdel y (by omega))
  have hh := (core8_four_neighbors_le_bad_ports C hC bad hdel X hX y).trans hcap
  exact hh

end DegreeEight

end Link9IncidenceSource


section NoFullPorts64Source

/- The actual order-64 core forces two distinct degree-nine neighbors at
 every non-Wagner twelve-triangle degree-eight vertex. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support
open DegreeEight

theorem nofull64_ports {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hC : C.CliqueFree 4) (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hCdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hnofull : ∀ v, 0 < C.degree v → G.degree v < 12)
    (X : Finset (Fin n))
    (hX : ∀ x ∈ X, C.degree x=8 ∧
      ((C.cliqueFinset 3).filter (fun t => x ∈ t)).card=12 ∧
      ¬Nonempty (WagnerChart C x)) :
    let Y := univ.filter (fun y => C.degree y=9)
    X.card ≤ Y.card ∧ ∀ x ∈ X, 2 ≤ (Y.filter (C.Adj x)).card := by
  classical
  let Y := univ.filter (fun y => C.degree y=9)
  have hCtri (a b) (hab : C.Adj a b) : ∃ z, C.Adj z a ∧ C.Adj z b := by
    obtain ⟨w,z,_,hwa,hwb,_⟩ := FullNeighborhood.double_common C hbad hdel a b hab
    exact ⟨w,hwa,hwb⟩
  have hlocal := nofull64_local_bounds hn G C hG hCG hno13 hdeg12 hCtri hCdeg hnofull
  have hports (x) (hx : x ∈ X) : 2 ≤
      (Y.filter fun y => C.Adj x y ∧ ((C.neighborFinset y).filter (C.Adj x)).card=4).card := by
    obtain ⟨hx8,hxe,hxW⟩ := hX x hx
    have he : (C.induce (C.neighborSet x)).edgeFinset.card=12 :=
      (link_edges_eq_incident_triangles C x).trans hxe
    have hp := (hlocal x (by omega)).1 hx8
    have hs : (∑ u ∈ C.neighborFinset x, (C.degree u-8))≤2 := by rw [hxe] at hp; omega
    obtain ⟨u,w,huw,hxu,hxw,hu9,hw9,hqu,hqw,_⟩ :=
      nonwagner_twelve_two_core9 C hC hbad hdel hCdeg x hx8 he hxW hs
    apply one_lt_card.mpr
    exact ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu9⟩,hxu,hqu⟩,
      w,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw9⟩,hxw,hqw⟩,huw⟩
  constructor
  · apply core8_card_le_core9_of_two_four_ports C hC hbad hdel X Y
      (fun x hx => (hX x hx).1) (fun y hy => (mem_filter.mp hy).2) _ hports
    intro y hy
    have hy9 := (mem_filter.mp hy).2
    rw [link_edges_eq_incident_triangles]
    exact (hlocal y (by omega)).2.1 hy9
  · intro x hx
    apply (hports x hx).trans
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩

end FullNeighborhood.Case53Support

end NoFullPorts64Source


section ActiveRank64Source

/- The core density inequality as an incidence-rank bound on active vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support

theorem active_core_rank {n : ℕ} (C : SimpleGraph (Fin n))
    (hCdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card) :
    let Vc := univ.filter (fun v : Fin n => 0 < C.degree v)
    3*(∑ v ∈ Vc,C.degree v) ≤
      2*(∑ v ∈ Vc,((C.cliqueFinset 3).filter (fun t => v ∈ t)).card) := by
  classical
  let Vc := univ.filter (fun v : Fin n => 0 < C.degree v)
  have hlink_Vc : (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    have h0 : C.degree v = 0 := by
      simp only [Vc,mem_filter, mem_univ, true_and, not_lt] at hv
      omega
    have he : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact h0)
    simp [he]
  have hdeg_Vc : (∑ v ∈ Vc, C.degree v) = ∑ v : Fin n, C.degree v := by
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    simp only [Vc,mem_filter, mem_univ, true_and, not_lt] at hv
    omega
  have hlink_ge : 3 * ∑ v ∈ Vc, C.degree v ≤
      ∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
    rw [hlink_Vc, sum_link_eq_six_tri, hdeg_Vc, C.sum_degrees_eq_twice_card_edges]
    omega
  simp_rw [link_eq_twice_tri C,←mul_sum] at hlink_ge
  exact hlink_ge

end FullNeighborhood.Case53Support

end ActiveRank64Source


section PopulationBookkeeping64Source

/- Pure finite-set bookkeeping for the no-full order-64 core argument. -/
namespace DegreeEight
open Finset
open scoped Classical

theorem sum_indicator_nat {V : Type} (A : Finset V) (p : V → Prop)
    [DecidablePred p] (k : ℕ) :
    (∑ v ∈ A, if p v then k else 0) = k * (A.filter p).card := by
  rw [← sum_filter]
  simp [Nat.mul_comm]

theorem population_degree_sum64 {V : Type} [Fintype V] (d : V → ℕ)
    (hd : ∀ v, d v = 0 ∨ d v = 8 ∨ d v = 9 ∨ d v = 10 ∨ d v = 11) :
    (∑ v, d v) =
      8 * (univ.filter (fun v => d v = 8)).card +
      9 * (univ.filter (fun v => d v = 9)).card +
      10 * (univ.filter (fun v => d v = 10)).card +
      11 * (univ.filter (fun v => d v = 11)).card := by
  have point (v : V) : d v = (if d v = 8 then 8 else 0) +
      (if d v = 9 then 9 else 0) + (if d v = 10 then 10 else 0) +
      (if d v = 11 then 11 else 0) := by
    rcases hd v with h | h | h | h | h <;> simp [h]
  have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => point v)
  simpa only [sum_add_distrib,sum_indicator_nat] using h

theorem population_active_count64 {V : Type} [Fintype V] (d : V → ℕ)
    (hd : ∀ v, d v = 0 ∨ d v = 8 ∨ d v = 9 ∨ d v = 10 ∨ d v = 11) :
    (univ.filter (fun v => 0 < d v)).card =
      (univ.filter (fun v => d v = 8)).card +
      (univ.filter (fun v => d v = 9)).card +
      (univ.filter (fun v => d v = 10)).card +
      (univ.filter (fun v => d v = 11)).card := by
  have point (v : V) : (if 0 < d v then 1 else 0) = (if d v = 8 then 1 else 0) +
      (if d v = 9 then 1 else 0) + (if d v = 10 then 1 else 0) +
      (if d v = 11 then 1 else 0) := by
    rcases hd v with h | h | h | h | h <;> simp [h]
  have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => point v)
  simpa only [sum_add_distrib,sum_indicator_nat,one_mul] using h

theorem population_eight_partition64 {V : Type} [Fintype V]
    (d t : V → ℕ) (W : Finset V)
    (hW : ∀ v ∈ W, d v = 8 ∧ t v = 12)
    (hcap : ∀ v, d v = 8 → t v ≤ 12) :
    (univ.filter (fun v => d v = 8)).card = W.card +
      (univ.filter (fun v => d v = 8 ∧ t v = 12 ∧ v ∉ W)).card +
      (univ.filter (fun v => d v = 8 ∧ t v ≤ 11)).card := by
  classical
  have point (v : V) : (if d v = 8 then 1 else 0) =
      (if v ∈ W then 1 else 0) +
      (if d v = 8 ∧ t v = 12 ∧ v ∉ W then 1 else 0) +
      (if d v = 8 ∧ t v ≤ 11 then 1 else 0) := by
    by_cases hw : v ∈ W
    · obtain ⟨hd,ht⟩ := hW v hw
      simp [hw,hd,ht]
    · by_cases hd : d v = 8
      · have hc := hcap v hd
        by_cases ht : t v = 12
        · simp [hw,hd,ht]
        · have hl : t v ≤ 11 := by omega
          simp [hw,hd,ht,hl]
      · simp [hw,hd]
  have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => point v)
  simpa only [sum_add_distrib,sum_indicator_nat,one_mul,filter_mem_eq_inter,
    univ_inter] using h

theorem population_rank64 {V : Type} [Fintype V] (d t : V → ℕ)
    (hd : ∀ v, d v = 0 ∨ d v = 8 ∨ d v = 9 ∨ d v = 10 ∨ d v = 11)
    (hcaps : ∀ v, (d v = 0 → t v = 0) ∧ (d v = 8 → t v ≤ 12) ∧
      (d v = 9 → t v ≤ 14) ∧ (d v = 10 → t v ≤ 17) ∧ (d v = 11 → t v ≤ 21))
    (hrank : 3 * (∑ v, d v) ≤ 2 * (∑ v, t v)) :
    2 * (univ.filter (fun v => d v = 8 ∧ t v ≤ 11)).card ≤
      (univ.filter (fun v => d v = 9)).card +
      4 * (univ.filter (fun v => d v = 10)).card +
      9 * (univ.filter (fun v => d v = 11)).card := by
  have point (v : V) : 2 * t v + (if d v = 8 ∧ t v ≤ 11 then 2 else 0) ≤
      3 * d v + (if d v = 9 then 1 else 0) + (if d v = 10 then 4 else 0) +
      (if d v = 11 then 9 else 0) := by
    obtain ⟨h0,h8,h9,h10,h11⟩ := hcaps v
    rcases hd v with h | h | h | h | h
    · simp [h,h0 h]
    · have ht := h8 h
      simp only [h]
      norm_num
      split_ifs <;> omega
    · have ht := h9 h
      simp [h]
      omega
    · have ht := h10 h
      simp [h]
      omega
    · have ht := h11 h
      simp [h]
      omega
  have hs := sum_le_sum (s := (univ : Finset V)) (fun v _ => point v)
  simp only [sum_add_distrib,sum_indicator_nat,one_mul,← mul_sum] at hs
  omega

theorem population_active_rank64 {V : Type} [Fintype V] (d t : V → ℕ)
    (hd : ∀ v, d v = 0 ∨ d v = 8 ∨ d v = 9 ∨ d v = 10 ∨ d v = 11)
    (hcaps : ∀ v, (d v = 0 → t v = 0) ∧ (d v = 8 → t v ≤ 12) ∧
      (d v = 9 → t v ≤ 14) ∧ (d v = 10 → t v ≤ 17) ∧ (d v = 11 → t v ≤ 21))
    (hrank : 3 * (∑ v ∈ univ.filter (fun v => 0 < d v), d v) ≤
      2 * (∑ v ∈ univ.filter (fun v => 0 < d v), t v)) :
    2 * (univ.filter (fun v => d v = 8 ∧ t v ≤ 11)).card ≤
      (univ.filter (fun v => d v = 9)).card +
      4 * (univ.filter (fun v => d v = 10)).card +
      9 * (univ.filter (fun v => d v = 11)).card := by
  have hdSum : (∑ v ∈ univ.filter (fun v => 0 < d v), d v) = ∑ v, d v := by
    apply sum_subset (filter_subset _ _)
    intro v _ hv
    simp only [mem_filter,mem_univ,true_and,not_lt] at hv
    omega
  have htSum : (∑ v ∈ univ.filter (fun v => 0 < d v), t v) = ∑ v, t v := by
    apply sum_subset (filter_subset _ _)
    intro v _ hv
    apply (hcaps v).1
    simp only [mem_filter,mem_univ,true_and,not_lt] at hv
    omega
  rw [hdSum,htSum] at hrank
  exact population_rank64 d t hd hcaps hrank

theorem population_wagner_bound64 {V : Type} [Fintype V]
    (d t : V → ℕ) (W : Finset V)
    (hd : ∀ v, d v = 0 ∨ d v = 8 ∨ d v = 9 ∨ d v = 10 ∨ d v = 11)
    (hW : ∀ v ∈ W, d v = 8 ∧ t v = 12)
    (hcap : ∀ v, d v = 8 → t v ≤ 12)
    (hpressure : 4*W.card +
      4*(univ.filter (fun v => d v = 8 ∧ t v = 12 ∧ v ∉ W)).card ≤
      ∑ v ∈ univ \ W, d v) :
    4*W.card ≤
      4*(univ.filter (fun v => d v = 8 ∧ t v = 12 ∧ v ∉ W)).card +
      8*(univ.filter (fun v => d v = 8 ∧ t v ≤ 11)).card +
      9*(univ.filter (fun v => d v = 9)).card +
      10*(univ.filter (fun v => d v = 10)).card +
      11*(univ.filter (fun v => d v = 11)).card := by
  classical
  have hsum := population_degree_sum64 d hd
  have hpart := population_eight_partition64 d t W hW hcap
  have hsplit := sum_sdiff (f := d) (subset_univ W)
  have hWsum : (∑ v ∈ W, d v) = 8*W.card := by
    calc
      _ = ∑ _v ∈ W, (8 : ℕ) := sum_congr rfl (fun v hv => (hW v hv).1)
      _ = _ := by simp [Nat.mul_comm]
  rw [hWsum,hsum,hpart] at hsplit
  omega

end DegreeEight

end PopulationBookkeeping64Source


section WagnerPair3DataSource

/- Generated candidate data. Every entry is checked in WagnerPair3Cert. -/
namespace WagnerPair3Cert
def witnesses : List Nat := [23252, 23252, 46262, 46262, 23252, 23252, 46262, 46262, 23252, 23252, 46262, 46262, 23252,
  23252, 46262, 45238, 42197, 42197, 46411, 46411, 42197, 42197, 46411, 46411, 42197, 42197,
  46411, 46411, 42197, 41173, 46411, 45379, 22228, 23252, 46254, 46262, 21204, 21204, 46246,
  46246, 23252, 23252, 46262, 46262, 21204, 21204, 46246, 45222, 22220, 42197, 46254, 46411,
  21188, 21188, 46246, 46246, 42197, 42197, 46411, 46411, 21188, 21188, 46246, 45222, 23188,
  23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188,
  23188, 23188, 42133, 42133, 42133, 42133, 42133, 42133, 42133, 42133, 42133, 42133, 42133,
  42133, 42133, 41109, 42133, 41109, 22164, 23188, 22164, 23188, 21140, 21140, 21140, 21140,
  23188, 23188, 23188, 23188, 21140, 21140, 21140, 21140, 22156, 42133, 22156, 42133, 21124,
  21124, 21124, 21124, 42133, 42133, 42133, 42133, 21124, 21124, 21124, 21124, 46262, 46262,
  38070, 38070, 46262, 46262, 38070, 38070, 46262, 46262, 38070, 38070, 46262, 45238, 38070,
  37046, 46411, 46411, 38219, 38219, 46411, 46411, 38219, 38219, 46411, 46411, 38219, 38219,
  46411, 45379, 38219, 37187, 46254, 46262, 38062, 38070, 46246, 46246, 38054, 38054, 46262,
  46262, 38070, 38070, 46246, 45222, 38054, 37030, 46254, 46411, 38062, 38219, 46246, 46246,
  38054, 38054, 46411, 46411, 38219, 38219, 46246, 45222, 38054, 37030, 23188, 23188, 23188,
  23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188, 23188,
  42133, 42133, 33941, 33941, 42133, 42133, 33941, 33941, 42133, 42133, 33941, 33941, 42133,
  41109, 33941, 32917, 22164, 23188, 22164, 23188, 21140, 21140, 21140, 21140, 23188, 23188,
  23188, 23188, 21140, 21140, 21140, 21140, 22156, 42133, 22156, 33941, 21124, 21124, 21124,
  21124, 42133, 42133, 33941, 33941, 21124, 21124, 21124, 21124, 15964, 23252, 46262, 46262,
  23252, 23252, 46262, 46262, 14932, 14932, 46262, 46262, 14932, 14932, 46262, 45238, 42077,
  42197, 46411, 46411, 42197, 42197, 46411, 46411, 42069, 42069, 46411, 46411, 42069, 41045,
  46411, 45379, 13916, 23252, 46254, 46262, 14036, 21204, 46246, 46246, 13908, 14932, 46262,
  46262, 12884, 12884, 46246, 45222, 13900, 42197, 46254, 46411, 13900, 21188, 46246, 46246,
  13900, 42069, 46411, 46411, 12868, 12868, 46246, 45222, 23132, 23188, 23188, 23188, 23188,
  23188, 23188, 23188, 23124, 23124, 23188, 23188, 23124, 23124, 23188, 23188, 42077, 42133,
  42133, 42133, 42133, 42133, 42133, 42133, 42069, 42069, 42133, 42133, 42069, 41045, 42133,
  41109, 22108, 23188, 22164, 23188, 21140, 21140, 21140, 21140, 23124, 23124, 23188, 23188,
  21076, 21076, 21140, 21140, 22092, 42133, 22156, 42133, 21068, 21124, 21124, 21124, 42061,
  42069, 42133, 42133, 21060, 21060, 21124, 21124, 7772, 46262, 37950, 38070, 46262, 46262,
  38070, 38070, 6740, 6740, 37942, 37942, 6740, 6740, 37942, 36918, 42077, 46411, 38219, 38219,
  46411, 46411, 38219, 38219, 42069, 42069, 38219, 38219, 42069, 41045, 38219, 37187, 5724,
  46262, 37934, 38070, 46126, 46246, 37934, 38054, 5716, 6740, 37934, 37942, 4692, 4692, 37926,
  36902, 5708, 46411, 37934, 38219, 5708, 46246, 37934, 38054, 5708, 42069, 37934, 38219, 4676,
  4676, 37926, 36902, 7708, 23188, 7708, 23188, 23188, 23188, 23188, 23188, 6676, 6676, 6676,
  6676, 6676, 6676, 6676, 6676, 42013, 42133, 33821, 33941, 42133, 42133, 33941, 33941, 42005,
  42005, 33813, 33813, 42005, 40981, 33813, 32789, 5660, 23188, 5660, 23188, 5780, 21140, 5780,
  21140, 5652, 6676, 5652, 6676, 4628, 4628, 4628, 4628, 5644, 42133, 5644, 33941, 5644, 21124,
  5644, 21124, 5644, 42005, 5644, 33813, 4612, 4612, 4612, 4612]
end WagnerPair3Cert

end WagnerPair3DataSource


section WagnerPair3CertSource

/- Pair-star extension for Wagner links with distinct chord partners at a shared edge. -/

namespace WagnerPair3Cert

def edges : List (Fin 7 × Fin 7) :=
  [(0,1),(0,4),(1,2),(1,5),(2,3),(2,6),(3,4),(4,5),(5,6)]

def port (i : Fin 3) : Fin 7 := Fin.ofNat 7 (3 * i.val)

def label (a : Fin 128) (i : Fin 7) : Bool := a.val.testBit i.val

def pattern (a : Fin 128) : Fin 8 :=
  Fin.ofNat 8 ((label a (port 0)).toNat + 2*(label a (port 1)).toNat +
    4*(label a (port 2)).toNat)

def good (l : Fin 512) (x : Fin 128) : Bool :=
  edges.zipIdx.all fun ((u,v),i) => !((label x u == l.val.testBit i) &&
    (label x v == l.val.testBit i))

def families : Fin 4 → Fin 8 × Fin 8
  | 0 => (1,3)
  | 1 => (1,4)
  | 2 => (3,6)
  | _ => (4,6)

def pick (l : Fin 512) : Fin 4 × Fin 128 × Fin 128 :=
  let code := witnesses[l.val]?.getD 0
  (Fin.ofNat 4 code, Fin.ofNat 128 (code / 4), Fin.ofNat 128 (code / 512))

def check (l : Fin 512) : Bool :=
  let (f, a, b) := pick l
  good l a && good l b && (pattern a == (families f).1) && (pattern b == (families f).2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked : ∀ l : Fin 512, check l = true := by decide +kernel

def OutsideValid (l : Fin 512) (x : Fin 128) : Prop :=
  ∀ p q i, ((p,q),i) ∈ edges.zipIdx →
    ¬ (label x p = l.val.testBit i ∧ label x q = l.val.testBit i)

private theorem good_sound {l : Fin 512} {x : Fin 128} (h : good l x = true) :
    OutsideValid l x := by
  intro p q i hmem hbad
  have hh := List.all_eq_true.mp h ((p,q),i) hmem
  simp [hbad.1,hbad.2] at hh

private theorem pattern_bits : ∀ (a : Fin 128) (i : Fin 3),
    (pattern a).val.testBit i.val = label a (port i) := by decide +kernel

private theorem boundary_choice : ∀ (p : Fin 3 → Fin 3) (f g : Fin 4),
    (∀ i j, p i = p j → i = j) → p 1 ≠ 1 →
    ∃ (a b : Fin 8) (c : Bool), (a = (families f).1 ∨ a = (families f).2) ∧
      (b = (families g).1 ∨ b = (families g).2) ∧
      ∀ i : Fin 3, ¬ (a.val.testBit i.val = c ∧ b.val.testBit (p i).val = c) := by
  decide +kernel

theorem pair_assignments (p : Fin 3 → Fin 3) (pinj : Function.Injective p) (hne : p 1 ≠ 1)
    (l r : Fin 512) :
    ∃ (dl dr : Fin 128) (c : Bool), OutsideValid l dl ∧ OutsideValid r dr ∧
      ∀ i, ¬ (label dl (port i) = c ∧ label dr (port (p i)) = c) := by
  rcases el : pick l with ⟨fl,al,bl⟩
  rcases er : pick r with ⟨fr,ar,br⟩
  have hl := checked l
  have hr := checked r
  unfold check at hl hr
  rw [el] at hl
  rw [er] at hr
  change ((good l al && good l bl) && (pattern al == (families fl).1) &&
    (pattern bl == (families fl).2)) = true at hl
  change ((good r ar && good r br) && (pattern ar == (families fr).1) &&
    (pattern br == (families fr).2)) = true at hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hl hr
  obtain ⟨a,b,c,ha,hb,hc⟩ := boundary_choice p fl fr (fun _ _ h => pinj h) hne
  have lif (s : Fin 8) (hs : s = (families fl).1 ∨ s = (families fl).2) :
      ∃ d, OutsideValid l d ∧ pattern d = s := by
    rcases hs with rfl|rfl
    · exact ⟨al,good_sound hl.1.1.1,hl.1.2⟩
    · exact ⟨bl,good_sound hl.1.1.2,hl.2⟩
  have rif (s : Fin 8) (hs : s = (families fr).1 ∨ s = (families fr).2) :
      ∃ d, OutsideValid r d ∧ pattern d = s := by
    rcases hs with rfl|rfl
    · exact ⟨ar,good_sound hr.1.1.1,hr.1.2⟩
    · exact ⟨br,good_sound hr.1.1.2,hr.2⟩
  obtain ⟨dl,hgl,rfl⟩ := lif a ha
  obtain ⟨dr,hgr,rfl⟩ := rif b hb
  exact ⟨dl,dr,c,hgl,hgr,by simpa only [pattern_bits] using hc⟩

def encodeLabels (c : Fin 9 → Bool) : Fin 512 :=
  Fin.ofNat 512 ((c 0).toNat + 2*(c 1).toNat + 4*(c 2).toNat + 8*(c 3).toNat +
    16*(c 4).toNat + 32*(c 5).toNat + 64*(c 6).toNat + 128*(c 7).toNat + 256*(c 8).toNat)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem encodeLabels_agrees : ∀ (c : Fin 9 → Bool) (i : Fin 9),
    (encodeLabels c).val.testBit i.val = c i := by decide +kernel

end WagnerPair3Cert

end WagnerPair3CertSource


section WagnerPair3Source

/- Chord-partner alignment across an edge whose two links are Wagner graphs. -/

namespace DegreeEight
open SimpleGraph
open scoped Classical

namespace PairFan

def outsideIndex (i : Fin 7) : Fin 8 := ⟨i.val+1, by have := i.isLt; omega⟩
theorem outsideIndex_inj : Function.Injective outsideIndex := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change i.val + 1 = j.val + 1 at hv
  omega

theorem cover_index : ∀ i : Fin 8, i ≠ 0 → ∃ j : Fin 7, outsideIndex j = i := by
  decide +kernel

def edgeAt (i : Fin 9) : Fin 7 × Fin 7 := WagnerPair3Cert.edges[i.val]'i.isLt

theorem edgeAt_mem : ∀ i : Fin 9, (edgeAt i, i.val) ∈ WagnerPair3Cert.edges.zipIdx := by
  decide +kernel

theorem edge_cover : ∀ i j : Fin 7, WagnerAdj (outsideIndex i) (outsideIndex j) →
    ∃ e : Fin 9, edgeAt e = (i,j) ∨ edgeAt e = (j,i) := by
  decide +kernel

abbrev portIndex (i : Fin 3) : Fin 8 := outsideIndex (WagnerPair3Cert.port i)
theorem portIndex_inj : Function.Injective portIndex := by
  have h : ∀ i j : Fin 3, portIndex i = portIndex j → i = j := by decide +kernel
  exact fun _ _ he => h _ _ he
theorem portIndex_adj : ∀ i : Fin 3, WagnerAdj 0 (portIndex i) := by decide +kernel
theorem portIndex_cover : ∀ p : Fin 8, WagnerAdj 0 p → ∃ i : Fin 3, portIndex i = p := by
  decide +kernel

variable {V : Type} {G : SimpleGraph V} {a b : V}

/-- The link is normalized only at the other root. -/
noncomputable def chart (A : WagnerChart G a) (hab : G.Adj a b) : WagnerChart G a :=
  A.normalize hab hab

noncomputable def outside (A : WagnerChart G a) (hab : G.Adj a b) (i : Fin 7) : V :=
  (chart A hab).vertex (outsideIndex i)

theorem outside_inj (A : WagnerChart G a) (hab : G.Adj a b) :
    Function.Injective (outside A hab) :=
  fun _ _ h => outsideIndex_inj ((chart A hab).vertex_inj h)

theorem outside_root_adj (A : WagnerChart G a) (hab : G.Adj a b) (i : Fin 7) :
    G.Adj a (outside A hab i) := (chart A hab).adj_vertex _

theorem outside_ne (A : WagnerChart G a) (hab : G.Adj a b) (i : Fin 7) :
    outside A hab i ≠ b := by
  intro h
  have e : (chart A hab).vertex (outsideIndex i) = (chart A hab).vertex 0 := by
    simpa [outside,chart] using h
  have ie := congrArg Fin.val ((chart A hab).vertex_inj e)
  change i.val + 1 = 0 at ie
  omega

theorem outside_cover (A : WagnerChart G a) (hab : G.Adj a b) {x : V} (ax : G.Adj a x)
    (xb : x ≠ b) : ∃ i : Fin 7, outside A hab i = x := by
  let L := chart A hab
  have hn : L.index ax ≠ 0 := by
    intro h
    have e := L.vertex_index ax
    rw [h] at e
    exact xb (by simpa [L,chart] using e.symm)
  obtain ⟨i,hi⟩ := cover_index (L.index ax) hn
  exact ⟨i,by change L.vertex (outsideIndex i) = x; rw [hi, L.vertex_index]⟩

noncomputable abbrev port (A : WagnerChart G a) (hab : G.Adj a b) (i : Fin 3) : V :=
  outside A hab (WagnerPair3Cert.port i)

theorem port_inj (A : WagnerChart G a) (hab : G.Adj a b) : Function.Injective (port A hab) :=
  fun _ _ h => portIndex_inj ((chart A hab).vertex_inj h)

theorem port_common (A : WagnerChart G a) (hab : G.Adj a b) (i : Fin 3) :
    G.Adj a (port A hab i) ∧ G.Adj b (port A hab i) := by
  refine ⟨outside_root_adj A hab _,?_⟩
  have h := ((chart A hab).adj_vertex_iff 0 (portIndex i)).mpr (portIndex_adj i)
  simpa [chart,port,outside,portIndex] using h

theorem port_cover (A : WagnerChart G a) (hab : G.Adj a b) {x : V}
    (ax : G.Adj a x) (bx : G.Adj b x) : ∃ i : Fin 3, port A hab i = x := by
  let L := chart A hab
  have h : WagnerAdj 0 (L.index ax) := (L.adj_vertex_iff _ _).mp (by
    rw [L.vertex_index]
    simpa [L,chart] using bx)
  obtain ⟨i,hi⟩ := portIndex_cover _ h
  exact ⟨i,by change L.vertex (portIndex i) = x; rw [hi,L.vertex_index]⟩

end PairFan

noncomputable def WagnerChart.opposite {V : Type} {G : SimpleGraph V} {a b : V}
    (L : WagnerChart G a) (h : G.Adj a b) : V := L.vertex (L.index h + 4)

theorem WagnerChart.opposite_eq_iff {V : Type} {G : SimpleGraph V} {a b x : V}
    (L : WagnerChart G a) (h : G.Adj a b) (hx : G.Adj a x) :
    L.opposite h = x ↔ L.chord h hx = true := by
  unfold WagnerChart.opposite WagnerChart.chord WagnerChord
  rw [decide_eq_true_eq]
  constructor
  · intro eq
    apply L.vertex_inj
    rw [L.vertex_index,eq]
  · intro eq
    rw [← eq,L.vertex_index]

theorem PairFan.port_opposite {V : Type} {G : SimpleGraph V} {a b : V}
    (A : WagnerChart G a) (hab : G.Adj a b) :
    PairFan.port A hab 1 = A.opposite hab := by
  have e : PairFan.portIndex 1 = 4 := rfl
  change (PairFan.chart A hab).vertex (PairFan.portIndex 1) = A.vertex (A.index hab + 4)
  rw [e,PairFan.chart,A.normalize_vertex]
  have hh := normalizedMap_opp (A.index hab) (A.index hab) 0
  rw [normalizedMap_first] at hh
  change normalizedMap (A.index hab) (A.index hab) 4 = A.index hab + 4 at hh
  rw [hh]

private theorem lift_assignment {V : Type} {G : SimpleGraph V} {a b : V}
    (A : WagnerChart G a) (hab : G.Adj a b) (old : Sym2 V → Bool)
    (lab : Fin 9 → Bool) (hLab : ∀ i,
      lab i = old s(PairFan.outside A hab (PairFan.edgeAt i).1,
        PairFan.outside A hab (PairFan.edgeAt i).2))
    (d : Fin 128) (ok : WagnerPair3Cert.OutsideValid (WagnerPair3Cert.encodeLabels lab) d) :
    ∃ col : V → Bool,
      (∀ i, col (PairFan.outside A hab i) = WagnerPair3Cert.label d i) ∧
      ∀ x y, G.Adj a x → G.Adj a y → x ≠ b → y ≠ b → G.Adj x y →
        ¬ (col x = old s(x,y) ∧ col y = old s(x,y)) := by
  classical
  let col (x : V) := if h : G.Adj a x ∧ x ≠ b then
    WagnerPair3Cert.label d (Classical.choose (PairFan.outside_cover A hab h.1 h.2))
    else false
  have he (i : Fin 7) : col (PairFan.outside A hab i) = WagnerPair3Cert.label d i := by
    have h : G.Adj a (PairFan.outside A hab i) ∧ PairFan.outside A hab i ≠ b :=
      ⟨PairFan.outside_root_adj A hab i,PairFan.outside_ne A hab i⟩
    simp only [col,dif_pos h]
    rw [PairFan.outside_inj A hab (Classical.choose_spec (PairFan.outside_cover A hab h.1 h.2))]
  refine ⟨col,he,?_⟩
  intro x y ax ay xb yb xy
  obtain ⟨i,rfl⟩ := PairFan.outside_cover A hab ax xb
  obtain ⟨j,rfl⟩ := PairFan.outside_cover A hab ay yb
  have ah := ((PairFan.chart A hab).adj_vertex_iff _ _).mp xy
  obtain ⟨k,hk|hk⟩ := PairFan.edge_cover i j ah
  · rw [he,he]
    have hk0 := PairFan.edgeAt_mem k
    rw [hk] at hk0
    have h := ok i j k.val hk0
    rwa [WagnerPair3Cert.encodeLabels_agrees,hLab,hk] at h
  · rw [he,he]
    have hk0 := PairFan.edgeAt_mem k
    rw [hk] at hk0
    have h := ok j i k.val hk0
    rw [WagnerPair3Cert.encodeLabels_agrees,hLab,hk, Sym2.eq_swap] at h
    exact fun hh => h hh.symm

theorem wagner_pair_opposite_eq {V : Type} {G : SimpleGraph V} {a b : V}
    (A : WagnerChart G a) (B : WagnerChart G b) (hab : G.Adj a b)
    (bad : ¬ ∃ c, Proper G c)
    (hdel : ∃ c, Proper (G.deleteEdges {s(a,b)}) c) :
    A.opposite hab = B.opposite hab.symm := by
  classical
  by_contra hne
  obtain ⟨old,hold⟩ := hdel
  have reaches (i : Fin 3) : ∃ j, PairFan.port B hab.symm j = PairFan.port A hab i :=
    PairFan.port_cover B hab.symm (PairFan.port_common A hab i).2 (PairFan.port_common A hab i).1
  choose align align_eq using reaches
  have inj : Function.Injective align := by
    intro i j he
    exact PairFan.port_inj A hab (by rw [← align_eq i, ← align_eq j, he])
  have nh : align 1 ≠ 1 := by
    intro h
    apply hne
    have e := align_eq 1
    rw [h,PairFan.port_opposite,PairFan.port_opposite] at e
    exact e.symm
  let ll (i : Fin 9) := old s(PairFan.outside A hab (PairFan.edgeAt i).1,
    PairFan.outside A hab (PairFan.edgeAt i).2)
  let rr (i : Fin 9) := old s(PairFan.outside B hab.symm (PairFan.edgeAt i).1,
    PairFan.outside B hab.symm (PairFan.edgeAt i).2)
  obtain ⟨dl,dr,k,hl,hr,portGood⟩ := WagnerPair3Cert.pair_assignments align inj nh
    (WagnerPair3Cert.encodeLabels ll) (WagnerPair3Cert.encodeLabels rr)
  obtain ⟨l,lread,lok⟩ := lift_assignment A hab old ll (fun _ => rfl) dl hl
  obtain ⟨r,rread,rok⟩ := lift_assignment B hab.symm old rr (fun _ => rfl) dr hr
  apply bad
  refine glue_pair_stars hab old hold l r k lok rok ?_
  intro x ax bx
  obtain ⟨i,rfl⟩ := PairFan.port_cover A hab ax bx
  rw [← align_eq i] at *
  have e := portGood i
  rw [← lread (WagnerPair3Cert.port i),← rread (WagnerPair3Cert.port (align i))] at e
  exact fun h => e ⟨by simpa only [align_eq i] using h.1,h.2⟩

end DegreeEight

end WagnerPair3Source


section WagnerNeighborhoodSource

/- A Wagner vertex in a minimal triangle-Ramsey graph has four non-Wagner neighbors. -/

namespace DegreeEight
open Finset SimpleGraph
open scoped Classical
noncomputable section

private theorem select_chord_config : ∀ (good : Fin 8 → Bool),
    ((univ : Finset (Fin 8)).filter fun i => good i = false).card ≤ 3 →
    ∃ i j : Fin 8, good i = true ∧ good (i+4) = true ∧ good j = true ∧
      WagnerAdj i j ∧ j ≠ i+4 := by
  decide +kernel

private theorem oddFlip_general : ∀ ab ac bc t : Bool,
    (ac ^^ !t) ≠ (bc ^^ !(ab ^^ t)) → (ab ^^ ac ^^ bc) = true := by
  decide +kernel

private theorem WagnerChart.opposites_adj {V : Type} {G : SimpleGraph V} {x a b : V}
    (L : WagnerChart G x) (hxa : G.Adj x a) (hxb : G.Adj x b) (hab : G.Adj a b) :
    G.Adj (L.opposite hxa) (L.opposite hxb) := by
  have edge : WagnerAdj (L.index hxa) (L.index hxb) :=
    (L.adj_vertex_iff _ _).mp (by simpa using hab)
  exact (L.adj_vertex_iff _ _).mpr (wagner_shift _ _ edge)

private theorem WagnerFan.port_opposite_pair {V : Type} {G : SimpleGraph V} {a b c x : V}
    (F : WagnerFan G a b c) (hf : F.kind = true) (i : Bool)
    (hx : G.Adj a x) (heq : F.port false i = x) :
    F.root.opposite hx = F.port true (!i) := by
  subst x
  exact (F.root.opposite_eq_iff hx (F.port_adj true (!i))).mpr (F.port_chord hf i)

theorem wagner_no_chord_config {V : Type} {G : SimpleGraph V} {a b c x : V}
    (bad : ¬ ∃ col, Proper G col)
    (deletion : ∀ e ∈ G.edgeSet, ∃ col, Proper (G.deleteEdges {e}) col)
    (L : WagnerChart G a) (M : WagnerChart G b) (N : WagnerChart G c) (X : WagnerChart G x)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hxne : x ≠ c)
    (hch : L.chord hab hac = true) : False := by
  let A : WagnerFan G a b c := ⟨L,hab,hac,hbc⟩
  let B : WagnerFan G b a c := ⟨M,hab.symm,hbc,hac⟩
  let C : WagnerFan G c a b := ⟨N,hac.symm,hbc.symm,hab⟩
  have ha : A.kind = true := hch
  have hb : B.kind = true := by
    change M.chord hab.symm hbc = true
    apply (M.opposite_eq_iff hab.symm hbc).mp
    rw [← wagner_pair_opposite_eq L M hab bad (deletion _ hab)]
    exact (L.opposite_eq_iff hab hac).mpr hch
  have hc : C.kind = true := by
    change N.chord hac.symm hbc.symm = true
    apply (N.opposite_eq_iff hac.symm hbc.symm).mp
    rw [← wagner_pair_opposite_eq L N hac bad (deletion _ hac)]
    exact (L.opposite_eq_iff hac hab).mpr ((L.chord_symm hac hab).trans hch)
  obtain ⟨ab,ac,bc,jab,jac,jbc⟩ := A.port_adjacencies B C
  obtain ⟨t,ht⟩ := A.port_cover false hax hbx hxne
  have htx : B.port false (ab ^^ t) = x := (jab t).symm.trans ht
  have leftAtX :
      X.opposite hax.symm = A.port true (!t) := by
    rw [← wagner_pair_opposite_eq L X hax bad (deletion _ hax)]
    exact A.port_opposite_pair ha t hax ht
  have rightAtX :
      X.opposite hbx.symm = B.port true (!(ab ^^ t)) := by
    rw [← wagner_pair_opposite_eq M X hbx bad (deletion _ hbx)]
    exact B.port_opposite_pair hb (ab ^^ t) hbx htx
  have close := X.opposites_adj hax.symm hbx.symm hab
  rw [leftAtX,rightAtX,jac (!t),jbc (!(ab ^^ t))] at close
  have parity := oddFlip_general ab ac bc t (C.port_chord_adj hc close)
  obtain ⟨old,hold⟩ := deletion s(a,b) hab
  exact bad (wagner_triangle_extends A B C jab jac jbc
    (Or.inr ⟨ha,hb,hc,parity⟩) hold)

theorem wagner_bad_indices {V : Type} {G : SimpleGraph V} {a : V}
    (bad : ¬ ∃ col, Proper G col)
    (deletion : ∀ e ∈ G.edgeSet, ∃ col, Proper (G.deleteEdges {e}) col)
    (L : WagnerChart G a) :
    4 ≤ ((univ : Finset (Fin 8)).filter fun i =>
      ¬ Nonempty (WagnerChart G (L.vertex i))).card := by
  classical
  by_contra hfew
  let good (i : Fin 8) := decide (Nonempty (WagnerChart G (L.vertex i)))
  have hfilter : ((univ : Finset (Fin 8)).filter fun i => good i = false) =
      (univ.filter fun i => ¬ Nonempty (WagnerChart G (L.vertex i))) := by
    ext i
    simp [good]
  have hle : ((univ : Finset (Fin 8)).filter fun i => good i = false).card ≤ 3 := by
    rw [hfilter]
    omega
  obtain ⟨i,j,hgi,hgo,hgj,hij,hjno⟩ := select_chord_config good hle
  let b := L.vertex i
  let c := L.vertex (i+4)
  let x := L.vertex j
  have wb : Nonempty (WagnerChart G b) := of_decide_eq_true hgi
  have wc : Nonempty (WagnerChart G c) := of_decide_eq_true hgo
  have wx : Nonempty (WagnerChart G x) := of_decide_eq_true hgj
  let M := Classical.choice wb
  let N := Classical.choice wc
  let X := Classical.choice wx
  have hab : G.Adj a b := L.adj_vertex _
  have hac : G.Adj a c := L.adj_vertex _
  have hbc : G.Adj b c := (L.adj_vertex_iff i (i+4)).mpr (Or.inr (Or.inr rfl))
  have hax : G.Adj a x := L.adj_vertex _
  have hbx : G.Adj b x := (L.adj_vertex_iff i j).mpr hij
  have hxne : x ≠ c := fun he => hjno (L.vertex_inj he)
  have hch : L.chord hab hac = true := by
    change L.chord (L.adj_vertex i) (L.adj_vertex (i+4)) = true
    simp [WagnerChart.chord,WagnerChord]
  exact wagner_no_chord_config bad deletion L M N X hab hac hbc hax hbx hxne hch

theorem wagner_four_nonwagner_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (bad : ¬ OMA.TriangleEdgeColorable G)
    (deletion : ∀ e ∈ G.edgeSet, OMA.TriangleEdgeColorable (G.deleteEdges {e}))
    {a : Fin n} (L : WagnerChart G a) :
    4 ≤ ((G.neighborFinset a).filter fun v => ¬ Nonempty (WagnerChart G v)).card := by
  classical
  have h := wagner_bad_indices (fun ex => bad ((triangleEdgeColorable_iff G).mpr ex))
    (fun e he => (triangleEdgeColorable_iff _).mp (deletion e he)) L
  apply h.trans
  refine card_le_card_of_injOn L.vertex ?_ L.vertex_inj.injOn
  intro i hi
  exact mem_filter.mpr ⟨(G.mem_neighborFinset a _).mpr (L.adj_vertex i),(mem_filter.mp hi).2⟩

end
end DegreeEight

end WagnerNeighborhoodSource


section WagnerPopulationSource

/- Sum the local Wagner scarcity bound over the whole core. -/

namespace DegreeEight
open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem wagner_population_pressure {n : ℕ} (G : SimpleGraph (Fin n))
    (bad : ¬ OMA.TriangleEdgeColorable G)
    (deletion : ∀ e ∈ G.edgeSet, OMA.TriangleEdgeColorable (G.deleteEdges {e})) :
    let W := (univ : Finset (Fin n)).filter (fun v => Nonempty (WagnerChart G v))
    let B := (univ : Finset (Fin n)) \ W
    4*W.card + (∑ v ∈ B, (B.filter (G.Adj v)).card) ≤ ∑ v ∈ B, G.degree v := by
  classical
  let W := (univ : Finset (Fin n)).filter (fun v => Nonempty (WagnerChart G v))
  let B := (univ : Finset (Fin n)) \ W
  have hdis : Disjoint W B := disjoint_sdiff
  have per (v : Fin n) (hv : v ∈ W) : 4 ≤ (B.filter (G.Adj v)).card := by
    have hW : Nonempty (WagnerChart G v) := (mem_filter.mp hv).2
    exact (wagner_four_nonwagner_neighbors G bad deletion (Classical.choice hW)).trans
      (card_le_card (fun w hw => by
        rw [mem_filter] at hw ⊢
        exact ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => hw.2 (mem_filter.mp h).2⟩,
          (G.mem_neighborFinset _ _).mp hw.1⟩))
  have sumper := sum_le_sum (s := W) per
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sumper
  have reverse :
      (∑ v ∈ W, (B.filter (G.Adj v)).card) =
        ∑ v ∈ B, (W.filter (G.Adj v)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by simp [G.adj_comm]
  rw [reverse] at sumper
  change 4*W.card + (∑ v ∈ B, (B.filter (G.Adj v)).card) ≤ ∑ v ∈ B, G.degree v
  refine (Nat.add_le_add_right sumper _).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have hd : Disjoint (W.filter (G.Adj v)) (B.filter (G.Adj v)) :=
    hdis.mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint hd, ← G.card_neighborFinset_eq_degree]
  refine card_le_card fun u hu => (G.mem_neighborFinset _ _).mpr ?_
  rcases mem_union.mp hu with hu | hu
  · exact (mem_filter.mp hu).2
  · exact (mem_filter.mp hu).2

end
end DegreeEight

end WagnerPopulationSource


section WagnerCrossPressureSource

/- Disjoint local classes strengthen the Wagner population pressure. -/

namespace DegreeEight
open Finset SimpleGraph
open scoped Classical
noncomputable section

theorem cross_neighbor_sum_eq {V : Type} (G : SimpleGraph V) (X Y : Finset V) :
    (∑ x ∈ X, (Y.filter (G.Adj x)).card) =
      ∑ y ∈ Y, (X.filter (G.Adj y)).card := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [G.adj_comm]

theorem internal_degree_sum_ge_twice_cross {V : Type}
    (G : SimpleGraph V) (B X Y : Finset V)
    (hX : X ⊆ B) (hY : Y ⊆ B) (hdis : Disjoint X Y) :
    2 * (∑ x ∈ X, (Y.filter (G.Adj x)).card) ≤
      ∑ v ∈ B, (B.filter (G.Adj v)).card := by
  classical
  have pointwise (v : V) :
      (X.filter (G.Adj v)).card + (Y.filter (G.Adj v)).card ≤
        (B.filter (G.Adj v)).card := by
    rw [← card_union_of_disjoint (hdis.mono (filter_subset _ _) (filter_subset _ _))]
    apply card_le_card
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · exact mem_filter.mpr ⟨hX (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
    · exact mem_filter.mpr ⟨hY (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
  have sumX : (∑ x ∈ X, (Y.filter (G.Adj x)).card) ≤
      ∑ v ∈ B, (Y.filter (G.Adj v)).card :=
    sum_le_sum_of_subset_of_nonneg hX (fun _ _ _ => Nat.zero_le _)
  have sumY : (∑ y ∈ Y, (X.filter (G.Adj y)).card) ≤
      ∑ v ∈ B, (X.filter (G.Adj v)).card :=
    sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ => Nat.zero_le _)
  have bound := sum_le_sum (s := B) (fun v _ => pointwise v)
  rw [sum_add_distrib] at bound
  rw [← cross_neighbor_sum_eq G X Y] at sumY
  omega

theorem cross_two_neighbors_card_le {V : Type}
    (G : SimpleGraph V) (X Y : Finset V)
    (hx : ∀ x ∈ X, 2 ≤ (Y.filter (G.Adj x)).card)
    (hy : ∀ y ∈ Y, (X.filter (G.Adj y)).card ≤ 2) : X.card ≤ Y.card := by
  classical
  have lower := sum_le_sum (s := X) hx
  have upper := sum_le_sum (s := Y) hy
  rw [sum_const, Nat.nsmul_eq_mul] at lower upper
  rw [cross_neighbor_sum_eq G X Y] at lower
  omega

theorem wagner_population_cross_pressure {n : ℕ} (G : SimpleGraph (Fin n))
    (bad : ¬ OMA.TriangleEdgeColorable G)
    (deletion : ∀ e ∈ G.edgeSet, OMA.TriangleEdgeColorable (G.deleteEdges {e}))
    (X Y : Finset (Fin n))
    (hX : X ⊆ univ \ (univ.filter (fun v => Nonempty (WagnerChart G v))))
    (hY : Y ⊆ univ \ (univ.filter (fun v => Nonempty (WagnerChart G v))))
    (hdis : Disjoint X Y)
    (hneighbors : ∀ x ∈ X, 2 ≤ (Y.filter (G.Adj x)).card) :
    let W := (univ : Finset (Fin n)).filter (fun v => Nonempty (WagnerChart G v))
    let B := (univ : Finset (Fin n)) \ W
    4*W.card + 4*X.card ≤ ∑ v ∈ B, G.degree v := by
  classical
  let W := (univ : Finset (Fin n)).filter (fun v => Nonempty (WagnerChart G v))
  let B := (univ : Finset (Fin n)) \ W
  have pressure := wagner_population_pressure G bad deletion
  change 4*W.card + (∑ v ∈ B, (B.filter (G.Adj v)).card) ≤
    ∑ v ∈ B, G.degree v at pressure
  have cross := internal_degree_sum_ge_twice_cross G B X Y hX hY hdis
  have lower := sum_le_sum (s := X) hneighbors
  rw [sum_const, Nat.nsmul_eq_mul] at lower
  change 4*W.card + 4*X.card ≤ ∑ v ∈ B, G.degree v
  omega

end
end DegreeEight

end WagnerCrossPressureSource


section NoFullClosing64Source

/- The no-full-degree branch at order64, without an additional structural
 assumption on the ambient K4-free graph. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support
open DegreeEight

set_option maxHeartbeats 1200000 in
theorem nofull64_impossible {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno13 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg12 : ∀ v, G.degree v ≤ 12)
    (hCedge : ∃ u v, C.Adj u v)
    (hCdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (hCdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hnofull : ∀ v, 0 < C.degree v → G.degree v < 12) : False := by
  classical
  let d (v : Fin n) := C.degree v
  let t (v : Fin n) := ((C.cliqueFinset 3).filter (fun s => v ∈ s)).card
  let W := univ.filter (fun v => Nonempty (WagnerChart C v))
  let X := univ.filter (fun v => d v=8 ∧ t v=12 ∧ v ∉ W)
  let L := univ.filter (fun v => d v=8 ∧ t v≤11)
  let B9 := univ.filter (fun v => d v=9)
  let B10 := univ.filter (fun v => d v=10)
  let B11 := univ.filter (fun v => d v=11)
  let Vc := univ.filter (fun v => 0<d v)
  have hC : C.CliqueFree 4 := hG.anti hCG
  have hCtri (a b) (hab : C.Adj a b) : ∃ z, C.Adj z a ∧ C.Adj z b := by
    obtain ⟨w,z,_,hwa,hwb,_⟩ := FullNeighborhood.double_common C hbad hdel a b hab
    exact ⟨w,hwa,hwb⟩
  have hlocal := nofull64_local_bounds hn G C hG hCG hno13 hdeg12 hCtri hCdeg hnofull
  have hd (v : Fin n) : d v=0 ∨ d v=8 ∨ d v=9 ∨ d v=10 ∨ d v=11 := by
    by_cases hv : C.degree v=0
    · exact Or.inl hv
    · have hpos : 0<C.degree v := by omega
      have hmin := hCdeg v hpos
      have hmax := (C.degree_le_of_le (v:=v) hCG).trans (Nat.le_of_lt_succ (hnofull v hpos))
      dsimp only [d]
      omega
  have hcap8 (v : Fin n) (hv : d v=8) : t v≤12 := by
    rw [show t v=(C.induce (C.neighborSet v)).edgeFinset.card from
      (link_edges_eq_incident_triangles C v).symm]
    exact bad_eight_edges_le_twelve ((C.card_neighborSet_eq_degree v).trans hv) _
      (link_triangle_free hC v) (core_link_not_near C hbad hdel v (by change 0<d v; omega))
  have hcaps (v : Fin n) : (d v=0 → t v=0) ∧ (d v=8 → t v≤12) ∧
      (d v=9 → t v≤14) ∧ (d v=10 → t v≤17) ∧ (d v=11 → t v≤21) := by
    refine ⟨?_,hcap8 v,?_,?_,?_⟩
    · intro hv
      have he : C.neighborFinset v=∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact hv)
      have hh := link_eq_twice_tri C v
      simp only [he,sum_empty] at hh
      change t v=0
      change 0=2*t v at hh
      omega
    · intro hv
      exact (hlocal v (by change 0<d v; omega)).2.1 hv
    · intro hv
      exact (hlocal v (by change 0<d v; omega)).2.2.1 hv
    · intro hv
      exact (hlocal v (by change 0<d v; omega)).2.2.2 hv
  have hW (v : Fin n) (hv : v ∈ W) : d v=8 ∧ t v=12 := by
    obtain ⟨chart⟩ := (mem_filter.mp hv).2
    exact ⟨chart.core_degree,chart.incident_triangles_twelve⟩
  have hW3 (v : Fin n) (hv : v ∈ W) (u : Fin n) (hu : u ∈ C.neighborFinset v) :
      3≤((C.neighborFinset v).filter (C.Adj u)).card := by
    obtain ⟨chart⟩ := (mem_filter.mp hv).2
    have hh := chart.link_cubic ⟨u,(C.mem_neighborFinset v u).mp hu⟩
    simpa only [link_degree_eq_filter] using hh.ge
  have hpart := population_eight_partition64 d t W hW hcap8
  have havg := nofull64_average hn G C hG hCG hno13 hdeg12 hCtri hCdens hCdeg hnofull
    W (fun v hv => (hW v hv).1) hW3
  have hfilter (k : ℕ) (hk : 0<k) : Vc.filter (fun v => d v=k)=univ.filter (fun v => d v=k) := by
    ext v
    simp only [Vc,mem_filter,mem_univ,true_and]
    omega
  change 8*(Vc.filter (fun v => d v=9)).card +15*(Vc.filter (fun v => d v=10)).card +
    23*(Vc.filter (fun v => d v=11)).card+W.card≤2*(Vc.filter (fun v => d v=8)).card at havg
  rw [hfilter 8 (by omega),hfilter 9 (by omega),hfilter 10 (by omega),hfilter 11 (by omega),hpart] at havg
  have hrank := population_active_rank64 d t hd hcaps (active_core_rank C hCdens)
  have hX (x : Fin n) (hx : x ∈ X) : C.degree x=8 ∧ t x=12 ∧ ¬Nonempty (WagnerChart C x) := by
    obtain ⟨_,hx8,hxt,hxW⟩ := mem_filter.mp hx
    exact ⟨hx8,hxt,fun hc => hxW (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩
  have hports := nofull64_ports hn G C hG hCG hno13 hdeg12 hC hbad hdel hCdeg hnofull X hX
  have hXB : X ⊆ univ \ W := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2.2⟩
  have hYB : B9 ⊆ univ \ W := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hw
    have h9 := (mem_filter.mp hy).2
    have h8 := (hW y hw).1
    omega
  have hXY : Disjoint X B9 := disjoint_left.mpr fun x hx hy => by
    have h8 := (hX x hx).1
    have h9 := (mem_filter.mp hy).2
    change d x=8 at h8
    omega
  have hpressure := wagner_population_cross_pressure C hbad hdel X B9 hXB hYB hXY hports.2
  have hwagner := population_wagner_bound64 d t W hd hW hcap8
    (by
      dsimp only [W,X,d] at hpressure ⊢
      convert hpressure using 1 <;> congr <;> exact Subsingleton.elim _ _)
  have hcount := population_active_count64 d hd
  obtain ⟨u,v,huv⟩ := hCedge
  have hpos : 0<Vc.card := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,
    (C.degree_pos_iff_exists_adj u).mpr ⟨v,huv⟩⟩⟩
  rw [hpart] at hcount
  apply nofull64_count_contradiction W.card X.card L.card B9.card B10.card B11.card
  · have hcount' : Vc.card=W.card+X.card+L.card+B9.card+B10.card+B11.card := by
      dsimp only [Vc,X,L,B9,B10,B11]
      convert hcount using 1 <;> congr
    omega
  · have havg' : 8*B9.card+15*B10.card+23*B11.card+W.card≤2*(W.card+X.card+L.card) := by
      dsimp only [B9,B10,B11,X,L]
      convert havg using 1 <;> congr
    omega
  · simpa only [L,B9,B10,B11] using hrank
  · simpa only [B9,d] using hports.1
  · dsimp only [X,L,B9,B10,B11]
    convert hwagner using 1 <;> congr

end FullNeighborhood.Case53Support

end NoFullClosing64Source


theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1.H2 := by
  exact FullNeighborhood.Case53Support.nofull64_impossible (n := 64) (by decide)
