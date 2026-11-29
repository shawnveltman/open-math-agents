import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1

-- Credit: @shawnveltman
/-!
This proof rules out an active degree-twelve vertex in the order-64 critical
core. It uses the parent reduction's rank and free-set lemmas and its credits
to @SanskarX10, @Exten298, @divmxnd0x, @tameraktasTU, and the other earlier
contributors. The two-regular link proof uses @FelixDou's component-coloring
lemma from the Hell–Zhu adaptable-coloring criterion.
-/


section ParentFoundationSource
/- Compact compatibility layer for the order-64 branches.  Definitions keep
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


section TightTwinIncidence64Source

/- A matched exterior support cannot meet twin feet more often than it
meets their two heads. -/
open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood

private theorem has_disjoint_supported_edges {V : Type} [DecidableEq V]
    (C : SimpleGraph V) (hC : C.CliqueFree 4) (v : V) (P : Finset V)
    (hP : ∀ u ∈ P, C.Adj v u) (hPne : P.Nonempty)
    (hcover : ∀ s ∈ P, ∃ u ∈ P, ∃ w ∈ P, C.Adj u w ∧ u ≠ s ∧ w ≠ s) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
      C.Adj a b ∧ C.Adj c d ∧ Disjoint ({a,b} : Finset V) {c,d} := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := hPne
  obtain ⟨a,ha,b,hb,hab,_,_⟩ := hcover i hi
  have inter (u w : V) (hu : u ∈ P) (hw : w ∈ P) (huw : C.Adj u w) :
      a=u ∨ a=w ∨ b=u ∨ b=w := by
    have hn := h a ha b hb u hu w hw hab huw
    by_contra! hn'
    apply hn
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with he|he <;> tauto
  obtain ⟨c,hc,d,hd,hcd,hca,hda⟩ := hcover a ha
  have hcdb : b=c ∨ b=d := by
    rcases inter c d hc hd hcd with h|h|h|h
    · exact (hca h.symm).elim
    · exact (hda h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨z,hz,hbz,hza⟩ : ∃ z ∈ P, C.Adj b z ∧ z ≠ a := by
    rcases hcdb with rfl|rfl
    · exact ⟨d,hd,hcd,hda⟩
    · exact ⟨c,hc,hcd.symm,hca⟩
  obtain ⟨j,hj,k,hk,hjk,hjb,hkb⟩ := hcover b hb
  obtain ⟨y,hy,hay,hyb⟩ : ∃ y ∈ P, C.Adj a y ∧ y ≠ b := by
    rcases inter j k hj hk hjk with rfl|rfl|h|h
    · exact ⟨k,hk,hjk,hkb⟩
    · exact ⟨j,hj,hjk.symm,hjb⟩
    · exact (hjb h.symm).elim
    · exact (hkb h.symm).elim
  have hn := h b hb z hz a ha y hy hbz hay
  have hyz : z = y := by
    by_contra hne
    apply hn
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [mem_insert,mem_singleton] at ht ht'
    rcases ht with rfl|rfl <;> rcases ht' with he|he
    · exact hab.ne he.symm
    · exact hyb he.symm
    · exact hza he
    · exact hne he
  subst y
  exact FullNeighborhood.Case53Support.not_four_clique hC (hP a ha) (hP b hb)
    (hP z hz) hab hay hbz

private theorem swaps_match_pair {V : Type} [DecidableEq V]
    (C : SimpleGraph V) (P : Finset V) {a b : V} (hab : C.Adj a b)
    (hP : P = {a,b}) :
    ∃ f : V ↪ V, ∀ u ∈ P, f u ∈ P ∧ C.Adj u (f u) := by
  refine ⟨(Equiv.swap a b).toEmbedding,?_⟩
  intro u hu
  rw [hP] at hu ⊢
  rcases Finset.mem_insert.mp hu with rfl | hu
  · simpa using hab
  · rw [Finset.mem_singleton] at hu
    subst u
    simpa using hab.symm

private theorem swaps_match_two_pairs {V : Type} [DecidableEq V]
    (C : SimpleGraph V) (P : Finset V) {a b c d : V}
    (hab : C.Adj a b) (hcd : C.Adj c d)
    (hd : Disjoint ({a,b} : Finset V) {c,d}) (hP : P = {a,b} ∪ {c,d}) :
    ∃ f : V ↪ V, ∀ u ∈ P, f u ∈ P ∧ C.Adj u (f u) := by
  classical
  have nd (x y : V) (hx : x ∈ ({a,b} : Finset V)) (hy : y ∈ ({c,d} : Finset V)) : x ≠ y := by
    rintro rfl
    exact Finset.disjoint_left.mp hd hx hy
  have hac : a ≠ c := nd a c (by simp) (by simp)
  have had : a ≠ d := nd a d (by simp) (by simp)
  have hbc : b ≠ c := nd b c (by simp) (by simp)
  have hbd : b ≠ d := nd b d (by simp) (by simp)
  refine ⟨((Equiv.swap a b).trans (Equiv.swap c d)).toEmbedding,?_⟩
  intro u hu
  rw [hP] at hu ⊢
  simp only [mem_union,mem_insert,mem_singleton] at hu
  rcases hu with (rfl|rfl)|(rfl|rfl)
  · simpa [Equiv.swap_apply_of_ne_of_ne,hbc,hbd] using hab
  · simpa [Equiv.swap_apply_of_ne_of_ne,hac,had] using hab.symm
  · simpa [Equiv.swap_apply_of_ne_of_ne,hac.symm,hbc.symm] using hcd
  · simpa [Equiv.swap_apply_of_ne_of_ne,had.symm,hbd.symm] using hcd.symm

theorem matched_support {V : Type} [DecidableEq V]
    (C : SimpleGraph V) (hC : C.CliqueFree 4) (v : V) (P : Finset V)
    (hP : ∀ u ∈ P, C.Adj v u)
    (hsize : P.card = 0 ∨ P.card = 2 ∨ P.card = 4)
    (htwo : P.card = 2 → ∃ u ∈ P, ∃ w ∈ P, C.Adj u w)
    (hfour : P.card = 4 → ∀ s ∈ P, ∃ u ∈ P, ∃ w ∈ P, C.Adj u w ∧ u ≠ s ∧ w ≠ s) :
    ∃ f : V ↪ V, ∀ u ∈ P, f u ∈ P ∧ C.Adj u (f u) := by
  classical
  rcases hsize with h0|h2|h4
  · exact ⟨Function.Embedding.refl V, by simp [Finset.card_eq_zero.mp h0]⟩
  · obtain ⟨u,hu,w,hw,huw⟩ := htwo h2
    have hsub : ({u,w} : Finset V) ⊆ P := by simp [insert_subset_iff,hu,hw]
    have he := eq_of_subset_of_card_le hsub (by simp [h2,Finset.card_pair huw.ne])
    exact swaps_match_pair C P huw he.symm
  · obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hdis⟩ :=
      has_disjoint_supported_edges C hC v P hP (Finset.card_pos.mp (by omega)) (hfour h4)
    have hsub : ({a,b} : Finset V) ∪ {c,d} ⊆ P := by simp [insert_subset_iff,ha,hb,hc,hd]
    have hcards := card_union_of_disjoint hdis
    rw [Finset.card_pair hab.ne, Finset.card_pair hcd.ne] at hcards
    have he := eq_of_subset_of_card_le hsub (by omega)
    exact swaps_match_two_pairs C P hab hcd hdis he.symm

theorem exterior_twin_incidence {V : Type} [DecidableEq V]
    (C : SimpleGraph V) (T X : Finset V) (p q a b : V)
    (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) (hab : a ≠ b)
    (htwins : ∀ u ∈ T, C.Adj p u ∨ C.Adj q u → u ∈ ({a,b} : Finset V))
    (hmatch : ∀ x ∈ X, ∃ f : V ↪ V, ∀ u ∈ T.filter (C.Adj x),
      f u ∈ T.filter (C.Adj x) ∧ C.Adj u (f u)) :
    (X.filter (C.Adj p)).card + (X.filter (C.Adj q)).card ≤
      (X.filter (C.Adj a)).card + (X.filter (C.Adj b)).card := by
  classical
  let I : Finset V := {p,q}
  let J : Finset V := {a,b}
  have hsum (K : Finset V) : (∑ u ∈ K, (X.filter (C.Adj u)).card) =
      ∑ x ∈ X, (K.filter (C.Adj x)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by rw [show C.Adj u x ↔ C.Adj x u from C.adj_comm u x]
  have hlocal (x : V) (hx : x ∈ X) : (I.filter (C.Adj x)).card ≤ (J.filter (C.Adj x)).card := by
    obtain ⟨f,hf⟩ := hmatch x hx
    apply card_le_card_of_injOn f _ f.injective.injOn
    intro u hu
    obtain ⟨huI,hxu⟩ := mem_filter.mp (show u ∈ I.filter (C.Adj x) from hu)
    have hI : u=p ∨ u=q := by simpa [I] using huI
    have huT : u ∈ T := hI.elim (fun h => h.symm ▸ hp) (fun h => h.symm ▸ hq)
    obtain ⟨hfilt,huadj⟩ := hf u (mem_filter.mpr ⟨huT,hxu⟩)
    obtain ⟨hfuT,hxfu⟩ := mem_filter.mp hfilt
    have hu' : C.Adj p (f u) ∨ C.Adj q (f u) := by
      rcases hI with rfl|rfl
      · exact Or.inl huadj
      · exact Or.inr huadj
    exact mem_filter.mpr ⟨htwins (f u) hfuT hu', hxfu⟩
  have h := Finset.sum_le_sum hlocal
  rw [← hsum I,← hsum J] at h
  simpa only [I,J,Finset.sum_pair hpq,Finset.sum_pair hab] using h

theorem tight_twin_degree_contradiction {n : ℕ}
    (G C : SimpleGraph (Fin n)) (hCG : C ≤ G) (v p q a b : Fin n)
    (hp : C.Adj v p) (hq : C.Adj v q) (ha : C.Adj v a) (hb : C.Adj v b)
    (hpq : p ≠ q) (hab : a ≠ b)
    (hdp : C.degree p = 8) (hdq : C.degree q = 8)
    (hda : C.degree a = 9) (hdb : C.degree b = 9)
    (hip : ((C.neighborFinset v).filter (C.Adj p)).card = 2)
    (hiq : ((C.neighborFinset v).filter (C.Adj q)).card = 2)
    (hia : ((C.neighborFinset v).filter (C.Adj a)).card = 4)
    (hib : ((C.neighborFinset v).filter (C.Adj b)).card = 4)
    (htwin : ∀ u ∈ C.neighborFinset v, C.Adj p u ∨ C.Adj q u →
      u ∈ ({a,b} : Finset (Fin n)))
    (hinside : ∀ u ∈ C.neighborFinset v, ∀ w ∈ G.neighborFinset v,
      C.Adj u w → w ∈ C.neighborFinset v)
    (hmatch : ∀ x ∈ (insert v (G.neighborFinset v))ᶜ,
      ∃ f : Fin n ↪ Fin n, ∀ u ∈ (C.neighborFinset v).filter (C.Adj x),
        f u ∈ (C.neighborFinset v).filter (C.Adj x) ∧ C.Adj u (f u)) :
    False := by
  classical
  let S := G.neighborFinset v
  let T := C.neighborFinset v
  let X := (insert v S)ᶜ
  have hXT : Disjoint X T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    exact (mem_compl.mp hx) (mem_insert_of_mem ((G.mem_neighborFinset v x).mpr
      (hCG ((C.mem_neighborFinset v x).mp ht))))
  have hcount (u : Fin n) (hu : C.Adj v u) :
      (X.filter (C.Adj u)).card + (T.filter (C.Adj u)).card + 1 = C.degree u := by
    let Y := (X.filter (C.Adj u)) ∪ (T.filter (C.Adj u))
    have heq : C.neighborFinset u = insert v Y := by
      ext w
      rw [C.mem_neighborFinset,mem_insert]
      change C.Adj u w ↔ w=v ∨ w ∈ Y
      constructor
      · intro huw
        by_cases h : w=v
        · exact Or.inl h
        · by_cases hS : w ∈ S
          · exact Or.inr (mem_union_right _ (mem_filter.mpr
              ⟨hinside u ((C.mem_neighborFinset v u).mpr hu) w hS huw,huw⟩))
          · exact Or.inr (mem_union_left _ (mem_filter.mpr
              ⟨mem_compl.mpr (fun hw => (mem_insert.mp hw).elim h hS),huw⟩))
      · rintro (rfl|hw)
        · exact hu.symm
        · exact (mem_union.mp hw).elim (fun hw => (mem_filter.mp hw).2)
            (fun hw => (mem_filter.mp hw).2)
    have hnot : v ∉ Y := by
      intro hv
      rcases mem_union.mp hv with h|h
      · exact mem_compl.mp (mem_filter.mp h).1 (mem_insert_self _ _)
      · exact C.notMem_neighborFinset_self v (mem_filter.mp h).1
    have hdj : Disjoint (X.filter (C.Adj u)) (T.filter (C.Adj u)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact Finset.disjoint_left.mp hXT (mem_filter.mp hz).1 (mem_filter.mp hz').1
    rw [← C.card_neighborFinset_eq_degree u,heq,card_insert_of_notMem hnot]
    exact congrArg (fun k : ℕ => k+1) (card_union_of_disjoint hdj).symm
  have hineq := exterior_twin_incidence C T X p q a b
    ((C.mem_neighborFinset v p).mpr hp) ((C.mem_neighborFinset v q).mpr hq)
    hpq hab htwin hmatch
  have hc₁ := hcount p hp
  have hc₂ := hcount q hq
  have hc₃ := hcount a ha
  have hc₄ := hcount b hb
  change (T.filter (C.Adj p)).card = 2 at hip
  change (T.filter (C.Adj q)).card = 2 at hiq
  change (T.filter (C.Adj a)).card = 4 at hia
  change (T.filter (C.Adj b)).card = 4 at hib
  omega

end FullNeighborhood

end TightTwinIncidence64Source


section TightPivot64Source

/- Equality in the weighted pivot count and its effect on bare edges. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Pivot

theorem pivot_count_tight {V : Type} [DecidableEq V] (S X : Finset V) (cost : V → ℕ)
    (can : V → V → Prop) [DecidableRel can]
    (low : ∀ x ∈ X, 2 ≤ cost x)
    (cover : ∀ x ∈ X, cost x ≤ 3 → ∃ s ∈ S, can x s)
    (capacity : ∀ s ∈ S, (X.filter fun x => can x s).card ≤ 2)
    (exclusive : ∀ x ∈ X, cost x = 2 → ∀ s ∈ S, can x s →
      (X.filter fun y => can y s).card ≤ 1)
    (heq : 4 * X.card = 2 * S.card + ∑ x ∈ X, cost x) :
    (∀ x ∈ X, cost x ≤ 4) ∧
    (∀ x ∈ X, cost x ≤ 3 → ∀ s ∈ S, ∀ t ∈ S, can x s → can x t → s = t) ∧
    (∀ s ∈ S, (∑ x ∈ X, if can x s then 4 - cost x else 0) = 2) := by
  let w (x : V) := 4 - cost x
  let a (x s : V) := if can x s then w x else 0
  have row (x) (hx : x ∈ X) : w x ≤ ∑ s ∈ S, a x s := by
    by_cases h : cost x ≤ 3
    · obtain ⟨s, hs, hu⟩ := cover x hx h
      have z := Finset.single_le_sum (f := a x) (fun _ (_ : _ ∈ S) => Nat.zero_le _) hs
      simpa [a, hu] using z
    · dsimp [w]
      omega
  have col (s) (hs : s ∈ S) : (∑ x ∈ X, a x s) ≤ 2 := by
    dsimp only [a]
    rw [← Finset.sum_filter]
    let F := X.filter fun x => can x s
    by_cases h : ∃ x ∈ F, cost x = 2
    · obtain ⟨x,hx,hc⟩ := h
      have xmem := mem_filter.mp hx
      have hcap := exclusive x xmem.1 hc s hs xmem.2
      have eq : F = {x} := (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
        (by simpa [F] using hcap)).symm
      change (∑ y ∈ F, w y) ≤ _
      simp [eq,w,hc]
    · push Not at h
      have lim : ∀ x ∈ F, w x ≤ 1 := by
        intro x hx
        have l := low x (mem_filter.mp hx).1
        have k := h x hx
        dsimp [w]
        omega
      change (∑ x ∈ F, w x) ≤ _
      calc
        _ ≤ ∑ _x ∈ F, 1 := Finset.sum_le_sum lim
        _ ≤ 2 := by simpa [F] using capacity s hs
  have rowTotals := Finset.sum_le_sum row
  have colTotals := Finset.sum_le_sum col
  have swap : (∑ x ∈ X, ∑ s ∈ S, a x s) = ∑ s ∈ S, ∑ x ∈ X, a x s :=
    Finset.sum_comm
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at colTotals
  have individual (x : V) (_hx : x ∈ X) : 4 ≤ w x + cost x := by
    dsimp [w]
    omega
  have total := Finset.sum_le_sum individual
  simp only [Finset.sum_const, Finset.sum_add_distrib, Nat.nsmul_eq_mul] at total
  have weights : (∑ x ∈ X, w x) = 2 * S.card := by omega
  have rowValue : (∑ x ∈ X, ∑ s ∈ S, a x s) = 2 * S.card := by omega
  have rowsExact (x : V) (hx : x ∈ X) : w x = ∑ s ∈ S, a x s := by
    by_contra h
    have hs := Finset.sum_lt_sum row ⟨x,hx,lt_of_le_of_ne (row x hx) h⟩
    omega
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_contra! h
    have hx' : 4 < w x + cost x := by omega
    have hs := Finset.sum_lt_sum individual ⟨x,hx,hx'⟩
    simp only [Finset.sum_const,Finset.sum_add_distrib,Nat.nsmul_eq_mul] at hs
    omega
  · intro x hx hcost s hs t ht hxs hxt
    by_contra hne
    have eq := rowsExact x hx
    have hs' : ({s,t} : Finset V) ⊆ S :=
      insert_subset_iff.mpr ⟨hs,singleton_subset_iff.mpr ht⟩
    have hmul : 2 * w x ≤ ∑ u ∈ S, a x u := by
      calc
        2 * w x = ∑ u ∈ ({s,t} : Finset V), a x u := by
          rw [sum_pair hne]
          simp [a,hxs,hxt,two_mul]
        _ ≤ _ := Finset.sum_le_sum_of_subset hs'
    have hp : 0 < w x := by dsimp [w]; omega
    omega
  · intro s hs
    change (∑ x ∈ X, a x s) = 2
    by_contra h
    have ht := Finset.sum_lt_sum col ⟨s,hs,lt_of_le_of_ne (col s hs) h⟩
    simp only [Finset.sum_const,Nat.nsmul_eq_mul] at ht
    omega

end Erdos151Pivot

namespace Clique151Pivot

variable {V : Type} {G : SimpleGraph V} {S X : Finset V}

def BareSatellite {V : Type} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop :=
  Bare G x s ∧ ∀ t ∈ S, G.Adj x t → t = s

private theorem pivot_of_independent_remainder (hS : Good G S) {x s : V} (hxs : G.Adj x s)
    (hn : ∀ a ∈ S.erase s, ¬ Bare G x a)
    (hi : ∀ a ∈ S.erase s, ∀ b ∈ S.erase s, G.Adj x a → G.Adj x b → ¬ G.Adj a b) :
    pivot G S x s := by
  refine ⟨hxs, (good_insert_iff G _ _).mpr ⟨?_,hn,hi⟩⟩
  exact ⟨fun a ha b hb c hc => hS.1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    c (mem_of_mem_erase hc), fun a ha b hb => hS.2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩

theorem satellite_support_and_cost (hS : Good G S) {x s : V} (hs : s ∈ S)
    (h : BareSatellite G S x s) : pivot G S x s ∧ cost G S x = 2 := by
  have hp := pivot_of_independent_remainder hS h.1.1
    (fun a ha hb => (ne_of_mem_erase ha) (h.2 a (mem_of_mem_erase ha) hb.1))
    (fun a ha _ _ hxa => ((ne_of_mem_erase ha) (h.2 a (mem_of_mem_erase ha) hxa)).elim)
  have hN : S.filter (G.Adj x) = {s} := by
    ext u
    simp only [mem_filter,mem_singleton]
    exact ⟨fun hu => h.2 u hu.1 hu.2, fun he => he.symm ▸ ⟨hs,h.1.1⟩⟩
  have hB : S.filter (Bare G x) = {s} := by
    ext u
    simp only [mem_filter,mem_singleton]
    exact ⟨fun hu => h.2 u hu.1 hu.2.1, fun he => he.symm ▸ ⟨hs,h.1⟩⟩
  exact ⟨hp, by simp [cost,hN,hB]⟩

private theorem cost_two_is_satellite (hS : Good G S) {x s : V}
    (hs : s ∈ S) (px : pivot G S x s) (hc : cost G S x = 2)
    (unique : ∀ i ∈ S, ∀ j ∈ S, pivot G S x i → pivot G S x j → i = j) :
    BareSatellite G S x s := by
  let A := S.filter (G.Adj x)
  let B := S.filter (Bare G x)
  change A.card + B.card = 2 at hc
  have sA : s ∈ A := mem_filter.mpr ⟨hs,px.1⟩
  have hApos := card_pos.mpr ⟨s,sA⟩
  by_cases hb : B.card = 0
  · have noBare (u : V) (hu : u ∈ S) : ¬ Bare G x u := by
      intro h
      have huB : u ∈ B := mem_filter.mpr ⟨hu,h⟩
      exact (notMem_empty u) (card_eq_zero.mp hb ▸ huB)
    obtain ⟨a,b,hab,hA⟩ := card_eq_two.mp (show A.card = 2 by omega)
    have ha : a ∈ A := by rw [hA]; simp
    have hb' : b ∈ A := by rw [hA]; simp
    have piv (i j : V) (hi : i ∈ A) (hpair : A = {i,j}) : pivot G S x i := by
      apply pivot_of_independent_remainder hS (mem_filter.mp hi).2
        (fun a ha => noBare a (mem_of_mem_erase ha))
      intro u hu w hw hxu hxw adj
      have each (t : V) (ht : t ∈ S.erase i) (hxt : G.Adj x t) : t = j := by
        have htA : t ∈ A := mem_filter.mpr ⟨mem_of_mem_erase ht,hxt⟩
        rw [hpair] at htA
        simpa [ne_of_mem_erase ht] using htA
      exact adj.ne ((each u hu hxu).trans (each w hw hxw).symm)
    have hBpair : A = {b,a} := by simpa [Finset.pair_comm] using hA
    exact (hab (unique a (mem_filter.mp ha).1 b (mem_filter.mp hb').1
      (piv a b ha hA) (piv b a hb' hBpair))).elim
  · have hAc : A.card = 1 := by omega
    have hBc : B.card = 1 := by omega
    have nset : A = {s} := (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr sA)
      (by simp [hAc])).symm
    have hle : B ⊆ A := fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    have bset : B = A := Finset.eq_of_subset_of_card_le hle (by omega)
    have sb : s ∈ B := by rw [bset,nset]; simp
    exact ⟨(mem_filter.mp sb).2, fun t ht hxt =>
      mem_singleton.mp (nset ▸ (mem_filter.mpr ⟨ht,hxt⟩ : t ∈ A))⟩

private theorem cost_three_singleton (G : SimpleGraph V) (hg : G.CliqueFree 4)
    (hS : Good G S) (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x s : V} (hx : x ∈ X) (hs : s ∈ S) (px : pivot G S x s) (hc : cost G S x = 3)
    (unique : ∀ i ∈ S, ∀ j ∈ S, pivot G S x i → pivot G S x j → i = j) :
    X.filter (pivot G S · s) = {x} := by
  apply Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    by_contra hne
    obtain ⟨hy,py⟩ := mem_filter.mp hy
    have hxy := co_pivot_adj G hd hm hx hy (fun he => hne (mem_singleton.mpr he.symm)) hs px py
    obtain ⟨z,hz,hxz,hyz⟩ :=
      co_pivot_link G hd hm hx hy (fun he => hne (mem_singleton.mpr he.symm)) hs px py
    have hzn := mem_of_mem_erase hz
    have hzs := ne_of_mem_erase hz
    have nobare (a : V) (ha : a ∈ S) : ¬ Bare G x a := by
      intro hbare
      by_cases h : a = s
      · subst a
        exact hbare.2 ⟨y,hxy.symm,py.1⟩
      · exact ((good_insert_iff G _ _).mp px.2).2.1 a (mem_erase.mpr ⟨h,ha⟩) hbare
    have hsz : ¬ G.Adj s z := fun e => not_four_clique hg hxy px.1 hxz py.1 hyz e
    let A := S.filter (G.Adj x)
    have hB : S.filter (Bare G x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact nobare
    change A.card + (S.filter (Bare G x)).card = 3 at hc
    have hAc : A.card = 3 := by simpa [hB] using hc
    have sA : s ∈ A := mem_filter.mpr ⟨hs,px.1⟩
    have zA : z ∈ A := mem_filter.mpr ⟨hzn,hxz⟩
    obtain ⟨t,tA,tnew⟩ : ∃ t ∈ A, t ∉ ({s,z} : Finset V) := by
      by_contra! hall
      have hle := card_le_card (show A ⊆ ({s,z} : Finset V) from hall)
      rw [hAc,card_pair hzs.symm] at hle
      omega
    have hts : t ≠ s := fun he => tnew (by simp [he])
    have hAset : A = {t,s,z} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · exact insert_subset_iff.mpr ⟨tA,insert_subset_iff.mpr
          ⟨sA,singleton_subset_iff.mpr zA⟩⟩
      · rw [hAc,card_insert_of_notMem tnew,card_pair hzs.symm]
    have tp : pivot G S x t := by
      apply pivot_of_independent_remainder hS (mem_filter.mp tA).2
        (fun a ha => nobare a (mem_of_mem_erase ha))
      intro u hu w hw hxu hxw edge
      have each (a : V) (ha : a ∈ S.erase t) (hxa : G.Adj x a) : a = s ∨ a = z := by
        have aA : a ∈ A := mem_filter.mpr ⟨mem_of_mem_erase ha,hxa⟩
        rw [hAset] at aA
        simpa [ne_of_mem_erase ha] using aA
      rcases each u hu hxu with rfl|rfl <;> rcases each w hw hxw with rfl|rfl
      · exact edge.ne rfl
      · exact hsz edge
      · exact hsz edge.symm
      · exact edge.ne rfl
    exact hts (unique t (mem_filter.mp tA).1 s hs tp px)
  · have h := card_le_card (show ({x} : Finset V) ⊆ X.filter (pivot G S · s) from
      singleton_subset_iff.mpr (mem_filter.mpr ⟨hx,px⟩))
    exact h

theorem tight_bare_satellites (G : SimpleGraph V) (hg : G.CliqueFree 4)
    (hS : Good G S) (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    (heq : 4 * X.card = 2 * S.card + ∑ x ∈ X, cost G S x) :
    (∀ x ∈ X, cost G S x = 2 ∨ cost G S x = 4) ∧
    (∀ x ∈ X, cost G S x = 2 → ∃ s ∈ S, BareSatellite G S x s) ∧
    (∀ s ∈ S, ∃! x, x ∈ X ∧ BareSatellite G S x s) := by
  have fails (x : V) (hx : x ∈ X) : ¬ Good G (insert x S) := by
    intro hgood
    have le := hm _ hgood
    rw [card_insert_of_notMem (fun h => disjoint_left.mp hd h hx)] at le
    omega
  have hlow (x : V) (hx : x ∈ X) :=
    low_and_cover hS (fails x hx)
  have bound (x : V) (hx : x ∈ X) : 2 ≤ cost G S x := (hlow x hx).1
  have covers (x : V) (hx : x ∈ X) (hc : cost G S x ≤ 3) :
      ∃ s ∈ S, pivot G S x s := (hlow x hx).2 hc
  obtain ⟨leFour,uniquePiv,cols⟩ := Erdos151Pivot.pivot_count_tight S X (cost G S) (pivot G S)
    bound covers (fun s hs => fiber_cap G hg hd hm hs)
    (fun x hx hc s hs px => fiber_exclusive G hg hS hd hm hx hc hs px) heq
  have noThree (x : V) (hx : x ∈ X) : cost G S x ≠ 3 := by
    intro hc
    obtain ⟨s,hs,px⟩ := covers x hx hc.le
    have hf := cost_three_singleton G hg hS hd hm hx hs px hc (uniquePiv x hx hc.le)
    have hcol := cols s hs
    rw [← Finset.sum_filter, hf] at hcol
    simp [hc] at hcol
  have types (x : V) (hx : x ∈ X) : cost G S x = 2 ∨ cost G S x = 4 := by
    have h1 := bound x hx
    have h2 := leFour x hx
    have h3 := noThree x hx
    omega
  have satellite (x : V) (hx : x ∈ X) (hc : cost G S x = 2) (s : V) (hs : s ∈ S)
      (px : pivot G S x s) : BareSatellite G S x s :=
    cost_two_is_satellite hS hs px hc (uniquePiv x hx (by rw [hc]; omega))
  refine ⟨types,?_,?_⟩
  · intro x hx hc
    obtain ⟨s,hs,px⟩ := covers x hx (by rw [hc]; omega)
    exact ⟨s,hs,satellite x hx hc s hs px⟩
  · intro s hs
    obtain ⟨x,hx,hc,px⟩ : ∃ x ∈ X, cost G S x = 2 ∧ pivot G S x s := by
      by_contra h
      have hz (x : V) (hx : x ∈ X) :
          (if pivot G S x s then (4 - cost G S x) else 0) = 0 := by
        rcases types x hx with hc|hc
        · have hp : ¬ pivot G S x s := fun p => h ⟨x,hx,hc,p⟩
          simp [hp]
        · simp [hc]
      have hh := cols s hs
      rw [Finset.sum_congr rfl hz] at hh
      simp at hh
    refine ⟨x,⟨hx,satellite x hx hc s hs px⟩,?_⟩
    intro y hy
    have py := (satellite_support_and_cost hS hs hy.2).1
    exact (Finset.card_le_one.mp (fiber_exclusive G hg hS hd hm hx hc hs px))
      y (mem_filter.mpr ⟨hy.1,py⟩) x (mem_filter.mpr ⟨hx,px⟩)

theorem tight_pivots_are_satellites (G : SimpleGraph V) (hg : G.CliqueFree 4)
    (hS : Good G S) (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    (heq : 4 * X.card = 2 * S.card + ∑ x ∈ X, cost G S x)
    {s x : V} (hs : s ∈ S) (hx : x ∈ X) (hp : pivot G S x s) :
    BareSatellite G S x s := by
  obtain ⟨y,⟨hy,hsat⟩,_⟩ := (tight_bare_satellites G hg hS hd hm heq).2.2 s hs
  obtain ⟨py,hc⟩ := satellite_support_and_cost hS hs hsat
  have he := (Finset.card_le_one.mp (fiber_exclusive G hg hS hd hm hy hc hs py))
    x (mem_filter.mpr ⟨hx,hp⟩) y (mem_filter.mpr ⟨hy,py⟩)
  exact he.symm ▸ hsat

noncomputable def supportedNeighbors {V : Type} (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter (fun s => G.Adj x s ∧ ¬ Bare G x s)

/-- Equality leaves zero, two adjacent, or four supported neighbors.
In the four-neighbor case, deleting any one of them leaves an edge. -/
theorem tight_exterior_support (G : SimpleGraph V) (hg : G.CliqueFree 4)
    (hS : Good G S) (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    (heq : 4 * X.card = 2 * S.card + ∑ x ∈ X, cost G S x)
    (x : V) (hx : x ∈ X) :
    let N := supportedNeighbors G S x
    N.card = 0 ∨
      (N.card = 2 ∧ ∀ a ∈ N, ∀ b ∈ N, a ≠ b → G.Adj a b) ∨
      (N.card = 4 ∧ ∀ s ∈ N, ∃ a ∈ N.erase s, ∃ b ∈ N.erase s, G.Adj a b) := by
  let A := S.filter (G.Adj x)
  let B := S.filter (Bare G x)
  let N := supportedNeighbors G S x
  change N.card = 0 ∨
    (N.card = 2 ∧ ∀ a ∈ N, ∀ b ∈ N, a ≠ b → G.Adj a b) ∨
    (N.card = 4 ∧ ∀ s ∈ N, ∃ a ∈ N.erase s, ∃ b ∈ N.erase s, G.Adj a b)
  have hsats := tight_bare_satellites G hg hS hd hm heq
  rcases hsats.1 x hx with htwo | hfour
  · obtain ⟨s,_,hsat⟩ := hsats.2.1 x hx htwo
    apply Or.inl
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro u hu ⟨hadj,hn⟩
    exact hn ((hsat.2 u hu hadj).symm ▸ hsat.1)
  have hnoExpensive (s : V) (hs : s ∈ S) : ¬ pivot G S x s := by
    intro hp
    have hsat := tight_pivots_are_satellites G hg hS hd hm heq hs hx hp
    have ht := (satellite_support_and_cost hS hs hsat).2
    omega
  have hsub : B ⊆ A := fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have hdiff : N = A \ B := by
    ext t
    simp only [N,supportedNeighbors, A,B,mem_filter,mem_sdiff]
    tauto
  have hbalance : N.card + B.card = A.card := by
    rw [hdiff]
    exact card_sdiff_add_card_eq_card hsub
  change A.card + B.card = 4 at hfour
  have possibilities : N.card = 0 ∨ N.card = 2 ∨ N.card = 4 := by omega
  rcases possibilities with hzero | htwo | hnFour
  · exact Or.inl hzero
  · right
    left
    refine ⟨htwo,fun a ha b hb hab => ?_⟩
    by_contra hab'
    obtain ⟨s,hsB⟩ : B.Nonempty := card_pos.mp (by omega)
    have hB : B = {s} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr hsB) (by simp; omega)).symm
    have hN : N = {a,b} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩) (by rw [htwo,card_pair hab])).symm
    have hbare (u : V) (hu : u ∈ S.erase s) : ¬ Bare G x u := by
      intro hf
      have huB : u ∈ B := mem_filter.mpr ⟨mem_of_mem_erase hu,hf⟩
      exact (ne_of_mem_erase hu) (mem_singleton.mp (hB ▸ huB))
    apply hnoExpensive s (mem_filter.mp hsB).1
    apply pivot_of_independent_remainder hS (mem_filter.mp hsB).2.1 hbare
    intro u hu w hw hxu hxw hadj
    have each (z : V) (hz : z ∈ S.erase s) (hxz : G.Adj x z) : z = a ∨ z = b := by
      have h : z ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hz,hxz,hbare z hz⟩
      rw [hN] at h
      simpa only [mem_insert,mem_singleton] using h
    rcases each u hu hxu with rfl | rfl <;> rcases each w hw hxw with rfl | rfl
    · exact hadj.ne rfl
    · exact hab' hadj
    · exact hab' hadj.symm
    · exact hadj.ne rfl
  · right
    right
    refine ⟨hnFour,fun s hs => ?_⟩
    by_contra! hn
    have hB : B = ∅ := card_eq_zero.mp (by omega)
    have nobare (u : V) (hu : u ∈ S) : ¬ Bare G x u := by
      intro hf
      have huB : u ∈ B := mem_filter.mpr ⟨hu,hf⟩
      exact (notMem_empty u) (hB ▸ huB)
    apply hnoExpensive s (mem_filter.mp hs).1
    apply pivot_of_independent_remainder hS (mem_filter.mp hs).2.1
      (fun a ha => nobare a (mem_of_mem_erase ha))
    intro u hu w hw hxu hxw
    have each (z : V) (hz : z ∈ S.erase s) (hxz : G.Adj x z) : z ∈ N.erase s :=
      mem_erase.mpr ⟨ne_of_mem_erase hz,mem_filter.mpr
        ⟨mem_of_mem_erase hz,hxz,nobare z (mem_of_mem_erase hz)⟩⟩
    exact hn u (each u hu hxu) w (each w hw hxw)


end Clique151Pivot

end TightPivot64Source


section NeighborCoreCostSource

/- The full-degree pivot estimate with actual neighbor core degrees retained. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood

theorem cost_upper_neighbor_core {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 12) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    (∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + (∑ u ∈ C.neighborFinset v, C.degree u) + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264 + C.degree v := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  let T := C.neighborFinset v
  let B (a b : Fin n) := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  change (∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (B x)).card)) +
    (∑ u ∈ S, (S.filter (G.Adj u)).card) + (∑ u ∈ C.neighborFinset v, C.degree u) + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264 + C.degree v
  have hbcomm (a b : Fin n) : B a b ↔ B b a := by
    constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm,fun ⟨z,h₁,h₂⟩ => h' ⟨z,h₂,h₁⟩⟩
  have htranspose (f : Fin n → Fin n → Prop) [DecidableRel f] (hs : ∀ x y, f x y ↔ f y x) :
      (∑ x ∈ X, (S.filter (f x)).card) = ∑ s ∈ S, (X.filter (f s)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [hs x s]
  rw [sum_add_distrib,htranspose G.Adj (G.adj_comm),htranspose B hbcomm,←sum_add_distrib,←sum_add_distrib]
  let f (u : Fin n) := (X.filter (G.Adj u)).card + (X.filter (B u)).card + (S.filter (G.Adj u)).card
  change (∑ u ∈ S, f u) + (∑ u ∈ C.neighborFinset v, C.degree u) + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card ≤ 264 + C.degree v
  have hs : S.card = 12 := (G.card_neighborFinset_eq_degree v).trans hd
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
  have h20 (u : Fin n) (hu : u ∈ S) : f u ≤ 22 := by
    have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    have := card_le_card hsub
    have := hmax u hu
    have := hdeg u
    dsimp [f]
    omega
  have h13 (u : Fin n) (hu : u ∈ T) : f u + (if G.degree u < 12 then 2 else 0) + C.degree u ≤ 23 := by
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
  have twocount : (∑ u ∈ T, if G.degree u < 12 then 2 else 0) =
      2 * (T.filter fun u => G.degree u < 12).card := by
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [sum_add_distrib,sum_add_distrib,twocount] at h1
  have htc := card_le_card hTS
  simp [hs,ht,card_sdiff_of_subset hTS] at h1 h2 htc
  change _ + _ + (∑ u ∈ T, C.degree u) + 2 * (T.filter fun u => G.degree u < 12).card ≤ 264 + C.degree v
  omega

end FullNeighborhood

end NeighborCoreCostSource


section FullPivotSaturation64Source

/- Equality in the full-pivot upper cost bound identifies all supported edges. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood

private theorem pointwise_eq_of_sum_eq {V : Type} (S : Finset V) (f g : V → ℕ)
    (hle : ∀ v ∈ S, f v ≤ g v) (hsum : (∑ v ∈ S,f v) = ∑ v ∈ S,g v)
    (v : V) (hv : v ∈ S) : f v = g v := by
  by_contra hne
  have hlt := sum_lt_sum hle ⟨v,hv,lt_of_le_of_ne (hle v hv) hne⟩
  omega

theorem cost_upper_neighbor_core_saturation {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 12)
    (heq :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    (∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + (∑ u ∈ C.neighborFinset v, C.degree u) + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card = 264 + C.degree v) :
    ∀ u ∈ G.neighborFinset v, ∀ x ∈ (insert v (G.neighborFinset v))ᶜ,
      G.Adj u x → ¬ Clique151Pivot.Bare G u x → C.Adj v u ∧ C.Adj u x := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  let T := C.neighborFinset v
  let B (a b : Fin n) := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  change (∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (B x)).card)) +
    (∑ u ∈ S, (S.filter (G.Adj u)).card) + (∑ u ∈ C.neighborFinset v, C.degree u) + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card = 264 + C.degree v at heq
  have hbcomm (a b : Fin n) : B a b ↔ B b a := by
    constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm,fun ⟨z,h₁,h₂⟩ => h' ⟨z,h₂,h₁⟩⟩
  have htranspose (f : Fin n → Fin n → Prop) [DecidableRel f] (hs : ∀ x y, f x y ↔ f y x) :
      (∑ x ∈ X, (S.filter (f x)).card) = ∑ s ∈ S, (X.filter (f s)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [hs x s]
  rw [sum_add_distrib,htranspose G.Adj (G.adj_comm),htranspose B hbcomm,←sum_add_distrib,←sum_add_distrib] at heq
  let f (u : Fin n) := (X.filter (G.Adj u)).card + (X.filter (B u)).card + (S.filter (G.Adj u)).card
  change (∑ u ∈ S, f u) + (∑ u ∈ C.neighborFinset v, C.degree u) + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card = 264 + C.degree v at heq
  have hs : S.card = 12 := (G.card_neighborFinset_eq_degree v).trans hd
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
  have h20 (u : Fin n) (hu : u ∈ S) : f u ≤ 22 := by
    have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    have := card_le_card hsub
    have := hmax u hu
    have := hdeg u
    dsimp [f]
    omega
  have h13 (u : Fin n) (hu : u ∈ T) : f u + (if G.degree u < 12 then 2 else 0) + C.degree u ≤ 23 := by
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
  have h1 := sum_le_sum (fun u (hu : u ∈ T) => h13 u hu)
  have h2 := sum_le_sum (fun u (hu : u ∈ S \ T) => h20 u (mem_sdiff.mp hu).1)
  have twocount : (∑ u ∈ T, if G.degree u < 12 then 2 else 0) =
      2 * (T.filter fun u => G.degree u < 12).card := by
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  have h1exp := h1
  rw [sum_add_distrib,sum_add_distrib,twocount] at h1exp
  rw [←sum_sdiff hTS] at heq
  change (∑ u ∈ S \ T, f u) + (∑ u ∈ T, f u) +
    (∑ u ∈ T, C.degree u) + 2 * (T.filter (fun u => G.degree u < 12)).card =
      264 + C.degree v at heq
  have htc := card_le_card hTS
  have h2exp := h2
  simp only [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset hTS,hs,ht] at h1exp h2exp htc
  have hs1 : (∑ u ∈ T, (f u + (if G.degree u < 12 then 2 else 0) + C.degree u)) =
      ∑ _u ∈ T, (23 : ℕ) := by
    rw [sum_add_distrib,sum_add_distrib,twocount]
    simp only [sum_const,Nat.nsmul_eq_mul,ht]
    omega
  have hs2 : (∑ u ∈ S \ T, f u) = ∑ _u ∈ S \ T, (22 : ℕ) := by
    simp only [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset hTS,hs,ht]
    omega
  intro u hu x hx hadj hnb
  change u ∈ S at hu
  change x ∈ X at hx
  by_cases huT : u ∈ T
  · have he := pointwise_eq_of_sum_eq T _ (fun _ => 23) h13 hs1 u huT
    have hdis : Disjoint (C.neighborFinset u) (X.filter (B u)) := by
      apply Finset.disjoint_left.mpr
      intro y hyC hyB
      obtain ⟨z,_,_,hz₁,hz₂,_,_⟩ := htri u y ((C.mem_neighborFinset _ _).mp hyC)
      exact (mem_filter.mp hyB).2.2 ⟨z,hCG hz₁,hCG hz₂⟩
    have hsub : C.neighborFinset u ∪ X.filter (B u) ⊆ G.neighborFinset u := by
      intro y hy
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_union.mp hy with hy | hy
      · exact hCG ((C.mem_neighborFinset _ _).mp hy)
      · exact (mem_filter.mp hy).2.1
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hcard
    have hm := hmax u hu
    have hg := hdeg u
    have heCard : C.degree u + (X.filter (B u)).card = G.degree u := by
      dsimp [f] at he
      split_ifs at he <;> omega
    have hunion : C.neighborFinset u ∪ X.filter (B u) = G.neighborFinset u := by
      apply eq_of_subset_of_card_le hsub
      rw [card_union_of_disjoint hdis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,heCard]
    have hmem : x ∈ C.neighborFinset u ∪ X.filter (B u) := by
      rw [hunion]
      exact (G.mem_neighborFinset _ _).mpr hadj
    rcases mem_union.mp hmem with hC | hB
    · exact ⟨(C.mem_neighborFinset _ _).mp huT, (C.mem_neighborFinset _ _).mp hC⟩
    · exact (hnb (mem_filter.mp hB).2).elim
  · have he := pointwise_eq_of_sum_eq (S \ T) f (fun _ => 22)
      (fun z hz => h20 z (mem_sdiff.mp hz).1) hs2 u (mem_sdiff.mpr ⟨hu,huT⟩)
    have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    have hc := card_le_card hsub
    have hm := hmax u hu
    have hg := hdeg u
    have heCard : (X.filter (B u)).card = (X.filter (G.Adj u)).card := by
      dsimp [f] at he
      omega
    have heSet : X.filter (B u) = X.filter (G.Adj u) := eq_of_subset_of_card_le hsub heCard.ge
    have hb : x ∈ X.filter (B u) := by rw [heSet]; exact mem_filter.mpr ⟨hx,hadj⟩
    exact (hnb (mem_filter.mp hb).2).elim


theorem link_sum_saturation {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (S T : Finset (Fin n)) (hTS : T ⊆ S)
    (heq : (∑ u ∈ T, (T.filter (C.Adj u)).card) =
      ∑ u ∈ S, (S.filter (G.Adj u)).card) :
    ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → u ∈ T ∧ w ∈ T ∧ C.Adj u w := by
  classical
  let f (u : Fin n) := if u ∈ T then (T.filter (C.Adj u)).card else 0
  have hsub (u : Fin n) : T.filter (C.Adj u) ⊆ S.filter (G.Adj u) := by
    intro w hw
    exact mem_filter.mpr ⟨hTS (mem_filter.mp hw).1,hCG (mem_filter.mp hw).2⟩
  have hle (u : Fin n) (_ : u ∈ S) : f u ≤ (S.filter (G.Adj u)).card := by
    dsimp [f]
    split_ifs
    · exact card_le_card (hsub u)
    · exact Nat.zero_le _
  have hsum : (∑ u ∈ S, f u) = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    calc
      _ = ∑ u ∈ T, f u := (sum_subset hTS (fun u _ hu => by simp [f,hu])).symm
      _ = ∑ u ∈ T, (T.filter (C.Adj u)).card := sum_congr rfl (fun u hu => by simp [f,hu])
      _ = _ := heq
  intro u hu w hw hadj
  have he := pointwise_eq_of_sum_eq S f (fun u => (S.filter (G.Adj u)).card) hle hsum u hu
  have hwG : w ∈ S.filter (G.Adj u) := mem_filter.mpr ⟨hw,hadj⟩
  have huT : u ∈ T := by
    by_contra hn
    have hp := card_pos.mpr (show (S.filter (G.Adj u)).Nonempty from ⟨w,hwG⟩)
    simp only [f,hn,↓reduceIte] at he
    omega
  have heCard : (T.filter (C.Adj u)).card = (S.filter (G.Adj u)).card := by
    simpa only [f,huT,↓reduceIte] using he
  have heSet := eq_of_subset_of_card_le (hsub u) heCard.ge
  have hwC : w ∈ T.filter (C.Adj u) := by rw [heSet]; exact hwG
  exact ⟨huT,(mem_filter.mp hwC).1,(mem_filter.mp hwC).2⟩


theorem full_pivot_tight64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 12)
    (htight : 2*((C.cliqueFinset 3).filter (fun t => v ∈ t)).card + 7*C.degree v +
      (∑ u ∈ C.neighborFinset v, (C.degree u - 8)) +
      2*((C.neighborFinset v).filter (fun u => G.degree u < 12)).card = 84) :
    let S := G.neighborFinset v
    let T := C.neighborFinset v
    let X := (insert v S)ᶜ
    n = 64 ∧
    4*X.card = 2*S.card + (∑ x ∈ X, Clique151Pivot.cost G S x) ∧
    (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → u ∈ T ∧ w ∈ T ∧ C.Adj u w) ∧
    (∀ u ∈ S, ∀ x ∈ X,
      (G.Adj x u ∧ ¬ Clique151Pivot.Bare G x u) ↔ (C.Adj v u ∧ C.Adj x u)) := by
  classical
  let S := G.neighborFinset v
  let T := C.neighborFinset v
  let X := (insert v S)ᶜ
  let total := ∑ x ∈ X, ((S.filter (G.Adj x)).card +
    (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card)
  let r := (T.filter (fun u => G.degree u < 12)).card
  have hST : T ⊆ S := fun _ ha =>
    (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp ha))
  have hint : (∑ u ∈ T, (T.filter (C.Adj u)).card) ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    calc
      _ ≤ ∑ u ∈ T, (S.filter (G.Adj u)).card :=
        sum_le_sum fun u _ => card_le_card (fun _ h =>
          mem_filter.mpr ⟨hST (mem_filter.mp h).1,hCG (mem_filter.mp h).2⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Nat.zero_le _)
  have hcard : X.card = n-13 := by
    simp [X,card_compl,S,hd]
    omega
  have hS : S.card = 12 := (G.card_neighborFinset_eq_degree v).trans hd
  have hl := Clique151Pivot.neighborhood_cost_lower_general G hg hno v hd
  have hu := cost_upper_neighbor_core G C hCG hdeg hcore htri v hd
  change 4*X.card ≤ 24+total at hl
  change total + (∑ u ∈ S, (S.filter (G.Adj u)).card) +
    (∑ u ∈ T, C.degree u) + 2*r ≤ 264+C.degree v at hu
  have hsumcore : (∑ u ∈ T, C.degree u) =
      (∑ u ∈ T, (C.degree u - 8)) + 8*C.degree v := by
    have per (u) (hu : u ∈ T) : C.degree u = (C.degree u - 8) + 8 := by
      have hpos := (C.degree_pos_iff_exists_adj u).mpr
        ⟨v,((C.mem_neighborFinset v u).mp hu).symm⟩
      have h := hcore u hpos
      omega
    rw [sum_congr rfl per,sum_add_distrib]
    simp [T,Nat.mul_comm]
  have hlinks := Case53Support.link_eq_twice_tri C v
  change (∑ u ∈ T, (T.filter (C.Adj u)).card) = _ at hlinks
  change 2*((C.cliqueFinset 3).filter (fun t => v ∈ t)).card + 7*C.degree v +
    (∑ u ∈ T, (C.degree u - 8)) + 2*r = 84 at htight
  rw [←hlinks] at htight
  have hn64 : n = 64 := by omega
  have htot : total = 180 := by omega
  have heqLink : (∑ u ∈ T, (T.filter (C.Adj u)).card) =
      ∑ u ∈ S, (S.filter (G.Adj u)).card := by omega
  have heqUpper : total + (∑ u ∈ S, (S.filter (G.Adj u)).card) +
      (∑ u ∈ T, C.degree u) + 2*r = 264+C.degree v := by omega
  have hsupported := cost_upper_neighbor_core_saturation G C hCG hdeg hcore htri v hd heqUpper
  have hCost (x : Fin n) : Clique151Pivot.cost G S x =
      (S.filter (G.Adj x)).card +
        (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card := by
    unfold Clique151Pivot.cost
    apply congrArg₂ (· + ·) <;> apply congrArg Finset.card <;> ext s <;>
      simp only [Finset.mem_filter,Clique151Pivot.Bare]
  have hTotalCost : (∑ x ∈ X, Clique151Pivot.cost G S x) = total :=
    sum_congr rfl (fun x _ => hCost x)
  change n = 64 ∧ 4*X.card = 2*S.card + (∑ x ∈ X, Clique151Pivot.cost G S x) ∧ _ ∧ _
  rw [hTotalCost]
  refine ⟨hn64, by omega, link_sum_saturation G C hCG S T hST heqLink, ?_⟩
  intro u hu x hx
  constructor
  · rintro ⟨hGx,hnb⟩
    obtain ⟨hvu,hux⟩ := hsupported u hu x hx hGx.symm
      (fun h => hnb (Clique151Pivot.bare_symm h))
    exact ⟨hvu,hux.symm⟩
  · rintro ⟨_,hC⟩
    refine ⟨hCG hC,?_⟩
    rintro ⟨_,hbare⟩
    obtain ⟨z,_,_,hzx,hzu,_,_⟩ := htri x u hC
    exact hbare ⟨z,hCG hzx,hCG hzu⟩


end FullNeighborhood

end FullPivotSaturation64Source


section TightTwinBridge64Source

/- Connect ambient support rows to matched core supports. -/
open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood

theorem transfer_matched_exterior_support {n : ℕ}
    (G C : SimpleGraph (Fin n)) (hCG : C ≤ G) (hG : G.CliqueFree 4)
    (v x : Fin n)
    (hagree : ∀ u ∈ G.neighborFinset v,
      (G.Adj x u ∧ ¬ Clique151Pivot.Bare G x u) ↔
        (C.Adj v u ∧ C.Adj x u))
    (hin : ∀ u ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v,
      G.Adj u w → C.Adj u w)
    (hrows : let N := Clique151Pivot.supportedNeighbors G (G.neighborFinset v) x
      N.card=0 ∨ (N.card=2 ∧ ∀ a ∈ N, ∀ b ∈ N, a≠b → G.Adj a b) ∨
      (N.card=4 ∧ ∀ s ∈ N, ∃ a ∈ N, ∃ b ∈ N, G.Adj a b ∧ a ≠ s ∧ b ≠ s)) :
    ∃ f : Fin n ↪ Fin n, ∀ u ∈ (C.neighborFinset v).filter (C.Adj x),
      f u ∈ (C.neighborFinset v).filter (C.Adj x) ∧ C.Adj u (f u) := by
  classical
  let S := G.neighborFinset v
  let P := (C.neighborFinset v).filter (C.Adj x)
  have hT (u : Fin n) (hu : u ∈ P) : u ∈ S :=
    (G.mem_neighborFinset v u).mpr (hCG ((C.mem_neighborFinset v u).mp (mem_filter.mp hu).1))
  have hset : Clique151Pivot.supportedNeighbors G S x = P := by
    ext u
    simp only [Clique151Pivot.supportedNeighbors,mem_filter,P,C.mem_neighborFinset]
    exact ⟨fun h => (hagree u h.1).mp h.2,fun h =>
      ⟨(G.mem_neighborFinset v u).mpr (hCG h.1),
       (hagree u ((G.mem_neighborFinset v u).mpr (hCG h.1))).mpr h⟩⟩
  dsimp only at hrows
  rw [hset] at hrows
  have hNv (u : Fin n) (hu : u ∈ P) : G.Adj v u := (G.mem_neighborFinset v u).mp (hT u hu)
  have hh : ∃ f : Fin n ↪ Fin n, ∀ u ∈ P, f u ∈ P ∧ G.Adj u (f u) := by
    rcases hrows with h0 | ⟨h2,h2adj⟩ | ⟨h4,h4adj⟩
    · exact matched_support G hG v P hNv (Or.inl h0) (by omega) (by omega)
    · apply matched_support G hG v P hNv (Or.inr (Or.inl h2)) _ (by omega)
      intro _
      obtain ⟨a,b,hab,hP⟩ := Finset.card_eq_two.mp h2
      have ha : a ∈ P := by simp [hP]
      have hb : b ∈ P := by simp [hP]
      exact ⟨a,ha,b,hb,h2adj a ha b hb hab⟩
    · apply matched_support G hG v P hNv (Or.inr (Or.inr h4)) (by omega)
      intro _ s hs
      exact h4adj s hs
  obtain ⟨f,hf⟩ := hh
  refine ⟨f,?_⟩
  intro u hu
  obtain ⟨hfu,huadj⟩ := hf u hu
  exact ⟨hfu,hin u (hT u hu) (f u) (hT (f u) hfu) huadj⟩

theorem tight_pivot_twin_contradiction {n : ℕ}
    (G C : SimpleGraph (Fin n)) (hCG : C ≤ G) (hG : G.CliqueFree 4)
    (v p q a b : Fin n)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hv : G.degree v = 12)
    (heq : let S := G.neighborFinset v; let X := (insert v S)ᶜ
      4*X.card = 2*S.card + ∑ x ∈ X, Clique151Pivot.cost G S x)
    (hagree : ∀ x ∈ (insert v (G.neighborFinset v))ᶜ, ∀ u ∈ G.neighborFinset v,
      (G.Adj x u ∧ ¬ Clique151Pivot.Bare G x u) ↔
        (C.Adj v u ∧ C.Adj x u))
    (hinternal : ∀ u ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v,
      G.Adj u w → C.Adj u w ∧ w ∈ C.neighborFinset v)
    (hp : C.Adj v p) (hq : C.Adj v q) (ha : C.Adj v a) (hb : C.Adj v b)
    (hpq : p ≠ q) (hab : a ≠ b)
    (hdp : C.degree p = 8) (hdq : C.degree q = 8)
    (hda : C.degree a = 9) (hdb : C.degree b = 9)
    (hip : ((C.neighborFinset v).filter (C.Adj p)).card = 2)
    (hiq : ((C.neighborFinset v).filter (C.Adj q)).card = 2)
    (hia : ((C.neighborFinset v).filter (C.Adj a)).card = 4)
    (hib : ((C.neighborFinset v).filter (C.Adj b)).card = 4)
    (htwin : ∀ u ∈ C.neighborFinset v, C.Adj p u ∨ C.Adj q u →
      u ∈ ({a,b} : Finset (Fin n))) :
    False := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  have hdis : Disjoint S X := Finset.disjoint_left.mpr
    fun s hs hx => mem_compl.mp hx (mem_insert_of_mem hs)
  have hm (U : Finset (Fin n)) (hu : Clique151Pivot.Good G U) : U.card ≤ S.card := by
    have hs : S.card = 12 := by simp [S,hv]
    rw [hs]
    exact hno U ((Clique151Pivot.good_iff_free hG U).mp hu)
  have hSsub : C.neighborFinset v ⊆ S := fun u hu =>
    (G.mem_neighborFinset v u).mpr (hCG ((C.mem_neighborFinset v u).mp hu))
  apply tight_twin_degree_contradiction G C hCG v p q a b hp hq ha hb hpq hab hdp hdq
    hda hdb hip hiq hia hib htwin
  · intro u hu w hw he
    exact (hinternal u (hSsub hu) w hw (hCG he)).2
  · intro x hx
    have hrows := Clique151Pivot.tight_exterior_support G hG
      (Clique151Pivot.good_neighborhood G hG v) hdis hm heq x hx
    refine transfer_matched_exterior_support G C hCG hG v x (hagree x hx)
      (fun u hu w hw he => (hinternal u hu w hw he).1) ?_
    rcases hrows with h0 | h2 | ⟨h4,h4adj⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ⟨h4,?_⟩)
      intro s hs
      obtain ⟨a,ha,b,hb,hab⟩ := h4adj s hs
      letI : DecidableEq (Fin n) := Classical.decEq _
      exact ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,hab,ne_of_mem_erase ha,ne_of_mem_erase hb⟩

theorem no_tight_full_twin64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v p q a b : Fin n) (hv : G.degree v = 12)
    (htight : 2*((C.cliqueFinset 3).filter (fun t => v ∈ t)).card + 7*C.degree v +
      (∑ u ∈ C.neighborFinset v, (C.degree u - 8)) +
      2*((C.neighborFinset v).filter (fun u => G.degree u < 12)).card = 84)
    (hp : C.Adj v p) (hq : C.Adj v q) (ha : C.Adj v a) (hb : C.Adj v b)
    (hpq : p ≠ q) (hab : a ≠ b)
    (hdp : C.degree p = 8) (hdq : C.degree q = 8)
    (hda : C.degree a = 9) (hdb : C.degree b = 9)
    (hip : ((C.neighborFinset v).filter (C.Adj p)).card = 2)
    (hiq : ((C.neighborFinset v).filter (C.Adj q)).card = 2)
    (hia : ((C.neighborFinset v).filter (C.Adj a)).card = 4)
    (hib : ((C.neighborFinset v).filter (C.Adj b)).card = 4)
    (htwin : ∀ u ∈ C.neighborFinset v, C.Adj p u ∨ C.Adj q u →
      u ∈ ({a,b} : Finset (Fin n))) :
    False := by
  have ⟨_,heq,hinside,houtside⟩ :=
    full_pivot_tight64 hn G C hG hCG hno hdeg hcore htri v hv htight
  exact tight_pivot_twin_contradiction G C hCG hG v p q a b hno hv heq
    (fun x hx u hu => houtside u hu x hx)
    (fun u hu w hw huw => ⟨(hinside u hu w hw huw).2.2,(hinside u hu w hw huw).2.1⟩)
    hp hq ha hb hpq hab hdp hdq hda hdb hip hiq hia hib htwin

end FullNeighborhood

end TightTwinBridge64Source


section FullProfile64Source

/- Full ambient-degree-twelve pivots in the order-64 case, retaining
neighboring core-degree excess rather than only counting nonfull neighbors. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
theorem full_profile64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 12) (hv : 0 < C.degree v) :
    let r := ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card
    (C.degree v = 8 ∨ C.degree v = 9) ∧
      2*((C.cliqueFinset 3).filter (fun t => v ∈ t)).card + 7*C.degree v +
        (∑ u ∈ C.neighborFinset v, (C.degree u - 8)) + 2*r ≤ 84 := by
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
  have hh := cost_upper_neighbor_core G C hCG hdeg hcore htri v hd
  let total := ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)
  let r := (T.filter (fun u => G.degree u < 12)).card
  change 4*X.card ≤ 24+total at hl
  rw [hcard] at hl
  change total + (∑ u ∈ S, (S.filter (G.Adj u)).card) +
    (∑ u ∈ T, C.degree u) + 2*r ≤ 264 + C.degree v at hh
  have hcoreT (u : Fin n) (hu : u ∈ T) : 8 ≤ C.degree u :=
    hcore u ((C.degree_pos_iff_exists_adj u).mpr ⟨v,((C.mem_neighborFinset v u).mp hu).symm⟩)
  have hsumcore : 8*C.degree v ≤ ∑ u ∈ T, C.degree u := by
    have h := sum_le_sum hcoreT
    simpa [T,Nat.mul_comm] using h
  have hsumExcess : (∑ u ∈ T, C.degree u) =
      (∑ u ∈ T, (C.degree u - 8)) + 8*C.degree v := by
    have he (u : Fin n) (hu : u ∈ T) : C.degree u = (C.degree u - 8) + 8 := by
      have h := hcoreT u hu
      omega
    rw [sum_congr rfl he,sum_add_distrib]
    simp [T,Nat.mul_comm]
  have hc := hcore v hv
  have h89 : C.degree v = 8 ∨ C.degree v = 9 := by omega
  have hraw : (∑ u ∈ T, (T.filter (C.Adj u)).card) +
      (∑ u ∈ T, C.degree u) + 2*r ≤ 84 + C.degree v := by omega
  rw [hsumExcess] at hraw
  have hlinks := Case53Support.link_eq_twice_tri C v
  change (∑ u ∈ T, (T.filter (C.Adj u)).card) = _ at hlinks
  rw [hlinks] at hraw
  change (C.degree v = 8 ∨ C.degree v = 9) ∧
    2*((C.cliqueFinset 3).filter (fun t => v ∈ t)).card + 7*C.degree v +
      (∑ u ∈ T, (C.degree u - 8)) + 2*r ≤ 84
  exact ⟨h89, by omega⟩

end FullNeighborhood

end FullProfile64Source


section ComponentColoringSource

-- Credit: @FelixDou
namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3

/-- Local extension for components with at most one exceptional edge each.
The two endpoints may coincide in a bipartite component. -/
def H1 : Prop :=
  ∀ (V : Type) (L : SimpleGraph V),
    (∀ C : L.ConnectedComponent, ∃ (side : V → Bool) (a b : V),
      ∀ x y, L.Adj x y → L.connectedComponentMk x = C → side x = side y →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
    ∀ c : V → V → Bool, (∀ x y, c x y = c y x) →
      ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

/-- Orient each component so its exceptional edge disagrees with the colour
of its endpoints. The argument works for infinite components as well. -/
theorem component_coloring : H1 := by
  intro V L hp c hc
  classical
  choose side a b hs using hp
  let adapt (C : L.ConnectedComponent) (x : V) :=
    if side C x = side C (a C) then !(c (a C) (b C)) else c (a C) (b C)
  refine ⟨fun x => adapt (L.connectedComponentMk x) x, ?_⟩
  intro x y hxy
  let C := L.connectedComponentMk x
  have he : L.connectedComponentMk y = C :=
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm
  change ¬ (adapt C x = c x y ∧ adapt (L.connectedComponentMk y) y = c x y)
  rw [he]
  rintro ⟨hx, hy⟩
  have inj (i j r k : Bool) :
      (if i = r then !k else k) = (if j = r then !k else k) → i = j := by
    cases i <;> cases j <;> cases r <;> cases k <;> decide
  have hside := inj (side C x) (side C y) (side C (a C)) (c (a C) (b C)) (hx.trans hy.symm)
  have flip (k : Bool) : (!k) ≠ k := by cases k <;> decide
  rcases hs C x y hxy rfl hside with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
  · have hx' := hx
    rw [show adapt C x = !(c (a C) (b C)) by simp [adapt, hxa]] at hx'
    rw [hxa, hyb] at hx'
    exact flip _ hx'
  · have hy' := hy
    rw [show adapt C y = !(c (a C) (b C)) by simp [adapt, hya]] at hy'
    rw [hxb, hya, hc (b C) (a C)] at hy'
    exact flip _ hy'


end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3

end ComponentColoringSource


section TwoRegularAdaptableSource

/- Every finite two-regular graph admits an adapted two-coloring for any edge labels. -/
open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

private theorem path_side {V : Type} (L : SimpleGraph V) {u v : V}
    (p : L.Walk u v) (hp : p.IsPath) :
    ∃ side : V → Bool, ∀ x y, s(x,y) ∈ p.edges → side x ≠ side y := by
  classical
  induction p with
  | nil =>
    exact ⟨fun _ => false, by simp⟩
  | @cons u v w huv tail ih =>
    obtain ⟨ht,hu⟩ := (SimpleGraph.Walk.cons_isPath_iff huv tail).mp hp
    obtain ⟨side,hs⟩ := ih ht
    let q (z : V) := if z = u then !(side v) else side z
    refine ⟨q, ?_⟩
    intro x y hxy
    simp only [SimpleGraph.Walk.edges_cons,List.mem_cons] at hxy
    rcases hxy with hxy | hxy
    · rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [q,huv.ne.symm]
      · simp [q,huv.ne.symm]
    · have hx : x ≠ u := fun h => hu (h ▸ tail.fst_mem_support_of_mem_edges hxy)
      have hy : y ≠ u := fun h => hu (h ▸ tail.snd_mem_support_of_mem_edges hxy)
      simpa [q,hx,hy] using hs x y hxy

theorem two_regular_adaptable {V : Type} [Fintype V]
    (L : SimpleGraph V) (hd : ∀ v : V, L.degree v = 2)
    (labels : V → V → Bool) (hsym : ∀ x y, labels x y = labels y x) :
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = labels x y ∧ d y = labels x y) := by
  classical
  apply OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3.component_coloring V L _ labels hsym
  intro C
  have hcyc : L.IsCycles := by
    intro v _
    rw [Set.ncard_eq_toFinset_card', ← L.neighborFinset_def,
      L.card_neighborFinset_eq_degree, hd]
  obtain ⟨v,hv⟩ := C.nonempty_supp
  have hnon : (L.neighborSet v).Nonempty := by
    apply L.degree_pos_iff_nonempty.mp
    rw [hd]
    decide
  obtain ⟨p,hp,hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hnon
  have hpAdj (x y : V) (hx : L.connectedComponentMk x = C) (hxy : L.Adj x y) :
      p.toSubgraph.Adj x y := by
    apply (hp.adj_toSubgraph_iff_of_isCycles hcyc _ y).mpr hxy
    rw [hverts]
    exact hx
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | @cons v w v hvw tail =>
    have htail := hp.isPath_tail
    rw [SimpleGraph.Walk.tail_cons] at htail
    have hpath : tail.IsPath := (SimpleGraph.Walk.isPath_copy tail _ _).mp htail
    obtain ⟨side,hs⟩ := path_side L tail hpath
    refine ⟨side,v,w,?_⟩
    intro x y hxy hx hside
    have he := hpAdj x y hx hxy
    rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges] at he
    simp only [SimpleGraph.Walk.edges_cons,List.mem_cons] at he
    rcases he with he | he
    · exact Sym2.eq_iff.mp he
    · exact (hs x y he hside).elim

end DegreeEight

end TwoRegularAdaptableSource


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


section CoreLinkExcessSource

open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

def Adaptable {V : Type} (L : SimpleGraph V) : Prop :=
  ∀ labels : V → V → Bool, (∀ x y, labels x y = labels y x) →
    ∃ d : V → Bool, ∀ x y, L.Adj x y → ¬ (d x = labels x y ∧ d y = labels x y)

/-- A minimal edge-arrowing core cannot have an adaptable link. -/
theorem core_link_not_adaptable {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : 0 < C.degree v) :
    ¬ Adaptable (C.induce (C.neighborSet v)) := by
  classical
  intro hadapt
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
  obtain ⟨d,hd⟩ := hadapt colEdge hsym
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
/-- Minimum degree two and at most one edge per vertex force a union of cycles. -/
theorem two_regular_of_edge_bound {V : Type} [Fintype V]
    (L : SimpleGraph V) (hmin : ∀ v : V, 2 ≤ L.degree v)
    (hE : L.edgeFinset.card ≤ Fintype.card V) : ∀ v : V, L.degree v = 2 := by
  classical
  intro v
  by_contra hne
  have hv : 2 < L.degree v := lt_of_le_of_ne (hmin v) (Ne.symm hne)
  have hsum : ∑ _ : V, (2 : ℕ) < ∑ v : V, L.degree v :=
    sum_lt_sum (fun v _ => hmin v) ⟨v, mem_univ v,hv⟩
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  simp only [sum_const,card_univ,smul_eq_mul] at hsum
  omega

/-- Every active vertex of an edge-critical triangle-Ramsey graph has more
triangles through it than neighbors. -/
theorem core_link_edges_gt_degree {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : 0 < C.degree v) :
    C.degree v + 1 ≤ (C.induce (C.neighborSet v)).edgeFinset.card := by
  classical
  let L := C.induce (C.neighborSet v)
  have hmin (u : C.neighborSet v) : 2 ≤ L.degree u := by
    obtain ⟨w,z,hwz,hwv,hwu,hzv,hzu⟩ := FullNeighborhood.double_common C hbad hdel v u.val u.property
    let w' : C.neighborSet v := ⟨w,hwv.symm⟩
    let z' : C.neighborSet v := ⟨z,hzv.symm⟩
    have hw : w' ∈ L.neighborFinset u := (L.mem_neighborFinset u w').mpr hwu.symm
    have hz : z' ∈ L.neighborFinset u := (L.mem_neighborFinset u z').mpr hzu.symm
    exact Finset.one_lt_card.mpr ⟨w',hw,z',hz,fun h => hwz (congrArg Subtype.val h)⟩
  by_contra! hbound
  have hE : L.edgeFinset.card ≤ Fintype.card (C.neighborSet v) := by
    rw [C.card_neighborSet_eq_degree v]
    exact Nat.le_of_lt_succ hbound
  have hregular := two_regular_of_edge_bound L hmin hE
  apply core_link_not_adaptable C hbad hdel v hv
  exact two_regular_adaptable L hregular

theorem core_triangles_ge_degree_add_one {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : 0 < C.degree v) :
    C.degree v + 1 ≤ ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
  rw [← link_edges_eq_incident_triangles C v]
  exact core_link_edges_gt_degree C hbad hdel v hv

end DegreeEight

end CoreLinkExcessSource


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

def sameBit (c : Fin 512) (e : Fin 9 × Fin 9) : Bool :=
  c.val.testBit e.1.val == c.val.testBit e.2.val

def nearCheck (es : EdgeList) (c : Fin 512) : Bool :=
  decide ((es.filter (sameBit c)).length ≤ 1)
end Link9Certificate
end Link9CheckedSource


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
end Link9Certificate
end Link9WitnessSource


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
end Link9Certificate
end Link9EligibleSource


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


section WagnerRecolorSource

/- Lift the finite fan certificate to arbitrary ambient graphs. -/

namespace DegreeEight

open SimpleGraph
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
end
end DegreeEight
end WagnerRecolorSource


section WagnerCoreSource

/- An edge-minimal triangle-Ramsey graph cannot be locally Wagner. -/

namespace DegreeEight

open SimpleGraph
open scoped Classical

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


section SparseNineCertSource

/- Certificates for the two sparse rooted-link edge counts. -/

namespace Link9Certificate

open SimpleGraph Finset
open scoped Classical

private def modelKey (b : Fin 7) (m : Masks) : ℕ :=
  b.val + 7*(m.1.val + 16*m.2.1.val + 256*m.2.2.1.val + 4096*m.2.2.2.val)

private def elevenCuts : ℕ → Fin 4 → Fin 512
  | 408808 => ![30,30,30,30]
  | 355048 => ![30,30,30,30]
  | 297928 => ![30,30,30,30]
  | 240808 => ![30,30,30,30]
  | 353263 => ![30,30,30,30]
  | 351583 => ![30,30,30,30]
  | 296143 => ![30,30,30,30]
  | 242383 => ![30,30,30,30]
  | 240703 => ![30,30,30,30]
  | 294358 => ![30,30,30,30]
  | 240598 => ![30,30,30,30]
  | 179321 => ![225,225,105,225]
  | 150761 => ![225,90,105,225]
  | 179433 => ![60,225,105,225]
  | 351465 => ![60,90,121,113]
  | 122201 => ![120,120,105,113]
  | 179657 => ![60,225,225,225]
  | 240585 => ![60,225,225,225]
  | 150768 => ![225,225,105,225]
  | 122208 => ![120,120,105,113]
  | 150992 => ![92,225,225,225]
  | 238800 => ![92,225,225,225]
  | 122327 => ![124,124,124,124]
  | 237015 => ![124,124,124,124]
  | 118394 => ![225,225,169,113]
  | 118506 => ![195,225,225,113]
  | 122090 => ![195,165,225,225]
  | 236778 => ![225,225,225,225]
  | 347771 => ![113,113,86,113]
  | 240251 => ![214,214,214,113]
  | 347883 => ![60,113,113,113]
  | 265451 => ![211,90,105,209]
  | 351467 => ![60,90,121,113]
  | 240363 => ![60,210,210,113]
  | 358635 => ![60,90,121,113]
  | 236891 => ![120,120,105,113]
  | 240587 => ![60,210,210,209]
  | 244395 => ![60,218,218,218]
  | 265458 => ![209,209,105,209]
  | 236898 => ![120,120,105,113]
  | 265682 => ![92,209,209,209]
  | 272850 => ![92,154,217,209]
  | 237017 => ![124,124,124,124]
  | 244185 => ![124,124,124,124]
  | 118396 => ![97,97,97,97]
  | 118508 => ![60,97,97,97]
  | 122092 => ![60,120,105,113]
  | 236780 => ![60,120,105,113]
  | 118515 => ![62,62,62,62]
  | 122099 => ![62,62,62,62]
  | 236787 => ![62,62,62,62]
  | 122323 => ![62,62,62,62]
  | 237011 => ![62,62,62,62]
  | 244179 => ![62,62,62,62]
  | _ => fun _ => 0

def withoutRootEdge (b : Fin 7) (m : Masks) (i : Fin 4) : EdgeList :=
  (graphEdges b m).filter fun edge => edge != (0, inner i)

private def attachmentCount (m : Fin 16) : ℕ :=
  ![0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4] m

private theorem attachmentCount_eq : ∀ m : Fin 16,
    ((List.finRange 4).filter fun j => m.val.testBit j.val).length =
      attachmentCount m := by decide +kernel

private def fastSize (b : Fin 7) (m : Masks) : ℕ :=
  4 + (baseEdges b).length + (attachmentCount m.1 + attachmentCount m.2.1 +
    attachmentCount m.2.2.1 + attachmentCount m.2.2.2)

private theorem fastSize_eq (b : Fin 7) (m : Masks) :
    (graphEdges b m).length = fastSize b m := by
  have fr : List.finRange 4 = [0,1,2,3] := by decide
  have count (i : Fin 4) :
      ([0,1,2,3].filter (outsideFlag m i)).length = attachmentCount (maskAt m i) := by
    rw [← fr]
    exact attachmentCount_eq _
  simp only [graphEdges, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, fastSize]
  rw [fr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, count]
  change 4 + (baseEdges b).length + (attachmentCount m.1 +
    (attachmentCount m.2.1 + (attachmentCount m.2.2.1 + (attachmentCount m.2.2.2 + 0)))) = _
  omega

/-- Check degree counts only after excluding every size other than ten or eleven. -/
def sparseCandidates (b : Fin 7) : List Masks := do
  let masks := (List.finRange 16).filter (permitted b)
  let x ← masks
  let y ← masks.filter fun y => decide (x.val ≤ y.val)
  let z ← masks.filter fun z => decide (y.val ≤ z.val)
  let w ← masks.filter fun w => decide (z.val ≤ w.val)
  let m := (x,y,z,w)
  if fastSize b m = 10 ∨ fastSize b m = 11 then
    if hasMinimumDegree b m then [m] else []
  else []

theorem sparse_eligible (b : Fin 7) (m : Masks)
    (hs : sortedMasks m) (ht : (model b m).CliqueFree 3)
    (hm : ∀ v, 2 ≤ (model b m).degree v)
    (he : (model b m).edgeFinset.card = 10 ∨ (model b m).edgeFinset.card = 11) :
    m ∈ sparseCandidates b := by
  have sz : fastSize b m = 10 ∨ fastSize b m = 11 := by
    simpa only [edge_count, fastSize_eq] using he
  have hmin : hasMinimumDegree b m = true := by
    apply List.all_eq_true.mpr
    intro p _
    simpa only [decide_eq_true_eq, degree_code_eq] using hm p
  have per := permitted_mask b m ht hm
  rcases m with ⟨x,y,z,w⟩
  rcases hs with ⟨hxy,hyz,hzw⟩
  let masks := (List.finRange 16).filter (permitted b)
  have px : x ∈ masks := List.mem_filter.mpr ⟨List.mem_finRange _,per 0⟩
  have py : y ∈ masks := List.mem_filter.mpr ⟨List.mem_finRange _,per 1⟩
  have pz : z ∈ masks := List.mem_filter.mpr ⟨List.mem_finRange _,per 2⟩
  have pw : w ∈ masks := List.mem_filter.mpr ⟨List.mem_finRange _,per 3⟩
  unfold sparseCandidates
  exact List.mem_flatMap.mpr ⟨x,px,List.mem_flatMap.mpr
    ⟨y,List.mem_filter.mpr ⟨py,decide_eq_true hxy⟩,List.mem_flatMap.mpr
    ⟨z,List.mem_filter.mpr ⟨pz,decide_eq_true hyz⟩,List.mem_flatMap.mpr
    ⟨w,List.mem_filter.mpr ⟨pw,decide_eq_true hzw⟩,by simp [sz,hmin]⟩⟩⟩⟩

private def sparseCheck (b : Fin 7) (m : Masks) : Bool :=
  let es := graphEdges b m
  if es.length = 10 then
    nearCheck es 225 || decide (b = 4 ∧ m = (1,2,4,8))
  else if es.length = 11 then
    (List.finRange 4).all fun i =>
      nearCheck (withoutRootEdge b m i) (elevenCuts (modelKey b m) i)
  else true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem sparseChecked (b : Fin 7) :
    (sparseCandidates b).all (sparseCheck b) = true := by
  fin_cases b <;> rfl

theorem sparse_eleven_cut (b : Fin 7) (m : Masks) (hm : m ∈ sparseCandidates b)
    (hlen : (graphEdges b m).length = 11) (i : Fin 4) :
    ∃ c : Fin 512, nearCheck (withoutRootEdge b m i) c = true := by
  have h := List.all_eq_true.mp (sparseChecked b) m hm
  unfold sparseCheck at h
  simp only [hlen, Nat.reduceEqDiff, if_false, if_true] at h
  exact ⟨_, List.all_eq_true.mp h i (List.mem_finRange _)⟩

/-- The only near-bipartite obstruction of size ten is the two pentagons
sharing a vertex. The labels are fixed by the checked normal form. -/
theorem sparse_ten_obstruction (b : Fin 7) (m : Masks) (hm : m ∈ sparseCandidates b)
    (hlen : (graphEdges b m).length = 10) (hn : ¬ DegreeEight.NearBipartite (model b m)) :
    b = 4 ∧ m = (1,2,4,8) := by
  have h := List.all_eq_true.mp (sparseChecked b) m hm
  unfold sparseCheck at h
  simp [hlen, Bool.or_eq_true] at h
  exact h.resolve_left (fun hc => hn (near_sound b m 225 hc))

theorem pentagons_fourProfile : Pair4Cert.FourProfile (model 4 (1,2,4,8)) 0 := by
  classical
  let side (x : Fin 9) := (120 : ℕ).testBit x.val
  refine ⟨side, ?_, ?_, 1, 5, ?_, ?_, ?_⟩
  · have h : ∀ (x y : Fin 9), x ≠ 0 → y ≠ 0 →
        (model 4 (1,2,4,8)).Adj x y → (120 : ℕ).testBit x.val ≠ (120 : ℕ).testBit y.val := by
      decide +kernel
    exact h
  · rintro (_|_)
    · calc
        _ = ({1,2} : Finset (Fin 9)).card := by
          apply congrArg Finset.card
          ext i
          simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton, side]
          fin_cases i <;> decide +kernel
        _ = 2 := by decide +kernel
    · calc
        _ = ({3,4} : Finset (Fin 9)).card := by
          apply congrArg Finset.card
          ext i
          simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton, side]
          fin_cases i <;> decide +kernel
        _ = 2 := by decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


end Link9Certificate

end SparseNineCertSource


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


section SparseNineSource

/- Sparse triangle-free nine-vertex links always have a usable degree-four
pivot unless they admit a two-coloring with at most one monochromatic edge. -/

namespace Link9Certificate

open Finset SimpleGraph
open scoped Classical

private theorem degree_eq_with_instances {V : Type} (L : SimpleGraph V)
    {u v : V} (h : u = v) (fu : Fintype (L.neighborSet u)) (fv : Fintype (L.neighborSet v)) :
    @SimpleGraph.degree V L u fu = @SimpleGraph.degree V L v fv := by
  subst v
  rw [Subsingleton.elim fu fv]

private theorem edge_count_eq_with_instances {V : Type} (L : SimpleGraph V)
    (fa fb : Fintype L.edgeSet) :
    (@SimpleGraph.edgeFinset V L fa).card = (@SimpleGraph.edgeFinset V L fb).card := by
  rw [Subsingleton.elim fa fb]

private theorem model_eligible {V : Type} [Fintype V] {L : SimpleGraph V}
    {b : Fin 7} {m : Masks} (e : L ≃g model b m) (hs : sortedMasks m)
    (hTF : L.CliqueFree 3) (hmin : ∀ v, 2 ≤ L.degree v)
    (hE : L.edgeFinset.card = 10 ∨ L.edgeFinset.card = 11) :
    m ∈ sparseCandidates b := by
  refine sparse_eligible b m hs ?_ ?_ (e.card_edgeFinset_eq ▸ hE)
  · intro s h
    obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp h
    exact hTF _ (is3Clique_triple_iff.mpr
      ⟨e.symm.map_adj_iff.mpr hxy,e.symm.map_adj_iff.mpr hxz,e.symm.map_adj_iff.mpr hyz⟩)
  · intro v
    have hd := e.degree_eq (e.symm v)
    have hev : e (e.symm v) = v := e.apply_symm_apply v
    convert (hmin (e.symm v)).trans_eq hd.symm using 1
    exact degree_eq_with_instances (model b m) hev.symm _ _

private theorem near_of_iso {V W : Type} {L : SimpleGraph V} {G : SimpleGraph W}
    (e : L ≃g G) :
    DegreeEight.NearBipartite G → DegreeEight.NearBipartite L := by
  rintro ⟨side,a,b,hs⟩
  refine ⟨side ∘ e,e.symm a,e.symm b,fun x y hxy hside => ?_⟩
  rcases hs (e x) (e y) (e.map_adj_iff.mpr hxy) hside with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact Or.inl ⟨by simpa using congrArg e.symm hx, by simpa using congrArg e.symm hy⟩
  · exact Or.inr ⟨by simpa using congrArg e.symm hx, by simpa using congrArg e.symm hy⟩

private theorem fourProfile_of_iso {V W : Type} [Fintype V] [Fintype W]
    {L : SimpleGraph V} {G : SimpleGraph W} (e : L ≃g G) {v : V}
    (h : Pair4Cert.FourProfile G (e v)) : Pair4Cert.FourProfile L v := by
  obtain ⟨p,hproper,hbal,leaf,w,hleaf,hw,huniq⟩ := h
  refine ⟨p ∘ e, ?_, ?_, e.symm leaf, e.symm w, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    exact hproper (e x) (e y) (fun he => hx (e.injective he))
      (fun he => hy (e.injective he)) (e.map_adj_iff.mpr hxy)
  · intro k
    have hb : ((L.neighborFinset v).filter fun z => p (e z) = k).card =
        ((G.neighborFinset (e v)).filter fun z => p z = k).card := by
      apply Finset.card_bij (fun z _ => e z)
      · intro z hz
        obtain ⟨hN,hp⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨G.mem_neighborFinset _ _ |>.mpr
          (e.map_adj_iff.mpr ((L.mem_neighborFinset _ _).mp hN)),hp⟩
      · intro x _ y _ he
        exact e.injective he
      · intro z hz
        obtain ⟨hN,hp⟩ := mem_filter.mp hz
        have hN' : L.Adj v (e.symm z) := e.map_adj_iff.mp (by
          simpa using (G.mem_neighborFinset _ _).mp hN)
        exact ⟨e.symm z, mem_filter.mpr ⟨(L.mem_neighborFinset _ _).mpr hN',by simpa using hp⟩,
          e.apply_symm_apply z⟩
    exact hb.trans (hbal k)
  · apply e.map_adj_iff.mp
    simpa using hleaf
  · intro he
    exact hw (by simpa using congrArg e he)
  · intro z hz hlz
    have hez : e z ≠ e v := fun he => hz (e.injective he)
    have h := huniq (e z) hez (show G.Adj leaf (e z) by
      simpa using (e.map_adj_iff.mpr hlz))
    exact e.injective (by simpa using h)

private theorem near_of_supported_cut {V : Type} {L : SimpleGraph V} (e : V ≃ Fin 9)
    (es : EdgeList) (c : Fin 512) (h : nearCheck es c = true)
    (hcover : ∀ x y, L.Adj x y → (e x,e y) ∈ es ∨ (e y,e x) ∈ es) :
    DegreeEight.NearBipartite L := by
  let side (v : V) := c.val.testBit (e v).val
  let bad := es.filter (sameBit c)
  have hlen : bad.length ≤ 1 := of_decide_eq_true h
  have hmem (x y : V) (ha : (e x,e y) ∈ es) (hs : side x = side y) :
      (e x,e y) ∈ bad := List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr hs⟩
  cases hbad : bad with
  | nil =>
    refine ⟨side,e.symm 0,e.symm 0,?_⟩
    intro x y hxy hs
    rcases hcover x y hxy with ha|ha
    · simpa [hbad] using hmem x y ha hs
    · simpa [hbad] using hmem y x ha hs.symm
  | cons edge rest =>
    have hl : (edge :: rest).length ≤ 1 := hbad ▸ hlen
    have h₀ : rest.length = 0 := by simp only [List.length_cons] at hl; omega
    have hsingle : bad = [edge] := by simpa [List.length_eq_zero_iff.mp h₀] using hbad
    refine ⟨side,e.symm edge.1,e.symm edge.2,?_⟩
    intro x y hxy hs
    rcases hcover x y hxy with ha|ha
    · have he := List.mem_singleton.mp (hsingle ▸ hmem x y ha hs)
      exact Or.inl ⟨by simpa using congrArg (e.symm ∘ Prod.fst) he,
        by simpa using congrArg (e.symm ∘ Prod.snd) he⟩
    · have he := List.mem_singleton.mp (hsingle ▸ hmem y x ha hs.symm)
      exact Or.inr ⟨by simpa using congrArg (e.symm ∘ Prod.snd) he,
        by simpa using congrArg (e.symm ∘ Prod.fst) he⟩

private theorem sparse_excess {V : Type} [Fintype V] (hV : Fintype.card V = 9)
    (L : SimpleGraph V) (hmin : ∀ v, 2 ≤ L.degree v) (hE : L.edgeFinset.card = 10) :
    (∑ v : V, (L.degree v - 2)) = 2 := by
  have hsum : (∑ v : V, L.degree v) = 20 := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hE]
  have hex : (∑ v : V, ((L.degree v - 2) + 2)) = ∑ v : V, L.degree v :=
    Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hmin v))
  rw [Finset.sum_add_distrib, hsum] at hex
  simp [hV] at hex
  omega

private theorem exists_edge_extension {V : Type} [Fintype V] (hV : Fintype.card V = 9)
    (L : SimpleGraph V) (hmin : ∀ v, 2 ≤ L.degree v) (hE : L.edgeFinset.card = 10)
    {v : V} (hv : L.degree v = 3) :
    ∃ x : V, v ≠ x ∧ ¬ L.Adj v x ∧ ∀ y, L.Adj v y → ¬ L.Adj x y := by
  let S := L.neighborFinset v
  let T := S.biUnion (fun u => (L.neighborFinset u).erase v)
  let B := (insert v S)ᶜ
  have hvs : v ∉ S := L.notMem_neighborFinset_self v
  have hsc : S.card = 3 := (L.card_neighborFinset_eq_degree v).trans hv
  have hbc : B.card = 5 := by
    rw [card_compl, card_insert_of_notMem hvs, hV, hsc]
  let excess (w : V) := L.degree w - 2
  have htotal : (∑ w : V, excess w) = 2 := sparse_excess hV L hmin hE
  have hoff : ∑ w ∈ (univ : Finset V).erase v, excess w = 1 := by
    have he := Finset.sum_erase_add (univ : Finset V) excess (mem_univ v)
    rw [htotal, show excess v = 1 by simp [excess,hv]] at he
    omega
  have hsub : S ⊆ (univ : Finset V).erase v := by
    intro u hu
    exact mem_erase.mpr ⟨fun h => hvs (h ▸ hu), mem_univ _⟩
  have hs := (Finset.sum_le_sum_of_subset hsub (f := excess)).trans_eq hoff
  have ht0 : T.card ≤ ∑ u ∈ S, ((L.neighborFinset u).erase v).card := Finset.card_biUnion_le
  have ht1 : (∑ u ∈ S, ((L.neighborFinset u).erase v).card) = ∑ u ∈ S, (excess u + 1) := by
    apply Finset.sum_congr rfl
    intro u hu
    have huv : v ∈ L.neighborFinset u :=
      (L.mem_neighborFinset _ _).mpr ((L.mem_neighborFinset _ _).mp hu).symm
    rw [card_erase_of_mem huv, L.card_neighborFinset_eq_degree u]
    have := hmin u
    change L.degree u - 1 = (L.degree u - 2) + 1
    omega
  have htc : T.card ≤ 4 := by
    rw [ht1, Finset.sum_add_distrib] at ht0
    simp [hsc] at ht0
    omega
  obtain ⟨x,hx,hn⟩ : ∃ x ∈ B, x ∉ T := by
    by_contra! h
    have hc := Finset.card_le_card (show B ⊆ T from h)
    omega
  have hx' : x ≠ v ∧ ¬ L.Adj v x := by
    simpa [B,S,L.mem_neighborFinset] using hx
  refine ⟨x,hx'.1.symm,hx'.2, fun y hvy hxy => hn (mem_biUnion.mpr ?_)⟩
  exact ⟨y, (L.mem_neighborFinset _ _).mpr hvy,
    mem_erase.mpr ⟨hx'.1, (L.mem_neighborFinset _ _).mpr hxy.symm⟩⟩

private theorem triangleFree_add_edge {V : Type} {L : SimpleGraph V} {v x : V}
    (hL : L.CliqueFree 3) (hnocommon : ∀ y, L.Adj v y → ¬ L.Adj x y) :
    (L ⊔ SimpleGraph.edge v x).CliqueFree 3 := by
  let H := L ⊔ SimpleGraph.edge v x
  have oldEdge {u t : V} (hu : H.Adj u t) (hv : t ≠ v) (hx : t ≠ x) : L.Adj u t := by
    rcases hu with hu|hu
    · exact hu
    · rcases (SimpleGraph.edge_adj _ _ _ _).mp hu |>.1 with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact (hx rfl).elim
      · exact (hv rfl).elim
  have impossible {a b c : V} (hab : (SimpleGraph.edge v x).Adj a b)
      (hac : H.Adj a c) (hbc : H.Adj b c) : False := by
    rcases (SimpleGraph.edge_adj _ _ _ _).mp hab |>.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hnocommon c (oldEdge hac hac.ne.symm hbc.ne.symm) (oldEdge hbc hac.ne.symm hbc.ne.symm)
    · exact hnocommon c (oldEdge hbc hbc.ne.symm hac.ne.symm) (oldEdge hac hbc.ne.symm hac.ne.symm)
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
  rcases hab with eab|eab
  · rcases hac with eac|eac
    · rcases hbc with ebc|ebc
      · exact hL _ (is3Clique_triple_iff.mpr ⟨eab,eac,ebc⟩)
      · exact impossible ebc (Or.inl eab.symm) (Or.inl eac.symm)
    · exact impossible eac (Or.inl eab) hbc.symm
  · exact impossible eab hac hbc

private theorem degree_add_edge {V : Type} [Fintype V] {L : SimpleGraph V} {v x : V}
    (hne : v ≠ x) (hn : ¬ L.Adj v x) :
    (L ⊔ SimpleGraph.edge v x).degree v = L.degree v + 1 := by
  let H := L ⊔ SimpleGraph.edge v x
  have hN : H.neighborFinset v = insert x (L.neighborFinset v) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, mem_insert]
    change L.Adj v u ∨ (SimpleGraph.edge v x).Adj v u ↔ u = x ∨ L.Adj v u
    rw [SimpleGraph.edge_adj]
    constructor
    · rintro (h|⟨⟨_,he⟩|⟨he,_⟩,_⟩)
      · exact Or.inr h
      · exact Or.inl he
      · exact (hne he).elim
    · rintro (rfl|h)
      · exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩
      · exact Or.inl h
  rw [← H.card_neighborFinset_eq_degree, hN,
    card_insert_of_notMem (fun h => hn ((L.mem_neighborFinset _ _).mp h)),
    L.card_neighborFinset_eq_degree]

set_option maxHeartbeats 1200000 in
private theorem near_of_sparse_degree_three {V : Type} [Fintype V] (hV : Fintype.card V = 9)
    (L : SimpleGraph V) (hTF : L.CliqueFree 3) (hmin : ∀ v, 2 ≤ L.degree v)
    (hE : L.edgeFinset.card = 10) {v : V} (hv : L.degree v = 3) :
    DegreeEight.NearBipartite L := by
  obtain ⟨x,hvx,hn,hcommon⟩ := exists_edge_extension hV L hmin hE hv
  let H := L ⊔ SimpleGraph.edge v x
  have hLH : L ≤ H := le_sup_left
  have hTFH : H.CliqueFree 3 := triangleFree_add_edge hTF hcommon
  have hminH (p : V) : 2 ≤ H.degree p := (hmin p).trans (L.degree_le_of_le hLH)
  have hvH : H.degree v = 4 := (degree_add_edge hvx hn).trans (by rw [hv])
  have hEH : H.edgeFinset.card = 11 := (L.card_edgeFinset_sup_edge hn hvx).trans (by rw [hE])
  obtain ⟨b,m,hs,e,hv0⟩ := normalize_link9_at hV H hTFH v (by
    convert hvH using 1
    exact degree_eq_with_instances H rfl _ _)
  have hm := model_eligible e hs hTFH (fun q => by
    convert hminH q using 1
    exact degree_eq_with_instances H rfl _ _)
    (Or.inr (by
      convert hEH using 1
      exact edge_count_eq_with_instances H _ _))
  have hlen : (graphEdges b m).length = 11 :=
    (e.card_edgeFinset_eq.trans (edge_count b m)).symm.trans hEH
  have hvxH : H.Adj v x :=
    Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hvx⟩)
  have hadj : (model b m).Adj 0 (e x) := by
    simpa only [hv0] using e.map_adj_iff.mpr hvxH
  obtain ⟨i,hxi⟩ : ∃ i : Fin 4, e x = inner i := by
    rcases all_vertices (e x) with h0 | hin | ⟨j,hj⟩
    · exact ((model b m).irrefl (h0 ▸ hadj)).elim
    · exact hin
    · exact (root_not_outer b m j (hj ▸ hadj)).elim
  obtain ⟨c,hc⟩ := sparse_eleven_cut b m hm hlen i
  apply near_of_supported_cut e.toEquiv (withoutRootEdge b m i) c hc
  have notRemoved {p q : V} (hpq : L.Adj p q) : (e p,e q) ≠ (0,inner i) := by
    intro he
    have h₁ := e.injective ((congrArg Prod.fst he).trans hv0.symm)
    have h₂ := e.injective ((congrArg Prod.snd he).trans hxi.symm)
    subst p q
    exact hn hpq
  intro p q hpq
  have ha : (model b m).Adj (e p) (e q) := e.map_adj_iff.mpr (hLH hpq)
  change (e p,e q) ∈ graphEdges b m ∨ (e q,e p) ∈ graphEdges b m at ha
  rcases ha with h|h
  · exact Or.inl (List.mem_filter.mpr ⟨h,bne_iff_ne.mpr (notRemoved hpq)⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨h,bne_iff_ne.mpr (notRemoved hpq.symm)⟩)

theorem sparse_nine_profile {V : Type} [Fintype V] (hV : Fintype.card V = 9)
    (L : SimpleGraph V) (hTF : L.CliqueFree 3) (hmin : ∀ v, 2 ≤ L.degree v)
    (hE : L.edgeFinset.card = 10) (hnear : ¬ DegreeEight.NearBipartite L) :
    (∃ v, L.degree v = 4) ∧
      (∀ v, L.degree v = 4 → Pair4Cert.FourProfile L v) := by
  constructor
  · by_contra! noFour
    have hexcess := sparse_excess hV L hmin hE
    have cap (u : V) : L.degree u ≤ 3 := by
      have ht : L.degree u - 2 ≤ ∑ v : V, (L.degree v - 2) :=
        Finset.single_le_sum (f := fun x : V => L.degree x - 2)
          (fun _ _ => Nat.zero_le _) (mem_univ u)
      have hn := noFour u
      omega
    have hv3 : ∃ v, L.degree v = 3 := by
      by_contra! noThree
      have htwo (u : V) : L.degree u = 2 := by
        have h₁ := hmin u
        have h₂ := cap u
        have h₃ := noThree u
        omega
      simp [htwo] at hexcess
    obtain ⟨v,hv⟩ := hv3
    exact hnear (near_of_sparse_degree_three hV L hTF hmin hE hv)
  · intro v hv
    obtain ⟨b,m,hs,e,hv0⟩ := normalize_link9_at hV L hTF v hv
    have hm := model_eligible e hs hTF hmin (Or.inl hE)
    have hlen : (graphEdges b m).length = 10 :=
      (e.card_edgeFinset_eq.trans (edge_count b m)).symm.trans hE
    have hnot : ¬ DegreeEight.NearBipartite (model b m) := fun h => hnear (near_of_iso e h)
    obtain ⟨rfl,rfl⟩ := sparse_ten_obstruction b m hm hlen hnot
    exact fourProfile_of_iso e (hv0.symm ▸ pentagons_fourProfile)


end Link9Certificate

end SparseNineSource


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


section FullNineExcluded64Source

/- Full ambient-degree-twelve vertices cannot have core degree nine in
 the order-64 extremal case. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
open DegreeEight

theorem full_core_degree_eight64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hd : G.degree v=12) (hv : 0 < C.degree v) : C.degree v=8 := by
  classical
  have hC : C.CliqueFree 4 := hg.anti hCG
  have htri := FullNeighborhood.double_common C hbad hdel
  have hp := full_profile64 hn G C hg hCG hno hdeg hcore htri
  have hmin (x : Fin n) (u : C.neighborSet x) :
      2 ≤ (C.induce (C.neighborSet x)).degree u := by
    obtain ⟨a,b,hab,hax,hau,hbx,hbu⟩ := htri x u.val u.property
    let a' : C.neighborSet x := ⟨a,hax.symm⟩
    let b' : C.neighborSet x := ⟨b,hbx.symm⟩
    apply one_lt_card.mpr
    exact ⟨a',((C.induce (C.neighborSet x)).mem_neighborFinset u a').mpr hau.symm,
      b',((C.induce (C.neighborSet x)).mem_neighborFinset u b').mpr hbu.symm,
      fun he => hab (congrArg Subtype.val he)⟩
  have h9 (x : Fin n) (hx : G.degree x=12) (hc : C.degree x=9) :
      (C.induce (C.neighborSet x)).edgeFinset.card=10 ∧
      ∀ y, C.Adj x y → G.degree y=12 := by
    have hpos : 0<C.degree x := by omega
    have hh := (hp x hx hpos).2
    have ht := core_triangles_ge_degree_add_one C hbad hdel x hpos
    have he : ((C.cliqueFinset 3).filter (fun t => x ∈ t)).card=10 := by omega
    have hr : ((C.neighborFinset x).filter (fun u => G.degree u<12)).card=0 := by omega
    refine ⟨(link_edges_eq_incident_triangles C x).trans he,?_⟩
    intro y hxy
    have hy := hdeg y
    by_contra hne
    have hlt : G.degree y<12 := by omega
    have hm : y ∈ (C.neighborFinset x).filter (fun u => G.degree u<12) := mem_filter.mpr ⟨(C.mem_neighborFinset x y).mpr hxy,hlt⟩
    rw [card_eq_zero.mp hr] at hm
    exact notMem_empty y hm
  rcases (hp v hd hv).1 with h8 | h9v
  · exact h8
  exfalso
  have data9 (x : Fin n) (hx : G.degree x=12) (hc : C.degree x=9) :=
    Link9Certificate.sparse_nine_profile ((C.card_neighborSet_eq_degree x).trans hc)
      (C.induce (C.neighborSet x)) (link_triangle_free hC x) (hmin x)
      (h9 x hx hc).1 (core_link_not_near C hbad hdel x (by omega))
  obtain ⟨u,hu4⟩ := (data9 v hd h9v).1
  have hud : G.degree u.val=12 := (h9 v hd h9v).2 u.val u.property
  have hup : 0<C.degree u.val := (C.degree_pos_iff_exists_adj u.val).mpr ⟨v,u.property.symm⟩
  have hq : (C.induce (C.neighborSet u.val)).degree ⟨v,u.property.symm⟩=4 :=
    (link_degree_symm C u.property).symm.trans hu4
  have hprofv := (data9 v hd h9v).2 u hu4
  have hprofu : Pair4Cert.FourProfile (C.induce (C.neighborSet u.val)) ⟨v,u.property.symm⟩ := by
    rcases (hp u.val hud hup).1 with hu8 | hu9
    · exact degree_four_profile ((C.card_neighborSet_eq_degree u.val).trans hu8) _
        (link_triangle_free hC u.val) (core_link_not_near C hbad hdel u.val hup) _ hq
    · exact (data9 u.val hud hu9).2 _ hq
  have hcommon := (link_degree_eq_filter C v u).symm.trans hu4
  exact Pair4Cert.no_q4_of_profiles C u.property hcommon hprofv hprofu hbad (hdel _ u.property)

end FullNeighborhood

end FullNineExcluded64Source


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
end DegreeEight
end Link9IncidenceSource


section EightFourTwinsSource

/- A four-port in a bad eight-vertex link forces a second four-port and
 two degree-two twins. This uses only minimum degree two. -/
open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

theorem degree_four_twins {V : Type} [Fintype V]
    (hV : Fintype.card V=8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬NearBipartite L) (hmin : ∀z,2≤L.degree z)
    (v : V) (hv : L.degree v=4) :
    ∃ a p q : V, a≠v ∧ p≠q ∧ L.degree a=4 ∧ L.degree p=2 ∧ L.degree q=2 ∧
      (∀z,L.Adj p z ↔ z=v ∨ z=a) ∧ (∀z,L.Adj q z ↔ z=v ∨ z=a) := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hT,eab,eac,ebc⟩ := degree_four_complement_path hV L hL hbad v hv
  obtain ⟨p,hp,hcenter,hleaf⟩ := path_complement_coloring L hL v a b c hab hac hbc hT eab eac ebc
  have hbal := balanced_of_not_near L hbad v hv p hp
  let N0 := (L.neighborFinset v).filter (fun z => p z=false)
  have outside (z : V) (hz : z ∈ ({a,b,c} : Finset V)) : z≠v ∧ ¬L.Adj v z := by
    have hh : z ∈ (insert v (L.neighborFinset v))ᶜ := by rw [hT]; exact hz
    simpa only [mem_compl,mem_insert,mem_neighborFinset,not_or] using hh
  have oa := outside a (by simp)
  have ob := outside b (by simp)
  have oc := outside c (by simp)
  have hxdata (x : V) (hx : x ∈ N0) :
      L.degree x=2 ∧ ∀z,L.Adj x z ↔ z=v ∨ z=a := by
    have hxv : L.Adj x v := ((L.mem_neighborFinset v x).mp (mem_filter.mp hx).1).symm
    have hxp : p x=false := (mem_filter.mp hx).2
    have hxa : L.Adj x a := by
      by_contra hna
      have hsub : L.neighborFinset x ⊆ ({v} : Finset V) := by
        intro z hz
        have hxz := (L.mem_neighborFinset x z).mp hz
        by_cases hzv : z=v
        · exact mem_singleton.mpr hzv
        · have hza := hleaf x hxv.symm hxp z hzv hxz
          exact (hna (hza ▸ hxz)).elim
      have hc := card_le_card hsub
      rw [L.card_neighborFinset_eq_degree,card_singleton] at hc
      have hm := hmin x
      omega
    have hadj (z : V) : L.Adj x z ↔ z=v ∨ z=a := by
      constructor
      · intro hxz
        by_cases hzv : z=v
        · exact Or.inl hzv
        · exact Or.inr (hleaf x hxv.symm hxp z hzv hxz)
      · rintro (rfl|rfl)
        · exact hxv
        · exact hxa
    refine ⟨?_,hadj⟩
    have hfin : L.neighborFinset x={v,a} := by ext z; simp only [mem_neighborFinset,mem_insert,mem_singleton,hadj]
    rw [←L.card_neighborFinset_eq_degree x,hfin,card_pair oa.1.symm]
  have hN0 : N0.card=2 := hbal false
  obtain ⟨x,y,hxy,hN0eq⟩ := card_eq_two.mp hN0
  have hx0 : x∈N0 := by rw [hN0eq]; simp
  have hy0 : y∈N0 := by rw [hN0eq]; simp
  have hx := hxdata x hx0
  have hy := hxdata y hy0
  have hvx : L.Adj v x := ((hx.2 v).mpr (Or.inl rfl)).symm
  have hvy : L.Adj v y := ((hy.2 v).mpr (Or.inl rfl)).symm
  have hxb : x≠b := fun he => ob.2 (he ▸ hvx)
  have hxc : x≠c := fun he => oc.2 (he ▸ hvx)
  have hyb : y≠b := fun he => ob.2 (he ▸ hvy)
  have hyc : y≠c := fun he => oc.2 (he ▸ hvy)
  have hsub : ({b,c,x,y} : Finset V) ⊆ L.neighborFinset a := by
    intro z hz
    apply (L.mem_neighborFinset a z).mpr
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact eab
    · exact eac
    · exact ((hx.2 a).mpr (Or.inr rfl)).symm
    · exact ((hy.2 a).mpr (Or.inr rfl)).symm
  have hcard : ({b,c,x,y} : Finset V).card=4 := by
    simp [hbc,hxy,hxb.symm,hxc.symm,hyb.symm,hyc.symm]
  have ha4 : 4≤L.degree a := by
    have hh := card_le_card hsub
    rwa [hcard,L.card_neighborFinset_eq_degree] at hh
  exact ⟨a,x,y,oa.1,hxy,le_antisymm (max_degree_four hV L hL hbad a) ha4,hx.1,hy.1,hx.2,hy.2⟩

/-- At ten edges, the two four-ports use all degree excess. -/
theorem two_four_ten_rest_two {V : Type} [Fintype V]
    (hV : Fintype.card V=8) (L : SimpleGraph V) (hmin : ∀z,2≤L.degree z)
    (he : L.edgeFinset.card=10) (v a : V) (hva : v≠a)
    (hv : L.degree v=4) (ha : L.degree a=4) :
    ∀z,z≠v → z≠a → L.degree z=2 := by
  classical
  let R := (univ : Finset V) \ {v,a}
  have hR : R.card=6 := by
    dsimp only [R]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hV,card_pair hva]
  have hsum := sum_sdiff (f:=fun z => L.degree z) (subset_univ ({v,a} : Finset V))
  rw [sum_pair hva,hv,ha,SimpleGraph.sum_degrees_eq_twice_card_edges,he] at hsum
  change (∑z∈R,L.degree z)+(4+4)=2*10 at hsum
  intro z hzv hza
  have hzR : z∈R := by simp [R,hzv,hza]
  have h2 := hmin z
  by_contra hne
  have hlt : 2<L.degree z := by omega
  have hs : (∑_z∈R,(2:ℕ)) < ∑z∈R,L.degree z :=
    sum_lt_sum (fun z _ => hmin z) ⟨z,hzR,hlt⟩
  simp only [sum_const,smul_eq_mul,hR] at hs
  omega


end DegreeEight

end EightFourTwinsSource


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


section FullFourPort64Source

/- A full ambient-degree pivot that has a core four-port can only have a
ten-edge link and two outsiders. -/
open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood
open DegreeEight

theorem full_four_port_profile64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : G.degree v = 12) (j : C.neighborSet v)
    (hj : (C.induce (C.neighborSet v)).degree j = 4) :
    let L := C.induce (C.neighborSet v)
    let R := (C.neighborFinset v).filter (fun u => G.degree u < 12)
    L.edgeFinset.card = 10 ∧ R.card = 2 ∧
    ∀ u : C.neighborSet v, u.val ∈ R ↔ L.degree u = 4 := by
  classical
  let L := C.induce (C.neighborSet v)
  change L.degree j = 4 at hj
  let T := C.neighborFinset v
  let R := T.filter (fun u => G.degree u < 12)
  let e := L.edgeFinset.card
  let d := ∑ u ∈ T, (C.degree u - 8)
  have hC := hG.anti hCG
  have hcvPos : 0 < C.degree v := (C.degree_pos_iff_exists_adj v).mpr ⟨j.val,j.property⟩
  have full8 := full_core_degree_eight64 hn G C hG hCG hno hdeg hcore hbad hdel
  have hcv := full8 v hv hcvPos
  have hT8 : T.card = 8 := (C.card_neighborFinset_eq_degree v).trans hcv
  have htri := FullNeighborhood.double_common C hbad hdel
  have hdense := (full_profile64 hn G C hG hCG hno hdeg hcore htri v hv hcvPos).2
  rw [← link_edges_eq_incident_triangles, hcv] at hdense
  change 2*e + 56 + d + 2*R.card ≤ 84 at hdense
  have hlmin := core_link_min_two C hbad hdel v
  have hlbad := core_link_not_near C hbad hdel v hcvPos
  have h8 := (C.card_neighborSet_eq_degree v).trans hcv
  obtain ⟨a,p,q,haj,hpq,ha,hp,hq,htp,htq⟩ :=
    degree_four_twins h8 L (link_triangle_free hC v) hlbad hlmin j hj
  have haj' : a.val ≠ j.val := fun h => haj (Subtype.ext h)
  have hm (u : C.neighborSet v) : u.val ∈ T := (C.mem_neighborFinset v _).mpr u.property
  have hd8 (u : Fin n) (hu : u ∈ T) : 8 ≤ C.degree u :=
    hcore u ((C.degree_pos_iff_exists_adj u).mpr ⟨v,((C.mem_neighborFinset v u).mp hu).symm⟩)
  have h9 (u : C.neighborSet v) (hu : L.degree u = 4) : 9 ≤ C.degree u.val := by
    have hh := hd8 u.val (hm u)
    by_contra! h
    have h8u : C.degree u.val = 8 := by omega
    exact no_codegree_four_core8 C hC hbad hdel u.property hcv h8u hu
  have hR (u : C.neighborSet v) (hu : L.degree u = 4) : u.val ∈ R := by
    refine mem_filter.mpr ⟨hm u,?_⟩
    by_contra! h
    have hfull := full8 u.val (by have := hdeg u.val; omega) (by have := h9 u hu; omega)
    have := h9 u hu
    omega
  have hjaR : ({j.val,a.val} : Finset (Fin n)) ⊆ R := by
    simp [insert_subset_iff,hR j hj,hR a ha]
  have hr := card_le_card hjaR
  rw [card_pair haj'.symm] at hr
  have hbsub : ({j.val,a.val} : Finset (Fin n)) ⊆ T := by
    simp [insert_subset_iff,hm j,hm a]
  have hsum := sum_le_sum_of_subset_of_nonneg hbsub (f := fun u => C.degree u - 8)
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair haj'.symm] at hsum
  change (C.degree j.val - 8) + (C.degree a.val - 8) ≤ d at hsum
  have hj9 := h9 j hj
  have ha9 := h9 a ha
  have hsum2 : 2 ≤ d := by omega
  have hlower : 10 ≤ e := by
    have hpairs : ({j,a} : Finset (C.neighborSet v)) ⊆ univ := subset_univ _
    have hrest : ((univ : Finset (C.neighborSet v)) \ {j,a}).card = 6 := by
      rw [card_sdiff_of_subset hpairs,card_univ,h8,card_pair haj.symm]
    have hsumRest := sum_le_sum (fun u (hu : u ∈ (univ : Finset (C.neighborSet v)) \ {j,a}) => hlmin u)
    rw [sum_const,smul_eq_mul,hrest] at hsumRest
    have hsplit := sum_sdiff hpairs (f := fun x => L.degree x)
    rw [sum_pair haj.symm] at hsplit
    have hsja : L.degree j + L.degree a = 8 := congrArg₂ (· + ·) hj ha
    have hs' : (∑ u ∈ (univ : Finset (C.neighborSet v)) \ {j,a},
        L.degree u) + 8 = 2*e := by
      simpa only [← hsja,L.sum_degrees_eq_twice_card_edges] using hsplit
    change 6 * 2 ≤ ∑ u ∈ (univ : Finset (C.neighborSet v)) \ {j,a}, L.degree u at hsumRest
    omega
  have htLoose : e = 10 ∧ R.card = 2 := by
    by_contra! h
    have h84 : 2*e + 56 + d + 2*R.card = 84 := by omega
    have le2 : d ≤ 2 := by omega
    obtain ⟨dj,da,others⟩ := two_high_neighbors_are_nine T (fun u => C.degree u) hd8 le2
      j.val a.val (hm j) (hm a) haj'.symm hj9 ha9
    have neq (u : C.neighborSet v) (hu : L.degree u=2) (w : C.neighborSet v) (hw : L.degree w=4) :
        u.val ≠ w.val := by
      intro h
      have he : u=w := Subtype.ext h
      rw [he,hw] at hu
      omega
    have hout : 2*((C.cliqueFinset 3).filter (fun t => v ∈ t)).card + 7*C.degree v +
        (∑ u ∈ C.neighborFinset v, (C.degree u - 8)) +
        2*((C.neighborFinset v).filter (fun u => G.degree u < 12)).card = 84 := by
      rw [← link_edges_eq_incident_triangles,hcv]
      exact h84
    apply no_tight_full_twin64 hn G C hG hCG hno hdeg hcore htri v p.val q.val j.val a.val hv hout
      p.property q.property j.property a.property (fun h => hpq (Subtype.ext h)) haj'.symm
      (others _ (hm p) (neq p hp j hj) (neq p hp a ha))
      (others _ (hm q) (neq q hq j hj) (neq q hq a ha))
      dj da
      ((link_degree_eq_filter C v p).symm.trans hp) ((link_degree_eq_filter C v q).symm.trans hq)
      ((link_degree_eq_filter C v j).symm.trans hj) ((link_degree_eq_filter C v a).symm.trans ha)
    intro u hu h
    let z : C.neighborSet v := ⟨u,(C.mem_neighborFinset v u).mp hu⟩
    have hm' : z=j ∨ z=a := h.elim (fun hp' => (htp z).mp hp') (fun hq' => (htq z).mp hq')
    simpa only [mem_insert,mem_singleton] using hm'.imp (congrArg Subtype.val) (congrArg Subtype.val)
  refine ⟨htLoose.1,htLoose.2,?_⟩
  intro u
  refine ⟨?_,hR u⟩
  have heq : ({j.val,a.val} : Finset (Fin n)) = R :=
    eq_of_subset_of_card_le hjaR (by rw [htLoose.2,card_pair haj'.symm])
  intro hu
  change u.val ∈ R at hu
  rw [← heq] at hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with h|h
  · have hh : u=j := Subtype.ext h
    subst u
    exact hj
  · have hh : u=a := Subtype.ext h
    subst u
    exact ha

end FullNeighborhood

end FullFourPort64Source


section EightThreeFourSource

/- In a bad eight-vertex link, every three-port sees a four-port if any
four-port exists. -/
open Finset SimpleGraph
open scoped Classical

namespace DegreeEight

theorem three_sees_four {V : Type} [Fintype V]
    (hV : Fintype.card V = 8) (L : SimpleGraph V) (hL : L.CliqueFree 3)
    (hbad : ¬NearBipartite L) (hmin : ∀ z, 2 ≤ L.degree z)
    (j : V) (hj : L.degree j = 3) (a : V) (ha : L.degree a = 4) :
    ∃ b, L.Adj j b ∧ L.degree b = 4 := by
  classical
  by_contra! h
  obtain ⟨b,p,q,hba,hpq,hb,hp,hq,htp,htq⟩ := degree_four_twins hV L hL hbad hmin a ha
  have neDeg (u w : V) (hd : L.degree u ≠ L.degree w) : u ≠ w := by
    rintro rfl
    exact hd rfl
  have hja : j ≠ a := neDeg _ _ (by omega)
  have hjb : j ≠ b := neDeg _ _ (by omega)
  have hjp : j ≠ p := neDeg _ _ (by omega)
  have hjq : j ≠ q := neDeg _ _ (by omega)
  have hap : a ≠ p := neDeg _ _ (by omega)
  have haq : a ≠ q := neDeg _ _ (by omega)
  have hbp : b ≠ p := neDeg _ _ (by omega)
  have hbq : b ≠ q := neDeg _ _ (by omega)
  have hja' : ¬ L.Adj j a := fun hh => h a hh ha
  have hjb' : ¬ L.Adj j b := fun hh => h b hh hb
  have hjp' : ¬ L.Adj j p := fun hh => ((htp j).mp hh.symm).elim hja hjb
  have hjq' : ¬ L.Adj j q := fun hh => ((htq j).mp hh.symm).elim hja hjb
  let U : Finset V := {j,a,b,p,q}
  have hNsub : L.neighborFinset j ⊆ Uᶜ := by
    intro u hu
    have hu' := (L.mem_neighborFinset j u).mp hu
    simp only [U,mem_compl,mem_insert,mem_singleton,not_or]
    exact ⟨fun hh => L.irrefl (hh ▸ hu'),fun hh => hja' (hh ▸ hu'),
      fun hh => hjb' (hh ▸ hu'),fun hh => hjp' (hh ▸ hu'),fun hh => hjq' (hh ▸ hu')⟩
  have hUc : U.card = 5 := by
    simp [U,card_insert_of_notMem,hja,hjb,hjp,hjq,hba.symm,hap,haq,hbp,hbq,hpq]
  have hN : L.neighborFinset j = Uᶜ :=
    eq_of_subset_of_card_le hNsub (by rw [card_compl,hV,hUc,L.card_neighborFinset_eq_degree,hj])
  have hab : ¬ L.Adj a b := not_adjacent_degree_four hV L hL hbad a b ha hb
  let I : Finset V := {j,a,b}
  let side (z : V) := decide (z ∈ I)
  apply hbad
  refine ⟨side,j,j,?_⟩
  intro x y hxy he
  exfalso
  have hxsy : x ∈ I ↔ y ∈ I := by
    by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I <;> simp [side,hxI,hyI] at he ⊢
  by_cases hxI : x ∈ I
  · have hyI := hxsy.mp hxI
    simp only [I,mem_insert,mem_singleton] at hxI hyI
    rcases hxI with rfl|rfl|rfl <;> rcases hyI with rfl|rfl|rfl
    all_goals first | exact L.irrefl hxy | exact hja' hxy | exact hja' hxy.symm |
      exact hjb' hxy | exact hjb' hxy.symm | exact hab hxy | exact hab hxy.symm
  · have hyI := fun hh => hxI (hxsy.mpr hh)
    have hpx : x ≠ p := by
      intro hh
      subst x
      exact hyI (by simpa only [I,mem_insert,mem_singleton] using Or.inr ((htp y).mp hxy))
    have hqx : x ≠ q := by
      intro hh
      subst x
      exact hyI (by simpa only [I,mem_insert,mem_singleton] using Or.inr ((htq y).mp hxy))
    have hpy : y ≠ p := by
      intro hh
      subst y
      exact hxI (by simpa only [I,mem_insert,mem_singleton] using Or.inr ((htp x).mp hxy.symm))
    have hqy : y ≠ q := by
      intro hh
      subst y
      exact hxI (by simpa only [I,mem_insert,mem_singleton] using Or.inr ((htq x).mp hxy.symm))
    have out (z : V) (hz : z ∉ I) (hp : z ≠ p) (hq : z ≠ q) : L.Adj j z := by
      apply (L.mem_neighborFinset j z).mp
      rw [hN]
      simpa [U,I,hp,hq] using hz
    exact triangle_false L hL (out x hxI hpx hqx) hxy (out y hyI hpy hqy)

end DegreeEight

end EightThreeFourSource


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


section Q3ChartGlueSource

/- Transfer finite link assignments to two adjacent centers of a critical graph. -/

namespace DegreeEight.Q3Chart

open SimpleGraph
open scoped Classical

/-- The assignments that avoid monochromatic triangles through one center,
    with the other center removed. -/
def FanValid {V : Type} (L : SimpleGraph V) (p : V)
    (old : V → V → Bool) (colors : V → Bool) : Prop :=
  ∀ u w, u ≠ p → w ≠ p → L.Adj u w →
    ¬ (colors u = old u w ∧ colors w = old u w)

structure Chart {V : Type} (G : SimpleGraph V) {a b : V} (hab : G.Adj a b)
    (L : SimpleGraph (Fin 8)) where
  iso : L ≃g G.induce (G.neighborSet a)
  port : Fin 3 → Fin 8
  injective_port : Function.Injective port
  adj_port : ∀ i, L.Adj (iso.symm ⟨b,hab⟩) (port i)
  cover_port : ∀ i, L.Adj (iso.symm ⟨b,hab⟩) i → ∃ j, port j = i

variable {V : Type} {G : SimpleGraph V} {a b : V} {hab : G.Adj a b}
variable {L R : SimpleGraph (Fin 8)}

abbrev Chart.root (F : Chart G hab L) : Fin 8 := F.iso.symm ⟨b,hab⟩

abbrev Chart.vertex (F : Chart G hab L) (i : Fin 8) : V := (F.iso i).val

abbrev Chart.labels (F : Chart G hab L) (old : Sym2 V → Bool) (i j : Fin 8) : Bool :=
  old s(F.vertex i,F.vertex j)

theorem Chart.labels_symm (F : Chart G hab L) (old : Sym2 V → Bool) (i j : Fin 8) :
    F.labels old i j = F.labels old j i := by rw [Chart.labels,Chart.labels,Sym2.eq_swap]

theorem Chart.adj_vertex (F : Chart G hab L) (i : Fin 8) : G.Adj a (F.vertex i) :=
  (F.iso i).property

theorem Chart.other_adj_port (F : Chart G hab L) (i : Fin 3) : G.Adj b (F.vertex (F.port i)) := by
  have h := F.iso.map_rel_iff.mpr (F.adj_port i)
  change G.Adj (F.vertex F.root) (F.vertex (F.port i)) at h
  simpa only [Chart.vertex, Chart.root, RelIso.apply_symm_apply] using h

theorem Chart.common_cover (F : Chart G hab L) {v : V} (av : G.Adj a v) (bv : G.Adj b v) :
    ∃ i, F.vertex (F.port i) = v := by
  let w : G.neighborSet a := ⟨v,av⟩
  have h : L.Adj F.root (F.iso.symm w) := by
    apply F.iso.map_rel_iff.mp
    change G.Adj (F.vertex F.root) (F.vertex (F.iso.symm w))
    simpa only [Chart.vertex,Chart.root,RelIso.apply_symm_apply] using bv
  obtain ⟨i,hi⟩ := F.cover_port _ h
  refine ⟨i,?_⟩
  simp only [Chart.vertex,hi,RelIso.apply_symm_apply]
  rfl

theorem Chart.port_vertex_injective (F : Chart G hab L) :
    Function.Injective (fun i => F.vertex (F.port i)) :=
  fun _ _ h => F.injective_port (F.iso.injective (Subtype.ext h))

noncomputable def Chart.align (F : Chart G hab L) (H : Chart G hab.symm R) (i : Fin 3) : Fin 3 :=
  Classical.choose (H.common_cover (F.other_adj_port i) (F.adj_vertex (F.port i)))

theorem Chart.align_spec (F : Chart G hab L) (H : Chart G hab.symm R) (i : Fin 3) :
    H.vertex (H.port (F.align H i)) = F.vertex (F.port i) :=
  Classical.choose_spec (H.common_cover (F.other_adj_port i) (F.adj_vertex (F.port i)))

theorem Chart.align_injective (F : Chart G hab L) (H : Chart G hab.symm R) :
    Function.Injective (F.align H) := by
  intro i j h
  apply F.port_vertex_injective
  change F.vertex (F.port i) = F.vertex (F.port j)
  rw [← F.align_spec H i, ← F.align_spec H j, h]

theorem Chart.align_surjective (F : Chart G hab L) (H : Chart G hab.symm R) :
    Function.Surjective (F.align H) := Finite.surjective_of_injective (F.align_injective H)

private noncomputable def Chart.lift (F : Chart G hab L) (colors : Fin 8 → Bool) (v : V) : Bool :=
  if hv : G.Adj a v then colors (F.iso.symm ⟨v,hv⟩) else false

private theorem Chart.lift_apply (F : Chart G hab L) (colors : Fin 8 → Bool) {v : V}
    (hv : G.Adj a v) : F.lift colors v = colors (F.iso.symm ⟨v,hv⟩) := by simp [Chart.lift,hv]

private theorem Chart.lift_vertex (F : Chart G hab L) (colors : Fin 8 → Bool) (i : Fin 8) :
    F.lift colors (F.vertex i) = colors i := by
  rw [F.lift_apply colors (F.adj_vertex i)]
  change colors (F.iso.symm (F.iso i)) = colors i
  rw [RelIso.symm_apply_apply]

private theorem Chart.lift_valid (F : Chart G hab L) (old : Sym2 V → Bool)
    (colors : Fin 8 → Bool) (hgood : FanValid L F.root (F.labels old) colors) :
    ∀ u w, G.Adj a u → G.Adj a w → u ≠ b → w ≠ b → G.Adj u w →
      ¬ (F.lift colors u = old s(u,w) ∧ F.lift colors w = old s(u,w)) := by
  intro u w au aw ub wb uw
  let i := F.iso.symm ⟨u,au⟩
  let j := F.iso.symm ⟨w,aw⟩
  have iv : F.vertex i = u := by simp [i,Chart.vertex]
  have jv : F.vertex j = w := by simp [j,Chart.vertex]
  have rv : F.vertex F.root = b := by simp [Chart.root,Chart.vertex]
  have ir : i ≠ F.root := fun hi => ub (iv.symm.trans ((congrArg F.vertex hi).trans rv))
  have jr : j ≠ F.root := fun hj => wb (jv.symm.trans ((congrArg F.vertex hj).trans rv))
  have ha : L.Adj i j := F.iso.map_rel_iff.mp (show G.Adj (F.vertex i) (F.vertex j) by rwa [iv,jv])
  have hg := hgood i j ir jr ha
  simp only [Chart.labels,iv,jv] at hg
  rw [F.lift_apply colors au,F.lift_apply colors aw]
  exact hg

/-- An extension of every old coloring on two finite models is impossible
    across an edge of an edge-minimal uncolorable graph. -/
theorem no_critical_pair {V : Type} {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    {L R : SimpleGraph (Fin 8)} (F : Chart G hab L) (H : Chart G hab.symm R)
    (hbad : ¬ ∃ c, Proper G c)
    (hdel : ∃ c, Proper (G.deleteEdges {s(a,b)}) c)
    (extend : ∀ old : Sym2 V → Bool,
      ∃ l r : Fin 8 → Bool, ∃ k : Bool,
        FanValid L F.root (F.labels old) l ∧ FanValid R H.root (H.labels old) r ∧
        ∀ i, ¬ (l (F.port i) = k ∧ r (H.port (F.align H i)) = k)) : False := by
  obtain ⟨old,hold⟩ := hdel
  obtain ⟨l,r,k,hl,hr,hports⟩ := extend old
  apply hbad
  refine glue_pair_stars hab old hold (F.lift l) (H.lift r) k
    (F.lift_valid old l hl) (H.lift_valid old r hr) ?_
  intro w aw bw
  obtain ⟨i,hi⟩ := F.common_cover aw bw
  have hj := (F.align_spec H i).trans hi
  have hp := hports i
  rw [← F.lift_vertex l (F.port i), ← H.lift_vertex r (H.port (F.align H i)), hi, hj] at hp
  exact hp

/-- A sufficient local condition in which the right fan always supplies two
    different responses and the left fan adapts to at least one of them. -/
theorem no_critical_pair_of_two_responses {V : Type} {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    {L R : SimpleGraph (Fin 8)} (F : Chart G hab L) (H : Chart G hab.symm R)
    (hbad : ¬ ∃ c, Proper G c)
    (hdel : ∃ c, Proper (G.deleteEdges {s(a,b)}) c)
    (left : ∀ old : Fin 8 → Fin 8 → Bool, (∀ i j, old i j = old j i) →
      ∀ f g : Fin 3 → Bool, f ≠ g →
      ∃ l : Fin 8 → Bool, ∃ k : Bool, FanValid L F.root old l ∧
        ((∀ i, ¬ (l (F.port i) = k ∧ f i = k)) ∨
         (∀ i, ¬ (l (F.port i) = k ∧ g i = k))))
    (right : ∀ old : Fin 8 → Fin 8 → Bool, (∀ i j, old i j = old j i) →
      ∃ f g : Fin 8 → Bool, FanValid R H.root old f ∧ FanValid R H.root old g ∧
      (fun i => f (H.port i)) ≠ (fun i => g (H.port i))) : False := by
  apply no_critical_pair hab F H hbad hdel
  intro old
  obtain ⟨f,g,hf,hg,hdiff⟩ := right _ (H.labels_symm old)
  let ff (i : Fin 3) := f (H.port (F.align H i))
  let gg (i : Fin 3) := g (H.port (F.align H i))
  have hd : ff ≠ gg := by
    intro he
    apply hdiff
    funext i
    obtain ⟨j,rfl⟩ := F.align_surjective H i
    exact congrFun he j
  obtain ⟨l,k,hl,h | h⟩ := left _ (F.labels_symm old) ff gg hd
  · exact ⟨l,f,k,hl,hf,h⟩
  · exact ⟨l,g,k,hl,hg,h⟩


end DegreeEight.Q3Chart

end Q3ChartGlueSource


section SubcubicEightFiniteSource

/- Finite profiles of eight-vertex links of minimum degree two and maximum degree three.
The fixed edge joins two degree-three vertices. -/

namespace DegreeEight.SubcubicEight

open Finset SimpleGraph

def profileEdges (i : Fin 3) : List (Fin 8 × Fin 8) :=
  ![[(0,4),(0,5),(1,4),(1,7),(2,5),(2,6),(3,6),(3,7),(4,6),(5,7)],
    [(0,3),(0,5),(1,4),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7)],
    [(0,3),(0,5),(0,7),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(4,7)]] i

def profileAdj (i : Fin 3) (u v : Fin 8) : Prop :=
  (u,v) ∈ profileEdges i ∨ (v,u) ∈ profileEdges i

instance (i : Fin 3) (u v : Fin 8) : Decidable (profileAdj i u v) := by
  unfold profileAdj
  infer_instance

private theorem profileAdj_irrefl : ∀ (i : Fin 3) (u : Fin 8), ¬ profileAdj i u u := by
  decide +kernel

def profile (i : Fin 3) : SimpleGraph (Fin 8) where
  Adj := profileAdj i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨profileAdj_irrefl i⟩

instance (i : Fin 3) : DecidableRel (profile i).Adj :=
  fun _ _ => inferInstanceAs (Decidable (profileAdj i _ _))

theorem profile_edge_count : ∀ i : Fin 3, (profile i).edgeFinset.card = if i = 2 then 11 else 10 := by
  decide +kernel

def rowPair (i : Fin 10) : Fin 8 × Fin 8 := ![(4,4),(5,5),(6,6),(7,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)] i

def rowMem (i : Fin 10) (j : Fin 8) : Bool :=
  j == (rowPair i).1 || j == (rowPair i).2

def outsideEdge (k : Fin 5) : Fin 8 × Fin 8 := ![(4,6),(4,7),(5,6),(5,7),(6,7)] k

def outsideCode (i j : Fin 8) : Option (Fin 5) :=
  if i = 4 ∧ j = 6 then some 0 else
  if i = 4 ∧ j = 7 then some 1 else
  if i = 5 ∧ j = 6 then some 2 else
  if i = 5 ∧ j = 7 then some 3 else
  if i = 6 ∧ j = 7 then some 4 else
  none

theorem outsideCode_spec : ∀ (i j : Fin 8) (k : Fin 5),
    outsideCode i j = some k ↔ outsideEdge k = (i,j) := by decide +kernel

theorem outsideEdge_cover : ∀ i j : Fin 8, 4 ≤ i.val → 4 ≤ j.val → i ≠ j →
    ¬ (i = 4 ∧ j = 5) → ¬ (i = 5 ∧ j = 4) →
    ∃ k : Fin 5, outsideEdge k = (i,j) ∨ outsideEdge k = (j,i) := by decide +kernel

theorem rowPair_cover : ∀ i j : Fin 8, 4 ≤ i.val → 4 ≤ j.val →
    ∃ k : Fin 10, rowPair k = (i,j) ∨ rowPair k = (j,i) := by decide +kernel

theorem rowMem_zero : ∀ k : Fin 10, rowMem k 0 = false := by decide +kernel

def edgeForward (r s : Fin 10) (m : Fin 32) (i j : Fin 8) : Bool :=
  if i = 0 then j == 1 || j == 2 || j == 3
  else if i = 1 then j == 4 || j == 5
  else if i = 2 then rowMem r j
  else if i = 3 then rowMem s j
  else match outsideCode i j with
    | some k => m.val.testBit k.val
    | none => false

def modelAdj (r s : Fin 10) (m : Fin 32) (i j : Fin 8) : Bool :=
  edgeForward r s m i j || edgeForward r s m j i

def encode (f : Fin 5 → Bool) : Fin 32 :=
  Fin.ofNat 32 ((List.finRange 5).foldl (fun n i => n + if f i then 2 ^ i.val else 0) 0)

theorem encode_agrees : ∀ (f : Fin 5 → Bool) (i : Fin 5),
    (encode f).val.testBit i.val = f i := by decide +kernel

def numericDegree (r s : Fin 10) (m : Fin 32) (i : Fin 8) : ℕ :=
  ((List.finRange 8).filter (modelAdj r s m i)).length

private theorem finRangeEight : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide

private theorem boolCount (b : Bool) : (if b then (1 : ℕ) else 0) = b.toNat := by
  cases b <;> rfl


def degreeAt4 (r s : Fin 10) (m : Fin 32) : ℕ :=
  1 + (rowMem r 4).toNat + (rowMem s 4).toNat + (m.val.testBit 0).toNat + (m.val.testBit 1).toNat

theorem degreeAt4_eq (r s : Fin 10) (m : Fin 32) :
    numericDegree r s m 4 = degreeAt4 r s m := by
  rw [numericDegree, ← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, boolCount]
  simp [modelAdj,edgeForward,outsideCode,degreeAt4]
  omega


def degreeAt5 (r s : Fin 10) (m : Fin 32) : ℕ :=
  1 + (rowMem r 5).toNat + (rowMem s 5).toNat + (m.val.testBit 2).toNat + (m.val.testBit 3).toNat

theorem degreeAt5_eq (r s : Fin 10) (m : Fin 32) :
    numericDegree r s m 5 = degreeAt5 r s m := by
  rw [numericDegree, ← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, boolCount]
  simp [modelAdj,edgeForward,outsideCode,degreeAt5]
  omega


def degreeAt6 (r s : Fin 10) (m : Fin 32) : ℕ :=
  (rowMem r 6).toNat + (rowMem s 6).toNat + (m.val.testBit 0).toNat + (m.val.testBit 2).toNat + (m.val.testBit 4).toNat

theorem degreeAt6_eq (r s : Fin 10) (m : Fin 32) :
    numericDegree r s m 6 = degreeAt6 r s m := by
  rw [numericDegree, ← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, boolCount]
  simp [modelAdj,edgeForward,outsideCode,degreeAt6]
  omega


def degreeAt7 (r s : Fin 10) (m : Fin 32) : ℕ :=
  (rowMem r 7).toNat + (rowMem s 7).toNat + (m.val.testBit 1).toNat + (m.val.testBit 3).toNat + (m.val.testBit 4).toNat

theorem degreeAt7_eq (r s : Fin 10) (m : Fin 32) :
    numericDegree r s m 7 = degreeAt7 r s m := by
  rw [numericDegree, ← List.countP_eq_length_filter, finRangeEight]
  simp only [List.countP_cons, List.countP_nil, boolCount]
  simp [modelAdj,edgeForward,outsideCode,degreeAt7]
  omega


def degreeBounds (r s : Fin 10) (m : Fin 32) : Prop :=
  (2 ≤ degreeAt4 r s m ∧ degreeAt4 r s m ≤ 3) ∧
  (2 ≤ degreeAt5 r s m ∧ degreeAt5 r s m ≤ 3) ∧
  (2 ≤ degreeAt6 r s m ∧ degreeAt6 r s m ≤ 3) ∧
  (2 ≤ degreeAt7 r s m ∧ degreeAt7 r s m ≤ 3)

instance (r s : Fin 10) (m : Fin 32) : Decidable (degreeBounds r s m) := by
  unfold degreeBounds
  infer_instance

-- 0 is unused, and tags 1,2,3,4 give a near cut, an isomorphism, a triangle, or a cubic graph.
private def witnessData : Fin 10 → Array ℕ
  | 0 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,2508,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,79606,0,0,79606,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65526,0,
      0,0,0,0,0,0,52886,0,566,67126,566,0,2508,0,2508,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,75766,0,0,0,0,0,0,391,391,77191,0,
      0,78471,0,0,2508,2508,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,566,0,0,0,2508,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,391,0,0,0,0,0,0,0,
      2508,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,566,0,0,0,2138,0,566,67126,566,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,391,0,0,391,391,77191,0,
      0,2458,0,0,0,0,0,0,0,0,0,0,0,0,31006,0,0,31006,0,0,
      52711,31006,31006,0,0,0,0,0,2498,0,2498,0,2498,2498,0,0,2498,0,0,0]
  | 1 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,79606,0,0,79606,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,2503,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65526,0,0,0,0,
      0,0,566,2503,0,0,68406,0,0,42726,566,2503,0,0,0,0,0,0,0,0,
      0,0,0,75766,0,0,0,0,0,0,0,0,0,391,0,2503,0,391,77191,2503,
      0,78471,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,566,0,
      0,0,68406,0,566,2098,566,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,391,0,0,391,391,2418,0,0,78471,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,566,2503,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,391,0,2503,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,42391,0,0,31006,31006,0,31006,0,31006,
      0,0,0,0,0,2498,2498,2498,0,0,2498,0,0,2498,0,0,0,0,0,0]
  | 2 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,64246,0,0,0,0,0,
      0,0,52886,0,566,67126,566,0,2508,0,2508,0,0,0,0,0,0,0,0,0,
      0,0,0,64246,0,0,0,0,0,0,566,2503,0,0,68406,0,0,42726,566,2503,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,10541,10541,0,0,10541,0,
      0,0,0,0,0,0,0,0,0,0,566,0,0,0,0,0,0,0,0,0,
      0,0,10541,10541,0,10541,0,10541,0,10541,10541,10541,0,0,0,0,0,0,227118152,0,
      0,227124872,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,566,0,0,0,68406,0,566,67126,566,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,566,0,0,0,68406,0,0,0,0,0,
      0,0,0,0,566,0,566,0,0,0,0,0,0,0,0,0,0,0,2418,0,
      0,101687677,0,0,52711,118906212,2418,0,0,0,0,0,20851,0,2418,0,76086,56852052,0,0,
      2508,0,0,0,0,0,0,0,0,0,0,0,0,0,566,67126,0,0,0,0,
      0,0,566,0,0,0,0,0,0,0,566,0,0,0,0,0,0,0,0,42391,
      0,0,101688517,118907052,0,2458,0,2458,0,0,0,0,0,20851,76086,2503,0,0,56791572,0,
      0,2458,0,0,0,0,0,0,0,0,0,0,0,0,10541,0,0,10541,10541,10541,
      0,0,10541,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 3 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,74486,0,0,0,0,0,0,
      391,391,77191,0,0,78471,0,0,2508,2508,0,0,0,0,0,0,0,0,0,74486,
      0,0,0,0,0,0,0,0,0,391,0,2503,0,391,77191,2503,0,78471,0,0,
      0,0,0,0,0,0,0,0,0,0,10541,10541,0,10541,0,10541,0,10541,10541,10541,
      0,0,0,0,0,0,196159112,0,0,196152392,0,0,0,0,0,0,0,0,0,0,
      0,10541,0,10541,0,0,0,0,0,10541,0,0,0,0,0,0,0,391,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,391,0,0,391,391,77191,0,0,78471,0,0,0,0,0,0,
      0,0,0,0,0,0,102117757,0,0,2098,0,0,52711,2098,122776932,0,0,0,0,0,
      65671,0,60784092,0,74806,2098,0,0,2508,0,0,0,0,0,0,0,0,391,0,0,
      0,0,0,0,0,78471,0,0,0,0,0,0,391,391,0,0,0,0,0,0,
      0,0,0,0,0,0,0,42391,0,0,2138,2138,0,102118597,0,122777772,0,0,0,0,
      0,65671,74806,2503,0,0,2138,0,0,60723612,0,0,0,0,0,0,0,0,0,0,
      0,391,0,77191,0,0,0,0,0,0,0,0,0,391,0,0,0,391,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,10541,10541,10541,0,10541,0,0,
      0,10541,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 4 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,566,0,0,0,68406,0,566,67126,566,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,391,0,0,391,391,77191,0,
      0,78471,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,566,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,391,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,566,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,391,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,31006,0,0,31006,0,0,
      0,0,0,0,2498,2498,2498,0,2498,0,2498,0,2498,2498,0,0,0,0,0,0]
  | 5 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,566,0,0,0,2508,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,566,0,0,0,68406,0,566,2093,566,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,566,0,0,0,68406,0,
      0,0,0,0,0,0,0,0,566,0,566,0,0,0,0,0,0,0,0,0,
      0,0,70660492,0,0,2093,0,0,52711,2093,91327332,0,0,0,0,0,64391,0,60300252,0,
      76086,2093,0,0,2508,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,566,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,566,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,52711,0,0,0,0,0,0,0,64391,0,0,0,76086,0,0,0,
      2508,0,0,0,0,0,0,0,0,0,0,0,0,0,566,0,0,0,0,0,
      0,0,566,0,0,0,0,0,566,0,566,0,0,0,0,0,0,0,0,0,
      0,0,145967442,0,0,2093,0,0,0,0,0,0,79431,2093,76086,0,64391,0,4,0,
      2458,2093,0,0,0,0,0,0,0,0,0,0,0,0,149892867,0,78151,2093,76086,0,
      52711,0,4,0,0,0,0,0,0,0,0,0,2498,0,0,0,0,0,0,0]
  | 6 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      391,0,0,0,0,0,0,0,2508,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,391,0,0,391,391,2413,0,0,78471,0,0,
      0,0,0,0,0,0,0,0,0,0,2413,0,0,70230412,0,0,52711,87456612,2413,0,
      0,0,0,0,31071,0,2413,0,74806,56368212,0,0,2508,0,0,0,0,0,0,0,
      0,391,0,0,0,0,0,0,0,78471,0,0,0,0,0,0,391,391,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,391,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,52711,0,0,0,0,0,0,0,
      65671,0,0,0,74806,0,0,0,2508,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,391,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,2413,0,0,145913682,0,0,0,0,0,0,
      79431,65671,2413,0,2138,0,2413,0,74806,4,0,0,0,0,0,0,0,0,0,0,
      0,391,0,0,0,0,0,0,0,0,0,0,0,391,0,0,391,391,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,67911,65671,2413,0,0,153763587,0,0,
      52711,4,0,0,0,0,0,0,2498,0,0,0,0,0,0,0,0,0,0,0]
  | 7 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,566,0,
      0,0,2133,0,566,67126,566,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,566,2503,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,566,67126,0,0,0,0,
      0,0,566,0,0,0,0,0,0,0,566,0,0,0,0,0,0,0,0,42391,
      0,0,2133,2133,0,70661332,0,91328172,0,0,0,0,0,64391,76086,2503,0,0,2133,0,
      0,60239772,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,566,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,566,0,0,0,0,0,0,0,566,0,
      0,0,0,0,566,0,566,0,0,0,0,0,0,0,0,0,0,0,2133,0,
      0,173492562,0,0,0,0,0,0,79431,64391,2418,0,2133,0,2133,0,76086,4,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,566,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42391,
      0,0,0,0,0,0,0,0,0,0,0,0,0,64391,76086,2503,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,76871,42391,0,0,2133,0,0,181342467,76086,4,
      0,0,0,0,0,0,2498,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 8 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,391,0,0,
      391,391,77191,0,0,2453,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,391,0,2503,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,42391,0,0,70231252,87457452,0,2453,0,2453,0,0,0,0,
      0,31071,74806,2503,0,0,56307732,0,0,2453,0,0,0,0,0,0,0,0,0,0,
      0,391,0,77191,0,0,0,0,0,0,0,0,0,391,0,0,0,391,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,391,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,173438802,0,0,2453,0,0,0,0,0,0,79431,2098,74806,0,
      65671,0,4,0,2453,2453,0,0,0,0,0,0,0,0,0,0,0,391,0,0,
      0,0,0,0,0,0,0,0,0,391,0,0,391,391,0,0,0,0,0,0,
      0,0,0,0,0,0,0,42391,0,0,0,0,0,0,0,0,0,0,0,0,
      0,65671,74806,2503,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,391,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,66631,0,42391,0,65671,185213187,4,0,2453,0,0,
      0,0,0,0,0,2498,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 9 => #[0,0,0,0,0,0,20746,0,0,20746,0,0,52711,20746,20746,0,0,0,0,0,
      2493,0,2493,0,2493,2493,0,0,2493,0,0,0,0,0,0,42391,0,0,20746,20746,
      0,20746,0,20746,0,0,0,0,0,2493,2493,2493,0,0,2493,0,0,2493,0,0,
      0,0,0,0,0,0,0,0,0,0,10541,0,0,10541,10541,10541,0,0,10541,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,10541,10541,10541,0,10541,0,0,0,10541,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,20746,0,0,20746,0,0,
      0,0,0,0,2493,2493,2493,0,2493,0,2493,0,2493,2493,0,0,0,0,0,0,
      0,0,0,0,0,0,149893707,0,78151,2098,74806,0,52711,0,4,0,0,0,0,0,
      0,0,0,0,2493,0,0,0,0,0,0,0,0,0,0,0,67911,64391,2418,0,
      0,153764427,0,0,52711,4,0,0,0,0,0,0,2493,0,0,0,0,0,0,0,
      0,0,0,0,0,0,76871,42391,0,0,2138,0,0,181343307,74806,4,0,0,0,0,
      0,0,2493,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66631,0,42391,
      0,64391,185214027,4,0,2458,0,0,0,0,0,0,0,2493,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,10541,0,0,10541,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

inductive Witness where
  | absent
  | near (cut : Fin 256) (a b : Fin 8)
  | matchProfile (i : Fin 3) (f : Fin 8 → Fin 8)
  | triangle (a b c : Fin 8)
  | cubic

def witness (r s : Fin 10) (m : Fin 32) : Witness :=
  let w := ((witnessData r)[32*s.val+m.val]?).getD 0
  let p := w / 5
  let vertex (n : ℕ) (i : ℕ) : Fin 8 := Fin.ofNat 8 (n / 8^i)
  match w % 5 with
  | 1 => .near (Fin.ofNat 256 p) (vertex (p/256) 0) (vertex (p/256) 1)
  | 2 => .matchProfile (Fin.ofNat 3 p) (fun i => vertex (p/3) i.val)
  | 3 => .triangle (vertex p 0) (vertex p 1) (vertex p 2)
  | 4 => .cubic
  | _ => .absent

def CertificateOK (r s : Fin 10) (m : Fin 32) : Prop :=
  match witness r s m with
  | .absent => False
  | .near c a b =>
    ∀ x y : Fin 8, modelAdj r s m x y = true → c.val.testBit x.val = c.val.testBit y.val →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  | .matchProfile i f =>
    (∀ x y, f x = f y → x = y) ∧
      (∀ x y, modelAdj r s m (f x) (f y) = true ↔ profileAdj i x y)
  | .triangle a b c =>
    modelAdj r s m a b = true ∧ modelAdj r s m a c = true ∧ modelAdj r s m b c = true
  | .cubic => ∀ u : Fin 8, numericDegree r s m u = 3

instance (r s : Fin 10) (m : Fin 32) : Decidable (CertificateOK r s m) := by
  unfold CertificateOK
  split <;> infer_instance

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_0 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 0 s m → CertificateOK 0 s m := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_1 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 1 s m → CertificateOK 1 s m := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_2 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 2 s m → CertificateOK 2 s m := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_3 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 3 s m → CertificateOK 3 s m := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_4 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 4 s m → CertificateOK 4 s m := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_5 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 5 s m → CertificateOK 5 s m := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_6 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 6 s m → CertificateOK 6 s m := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_7 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 7 s m → CertificateOK 7 s m := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_8 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 8 s m → CertificateOK 8 s m := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checked_model_9 : ∀ (s : Fin 10) (m : Fin 32),
    degreeBounds 9 s m → CertificateOK 9 s m := by decide +kernel

private theorem first_row_cases : ∀ r : Fin 10, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem checked_model (r : Fin 10) (s : Fin 10) (m : Fin 32)
    (h : degreeBounds r s m) : CertificateOK r s m := by
  rcases first_row_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_model_0 s m h
  · exact checked_model_1 s m h
  · exact checked_model_2 s m h
  · exact checked_model_3 s m h
  · exact checked_model_4 s m h
  · exact checked_model_5 s m h
  · exact checked_model_6 s m h
  · exact checked_model_7 s m h
  · exact checked_model_8 s m h
  · exact checked_model_9 s m h

end DegreeEight.SubcubicEight

end SubcubicEightFiniteSource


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


section Q3FanTrialDataSource

/- Trial cuts for all rooted subcubic eight-vertex profiles. -/
namespace DegreeEight.Q3Fan
def trialData : Fin 4 → Fin 8 → List (Fin 256) × List (Fin 8 × Fin 8)
  | 0, 4 => ([15, 224, 42, 197, 98, 141], [(2, 6), (3, 7), (5, 7)])
  | 0, 5 => ([15, 208, 28, 195, 67, 156], [(1, 7), (3, 7), (4, 6)])
  | 0, 6 => ([15, 176, 42, 149, 56, 135], [(0, 4), (1, 7), (5, 7)])
  | 0, 7 => ([15, 112, 28, 99, 56, 71], [(0, 5), (2, 6), (4, 6)])
  | 1, 2 => ([42, 209, 81, 170, 120, 131], [(3, 6), (3, 7), (4, 7)])
  | 1, 3 => ([7, 240, 85, 162, 112, 135], [(2, 6), (2, 7), (4, 7)])
  | 1, 6 => ([21, 170, 28, 163, 56, 135], [(0, 5), (2, 7), (3, 7)])
  | 1, 7 => ([7, 120, 14, 113, 42, 85], [(0, 5), (2, 6), (3, 6)])
  | 2, 0 => ([14, 240, 112, 142], [(2, 7), (4, 7)])
  | 2, 1 => ([21, 232, 85, 168], [(2, 6), (3, 6)])
  | 2, 2 => ([81, 170, 113, 138], [(0, 5), (1, 5)])
  | 2, 5 => ([81, 142, 85, 138], [(2, 6), (2, 7)])
  | 2, 6 => ([7, 184, 21, 170], [(1, 5), (4, 7)])
  | 2, 7 => ([7, 120, 14, 113], [(0, 5), (3, 6)])
  | 3, 0 => ([74, 180, 90, 164], [(3, 4), (4, 5)])
  | 3, 1 => ([73, 180, 105, 148], [(4, 5), (5, 6)])
  | 3, 2 => ([41, 210, 105, 146], [(5, 6), (6, 7)])
  | 3, 3 => ([37, 210, 82, 165], [(0, 7), (6, 7)])
  | 3, 4 => ([74, 165, 75, 164], [(0, 1), (0, 7)])
  | 3, 5 => ([73, 150, 75, 148], [(0, 1), (1, 2)])
  | 3, 6 => ([41, 150, 45, 146], [(1, 2), (2, 3)])
  | 3, 7 => ([37, 90, 45, 82], [(2, 3), (3, 4)])
  | _, _ => ([], [])
end DegreeEight.Q3Fan

end Q3FanTrialDataSource


section Q3FanModelSource

/- Common models and port orderings for the codegree-three fan arguments. -/
namespace DegreeEight.Q3Fan

open SimpleGraph

def wagnerEdges : List (Fin 8 × Fin 8) :=
  [(0,1),(0,4),(0,7),(1,2),(1,5),(2,3),(2,6),(3,4),(3,7),(4,5),(5,6),(6,7)]

private theorem wagner_symm : ∀ u v : Fin 8, WagnerAdj u v → WagnerAdj v u := by
  decide +kernel
private theorem wagner_irrefl : ∀ u : Fin 8, ¬WagnerAdj u u := by
  decide +kernel

def wagner : SimpleGraph (Fin 8) where
  Adj := WagnerAdj
  symm := ⟨wagner_symm⟩
  loopless := ⟨wagner_irrefl⟩

instance : DecidableRel wagner.Adj := fun _ _ => inferInstanceAs (Decidable (WagnerAdj _ _))

def model (k : Fin 4) : SimpleGraph (Fin 8) :=
  if h : k.val < 3 then SubcubicEight.profile ⟨k.val,h⟩ else wagner

instance (k : Fin 4) : DecidableRel (model k).Adj := by
  unfold model
  split <;> infer_instance

@[simp] theorem model_three : model 3 = wagner := rfl

theorem model_profile (i : Fin 3) :
    model ⟨i.val,i.isLt.trans (by decide : 3 < 4)⟩ = SubcubicEight.profile i := by
  simp [model,i.isLt]

def modelEdges (k : Fin 4) : List (Fin 8 × Fin 8) :=
  if h : k.val < 3 then SubcubicEight.profileEdges ⟨k.val,h⟩ else wagnerEdges

theorem model_edge_iff : ∀ k u v, (model k).Adj u v ↔
    (u,v) ∈ modelEdges k ∨ (v,u) ∈ modelEdges k := by
  decide +kernel

def portList (k : Fin 4) (p : Fin 8) : List (Fin 8) :=
  (List.finRange 8).filter fun u => decide ((model k).Adj p u)

def port (k : Fin 4) (p : Fin 8) (i : Fin 3) : Fin 8 :=
  (portList k p)[i.val]?.getD 0

theorem port_adj : ∀ k p, (model k).degree p = 3 → ∀ i,
    (model k).Adj p (port k p i) := by decide +kernel

theorem port_cover : ∀ k p, (model k).degree p = 3 → ∀ z,
    (model k).Adj p z → ∃ i, port k p i = z := by decide +kernel

theorem port_inj : ∀ k p, (model k).degree p = 3 → Function.Injective (port k p) := by
  decide +kernel

def GoodAt (k : Fin 4) (p : Fin 8) (old : Fin 8 → Fin 8 → Bool) (a : Fin 8 → Bool) : Prop :=
  ∀ u w, u ≠ p → w ≠ p → (model k).Adj u w → ¬(a u = old u w ∧ a w = old u w)

end DegreeEight.Q3Fan

end Q3FanModelSource


section Q3FanResponsesSource

/- The two ten-edge subcubic profiles can be paired with any of the four
subcubic models across a three-port. The trial cuts use only three edge bits. -/
namespace DegreeEight.Q3Fan

open SimpleGraph

abbrev Edge := Fin 8 × Fin 8
abbrev Bits := Bool × Bool × Bool

def cut (a : Fin 256) (u : Fin 8) : Bool := a.val.testBit u.val

def outerEdges (k : Fin 4) (p : Fin 8) : List Edge :=
  (modelEdges k).filter fun e => (e.1 != p) && (e.2 != p)

def trials (k : Fin 4) (p : Fin 8) : List (Fin 256) := (trialData k p).1

def activeEdge (k : Fin 4) (p : Fin 8) (i : Fin 3) : Edge :=
  (trialData k p).2[i.val]?.getD (0,0)

def bitsOf (k : Fin 4) (p : Fin 8) (old : Fin 8 → Fin 8 → Bool) : Bits :=
  (old (activeEdge k p 0).1 (activeEdge k p 0).2,
   old (activeEdge k p 1).1 (activeEdge k p 1).2,
   old (activeEdge k p 2).1 (activeEdge k p 2).2)

def edgeBit (k : Fin 4) (p : Fin 8) (b : Bits) (e : Edge) : Bool :=
  if e = activeEdge k p 0 then b.1 else
    if e = activeEdge k p 1 then b.2.1 else
      if e = activeEdge k p 2 then b.2.2 else false

def safe (k : Fin 4) (p : Fin 8) (b : Bits) (a : Fin 256) : Bool :=
  (outerEdges k p).all fun e => !((cut a e.1 == edgeBit k p b e) &&
    (cut a e.2 == edgeBit k p b e))

def onPorts (k : Fin 4) (p : Fin 8) (a : Fin 256) (i : Fin 3) : Bool :=
  cut a (port k p i)

def compatible (f g : Fin 3 → Bool) : Prop :=
  ∃ s : Bool, ∀ i : Fin 3, ¬ (f i = s ∧ g i = s)

instance (f g : Fin 3 → Bool) : Decidable (compatible f g) := by
  unfold compatible
  infer_instance

private theorem relevant : ∀ (k : Fin 4) (p : Fin 8) (a : Fin 256),
    a ∈ trials k p → ∀ e ∈ outerEdges k p, cut a e.1 = cut a e.2 →
    e = activeEdge k p 0 ∨ e = activeEdge k p 1 ∨ e = activeEdge k p 2 := by
  intro k p
  fin_cases k <;> fin_cases p <;> decide +kernel

private theorem left_checked (k : Fin 4) (p : Fin 8) :
    k.val < 2 → (model k).degree p = 3 →
    ∀ (l : Bits) (f g : Fin 3 → Bool), f ≠ g →
      (trials k p).any (fun a => safe k p l a &&
        decide (compatible (onPorts k p a) f ∨ compatible (onPorts k p a) g)) = true := by
  fin_cases k <;> fin_cases p <;> decide +kernel

private theorem right_checked (k : Fin 4) (p : Fin 8) :
    (model k).degree p = 3 →
    ∀ (l : Bits) (f : Fin 3 → Bool),
      (trials k p).any (fun a => safe k p l a && decide (onPorts k p a ≠ f)) = true := by
  fin_cases k <;> fin_cases p <;> decide +kernel

private theorem edgeBit_agrees (k : Fin 4) (p : Fin 8) (old : Fin 8 → Fin 8 → Bool) (e : Edge)
    (he : e = activeEdge k p 0 ∨ e = activeEdge k p 1 ∨ e = activeEdge k p 2) :
    edgeBit k p (bitsOf k p old) e = old e.1 e.2 := by
  unfold edgeBit
  split
  · rename_i h
    simp only [bitsOf,h]
  · split
    · rename_i h
      simp only [bitsOf,h]
    · split
      · rename_i h
        simp only [bitsOf,h]
      · tauto

private theorem safe_sound (k : Fin 4) (p : Fin 8) (old : Fin 8 → Fin 8 → Bool)
    (hsym : ∀ u w, old u w = old w u) (a : Fin 256) (ha : a ∈ trials k p)
    (hgood : safe k p (bitsOf k p old) a = true) : GoodAt k p old (cut a) := by
  have hs : ∀ e ∈ outerEdges k p, ¬ (cut a e.1 = old e.1 e.2 ∧ cut a e.2 = old e.1 e.2) := by
    intro e he h
    have hr := relevant k p a ha e he (h.1.trans h.2.symm)
    have hbit := edgeBit_agrees k p old e hr
    have hh := List.all_eq_true.mp hgood e he
    simp [hbit,h.1,h.2] at hh
  intro u w hu hw hadj h
  rcases (model_edge_iff k u w).mp hadj with he|he
  · have ho : (u,w) ∈ outerEdges k p := List.mem_filter.mpr ⟨he,by simp [hu,hw]⟩
    exact hs (u,w) ho h
  · have ho : (w,u) ∈ outerEdges k p := List.mem_filter.mpr ⟨he,by simp [hu,hw]⟩
    exact hs (w,u) ho (by rw [hsym w u]; exact h.symm)

theorem e10_responses (k : Fin 4) (p : Fin 8) (h10 : k.val < 2)
    (hdeg : (model k).degree p = 3) (old : Fin 8 → Fin 8 → Bool)
    (hsym : ∀ u w, old u w = old w u) (f g : Fin 3 → Bool) (hne : f ≠ g) :
    ∃ (a : Fin 8 → Bool) (s : Bool), GoodAt k p old a ∧
      ((∀ i, ¬ (a (port k p i) = s ∧ f i = s)) ∨
       (∀ i, ¬ (a (port k p i) = s ∧ g i = s))) := by
  have hb := left_checked k p h10 hdeg (bitsOf k p old) f g hne
  obtain ⟨a,ha,hb⟩ := List.any_eq_true.mp hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hsafe := safe_sound k p old hsym a ha hb.1
  rcases hb.2 with ⟨s,hs⟩ | ⟨s,hs⟩
  · exact ⟨cut a,s,hsafe,Or.inl hs⟩
  · exact ⟨cut a,s,hsafe,Or.inr hs⟩

theorem two_responses (k : Fin 4) (p : Fin 8) (hdeg : (model k).degree p = 3)
    (old : Fin 8 → Fin 8 → Bool) (hsym : ∀ u w, old u w = old w u) :
    ∃ a b : Fin 8 → Bool, GoodAt k p old a ∧ GoodAt k p old b ∧
      (fun i => a (port k p i)) ≠ (fun i => b (port k p i)) := by
  have aux (f : Fin 3 → Bool) : ∃ a, GoodAt k p old (cut a) ∧ onPorts k p a ≠ f := by
    obtain ⟨a,ha,h⟩ := List.any_eq_true.mp (right_checked k p hdeg (bitsOf k p old) f)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨a,safe_sound k p old hsym a ha h.1,h.2⟩
  obtain ⟨a,ha,_⟩ := aux (fun _ => false)
  obtain ⟨b,hb,hn⟩ := aux (onPorts k p a)
  exact ⟨cut a,cut b,ha,hb,Ne.symm hn⟩

end DegreeEight.Q3Fan

end Q3FanResponsesSource


section SubcubicEightSource

/- Classification of the eight-vertex subcubic links with ten or eleven edges. -/

open Finset SimpleGraph
open scoped Classical

namespace DegreeEight.SubcubicEight

private theorem adjacent_cubic_vertices {V : Type} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hdeg : ∀ v, 2 ≤ L.degree v ∧ L.degree v ≤ 3)
    (he : 10 ≤ L.edgeFinset.card) : ∃ a b, L.Adj a b ∧ L.degree a = 3 ∧ L.degree b = 3 := by
  let U : Finset V := univ.filter fun v => L.degree v = 3
  let D : Finset V := Uᶜ
  have high (v : V) : v ∈ U ↔ L.degree v = 3 := by simp [U]
  have low (v : V) (hv : v ∈ D) : L.degree v = 2 := by
    have hh := (mem_compl.mp hv : v ∉ U)
    have h := hdeg v
    rw [high] at hh
    omega
  have hp : U.card + D.card = 8 := by
    have hu := U.card_le_univ
    rw [hV] at hu
    simp only [D, card_compl, hV]
    omega
  have hsU : ∑ v ∈ U, L.degree v = 3 * U.card := by
    rw [sum_congr rfl (fun v hv => (high v).mp hv)]
    simp [mul_comm]
  have hsD : ∑ v ∈ D, L.degree v = 2 * D.card := by
    rw [sum_congr rfl (fun v hv => low v hv)]
    simp [mul_comm]
  have hsum := L.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl U, ← show D = Uᶜ from rfl, hsU, hsD] at hsum
  have hU : 4 ≤ U.card := by omega
  by_contra! hn
  have hNbr (v : V) (hv : v ∈ U) : L.neighborFinset v ⊆ D := by
    intro w hw
    apply mem_compl.mpr
    intro hwu
    exact hn v w ((L.mem_neighborFinset v w).mp hw) ((high v).mp hv) ((high w).mp hwu)
  have count (s : Finset V) (v : V) :
      ∑ w ∈ s, (if L.Adj v w then 1 else 0) = (s.filter (L.Adj v)).card := by
    rw [← sum_filter]
    simp
  have lower (v : V) (hv : v ∈ U) :
      ∑ w ∈ D, (if L.Adj v w then 1 else 0) = L.degree v := by
    rw [count, ← L.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [mem_filter, L.mem_neighborFinset]
    exact ⟨And.right, fun h => ⟨hNbr v hv ((L.mem_neighborFinset v w).mpr h),h⟩⟩
  have upper (v : V) (hv : v ∈ D) :
      ∑ w ∈ U, (if L.Adj v w then 1 else 0) ≤ L.degree v := by
    rw [count, ← L.card_neighborFinset_eq_degree]
    exact card_le_card (fun w hw => (L.mem_neighborFinset v w).mpr (mem_filter.mp hw).2)
  have hle : 3 * U.card ≤ 2 * D.card := calc
    3 * U.card = ∑ v ∈ U, ∑ w ∈ D, (if L.Adj v w then 1 else 0) := by
      rw [sum_congr rfl lower, hsU]
    _ = ∑ w ∈ D, ∑ v ∈ U, (if L.Adj w v then 1 else 0) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro w hw
      apply sum_congr rfl
      intro v hv
      rw [L.adj_comm v w]
    _ ≤ 2 * D.card := by rw [← hsD]; exact sum_le_sum upper
  omega

private theorem canonical_chart {V : Type} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hL : L.CliqueFree 3) {o a : V} (oa : L.Adj o a)
    (hco : L.degree o = 3) (hca : L.degree a = 3) :
    ∃ f : Fin 8 ≃ V,
      (∀ j, L.Adj (f 0) (f j) ↔ j = 1 ∨ j = 2 ∨ j = 3) ∧
      ∀ j, L.Adj (f 1) (f j) ↔ j = 0 ∨ j = 4 ∨ j = 5 := by
  have ha : a ∈ L.neighborFinset o := (L.mem_neighborFinset o a).mpr oa
  have hN0c : ((L.neighborFinset o).erase a).card = 2 := by
    rw [card_erase_of_mem ha, L.card_neighborFinset_eq_degree, hco]
  obtain ⟨b,c,hbc,hN0erase⟩ := card_eq_two.mp hN0c
  have hN0 : L.neighborFinset o = {a,b,c} := by rw [← insert_erase ha, hN0erase]
  have hbm : b ∈ (L.neighborFinset o).erase a := by rw [hN0erase]; simp
  have hcm : c ∈ (L.neighborFinset o).erase a := by rw [hN0erase]; simp
  have hab : a ≠ b := (mem_erase.mp hbm).1.symm
  have hac : a ≠ c := (mem_erase.mp hcm).1.symm
  have ob : L.Adj o b := (L.mem_neighborFinset o b).mp (by rw [hN0]; simp)
  have oc : L.Adj o c := (L.mem_neighborFinset o c).mp (by rw [hN0]; simp)
  have ho : o ∈ L.neighborFinset a := (L.mem_neighborFinset a o).mpr oa.symm
  have hN1c : ((L.neighborFinset a).erase o).card = 2 := by
    rw [card_erase_of_mem ho, L.card_neighborFinset_eq_degree, hca]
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

private theorem below_cases : ∀ i : Fin 8, i.val < 4 →
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel

private theorem remaining_row (Q : SimpleGraph (Fin 8)) (hQ : Q.CliqueFree 3)
    (h0 : ∀ j, Q.Adj 0 j ↔ j = 1 ∨ j = 2 ∨ j = 3)
    (i : Fin 8) (hi : i = 2 ∨ i = 3) (hc : 2 ≤ Q.degree i ∧ Q.degree i ≤ 3) :
    ∃ r : Fin 10, ∀ j, Q.Adj i j ↔ j = 0 ∨ rowMem r j = true := by
  have h0i : Q.Adj 0 i := (h0 i).mpr (Or.inr hi)
  have hN0 : 0 ∈ Q.neighborFinset i := (Q.mem_neighborFinset i 0).mpr h0i.symm
  let N := (Q.neighborFinset i).erase 0
  have hn : N.card = 1 ∨ N.card = 2 := by
    change ((Q.neighborFinset i).erase 0).card = 1 ∨ ((Q.neighborFinset i).erase 0).card = 2
    rw [card_erase_of_mem hN0, Q.card_neighborFinset_eq_degree]
    omega
  have hp : ∃ d e, N = {d,e} := by
    rcases hn with hn | hn
    · obtain ⟨d,hd⟩ := card_eq_one.mp hn
      exact ⟨d,d,by simpa using hd⟩
    · obtain ⟨d,e,_,hd⟩ := card_eq_two.mp hn
      exact ⟨d,e,hd⟩
  obtain ⟨d,e,hN⟩ := hp
  have outside (j : Fin 8) (hj : j ∈ N) : 4 ≤ j.val := by
    by_contra! hn
    rcases below_cases j hn with hj0 | hj1 | hj2 | hj3
    · exact (mem_erase.mp hj).1 hj0
    all_goals
      have h0j := (h0 j).mpr (by tauto)
      exact triangle_false Q hQ h0i
        ((Q.mem_neighborFinset i j).mp (mem_erase.mp hj).2) h0j
  obtain ⟨r,hr⟩ := rowPair_cover d e
    (outside d (by rw [hN]; simp)) (outside e (by rw [hN]; simp))
  have hN' : Q.neighborFinset i = {0,d,e} := by
    rw [← insert_erase hN0, ← show N = (Q.neighborFinset i).erase 0 from rfl, hN]
  refine ⟨r, fun j => ?_⟩
  rw [← Q.mem_neighborFinset, hN']
  rcases hr with hr | hr
  · simp [rowMem, hr]
  · simp [rowMem, hr, or_comm]

private theorem represented_adj (Q : SimpleGraph (Fin 8)) (hQ : Q.CliqueFree 3)
    (h0 : ∀ j, Q.Adj 0 j ↔ j = 1 ∨ j = 2 ∨ j = 3)
    (r s : Fin 10) (h1 : ∀ j, Q.Adj 1 j ↔ j = 0 ∨ j = 4 ∨ j = 5)
    (h2 : ∀ j, Q.Adj 2 j ↔ j = 0 ∨ rowMem r j = true)
    (h3 : ∀ j, Q.Adj 3 j ↔ j = 0 ∨ rowMem s j = true) :
    ∃ m : Fin 32, ∀ i j, Q.Adj i j ↔ modelAdj r s m i j = true := by
  let m := encode (fun k => decide (Q.Adj (outsideEdge k).1 (outsideEdge k).2))
  have hmask (k : Fin 5) : m.val.testBit k.val = true ↔
      Q.Adj (outsideEdge k).1 (outsideEdge k).2 := by
    simp [m, encode_agrees]
  have hn45 : ¬ Q.Adj 4 5 :=
    fun h => triangle_false Q hQ ((h1 4).mpr (by decide)) h ((h1 5).mpr (by decide))
  have low (i j : Fin 8) (hi : i.val < 4) :
      edgeForward r s m i j = true ↔ Q.Adj i j ∧ (i = 0 ∨ j ≠ 0) := by
    rcases below_cases i hi with rfl | rfl | rfl | rfl
    · simp [edgeForward, h0, or_assoc]
    · by_cases hj : j = 0 <;> simp [edgeForward, h1, hj]
    · by_cases hj : j = 0 <;> simp [edgeForward, h2, hj, rowMem_zero]
    · by_cases hj : j = 0 <;> simp [edgeForward, h3, hj, rowMem_zero]
  have high (i j : Fin 8) (hi : 4 ≤ i.val) :
      edgeForward r s m i j = true ↔ ∃ k : Fin 5, outsideEdge k = (i,j) ∧ Q.Adj i j := by
    have hi0 : i ≠ 0 := fun h => by subst i; omega
    have hi1 : i ≠ 1 := fun h => by subst i; omega
    have hi2 : i ≠ 2 := fun h => by subst i; omega
    have hi3 : i ≠ 3 := fun h => by subst i; omega
    simp only [edgeForward, hi0, hi1, hi2, hi3, if_false]
    cases hc : outsideCode i j with
    | none =>
      constructor
      · simp
      · rintro ⟨k,hk,_⟩
        have hh := (outsideCode_spec i j k).mpr hk
        rw [hc] at hh
        contradiction
    | some k =>
      have hk := (outsideCode_spec i j k).mp hc
      constructor
      · intro hb
        exact ⟨k,hk,by simpa only [hk] using (hmask k).mp hb⟩
      · rintro ⟨_,_,ha⟩
        exact (hmask k).mpr (by simpa only [hk] using ha)
  have forward_sound (i j : Fin 8) (h : edgeForward r s m i j = true) : Q.Adj i j := by
    by_cases hi : i.val < 4
    · exact ((low i j hi).mp h).1
    · obtain ⟨_,_,h⟩ := (high i j (by omega)).mp h
      exact h
  refine ⟨m, fun i j => ?_⟩
  simp only [modelAdj, Bool.or_eq_true]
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
    obtain ⟨k,hk | hk⟩ := outsideEdge_cover i j (by omega) (by omega) hij.ne
      (fun ⟨hi,hj⟩ => hn45 (hi ▸ hj ▸ hij)) (fun ⟨hi,hj⟩ => hn45 (hi ▸ hj ▸ hij.symm))
    · exact Or.inl ((high i j (by omega)).mpr ⟨k,hk,hij⟩)
    · exact Or.inr ((high j i (by omega)).mpr ⟨k,hk,hij.symm⟩)
  · exact fun h => h.elim (forward_sound i j) (fun hh => (forward_sound j i hh).symm)

/-- A triangle-free eight-vertex link with degrees two or three, ten or eleven edges,
    and no cut leaving at most one monochromatic edge is one of three profiles. -/
theorem classify_eight {V : Type} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hTF : L.CliqueFree 3) (hNear : ¬ DegreeEight.NearBipartite L)
    (hdeg : ∀ v, 2 ≤ L.degree v ∧ L.degree v ≤ 3)
    (he : L.edgeFinset.card = 10 ∨ L.edgeFinset.card = 11) :
    ∃ i : Fin 3, Nonempty (L ≃g profile i) := by
  have he10 : 10 ≤ L.edgeFinset.card := by omega
  obtain ⟨a,b,hab,ha,hb⟩ := adjacent_cubic_vertices hV L hdeg he10
  obtain ⟨f,h0,h1⟩ := canonical_chart hV L hTF hab ha hb
  let Q := L.comap f
  have hQdeg (i : Fin 8) : Q.degree i = L.degree (f i) :=
    ((SimpleGraph.Iso.comap f L).degree_eq i).symm
  have hQc (i : Fin 8) : 2 ≤ Q.degree i ∧ Q.degree i ≤ 3 := hQdeg i ▸ hdeg (f i)
  have hQ : Q.CliqueFree 3 := by
    intro t ht
    obtain ⟨u,v,w,uv,uw,vw,_⟩ := is3Clique_iff.mp ht
    exact triangle_false L hTF uv vw uw
  obtain ⟨r,h2⟩ := remaining_row Q hQ h0 2 (Or.inl rfl) (hQc 2)
  obtain ⟨s,h3⟩ := remaining_row Q hQ h0 3 (Or.inr rfl) (hQc 3)
  obtain ⟨m,hm⟩ := represented_adj Q hQ h0 r s h1 h2 h3
  have hd (i : Fin 8) : numericDegree r s m i = Q.degree i := by
    let li := (List.finRange 8).filter (modelAdj r s m i)
    have hn := (List.nodup_finRange 8).filter (modelAdj r s m i)
    have hl : li.toFinset = Q.neighborFinset i := by
      ext j
      simp [li, Q.mem_neighborFinset, hm]
    change li.length = Q.degree i
    rw [← List.toFinset_card_of_nodup (show li.Nodup from hn), hl, Q.card_neighborFinset_eq_degree]
  have hdb : degreeBounds r s m := by
    unfold degreeBounds
    rw [← degreeAt4_eq, ← degreeAt5_eq, ← degreeAt6_eq, ← degreeAt7_eq]
    simp only [hd]
    exact ⟨hQc 4,hQc 5,hQc 6,hQc 7⟩
  have hw := checked_model r s m hdb
  unfold CertificateOK at hw
  split at hw
  · exact hw.elim
  · rename_i cut u v _
    exfalso
    apply hNear
    refine ⟨fun x => cut.val.testBit (f.symm x).val, f u, f v, ?_⟩
    intro x y hxy hsame
    have hxy' : Q.Adj (f.symm x) (f.symm y) := by simpa [Q] using hxy
    rcases hw _ _ ((hm _ _).mp hxy') hsame with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by simpa using congrArg f hx, by simpa using congrArg f hy⟩
    · exact Or.inr ⟨by simpa using congrArg f hx, by simpa using congrArg f hy⟩
  · rename_i i p _
    let ep := Equiv.ofBijective p ⟨fun _ _ => hw.1 _ _, Finite.surjective_of_injective (fun _ _ => hw.1 _ _)⟩
    let iso : profile i ≃g L :=
      { toEquiv := ep.trans f
        map_rel_iff' := fun {u v} => (hm (p u) (p v)).trans (hw.2 u v) }
    exact ⟨i,⟨iso.symm⟩⟩
  · rename_i u v w _
    exact (triangle_false Q hQ ((hm _ _).mpr hw.1) ((hm _ _).mpr hw.2.2) ((hm _ _).mpr hw.2.1)).elim
  · exfalso
    have hL3 (v : V) : L.degree v = 3 := by
      obtain ⟨i,rfl⟩ := f.surjective v
      rw [← hQdeg, ← hd]
      exact hw i
    have hsum := L.sum_degrees_eq_twice_card_edges
    simp only [hL3, sum_const, card_univ, hV, smul_eq_mul] at hsum
    omega


end DegreeEight.SubcubicEight

end SubcubicEightSource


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


section Q3FanCoreSource

/- The codegree-three recoloring obstruction for the two sparse subcubic profiles. -/

namespace DegreeEight.Q3Fan
open Finset SimpleGraph
open scoped Classical

private theorem cubic_of_twelve {V : Type} [Fintype V] (L : SimpleGraph V)
    (hV : Fintype.card V = 8) (hmax : ∀ v, L.degree v ≤ 3)
    (he : L.edgeFinset.card = 12) : ∀ v, L.degree v = 3 := by
  intro v
  by_contra h
  have hv : L.degree v < 3 := lt_of_le_of_ne (hmax v) h
  have hs := sum_lt_sum (s := (univ : Finset V))
    (fun w _ => hmax w) ⟨v, mem_univ v, hv⟩
  rw [L.sum_degrees_eq_twice_card_edges, he, sum_const, card_univ, hV, smul_eq_mul] at hs
  omega

theorem classify_models {V : Type} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hTF : L.CliqueFree 3) (hNear : ¬ NearBipartite L)
    (hdeg : ∀ v, 2 ≤ L.degree v ∧ L.degree v ≤ 3)
    (he : 10 ≤ L.edgeFinset.card) : ∃ k : Fin 4, Nonempty (model k ≃g L) := by
  have hs := sum_le_sum (s := (univ : Finset V)) (fun v _ => (hdeg v).2)
  rw [L.sum_degrees_eq_twice_card_edges, sum_const, card_univ, hV, smul_eq_mul] at hs
  by_cases h12 : L.edgeFinset.card = 12
  · obtain ⟨f,hf⟩ := cubic_eq_wagner hV L hTF hNear (cubic_of_twelve L hV (fun v => (hdeg v).2) h12)
    refine ⟨3, ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩⟩
    intro u v
    exact hf u v
  · obtain ⟨i,⟨f⟩⟩ := SubcubicEight.classify_eight hV L hTF hNear hdeg (by omega)
    refine ⟨⟨i.val,i.isLt.trans (by decide : 3 < 4)⟩, ?_⟩
    rw [model_profile]
    exact ⟨f.symm⟩

theorem classify_models_ten {V : Type} [Fintype V] (hV : Fintype.card V = 8)
    (L : SimpleGraph V) (hTF : L.CliqueFree 3) (hNear : ¬ NearBipartite L)
    (hdeg : ∀ v, 2 ≤ L.degree v ∧ L.degree v ≤ 3)
    (he : L.edgeFinset.card = 10) : ∃ k : Fin 4, k.val < 2 ∧ Nonempty (model k ≃g L) := by
  obtain ⟨i,⟨f⟩⟩ := SubcubicEight.classify_eight hV L hTF hNear hdeg (Or.inl he)
  have hcard := f.card_edgeFinset_eq
  rw [he, SubcubicEight.profile_edge_count] at hcard
  have hi : i ≠ 2 := by
    intro h
    simp [h] at hcard
  have hv : i.val < 2 := by
    have hle := i.isLt
    by_contra! hge
    have h : i.val = (2 : Fin 3).val := by omega
    exact hi (Fin.ext h)
  refine ⟨⟨i.val,i.isLt.trans (by decide : 3 < 4)⟩, hv, ?_⟩
  rw [model_profile]
  exact ⟨f.symm⟩

theorem no_critical_q3_of_models {n : ℕ} {C : SimpleGraph (Fin n)} {u v : Fin n}
    (huv : C.Adj u v) (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : OMA.TriangleEdgeColorable (C.deleteEdges {s(u,v)}))
    (k l : Fin 4) (hk : k.val < 2)
    (f : model k ≃g C.induce (C.neighborSet u))
    (g : model l ≃g C.induce (C.neighborSet v))
    (hf : (C.induce (C.neighborSet u)).degree ⟨v,huv⟩ = 3)
    (hg : (C.induce (C.neighborSet v)).degree ⟨u,huv.symm⟩ = 3) : False := by
  let p := f.symm ⟨v,huv⟩
  let q := g.symm ⟨u,huv.symm⟩
  have hp : (model k).degree p = 3 := (f.symm.degree_eq _).trans hf
  have hq : (model l).degree q = 3 := (g.symm.degree_eq _).trans hg
  let F : Q3Chart.Chart C huv (model k) := ⟨f, port k p, port_inj k p hp,
    port_adj k p hp, port_cover k p hp⟩
  let H : Q3Chart.Chart C huv.symm (model l) := ⟨g, port l q, port_inj l q hq,
    port_adj l q hq, port_cover l q hq⟩
  exact Q3Chart.no_critical_pair_of_two_responses huv F H
    (fun hc => hbad ((triangleEdgeColorable_iff _).mpr hc))
    ((triangleEdgeColorable_iff _).mp hdel)
    (e10_responses k p hk hp) (two_responses l q hq)

end DegreeEight.Q3Fan

end Q3FanCoreSource


section SparseLinkColoringSource

/- A triangle-free link on eight vertices with at most nine edges is adaptable
when all its vertices have degree at least two. -/

open Finset SimpleGraph
open scoped Classical

namespace DegreeEight

private theorem common_neighbor_of_two_walk {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : p.length = 2) : ∃ w, G.Adj u w ∧ G.Adj v w := by
  cases p with
  | nil => simp at h
  | @cons a b c hab p =>
    cases p with
    | nil => simp at h
    | @cons b d c hbd q =>
      have h0 : q.length = 0 := by simp only [Walk.length_cons] at h; omega
      have hdc := Walk.eq_of_length_eq_zero h0
      exact ⟨b, hab, hdc ▸ hbd.symm⟩

private theorem path_length_of_bad_edge {V : Type} {G T : SimpleGraph V}
    (hG : G.CliqueFree 3) (hTG : T ≤ G) (c : T.Coloring Bool) {u v : V}
    (huv : G.Adj u v) (hc : c u = c v) (p : T.Walk u v) : 4 ≤ p.length := by
  have h0 : p.length ≠ 0 := fun h => huv.ne (Walk.eq_of_length_eq_zero h)
  have h2 : p.length ≠ 2 := by
    intro h
    obtain ⟨w, huw, hvw⟩ := common_neighbor_of_two_walk p h
    exact triangle_false G hG huv (hTG hvw) (hTG huw)
  obtain ⟨k, hk⟩ := (c.even_length_iff_congr p).2 (by rw [hc])
  omega

private theorem reach_either_after_tree_edge_delete {V : Type} {T : SimpleGraph V}
    (hT : T.Connected) (a b : V) (x : V) :
    (T.deleteEdges {s(a, b)}).Reachable a x ∨ (T.deleteEdges {s(a, b)}).Reachable b x := by
  let F := T.deleteEdges {s(a, b)}
  have hStep (u z : V) (p : T.Walk u z) :
      (F.Reachable a z ∨ F.Reachable b z) → F.Reachable a u ∨ F.Reachable b u := by
    induction p with
    | nil => exact id
    | @cons u w z hu p ih =>
      intro hz
      by_cases he : s(u, w) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨he', _⟩ | ⟨he', _⟩
        · exact Or.inl (he'.symm ▸ ⟨Walk.nil⟩)
        · exact Or.inr (he'.symm ▸ ⟨Walk.nil⟩)
      · have h' : F.Adj w u := (deleteEdges_adj.mpr ⟨hu, by simpa using he⟩).symm
        exact (ih hz).imp (fun h => h.trans h'.reachable) (fun h => h.trans h'.reachable)
  obtain ⟨p⟩ := hT.preconnected x a
  exact hStep x a p (Or.inl ⟨Walk.nil⟩)

/-- A connected triangle-free graph with at most eight vertices and at most
one more edge than vertex is bipartite after erasing at most one edge. -/
theorem near_bipartite_of_connected_sparse {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (hConn : G.Connected)
    (hV : Fintype.card V ≤ 8) (hE : G.edgeFinset.card ≤ Fintype.card V + 1) : NearBipartite G := by
  classical
  obtain ⟨T, hTG, hT⟩ := hConn.exists_isTree_le
  let c : T.Coloring Bool := recolorOfEquiv T finTwoEquiv hT.coloringTwo
  by_contra hNot
  obtain ⟨u₁, v₁, he₁, hc₁⟩ : ∃ u v, G.Adj u v ∧ c u = c v := by
    by_contra! h
    obtain ⟨a⟩ := hConn.nonempty
    exact hNot ⟨c, a, a, fun x y hxy hcol => (h x y hxy hcol).elim⟩
  obtain ⟨u₂, v₂, he₂, hc₂, hne⟩ : ∃ u v, G.Adj u v ∧ c u = c v ∧ s(u, v) ≠ s(u₁, v₁) := by
    by_contra! h
    exact hNot ⟨c, u₁, v₁, fun x y hxy hcol => Sym2.eq_iff.mp (h x y hxy hcol)⟩
  let R := G.edgeFinset \ T.edgeFinset
  have hTsmall : T.edgeFinset.card ≤ 7 := by have h := hT.card_edgeFinset; omega
  have hR : R.card ≤ 2 := by
    have h := hT.card_edgeFinset
    change (G.edgeFinset \ T.edgeFinset).card ≤ 2
    rw [card_sdiff_of_subset (edgeFinset_mono hTG)]
    omega
  have hRexact : R = {s(u₁, v₁), s(u₂, v₂)} := by
    have h₁ : s(u₁, v₁) ∈ R := mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr he₁,
      fun h => c.valid (T.mem_edgeFinset.mp h) hc₁⟩
    have h₂ : s(u₂, v₂) ∈ R := mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr he₂,
      fun h => c.valid (T.mem_edgeFinset.mp h) hc₂⟩
    apply (eq_of_subset_of_card_le (show ({s(u₁, v₁), s(u₂, v₂)} : Finset (Sym2 V)) ⊆ R from ?_) ?_).symm
    · simp [insert_subset_iff, h₁, h₂]
    · simpa [card_pair (Ne.symm hne)] using hR
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u₁ v₁
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path u₂ v₂
  have hpLength := path_length_of_bad_edge hG hTG c he₁ hc₁ p
  have hqLength := path_length_of_bad_edge hG hTG c he₂ hc₂ q
  have hpCard : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hp.support_nodup), Walk.length_edges]
  have hqCard : q.edges.toFinset.card = q.length := by
    rw [List.toFinset_card_of_nodup (Walk.edges_nodup_of_support_nodup hq.support_nodup), Walk.length_edges]
  obtain ⟨e, hep, heq⟩ : ∃ e ∈ p.edges, e ∈ q.edges := by
    by_contra! h
    have hdis : Disjoint p.edges.toFinset q.edges.toFinset := by
      apply Finset.disjoint_left.mpr
      intro e he he'
      exact h e (List.mem_toFinset.mp he) (List.mem_toFinset.mp he')
    have hSub : p.edges.toFinset ∪ q.edges.toFinset ⊆ T.edgeFinset := by
      intro e he
      rcases mem_union.mp he with he | he
      · exact T.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
      · exact T.mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hcap := card_le_card hSub
    rw [card_union_of_disjoint hdis, hpCard, hqCard] at hcap
    omega
  obtain ⟨a, b⟩ := e
  let F := T.deleteEdges {s(a, b)}
  have hSeparated {u v : V} {w : T.Walk u v} (hw : w.IsPath) (he : s(a, b) ∈ w.edges) :
      ¬ F.Reachable u v := by
    intro h
    obtain ⟨w', hw'⟩ := reachable_deleteEdges_iff_exists_walk.mp h
    have hEq : w = (w'.toPath : T.Walk u v) := (hT.existsUnique_path u v).unique hw w'.toPath.property
    exact hw' (w'.edges_toPath_subset_edges (hEq ▸ he))
  let d (x : V) := if F.Reachable a x then !(c x) else c x
  have hBad {u v : V} (hcol : c u = c v) (hsep : ¬ F.Reachable u v) : d u ≠ d v := by
    by_cases hu : F.Reachable a u
    · have hv : ¬ F.Reachable a v := fun h => hsep (hu.symm.trans h)
      simp [d, hu, hv, hcol]
    · by_cases hv : F.Reachable a v
      · simp [d, hu, hv, hcol]
      · have hu' := (reach_either_after_tree_edge_delete hT.connected a b u).resolve_left hu
        have hv' := (reach_either_after_tree_edge_delete hT.connected a b v).resolve_left hv
        exact (hsep (hu'.symm.trans hv')).elim
  apply hNot
  refine ⟨d, a, b, ?_⟩
  intro x y hxy hdeq
  by_cases hxyT : T.Adj x y
  · apply Sym2.eq_iff.mp
    by_contra hneF
    have hF : F.Adj x y := deleteEdges_adj.mpr ⟨hxyT, by simpa using hneF⟩
    have hroute : F.Reachable a x ↔ F.Reachable a y :=
      ⟨fun h => h.trans hF.reachable, fun h => h.trans hF.symm.reachable⟩
    apply c.valid hxyT
    by_cases hx : F.Reachable a x
    · simpa [d, hx, hroute.mp hx] using hdeq
    · have hy : ¬ F.Reachable a y := fun h => hx (hroute.mpr h)
      simpa [d, hx, hy] using hdeq
  · have hxyR : s(x, y) ∈ R := mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hxy,
      fun h => hxyT (T.mem_edgeFinset.mp h)⟩
    rw [hRexact] at hxyR
    rcases mem_insert.mp hxyR with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hBad hc₁ (hSeparated hp hep) hdeq).elim
      · exact (hBad hc₁ (hSeparated hp hep) hdeq.symm).elim
    · rcases Sym2.eq_iff.mp (mem_singleton.mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hBad hc₂ (hSeparated hq heq) hdeq).elim
      · exact (hBad hc₂ (hSeparated hq heq) hdeq.symm).elim

private theorem degree_add_two_le_reachable_card {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (hmin : ∀ x, 2 ≤ G.degree x) (v : V) :
    G.degree v + 2 ≤ (univ.filter (G.Reachable v)).card := by
  classical
  have hv := hmin v
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
    rw [G.card_neighborFinset_eq_degree]; omega)
  have hvx := (G.mem_neighborFinset v x).mp hx
  have hvm : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr hvx.symm
  have hdx := hmin x
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((G.neighborFinset x).erase v).card by
    rw [card_erase_of_mem hvm, G.card_neighborFinset_eq_degree]; omega)
  have hyv := (mem_erase.mp hy).1
  have hxy := (G.mem_neighborFinset x y).mp (mem_erase.mp hy).2
  have hyN : y ∉ insert v (G.neighborFinset v) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hyv h
    · exact triangle_false G hG hvx hxy ((G.mem_neighborFinset v y).mp h)
  have vN : v ∉ G.neighborFinset v := by simp
  have hsub : insert y (insert v (G.neighborFinset v)) ⊆ univ.filter (G.Reachable v) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hz with hz | hz
    · rw [hz]
      exact hvx.reachable.trans hxy.reachable
    · rcases mem_insert.mp hz with hz | hz
      · rw [hz]
      · exact ((G.mem_neighborFinset v z).mp hz).reachable
  have h := card_le_card hsub
  rw [card_insert_of_notMem hyN, card_insert_of_notMem vN, G.card_neighborFinset_eq_degree] at h
  omega

/-- Sparse eight-vertex links are adaptable, even if disconnected. -/
theorem sparse_eight_adaptable {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hV : Fintype.card V = 8) (hE : G.edgeFinset.card ≤ 9)
    (hmin : ∀ x, 2 ≤ G.degree x) :
    ∀ c : V → V → Bool, (∀ x y, c x y = c y x) →
      ∃ d : V → Bool, ∀ x y, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  classical
  by_cases hConn : G.Connected
  · exact nearBipartite_adapted G (near_bipartite_of_connected_sparse G hG hConn (by omega) (by omega))
  apply two_regular_adaptable
  intro v
  obtain ⟨w, hw⟩ : ∃ w, ¬ G.Reachable v w := by
    by_contra! h
    have : Nonempty V := ⟨v⟩
    exact hConn ⟨fun x y => (h x).symm.trans (h y)⟩
  let A := univ.filter (G.Reachable v)
  let B := univ.filter (G.Reachable w)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hw ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm)
  have hcap := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint hdis, hV] at hcap
  have ha : G.degree v + 2 ≤ A.card := degree_add_two_le_reachable_card G hG hmin v
  have hb : G.degree w + 2 ≤ B.card := degree_add_two_le_reachable_card G hG hmin w
  have h₁ := hmin v
  have h₂ := hmin w
  omega


end DegreeEight

end SparseLinkColoringSource


section FullSubcubicTen64Source

/- Exclude ten-edge subcubic full pivots using the mixed three-port extension. -/
open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood
open DegreeEight

theorem full_subcubic_ten_impossible_of_mixed64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : G.degree v = 12) (hvpos : 0 < C.degree v)
    (he : (C.induce (C.neighborSet v)).edgeFinset.card = 10)
    (hsub : ∀ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u ≤ 3)
    (hmixed : ∀ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u = 3 →
      C.degree u.val = 8 →
      (∀ w : C.neighborSet u.val, (C.induce (C.neighborSet u.val)).degree w ≤ 3) →
      False) :
    False := by
  classical
  let T := C.neighborFinset v
  let R := T.filter (fun u => G.degree u < 12)
  let q (u : Fin n) := (T.filter (C.Adj u)).card
  let d := ∑ u ∈ T, (C.degree u - 8)
  let L := C.induce (C.neighborSet v)
  have hC := hG.anti hCG
  have full8 := full_core_degree_eight64 hn G C hG hCG hno hdeg hcore hbad hdel
  have hcv := full8 v hv hvpos
  have hT8 : T.card = 8 := (C.card_neighborFinset_eq_degree v).trans hcv
  have htri := FullNeighborhood.double_common C hbad hdel
  have hdense := (full_profile64 hn G C hG hCG hno hdeg hcore htri v hv hvpos).2
  rw [← link_edges_eq_incident_triangles, he, hcv] at hdense
  change 20 + 56 + d + 2*R.card ≤ 84 at hdense
  have active (u : C.neighborSet v) : 0 < C.degree u.val :=
    (C.degree_pos_iff_exists_adj u.val).mpr ⟨v,u.property.symm⟩
  have notNear (u : C.neighborSet v) :=
    core_link_not_near C hbad hdel u.val (active u)
  have hmax4 (u : C.neighborSet v) (hc : C.degree u.val=8) (w : C.neighborSet u.val) :
      (C.induce (C.neighborSet u.val)).degree w ≤ 4 :=
    max_degree_four ((C.card_neighborSet_eq_degree _).trans hc) _
      (link_triangle_free hC _) (notNear u) w
  have noFull (u : C.neighborSet v) (hu : L.degree u=3) : G.degree u.val < 12 := by
    by_contra! h
    have hfull : G.degree u.val = 12 := by have := hdeg u.val; omega
    have hcv' := full8 u.val hfull (active u)
    apply hmixed u hu hcv'
    intro w
    by_contra! hw
    have hw4 : (C.induce (C.neighborSet u.val)).degree w = 4 := by
      have := hmax4 u hcv' w
      omega
    have hleft : (C.induce (C.neighborSet u.val)).degree ⟨v,u.property.symm⟩ = 3 :=
      (link_degree_symm C u.property).symm.trans hu
    have hL8 := (C.card_neighborSet_eq_degree u.val).trans hcv'
    have hEe := (full_four_port_profile64 hn G C hG hCG hno hdeg hcore hbad hdel _
      hfull w hw4).1
    obtain ⟨a,p,q,hne,_,ha,_,_,_,_⟩ :=
      degree_four_twins hL8 _ (link_triangle_free hC _) (notNear u)
        (core_link_min_two C hbad hdel _) w hw4
    have hnw : (⟨v,u.property.symm⟩ : C.neighborSet u.val) ≠ w := by
      intro heq
      rw [heq,hw4] at hleft
      omega
    have hna : (⟨v,u.property.symm⟩ : C.neighborSet u.val) ≠ a := by
      intro heq
      rw [heq] at hleft
      exact (by decide : (4:ℕ) ≠ 3) (ha.symm.trans hleft)
    have htwo := two_four_ten_rest_two hL8 _ (core_link_min_two C hbad hdel _)
      hEe w a hne.symm hw4 ha ⟨v,u.property.symm⟩ hnw hna
    exact (by decide : (2:ℕ) ≠ 3) (htwo.symm.trans hleft)
  have hqBounds (u : Fin n) (hu : u ∈ T) : 2 ≤ q u ∧ q u ≤ 3 := by
    let u' : C.neighborSet v := ⟨u,(C.mem_neighborFinset v u).mp hu⟩
    have heq : L.degree u' = q u := link_degree_eq_filter C v u'
    have hm : 2 ≤ L.degree u' := core_link_min_two C hbad hdel v u'
    have hs : L.degree u' ≤ 3 := hsub u'
    exact ⟨heq ▸ hm, heq ▸ hs⟩
  let Q := T.filter (fun u => q u = 3)
  have hQR : Q ⊆ R := by
    intro u hu
    obtain ⟨hut,huq⟩ := mem_filter.mp hu
    let u' : C.neighborSet v := ⟨u,(C.mem_neighborFinset v u).mp hut⟩
    exact mem_filter.mpr ⟨hut,noFull u' ((link_degree_eq_filter C v u').trans huq)⟩
  have hQ4 : Q.card = 4 := by
    have hsum : (∑ u ∈ T, q u) = 20 := by
      change _ = 20
      unfold q
      change (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) = 20
      rw [Case53Support.link_eq_twice_tri, ← link_edges_eq_incident_triangles, he]
    have hq (u : Fin n) (hu : u ∈ T) : q u = 2 + if q u = 3 then 1 else 0 := by
      have := hqBounds u hu
      split_ifs <;> omega
    rw [sum_congr rfl hq,sum_add_distrib,← Finset.sum_filter] at hsum
    simp only [sum_const,smul_eq_mul,mul_one,hT8] at hsum
    change 16+Q.card = 20 at hsum
    omega
  have hr : 4 ≤ R.card := hQ4 ▸ card_le_card hQR
  have h0 : d = 0 := by omega
  have all8 (u : Fin n) (hu : u ∈ T) : C.degree u = 8 := by
    have hh := Finset.single_le_sum (f := fun u => C.degree u - 8)
      (fun u (_ : u ∈ T) => Nat.zero_le _) hu
    change C.degree u - 8 ≤ d at hh
    have := hcore u (active ⟨u,(C.mem_neighborFinset v u).mp hu⟩)
    omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨huT,huq⟩ := mem_filter.mp hu
  let u' : C.neighborSet v := ⟨u,(C.mem_neighborFinset v u).mp huT⟩
  have hu8 := all8 u huT
  apply hmixed u' ((link_degree_eq_filter C v u').trans huq) hu8
  intro j
  by_contra! h
  have h4 : (C.induce (C.neighborSet u)).degree j = 4 := by
    have hh : (C.induce (C.neighborSet u)).degree j ≤ 4 := hmax4 u' hu8 j
    exact Nat.le_antisymm hh (Nat.succ_le_of_lt h)
  have qback : (C.induce (C.neighborSet u)).degree ⟨v,u'.property.symm⟩ = 3 :=
    (link_degree_symm C u'.property).symm.trans ((link_degree_eq_filter C v u').trans huq)
  obtain ⟨z,hvz,hz⟩ :=
    three_sees_four ((C.card_neighborSet_eq_degree u).trans hu8) _ (link_triangle_free hC u)
      (notNear u') (core_link_min_two C hbad hdel u) ⟨v,u'.property.symm⟩ qback j h4
  have hzT : z.val ∈ T := (C.mem_neighborFinset v z.val).mpr hvz
  exact no_codegree_four_core8 C hC hbad hdel z.property hu8 (all8 z.val hzT) hz

theorem full_subcubic_ten_impossible64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : G.degree v = 12) (hvpos : 0 < C.degree v)
    (he : (C.induce (C.neighborSet v)).edgeFinset.card = 10)
    (hsub : ∀ u : C.neighborSet v, (C.induce (C.neighborSet v)).degree u ≤ 3) :
    False := by
  classical
  let L := C.induce (C.neighborSet v)
  have hC := hG.anti hCG
  have hv8 := full_core_degree_eight64 hn G C hG hCG hno hdeg hcore hbad hdel v hv hvpos
  obtain ⟨k,hk,⟨f⟩⟩ := Q3Fan.classify_models_ten
    ((C.card_neighborSet_eq_degree v).trans hv8) L (link_triangle_free hC v)
    (core_link_not_near C hbad hdel v hvpos)
    (fun u => ⟨core_link_min_two C hbad hdel v u,hsub u⟩) he
  apply full_subcubic_ten_impossible_of_mixed64 hn G C hG hCG hno hdeg hcore hbad hdel v hv hvpos he hsub
  intro u hq hu8 huSub
  let R := C.induce (C.neighborSet u.val)
  have hupos : 0 < C.degree u.val := by omega
  have hUcard := (C.card_neighborSet_eq_degree u.val).trans hu8
  have hTF := link_triangle_free hC u.val
  have hmin := core_link_min_two C hbad hdel u.val
  have hE : 10 ≤ R.edgeFinset.card := by
    by_contra! h
    exact core_link_not_adaptable C hbad hdel u.val hupos
      (sparse_eight_adaptable R hTF hUcard (Nat.le_of_lt_succ h) hmin)
  obtain ⟨l,⟨g⟩⟩ := Q3Fan.classify_models hUcard R hTF
    (core_link_not_near C hbad hdel u.val hupos) (fun w => ⟨hmin w,huSub w⟩) hE
  exact Q3Fan.no_critical_q3_of_models u.property hbad (hdel _ u.property) k l hk f g hq
    ((link_degree_symm C u.property).symm.trans hq)

end FullNeighborhood

end FullSubcubicTen64Source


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


section FullTwelveWagner64Source

/- A full degree-eight core vertex with twelve incident triangles is locally
 Wagner in the order-64 extremal case. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
open DegreeEight

theorem full_twelve_wagner64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hd : G.degree v=12) (hv : 0 < C.degree v)
    (he : ((C.cliqueFinset 3).filter (fun s => v ∈ s)).card=12) :
    Nonempty (WagnerChart C v) := by
  classical
  have hC : C.CliqueFree 4 := hg.anti hCG
  have htri := FullNeighborhood.double_common C hbad hdel
  have hc := full_core_degree_eight64 hn G C hg hCG hno hdeg hcore hbad hdel v hd hv
  have hp := (full_profile64 hn G C hg hCG hno hdeg hcore htri v hd hv).2
  have heL : (C.induce (C.neighborSet v)).edgeFinset.card=12 :=
    (link_edges_eq_incident_triangles C v).trans he
  by_contra hnon
  obtain ⟨u,hu4⟩ := core_nonwagner_eight_twelve_four C hC hbad hdel v hc heL hnon
  obtain ⟨w,hwu,hw4⟩ := degree_four_twelve_second
    ((C.card_neighborSet_eq_degree v).trans hc) (C.induce (C.neighborSet v))
    (link_triangle_free hC v) (core_link_not_near C hbad hdel v hv) u hu4 heL
  have huw : u.val≠w.val := fun hh => hwu (Subtype.ext hh.symm)
  have hport (a : C.neighborSet v) (ha : (C.induce (C.neighborSet v)).degree a=4) :
      9≤C.degree a.val ∧ G.degree a.val<12 := by
    have hpos := (C.degree_pos_iff_exists_adj a.val).mpr ⟨v,a.property.symm⟩
    have hmin := hcore a.val hpos
    have hne : C.degree a.val≠8 := fun h8 => no_codegree_four_core8 C hC hbad hdel a.property hc h8 ha
    have h9 : 9≤C.degree a.val := by omega
    refine ⟨h9,?_⟩
    have hle := hdeg a.val
    by_contra! hge
    have h12 : G.degree a.val=12 := by omega
    have h8 := full_core_degree_eight64 hn G C hg hCG hno hdeg hcore hbad hdel a.val h12 hpos
    omega
  obtain ⟨hu9,hug⟩ := hport u hu4
  obtain ⟨hw9,hwg⟩ := hport w hw4
  have huS := (C.mem_neighborFinset v u.val).mpr u.property
  have hwS := (C.mem_neighborFinset v w.val).mpr w.property
  have hs : ({u.val,w.val} : Finset (Fin n)) ⊆ C.neighborFinset v :=
    insert_subset_iff.mpr ⟨huS,singleton_subset_iff.mpr hwS⟩
  have hexc := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    (f:=fun x => C.degree x-8)
  rw [sum_pair huw] at hexc
  have hr : 2≤((C.neighborFinset v).filter (fun x => G.degree x<12)).card :=
    one_lt_card.mpr ⟨u.val,mem_filter.mpr ⟨huS,hug⟩,
      w.val,mem_filter.mpr ⟨hwS,hwg⟩,huw⟩
  rw [hc,he] at hp
  omega

end FullNeighborhood

end FullTwelveWagner64Source


section FullClassCases64Source

/- Exhaustive full-pivot cases after excluding sparse and subcubic ten-edge
 links; no full link profile is omitted. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
open DegreeEight

theorem full_class_cases64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : G.degree v=12) (hvpos : 0<C.degree v) :
    let L := C.induce (C.neighborSet v)
    let R := (C.neighborFinset v).filter (fun u => G.degree u<12)
    (L.edgeFinset.card=10 ∧ R.card=2 ∧
      ∀u:C.neighborSet v,u.val∈R ↔ L.degree u=4) ∨
    (L.edgeFinset.card=11 ∧ ∀u:C.neighborSet v,L.degree u≤3) ∨
    (Nonempty (WagnerChart C v) ∧ L.edgeFinset.card=12 ∧ R.card≤2) := by
  classical
  let L := C.induce (C.neighborSet v)
  let R := (C.neighborFinset v).filter (fun u => G.degree u<12)
  have hC := hG.anti hCG
  have hc := full_core_degree_eight64 hn G C hG hCG hno hdeg hcore hbad hdel v hv hvpos
  have hV := (C.card_neighborSet_eq_degree v).trans hc
  have hTF := link_triangle_free hC v
  have hnear := core_link_not_near C hbad hdel v hvpos
  by_cases hfour : ∃u:C.neighborSet v,L.degree u=4
  · obtain ⟨u,hu⟩ := hfour
    exact Or.inl (full_four_port_profile64 hn G C hG hCG hno hdeg hcore hbad hdel v hv u hu)
  have hsub (u : C.neighborSet v) : L.degree u≤3 := by
    have hm : L.degree u≤4 := max_degree_four hV L hTF hnear u
    have hh : L.degree u≠4 := fun he => hfour ⟨u,he⟩
    omega
  have he10 : 10≤L.edgeFinset.card := by
    by_contra! hh
    exact core_link_not_adaptable C hbad hdel v hvpos
      (sparse_eight_adaptable L hTF hV (Nat.le_of_lt_succ hh) (core_link_min_two C hbad hdel v))
  have he12 : L.edgeFinset.card≤12 := bad_eight_edges_le_twelve hV L hTF hnear
  have hne10 : L.edgeFinset.card≠10 := fun hh =>
    full_subcubic_ten_impossible64 hn G C hG hCG hno hdeg hcore hbad hdel v hv hvpos hh hsub
  have hcases : L.edgeFinset.card=11 ∨ L.edgeFinset.card=12 := by omega
  rcases hcases with h11|h12
  · exact Or.inr (Or.inl ⟨h11,hsub⟩)
  · have he : ((C.cliqueFinset 3).filter (fun t => v∈t)).card=12 :=
      (link_edges_eq_incident_triangles C v).symm.trans h12
    have hw := full_twelve_wagner64 hn G C hG hCG hno hdeg hcore hbad hdel v hv hvpos he
    have hp := (full_profile64 hn G C hG hCG hno hdeg hcore
      (FullNeighborhood.double_common C hbad hdel) v hv hvpos).2
    rw [hc,he] at hp
    exact Or.inr (Or.inr ⟨hw,h12,by change R.card≤2; change _+2*R.card≤84 at hp; omega⟩)

end FullNeighborhood

end FullClassCases64Source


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


section CompletedWagner64Source

/- The eleven-edge model is the Wagner graph with one chord removed.
    At a degree-three vertex its three neighbors are those of the completed graph. -/

namespace DegreeEight
open SimpleGraph
open scoped Classical

namespace CompletedWagner

def Missing (m : Option (Fin 8)) (i j : Fin 8) : Prop :=
  ∃ w, m = some w ∧ ((i = w ∧ j = w + 4) ∨ (j = w ∧ i = w + 4))

instance (m : Option (Fin 8)) (i j : Fin 8) : Decidable (Missing m i j) := by
  unfold Missing
  infer_instance

private theorem adj_symm : ∀ (m : Option (Fin 8)) (i j : Fin 8),
    WagnerAdj i j ∧ ¬ Missing m i j → WagnerAdj j i ∧ ¬ Missing m j i := by decide +kernel
private theorem adj_irrefl : ∀ (m : Option (Fin 8)) (i : Fin 8),
    ¬ (WagnerAdj i i ∧ ¬ Missing m i i) := by decide +kernel

def model (m : Option (Fin 8)) : SimpleGraph (Fin 8) where
  Adj i j := WagnerAdj i j ∧ ¬ Missing m i j
  symm := ⟨adj_symm m⟩
  loopless := ⟨adj_irrefl m⟩

instance (m : Option (Fin 8)) : DecidableRel (model m).Adj :=
  fun i j => inferInstanceAs (Decidable (WagnerAdj i j ∧ ¬ Missing m i j))

theorem full_port : ∀ m i, (model m).degree i = 3 → ∀ j,
    (model m).Adj i j ↔ WagnerAdj i j := by decide +kernel

def elevenPerm (i : Fin 8) : Fin 8 := ![0,3,6,2,7,4,1,5] i

theorem elevenPerm_injective : Function.Injective elevenPerm := by decide +kernel

theorem elevenPerm_adj : ∀ i j : Fin 8,
    (SubcubicEight.profile 2).Adj (elevenPerm i) (elevenPerm j) ↔ (model (some 1)).Adj i j := by
  decide +kernel

noncomputable def elevenIso : model (some 1) ≃g SubcubicEight.profile 2 where
  toEquiv := Equiv.ofBijective elevenPerm ⟨elevenPerm_injective,
    Finite.surjective_of_injective elevenPerm_injective⟩
  map_rel_iff' := elevenPerm_adj _ _

private theorem missing_rotate (m : Option (Fin 8)) (p i j : Fin 8) :
    Missing m (normalizedMap p p i) (normalizedMap p p j) ↔
      Missing (m.map (normalizedPerm p p).symm) i j := by
  constructor
  · rintro ⟨w,hw,h⟩
    let e := normalizedPerm p p
    refine ⟨e.symm w, by rw [hw]; rfl, ?_⟩
    rw [← e.apply_symm_apply w] at h
    have hx (z : Fin 8) : e (z + 4) = e z + 4 := normalizedMap_opp p p z
    rw [← hx] at h
    exact h.imp (fun ⟨h₁,h₂⟩ => ⟨e.injective h₁,e.injective h₂⟩)
      (fun ⟨h₁,h₂⟩ => ⟨e.injective h₁,e.injective h₂⟩)
  · rintro ⟨w,hw,h⟩
    let e := normalizedPerm p p
    have hm : m = some (e w) := by
      cases m with
      | none => simp at hw
      | some q =>
        have hq : e.symm q = w := Option.some.inj hw
        rw [← hq,e.apply_symm_apply]
    refine ⟨e w,hm,?_⟩
    have hx : e (w + 4) = e w + 4 := normalizedMap_opp p p w
    rw [← hx]
    exact h.imp (fun ⟨h₁,h₂⟩ => ⟨congrArg e h₁,congrArg e h₂⟩)
      (fun ⟨h₁,h₂⟩ => ⟨congrArg e h₁,congrArg e h₂⟩)

end CompletedWagner

structure CompletedWagnerChart {V : Type} (G : SimpleGraph V) (a : V) where
  missing : Option (Fin 8)
  iso : CompletedWagner.model missing ≃g G.induce (G.neighborSet a)

namespace CompletedWagnerChart
variable {V : Type} {G : SimpleGraph V} {a b : V}

noncomputable def ofWagner (W : WagnerChart G a) : CompletedWagnerChart G a where
  missing := none
  iso := ⟨W.label, fun {i j} => by simpa [CompletedWagner.model,CompletedWagner.Missing] using W.adj_iff i j⟩

noncomputable def ofEleven (e : SubcubicEight.profile 2 ≃g G.induce (G.neighborSet a)) :
    CompletedWagnerChart G a := ⟨some 1, CompletedWagner.elevenIso.trans e⟩

abbrev vertex (W : CompletedWagnerChart G a) (i : Fin 8) : V := (W.iso i).val
abbrev index (W : CompletedWagnerChart G a) (hab : G.Adj a b) : Fin 8 := W.iso.symm ⟨b,hab⟩

theorem adj_vertex (W : CompletedWagnerChart G a) (i : Fin 8) : G.Adj a (W.vertex i) :=
  (W.iso i).property

theorem adj_iff (W : CompletedWagnerChart G a) (i j : Fin 8) :
    G.Adj (W.vertex i) (W.vertex j) ↔ (CompletedWagner.model W.missing).Adj i j :=
  W.iso.map_rel_iff

theorem wagner_adj (W : CompletedWagnerChart G a) {i j : Fin 8}
    (h : G.Adj (W.vertex i) (W.vertex j)) : WagnerAdj i j := ((W.adj_iff _ _).mp h).1

theorem vertex_index (W : CompletedWagnerChart G a) (hab : G.Adj a b) : W.vertex (W.index hab) = b := by
  simp only [vertex,index,RelIso.apply_symm_apply]

theorem vertex_injective (W : CompletedWagnerChart G a) : Function.Injective W.vertex :=
  fun _ _ he => W.iso.injective (Subtype.ext he)

abbrev opposite (W : CompletedWagnerChart G a) (hab : G.Adj a b) : V := W.vertex (W.index hab + 4)

theorem full_port [Fintype V] (W : CompletedWagnerChart G a) (hab : G.Adj a b)
    (hdeg : (G.induce (G.neighborSet a)).degree ⟨b,hab⟩ = 3) (i : Fin 8) :
    G.Adj b (W.vertex i) ↔ WagnerAdj (W.index hab) i := by
  simpa only [W.vertex_index hab] using (W.adj_iff (W.index hab) i).trans
    (CompletedWagner.full_port _ _ ((W.iso.symm.degree_eq _).trans hdeg) i)

noncomputable def normalize (W : CompletedWagnerChart G a) (hab : G.Adj a b) :
    CompletedWagnerChart G a where
  missing := W.missing.map (normalizedPerm (W.index hab) (W.index hab)).symm
  iso := {
    toEquiv := (normalizedPerm (W.index hab) (W.index hab)).trans W.iso.toEquiv
    map_rel_iff' := fun {i j} => (W.adj_iff _ _).trans
      (and_congr (normalizedMap_adj _ _ _ _) ((CompletedWagner.missing_rotate _ _ _ _).not)) }

theorem norm_vertex (W : CompletedWagnerChart G a) (hab : G.Adj a b) (i : Fin 8) :
    (W.normalize hab).vertex i = W.vertex (normalizedMap (W.index hab) (W.index hab) i) := rfl

@[simp] theorem norm_zero (W : CompletedWagnerChart G a) (hab : G.Adj a b) :
    (W.normalize hab).vertex 0 = b := by rw [norm_vertex,normalizedMap_first,vertex_index]

@[simp] theorem norm_four (W : CompletedWagnerChart G a) (hab : G.Adj a b) :
    (W.normalize hab).vertex 4 = W.opposite hab := by
  rw [norm_vertex, show (4 : Fin 8) = 0 + 4 from rfl, normalizedMap_opp, normalizedMap_first]

end CompletedWagnerChart

end DegreeEight

end CompletedWagner64Source


section CompletedWagnerPair64Source

/- Align the distinguished triangle across a codegree-three critical edge,
    allowing completed Wagner charts on either side. -/

namespace DegreeEight.CompletedWagnerChart

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {a b : V}

private theorem index_normalized_zero (W : CompletedWagnerChart G a) (hab : G.Adj a b) :
    (W.normalize hab).index hab = 0 := by
  apply (W.normalize hab).vertex_injective
  rw [vertex_index,norm_zero]

private theorem canonical_port [Fintype V] (W : CompletedWagnerChart G a) (hab : G.Adj a b)
    (hdeg : (G.induce (G.neighborSet a)).degree ⟨b,hab⟩ = 3) (i : Fin 8) :
    (CompletedWagner.model (W.normalize hab).missing).Adj ((W.normalize hab).index hab) i ↔
      WagnerAdj 0 i := by
  rw [← (W.normalize hab).adj_iff, (W.normalize hab).vertex_index hab,
    (W.normalize hab).full_port hab hdeg, index_normalized_zero]

noncomputable def q3 (W : CompletedWagnerChart G a) (hab : G.Adj a b)
    (hdeg : (G.induce (G.neighborSet a)).degree ⟨b,hab⟩ = 3) :
    Q3Chart.Chart G hab (CompletedWagner.model (W.normalize hab).missing) where
  iso := (W.normalize hab).iso
  port := PairFan.portIndex
  injective_port := PairFan.portIndex_inj
  adj_port i := (canonical_port W hab hdeg _).mpr (PairFan.portIndex_adj i)
  cover_port i hi := PairFan.portIndex_cover _ ((canonical_port W hab hdeg i).mp hi)

theorem q3_root (W : CompletedWagnerChart G a) (hab : G.Adj a b) (hdeg) :
    (W.q3 hab hdeg).root = 0 := index_normalized_zero W hab

private theorem q3_port_one (W : CompletedWagnerChart G a) (hab : G.Adj a b) (hdeg) :
    (W.q3 hab hdeg).vertex ((W.q3 hab hdeg).port 1) = W.opposite hab := by
  change (W.normalize hab).vertex 4 = W.opposite hab
  exact norm_four W hab

private def fullColors (c : Fin 128) (i : Fin 8) : Bool :=
  WagnerPair3Cert.label c (Fin.ofNat 7 (i.val - 1))

private theorem fullColors_agree (c : Fin 128) (i : Fin 7) :
    fullColors c (PairFan.outsideIndex i) = WagnerPair3Cert.label c i := by
  have h : Fin.ofNat 7 ((PairFan.outsideIndex i).val - 1) = i := by
    apply Fin.ext
    change (i.val + 1 - 1) % 7 = i.val
    rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt i.isLt]
  simp only [fullColors,h]

private def pack (old : Fin 8 → Fin 8 → Bool) : Fin 512 :=
  WagnerPair3Cert.encodeLabels fun i =>
    old (PairFan.outsideIndex (PairFan.edgeAt i).1) (PairFan.outsideIndex (PairFan.edgeAt i).2)

private theorem outside_valid (m : Option (Fin 8)) (old : Fin 8 → Fin 8 → Bool)
    (symm : ∀ u v, old u v = old v u) (c : Fin 128)
    (hc : WagnerPair3Cert.OutsideValid (pack old) c) :
    Q3Chart.FanValid (CompletedWagner.model m) 0 old (fullColors c) := by
  intro u v hu hv huv
  obtain ⟨i,rfl⟩ := PairFan.cover_index u hu
  obtain ⟨j,rfl⟩ := PairFan.cover_index v hv
  have hW : WagnerAdj (PairFan.outsideIndex i) (PairFan.outsideIndex j) := huv.1
  rw [fullColors_agree,fullColors_agree]
  obtain ⟨k,hk | hk⟩ := PairFan.edge_cover i j hW
  · have hm := PairFan.edgeAt_mem k
    rw [hk] at hm
    have h := hc i j k.val hm
    rwa [pack, WagnerPair3Cert.encodeLabels_agrees,hk] at h
  · have hm := PairFan.edgeAt_mem k
    rw [hk] at hm
    have h := hc j i k.val hm
    rw [pack, WagnerPair3Cert.encodeLabels_agrees,hk,symm (PairFan.outsideIndex j) (PairFan.outsideIndex i)] at h
    exact fun hh => h hh.symm

/-- Two Wagner or eleven-edge links use the same common neighbor opposite the
    other center whenever the critical connecting edge has three triangles. -/
theorem opposite_eq_on_critical_q3 (W : CompletedWagnerChart G a) (Z : CompletedWagnerChart G b)
    (hab : G.Adj a b)
    (hdA : (G.induce (G.neighborSet a)).degree ⟨b,hab⟩ = 3)
    (hdB : (G.induce (G.neighborSet b)).degree ⟨a,hab.symm⟩ = 3)
    (bad : ¬ ∃ c, Proper G c)
    (hdel : ∃ c, Proper (G.deleteEdges {s(a,b)}) c) : W.opposite hab = Z.opposite hab.symm := by
  by_contra hneq
  let F := W.q3 hab hdA
  let H := Z.q3 hab.symm hdB
  have hne : F.align H 1 ≠ 1 := by
    intro eq
    have he := F.align_spec H 1
    rw [eq] at he
    exact hneq ((q3_port_one W hab hdA).symm.trans (he.symm.trans (q3_port_one Z hab.symm hdB)))
  apply Q3Chart.no_critical_pair hab F H bad hdel
  intro old
  obtain ⟨dl,dr,c,hl,hr,hports⟩ := WagnerPair3Cert.pair_assignments (F.align H) (F.align_injective H) hne
    (pack (F.labels old)) (pack (H.labels old))
  refine ⟨fullColors dl, fullColors dr, c, ?_, ?_, ?_⟩
  · rw [show F.root = 0 from W.q3_root hab hdA]
    exact outside_valid _ _ (F.labels_symm old) _ hl
  · rw [show H.root = 0 from Z.q3_root hab.symm hdB]
    exact outside_valid _ _ (H.labels_symm old) _ hr
  · intro i
    change ¬ (fullColors dl (PairFan.outsideIndex (WagnerPair3Cert.port i)) = c ∧
      fullColors dr (PairFan.outsideIndex (WagnerPair3Cert.port (F.align H i))) = c)
    rw [fullColors_agree,fullColors_agree]
    exact hports i

end DegreeEight.CompletedWagnerChart

end CompletedWagnerPair64Source


section EOuterTriangleCertSource

/- Finite three-star extension with an outer distinguished fan of the
Wagner-minus-chord graph. Other fans may be the same type or Wagner chord
fans. All arbitrary old edge labels and boundary identifications are checked
in the kernel. This module supplies assignments, not an ambient chart theorem. -/

namespace EOuterTriangleCert

/-- Kind false is the outer E fan obtained by deleting vertices 0,7 from
profile5; remaining labels [1,2,3,4,5,6] are renumbered in order. Kind true
is the canonical Wagner chord fan. The false fan has six edges, so the
seventh label bit is ignored. -/
def fanEdges : Bool → List (Fin 6 × Fin 6)
  | false => [(0,3),(0,4),(0,5),(1,4),(1,5),(2,5)]
  | true => [(0,1),(0,3),(1,2),(1,4),(2,5),(3,4),(4,5)]

def boundary : Bool → Fin 4 → Fin 6
  | false, i => if i = 0 then 2 else if i = 1 then 4 else if i = 2 then 1 else 3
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
  | false => [[4,12,5,13,10],[4,5,2,10],[5,13,10,11],[5,2,10,3,11]]
  | true => [[5,10]]

def ofNatAssignments : List (Fin 64) := List.finRange 64

def familyWitness (chord : Bool) (labels : Fin 128) (family : List ℕ) : Bool :=
  family.all fun p => ofNatAssignments.any fun x =>
    validOutside chord labels x && (boundaryPattern chord x == p)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem everyFan (chord : Bool) (labels : Fin 128) :
    (families chord).any (familyWitness chord labels) = true := by
  have checked : ∀ (k : Bool) (l : Fin 128),
      (families k).any (familyWitness k l) = true := by decide +kernel
  exact checked chord labels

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

/- At least one outer E fan always removes the triangle obstruction,
independently of the three boundary-order flips. The all-diagonal case
also extends when the flip parity is odd, as in the Wagner certificate. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem everyTriangle (a b c ab ac bc : Bool)
    (h : (a = false ∨ b = false ∨ c = false) ∨
      (a = true ∧ b = true ∧ c = true ∧ (ab ^^ ac ^^ bc) = true)) : extensionCheck a b c ab ac bc = true := by
  have checked : ∀ (a b c ab ac bc : Bool),
      ((a = false ∨ b = false ∨ c = false) ∨
      (a = true ∧ b = true ∧ c = true ∧ (ab ^^ ac ^^ bc) = true)) → extensionCheck a b c ab ac bc = true := by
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
    (h : (a = false ∨ b = false ∨ c = false) ∨
      (a = true ∧ b = true ∧ c = true ∧ (ab ^^ ac ^^ bc) = true)) :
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

end EOuterTriangleCert

end EOuterTriangleCertSource


section CompletedWagnerFanModel64Source

/- Finite identifications of the exterior of a distinguished triangle in a
completed Wagner chart. -/

namespace DegreeEight.CompletedWagner

open SimpleGraph

def fanKind (m : Option (Fin 8)) : Bool :=
  !(m == some 1 || m == some 3 || m == some 5 || m == some 7)

private def outerMap (i : Fin 6) : Fin 8 := ![6,3,1,5,7,2] i

def fanIndex (m : Option (Fin 8)) (i : Fin 6) : Fin 8 :=
  if fanKind m then ![1,2,3,5,6,7] i
  else if m = some 3 ∨ m = some 7 then 0 - outerMap i else outerMap i

theorem fanIndex_inj : ∀ m (i j : Fin 6), fanIndex m i = fanIndex m j → i = j := by
  decide +kernel

theorem fanIndex_excludes : ∀ m i, fanIndex m i ≠ 0 ∧ fanIndex m i ≠ 4 := by
  decide +kernel

theorem fanIndex_cover : ∀ m (i : Fin 8), i ≠ 0 → i ≠ 4 → ∃ j, fanIndex m j = i := by
  decide +kernel

theorem fanIndex_edge : ∀ m i j, (model m).Adj (fanIndex m i) (fanIndex m j) →
    ∃ k : Fin 7, ((i,j),k.val) ∈ (EOuterTriangleCert.fanEdges (fanKind m)).zipIdx ∨
      ((j,i),k.val) ∈ (EOuterTriangleCert.fanEdges (fanKind m)).zipIdx := by
  decide +kernel

theorem fanIndex_ports : ∀ m, (model m).Adj 0 4 → ∀ s : Bool, ∀ i : Fin 6,
    (model m).Adj (if s then 4 else 0) (fanIndex m i) ↔
      ∃ b : Bool, EOuterTriangleCert.pairVertex (fanKind m) s b = i := by
  decide +kernel

theorem fan_chord_partner : ∀ m, fanKind m = true → ∀ i : Bool,
    fanIndex m (EOuterTriangleCert.pairVertex (fanKind m) false i) + 4 =
      fanIndex m (EOuterTriangleCert.pairVertex (fanKind m) true (!i)) := by
  decide +kernel

theorem fan_chord_only : ∀ m, fanKind m = true → ∀ i j : Bool,
    (model m).Adj (fanIndex m (EOuterTriangleCert.pairVertex (fanKind m) false i))
      (fanIndex m (EOuterTriangleCert.pairVertex (fanKind m) true j)) → j = !i := by
  decide +kernel

theorem shift_adj : ∀ m p q, (model m).Adj p q → (model m).Adj (p + 4) (q + 4) := by
  decide +kernel

theorem ambient_cubic_at_diagonal : ∀ m, fanKind m = true → (model m).Adj 0 4 →
    ∀ (s : Bool) (i : Fin 8), (model m).Adj (if s then 4 else 0) i → (model m).degree i = 3 := by
  decide +kernel

theorem outer_if_even : ∀ p q : Fin 8, p.val % 2 = 0 → normalizedMap p p q = 1 →
    fanKind (some q) = false := by decide +kernel

theorem eleven_degree_three : ∀ p : Fin 8, (SubcubicEight.profile 2).degree p =
    if p = 3 ∨ p = 4 then 2 else 3 := by decide +kernel

theorem eleven_outer_adj : ∀ x y : Fin 8,
    ((x = 0 ∧ y = 7) ∨ (x = 1 ∧ y = 6)) → (SubcubicEight.profile 2).Adj x y := by
  decide +kernel

theorem eleven_outer_antiedges : ∀ x y : Fin 8, (x = 0 ∨ x = 7) → (y = 1 ∨ y = 6) →
    ¬ (SubcubicEight.profile 2).Adj x y := by decide +kernel

theorem eleven_outer_coords : ∀ (i j : Fin 8),
    ((elevenPerm i = 0 ∧ elevenPerm j = 7) ∨ (elevenPerm i = 1 ∧ elevenPerm j = 6)) →
    i.val % 2 = 0 ∧ j = i + 4 := by decide +kernel

end DegreeEight.CompletedWagner

end CompletedWagnerFanModel64Source


section TriangleSpliceSource

/- Generic triangle-star splicing, copied from the already checked Wagner
recoloring argument so the original published module remains unchanged. -/

namespace EOuterSplice
open SimpleGraph DegreeEight
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V} {a b c x y z : V}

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

theorem splice_proper (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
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

end
end EOuterSplice

end TriangleSpliceSource


section EOuterAmbientSource

/- Ambient transfer of the outer eleven-edge / diagonal Wagner triangle
certificate.  The abstract fan hypotheses separate finite local geometry from
the arbitrary-graph recoloring argument. -/

namespace DegreeEight

open SimpleGraph EOuterTriangleCert
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {a b c : V}

structure EOuterFan (G : SimpleGraph V) (a b c : V) where
  kind : Bool
  firstAdj : G.Adj a b
  secondAdj : G.Adj a c
  innerAdj : G.Adj b c
  outside : Fin 6 → V
  outside_inj : Function.Injective outside
  outside_adj : ∀ p, G.Adj a (outside p)
  outside_ne_first : ∀ p, outside p ≠ b
  outside_ne_second : ∀ p, outside p ≠ c
  outside_cover : ∀ {x}, G.Adj a x → x ≠ b → x ≠ c → ∃ p, outside p = x
  outside_edge : ∀ {p q}, G.Adj (outside p) (outside q) →
    ∃ i : Fin 7, ((p,q),i.val) ∈ (fanEdges kind).zipIdx ∨
      ((q,p),i.val) ∈ (fanEdges kind).zipIdx
  first_ports : ∀ p, G.Adj b (outside p) ↔ ∃ i : Bool, pairVertex kind false i = p
  second_ports : ∀ p, G.Adj c (outside p) ↔ ∃ i : Bool, pairVertex kind true i = p

private theorem pairVertex_injective : ∀ k s : Bool,
    Function.Injective (pairVertex k s) := by decide +kernel

private def eOuterEdgeAt (k : Bool) (i : Fin 7) : Fin 6 × Fin 6 :=
  (fanEdges k).getD i.val (0,0)

private theorem eOuterEdgeAt_of_zip : ∀ (k : Bool) (p q : Fin 6) (i : Fin 7),
    ((p,q),i.val) ∈ (fanEdges k).zipIdx → eOuterEdgeAt k i = (p,q) := by
  decide +kernel

namespace EOuterFan

def side (_F : EOuterFan G a b c) (s : Bool) : V := if s then c else b

def port (F : EOuterFan G a b c) (s i : Bool) : V := F.outside (pairVertex F.kind s i)

theorem port_inj (F : EOuterFan G a b c) (s : Bool) : Function.Injective (F.port s) :=
  fun _ _ h => pairVertex_injective F.kind s (F.outside_inj h)

theorem port_adj (F : EOuterFan G a b c) (s i : Bool) : G.Adj a (F.port s i) :=
  F.outside_adj _

theorem port_adj_side (F : EOuterFan G a b c) (s i : Bool) :
    G.Adj (F.side s) (F.port s i) := by
  cases s
  · exact (F.first_ports _).mpr ⟨i,rfl⟩
  · exact (F.second_ports _).mpr ⟨i,rfl⟩

theorem port_ne_other (F : EOuterFan G a b c) (s i : Bool) :
    F.port s i ≠ F.side (!s) := by
  cases s
  · exact F.outside_ne_second _
  · exact F.outside_ne_first _

theorem port_cover (F : EOuterFan G a b c) (s : Bool) {x : V}
    (hax : G.Adj a x) (hsx : G.Adj (F.side s) x) (hxo : x ≠ F.side (!s)) :
    ∃ i : Bool, F.port s i = x := by
  have hxb : x ≠ b := by
    cases s
    · exact hsx.ne.symm
    · exact hxo
  have hxc : x ≠ c := by
    cases s
    · exact hxo
    · exact hsx.ne.symm
  obtain ⟨p,rfl⟩ := F.outside_cover hax hxb hxc
  have he : ∃ i : Bool, pairVertex F.kind s i = p := by
    cases s
    · exact (F.first_ports p).mp hsx
    · exact (F.second_ports p).mp hsx
  obtain ⟨i,hi⟩ := he
  exact ⟨i,congrArg F.outside hi⟩

def color (F : EOuterFan G a b c) (assign : Fin 64) (x : V) : Bool :=
  if hx : ∃ i : Fin 6, F.outside i = x then vertexColor assign (Classical.choose hx) else false

theorem color_outside (F : EOuterFan G a b c) (assign : Fin 64) (p : Fin 6) :
    F.color assign (F.outside p) = vertexColor assign p := by
  have hx : ∃ i : Fin 6, F.outside i = F.outside p := ⟨p,rfl⟩
  have hi := F.outside_inj (Classical.choose_spec hx)
  simp [color,hi]

def oldColors (F : EOuterFan G a b c) (old : Sym2 V → Bool) (i : Fin 7) : Bool :=
  let (p,q) := eOuterEdgeAt F.kind i
  old s(F.outside p,F.outside q)

theorem outside_colors (F : EOuterFan G a b c) {old : Sym2 V → Bool} {assign : Fin 64}
    (hv : OutsideValid F.kind (encodeLabels (F.oldColors old)) assign)
    {x y : V} (hxb : x ≠ b) (hxc : x ≠ c) (hyb : y ≠ b) (hyc : y ≠ c)
    (hax : G.Adj a x) (hay : G.Adj a y) (hxy : G.Adj x y) :
    ¬ (F.color assign x = old s(x,y) ∧ F.color assign y = old s(x,y)) := by
  obtain ⟨p,rfl⟩ := F.outside_cover hax hxb hxc
  obtain ⟨q,rfl⟩ := F.outside_cover hay hyb hyc
  obtain ⟨i,hi | hi⟩ := F.outside_edge hxy
  · have he := eOuterEdgeAt_of_zip F.kind p q i hi
    simpa [color_outside, encodeLabels_agrees, oldColors, he] using hv p q i.val hi
  · have he := eOuterEdgeAt_of_zip F.kind q p i hi
    have hh := hv q p i.val hi
    simp only [encodeLabels_agrees,oldColors,he] at hh
    rw [Sym2.eq_swap] at hh
    simpa [color_outside,and_comm] using hh

end EOuterFan

private theorem identifyOuterPair {f g : Bool → V}
    (hf : Function.Injective f) (hcover : ∀ i : Bool, ∃ j : Bool, f i = g j) :
    ∃ flip : Bool, ∀ i : Bool, f i = g (flip ^^ i) := by
  obtain ⟨flip,hflip⟩ := hcover false
  obtain ⟨j,hj⟩ := hcover true
  have hne : j ≠ flip := by
    intro h
    exact Bool.false_ne_true (hf (hflip.trans (h.symm ▸ hj.symm)))
  refine ⟨flip,fun i => ?_⟩
  cases i
  · simpa using hflip
  · have heq : j = (flip ^^ true) := by cases j <;> cases flip <;> simp_all
    exact hj.trans (congrArg g heq)

theorem eOuter_fan_align {d e f : V} (F : EOuterFan G a b c) (F' : EOuterFan G d e f)
    (s t : Bool) (hs : F.side s = d) (ht : F'.side t = a)
    (ho : F.side (!s) = F'.side (!t)) :
    ∃ flip : Bool, ∀ i : Bool, F.port s i = F'.port t (flip ^^ i) := by
  apply identifyOuterPair (F.port_inj s)
  intro i
  obtain ⟨j,hj⟩ := F'.port_cover t
    (hs ▸ F.port_adj_side s i) (ht.symm ▸ F.port_adj s i)
    (ho ▸ F.port_ne_other s i)
  exact ⟨j,hj.symm⟩

private theorem outer_ports_colors
    {d e f : V} (F : EOuterFan G a b c) (F' : EOuterFan G d e f)
    (s t flip bit : Bool) (da db : Fin 64)
    (hj : ∀ i, F.port s i = F'.port t (flip ^^ i))
    (hv : PairValid F.kind s F'.kind t flip bit da db)
    {x : V} (hax : G.Adj a x) (hsx : G.Adj (F.side s) x) (hxo : x ≠ F.side (!s)) :
    ¬ (F.color da x = bit ∧ F'.color db x = bit) := by
  obtain ⟨i,hi⟩ := F.port_cover s hax hsx hxo
  have h₁ : F.color da x = vertexColor da (pairVertex F.kind s i) := by
    rw [← hi]
    exact F.color_outside _ _
  have h₂ : F'.color db x = vertexColor db (pairVertex F'.kind t (flip ^^ i)) := by
    rw [← hi,hj i]
    exact F'.color_outside _ _
  rw [h₁,h₂]
  exact hv i

theorem eOuter_triangle_extends_aligned
    (A : EOuterFan G a b c) (B : EOuterFan G b a c) (C : EOuterFan G c a b)
    {ab ac bc : Bool}
    (jab : ∀ i, A.port false i = B.port false (ab ^^ i))
    (jac : ∀ i, A.port true i = C.port false (ac ^^ i))
    (jbc : ∀ i, B.port true i = C.port true (bc ^^ i))
    (hkind : (A.kind = false ∨ B.kind = false ∨ C.kind = false) ∨
      (A.kind = true ∧ B.kind = true ∧ C.kind = true ∧ (ab ^^ ac ^^ bc) = true))
    {old : Sym2 V → Bool} (hold : Proper (G.deleteEdges {s(a,b)}) old) :
    ∃ col : Sym2 V → Bool, Proper G col := by
  obtain ⟨da,db,dc,ca,cb,cc,ha,hb,hc,hin,hab,hac,hbc⟩ :=
    triangleAssignments A.kind B.kind C.kind ab ac bc
      (encodeLabels (A.oldColors old)) (encodeLabels (B.oldColors old))
      (encodeLabels (C.oldColors old)) hkind
  refine ⟨EOuterSplice.splice a b c old (A.color da) (B.color db) (C.color dc) ca cb cc,
    EOuterSplice.splice_proper A.firstAdj A.secondAdj A.innerAdj old _ _ _ _ _ _
      ?_ hin ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y z hx hy hz bit m
    have adj {p q : V} (hp : p ≠ a) (hq : q ≠ a) (h : G.Adj p q) :
        (G.deleteEdges {s(a,b)}).Adj p q :=
      deleteEdges_adj.mpr ⟨h,by simp [hp,hq]⟩
    exact hold ⟨adj hx.1 hy.1 m.xy,adj hx.1 hz.1 m.xz,
      adj hy.1 hz.1 m.yz,m.colXY,m.colXZ,m.colYZ⟩
  · exact fun _ _ hx hy => A.outside_colors ha hx.2.1 hx.2.2 hy.2.1 hy.2.2
  · exact fun _ _ hx hy => B.outside_colors hb hx.1 hx.2.2 hy.1 hy.2.2
  · exact fun _ _ hx hy => C.outside_colors hc hx.1 hx.2.1 hy.1 hy.2.1
  · exact fun _ hx hax hbx => outer_ports_colors A B false false ab ca da db jab hab hax hbx hx.2.2
  · exact fun _ hx hax hcx => outer_ports_colors A C true false ac cb da dc jac hac hax hcx hx.2.1
  · exact fun _ hx hbx hcx => outer_ports_colors B C true true bc cc db dc jbc hbc hbx hcx hx.1

theorem eOuter_triangle_extends
    (A : EOuterFan G a b c) (B : EOuterFan G b a c) (C : EOuterFan G c a b)
    (hkind : A.kind = false ∨ B.kind = false ∨ C.kind = false)
    {old : Sym2 V → Bool} (hold : Proper (G.deleteEdges {s(a,b)}) old) :
    ∃ col : Sym2 V → Bool, Proper G col := by
  obtain ⟨ab,jab⟩ := eOuter_fan_align A B false false rfl rfl rfl
  obtain ⟨ac,jac⟩ := eOuter_fan_align A C true false rfl rfl rfl
  obtain ⟨bc,jbc⟩ := eOuter_fan_align B C true true rfl rfl rfl
  exact eOuter_triangle_extends_aligned A B C jab jac jbc (Or.inl hkind) hold


end
end DegreeEight

end EOuterAmbientSource


section CompletedWagnerFan64Source

/- Completed Wagner charts supply the fans for distinguished triangle recoloring. -/

namespace DegreeEight.CompletedWagnerChart

open SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {a b c : V}

noncomputable def triangleFan (W : CompletedWagnerChart G a) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (opp : W.opposite hab = c) : EOuterFan G a b c := by
  let N := W.normalize hab
  let mi := N.missing
  have hb : N.vertex 0 = b := W.norm_zero hab
  have hc : N.vertex 4 = c := (W.norm_four hab).trans opp
  have h04 : (CompletedWagner.model mi).Adj 0 4 := (N.adj_iff _ _).mp (by rwa [hb,hc])
  refine {
    kind := CompletedWagner.fanKind mi
    firstAdj := hab
    secondAdj := hac
    innerAdj := hbc
    outside := fun i => N.vertex (CompletedWagner.fanIndex mi i)
    outside_inj := fun i j h => CompletedWagner.fanIndex_inj _ i j (N.vertex_injective h)
    outside_adj := fun i => N.adj_vertex _
    outside_ne_first := ?_
    outside_ne_second := ?_
    outside_cover := ?_
    outside_edge := ?_
    first_ports := ?_
    second_ports := ?_ }
  · intro i hi
    exact (CompletedWagner.fanIndex_excludes mi i).1 (N.vertex_injective (hi.trans hb.symm))
  · intro i hi
    exact (CompletedWagner.fanIndex_excludes mi i).2 (N.vertex_injective (hi.trans hc.symm))
  · intro x hx hxb hxc
    have hv := N.vertex_index hx
    obtain ⟨i,hi⟩ := CompletedWagner.fanIndex_cover mi (N.index hx)
      (fun he => hxb (hv.symm.trans ((congrArg N.vertex he).trans hb)))
      (fun he => hxc (hv.symm.trans ((congrArg N.vertex he).trans hc)))
    exact ⟨i,(congrArg N.vertex hi).trans hv⟩
  · intro i j h
    exact CompletedWagner.fanIndex_edge mi i j ((N.adj_iff _ _).mp h)
  · intro i
    rw [← hb,N.adj_iff]
    exact CompletedWagner.fanIndex_ports mi h04 false i
  · intro i
    rw [← hc,N.adj_iff]
    exact CompletedWagner.fanIndex_ports mi h04 true i

theorem triangleFan_kind (W : CompletedWagnerChart G a) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (opp : W.opposite hab = c) :
    (W.triangleFan hab hac hbc opp).kind = CompletedWagner.fanKind (W.normalize hab).missing := rfl

theorem triangleFan_opposite (W : CompletedWagnerChart G a) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (opp : W.opposite hab = c)
    (hkind : (W.triangleFan hab hac hbc opp).kind = true) (i : Bool) :
    let A := W.triangleFan hab hac hbc opp
    W.opposite (A.port_adj false i) = A.port true (!i) := by
  let N := W.normalize hab
  let A := W.triangleFan hab hac hbc opp
  let p := CompletedWagner.fanIndex N.missing (EOuterTriangleCert.pairVertex A.kind false i)
  let q := CompletedWagner.fanIndex N.missing (EOuterTriangleCert.pairVertex A.kind true (!i))
  have hidx : W.index (A.port_adj false i) = normalizedMap (W.index hab) (W.index hab) p := by
    apply W.vertex_injective
    rw [W.vertex_index]
    rfl
  change W.vertex (W.index (A.port_adj false i) + 4) = N.vertex q
  rw [hidx, ← normalizedMap_opp, ← norm_vertex]
  exact congrArg N.vertex (CompletedWagner.fan_chord_partner N.missing hkind i)

theorem triangleFan_adj_forces_neg (W : CompletedWagnerChart G a) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (opp : W.opposite hab = c)
    (hkind : (W.triangleFan hab hac hbc opp).kind = true) (i j : Bool) :
    let A := W.triangleFan hab hac hbc opp
    G.Adj (A.port false i) (A.port true j) → j = !i := by
  let N := W.normalize hab
  let A := W.triangleFan hab hac hbc opp
  change G.Adj (A.port false i) (A.port true j) → j = !i
  intro h
  exact CompletedWagner.fan_chord_only N.missing hkind i j ((N.adj_iff _ _).mp h)

theorem shift_adj (W : CompletedWagnerChart G a) {u v : V} (hau : G.Adj a u) (hav : G.Adj a v)
    (huv : G.Adj u v) : G.Adj (W.opposite hau) (W.opposite hav) := by
  apply (W.adj_iff _ _).mpr
  apply CompletedWagner.shift_adj
  apply (W.adj_iff _ _).mp
  rw [W.vertex_index,W.vertex_index]
  exact huv

end DegreeEight.CompletedWagnerChart

end CompletedWagnerFan64Source


section CompletedWagnerOuter64Source

/- The outer distinguished triangles extend any coloring of an edge deletion. -/

namespace DegreeEight.CompletedWagnerChart
open SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {a b c : V}

theorem ofEleven_outer_triangle (e : SubcubicEight.profile 2 ≃g G.induce (G.neighborSet a))
    (hab : G.Adj a b) (hac : G.Adj a c)
    (he : ((e.symm ⟨b,hab⟩ = 0 ∧ e.symm ⟨c,hac⟩ = 7) ∨
           (e.symm ⟨b,hab⟩ = 1 ∧ e.symm ⟨c,hac⟩ = 6))) :
    let W := ofEleven e
    W.opposite hab = c ∧ CompletedWagner.fanKind (W.normalize hab).missing = false := by
  let W := ofEleven e
  have label (d : V) (had : G.Adj a d) :
      CompletedWagner.elevenPerm (W.index had) = e.symm ⟨d,had⟩ := by
    change CompletedWagner.elevenIso ((CompletedWagner.elevenIso.trans e).symm ⟨d,had⟩) = _
    apply e.injective
    exact ((CompletedWagner.elevenIso.trans e).apply_symm_apply ⟨d,had⟩).trans
      (e.apply_symm_apply ⟨d,had⟩).symm
  have ⟨heven,hinc⟩ := CompletedWagner.eleven_outer_coords (W.index hab) (W.index hac)
    (by rwa [label b hab,label c hac])
  refine ⟨?_,?_⟩
  · change W.vertex (W.index hab + 4) = c
    rw [← hinc,W.vertex_index]
  · let P := normalizedPerm (W.index hab) (W.index hab)
    exact CompletedWagner.outer_if_even (W.index hab) (P.symm 1) heven (P.apply_symm_apply 1)

variable [Fintype V]

theorem outer_triangle_impossible (W : CompletedWagnerChart G a)
    (X : CompletedWagnerChart G b) (Y : CompletedWagnerChart G c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hop : W.opposite hab = c) (hk : CompletedWagner.fanKind (W.normalize hab).missing = false)
    (hdab : (G.induce (G.neighborSet a)).degree ⟨b,hab⟩ = 3)
    (hdba : (G.induce (G.neighborSet b)).degree ⟨a,hab.symm⟩ = 3)
    (hdac : (G.induce (G.neighborSet a)).degree ⟨c,hac⟩ = 3)
    (hdca : (G.induce (G.neighborSet c)).degree ⟨a,hac.symm⟩ = 3)
    (bad : ¬ ∃ color, Proper G color)
    (del : ∀ {u v}, G.Adj u v → ∃ color, Proper (G.deleteEdges {s(u,v)}) color) : False := by
  have he : W.index hac = W.index hab + 4 :=
    W.vertex_injective ((W.vertex_index hac).trans hop.symm)
  have hop' : W.opposite hac = b := by
    change W.vertex (W.index hac + 4) = b
    rw [he, add_assoc, show (4 : Fin 8)+4=0 from rfl,add_zero,W.vertex_index]
  have hX := (W.opposite_eq_on_critical_q3 X hab hdab hdba bad (del hab)).symm.trans hop
  have hY := (W.opposite_eq_on_critical_q3 Y hac hdac hdca bad (del hac)).symm.trans hop'
  let A := W.triangleFan hab hac hbc hop
  let B := X.triangleFan hab.symm hbc hac hX
  let C := Y.triangleFan hac.symm hbc.symm hab hY
  obtain ⟨old,hold⟩ := del hab
  exact bad (eOuter_triangle_extends A B C (Or.inl hk) hold)

end DegreeEight.CompletedWagnerChart

end CompletedWagnerOuter64Source


section FullQ3Partners64Source

/- A three-port of a full eleven- or twelve-edge subcubic link has only
eleven-edge subcubic or Wagner partners when the common neighbors allow it. -/
open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood
open DegreeEight

theorem q3_partner_models64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    {v u : Fin n} (hvu : C.Adj v u) (hv : G.degree v = 12)
    (he : 11 ≤ (C.induce (C.neighborSet v)).edgeFinset.card)
    (hsub : ∀ z, (C.induce (C.neighborSet v)).degree z ≤ 3)
    (hq : (C.induce (C.neighborSet v)).degree ⟨u,hvu⟩ = 3)
    (hu8 : C.degree u = 8)
    (hcommon : G.degree u = 12 ∨ (∀ z, C.Adj u z → C.Adj v z → C.degree z = 8)) :
    ∃ k : Fin 4, 2 ≤ k.val ∧ Nonempty (Q3Fan.model k ≃g C.induce (C.neighborSet u)) := by
  classical
  let L := C.induce (C.neighborSet v)
  let R := C.induce (C.neighborSet u)
  let j : C.neighborSet u := ⟨v,hvu.symm⟩
  have hC := hG.anti hCG
  have hvpos : 0 < C.degree v := (C.degree_pos_iff_exists_adj v).mpr ⟨u,hvu⟩
  have hupos : 0 < C.degree u := by omega
  have hv8 := full_core_degree_eight64 hn G C hG hCG hno hdeg hcore hbad hdel v hv hvpos
  have hvcard := (C.card_neighborSet_eq_degree v).trans hv8
  have hucard := (C.card_neighborSet_eq_degree u).trans hu8
  have hvNear := core_link_not_near C hbad hdel v hvpos
  have huNear := core_link_not_near C hbad hdel u hupos
  have hvmin := core_link_min_two C hbad hdel v
  have humin := core_link_min_two C hbad hdel u
  have hqback : R.degree j = 3 := (link_degree_symm C hvu).symm.trans hq
  have huSub (w : C.neighborSet u) : R.degree w ≤ 3 := by
    by_contra! h
    have hmax : R.degree w ≤ 4 :=
      max_degree_four hucard R (link_triangle_free hC u) huNear w
    have hw4 : R.degree w = 4 := by omega
    rcases hcommon with hfull | hall
    · have hEe := (full_four_port_profile64 hn G C hG hCG hno hdeg hcore hbad hdel u
        hfull w hw4).1
      obtain ⟨a,p,q,hne,_,ha,_,_,_,_⟩ :=
        degree_four_twins hucard R (link_triangle_free hC u) huNear humin w hw4
      have hnw : j ≠ w := by
        intro he
        rw [he] at hqback
        exact (by decide : (4 : ℕ) ≠ 3) (hw4.symm.trans hqback)
      have hna : j ≠ a := by
        intro he
        rw [he] at hqback
        exact (by decide : (4 : ℕ) ≠ 3) (ha.symm.trans hqback)
      have h2 := two_four_ten_rest_two hucard R humin hEe w a hne.symm hw4 ha j hnw hna
      exact (by decide : (2 : ℕ) ≠ 3) (h2.symm.trans hqback)
    · obtain ⟨z,hjz,hz4⟩ := three_sees_four hucard R (link_triangle_free hC u)
        huNear humin j hqback w hw4
      exact no_codegree_four_core8 C hC hbad hdel z.property hu8
        (hall z.val z.property hjz) hz4
  have hE : 10 ≤ R.edgeFinset.card := by
    by_contra! h
    exact core_link_not_adaptable C hbad hdel u hupos
      (sparse_eight_adaptable R (link_triangle_free hC u) hucard (Nat.le_of_lt_succ h) humin)
  have hR : 11 ≤ R.edgeFinset.card := by
    by_contra! h
    have ht : R.edgeFinset.card = 10 := by omega
    obtain ⟨k,hk,⟨g⟩⟩ := Q3Fan.classify_models_ten hucard R (link_triangle_free hC u)
      huNear (fun z => ⟨humin z,huSub z⟩) ht
    obtain ⟨l,⟨f⟩⟩ := Q3Fan.classify_models hvcard L (link_triangle_free hC v)
      hvNear (fun z => ⟨hvmin z,hsub z⟩) (by exact (by decide : 10 ≤ 11).trans he)
    exact Q3Fan.no_critical_q3_of_models hvu.symm hbad (hdel _ hvu.symm) k l hk g f hqback hq
  obtain ⟨k,⟨g⟩⟩ := Q3Fan.classify_models hucard R (link_triangle_free hC u)
    huNear (fun z => ⟨humin z,huSub z⟩) hE
  refine ⟨k,?_,⟨g⟩⟩
  by_contra! h
  let i : Fin 3 := ⟨k.val,by omega⟩
  have hk : (⟨i.val,i.isLt.trans (by decide : 3 < 4)⟩ : Fin 4) = k := Fin.ext rfl
  have him : i ≠ 2 := by
    intro hh
    have he := congrArg Fin.val hh
    change k.val=2 at he
    omega
  have hmodel := Q3Fan.model_profile i
  rw [hk] at hmodel
  have hm : (Q3Fan.model k).edgeFinset.card = 10 := by
    have hIso : Q3Fan.model k ≃g SubcubicEight.profile i := by
      rw [hmodel]
    exact hIso.card_edgeFinset_eq.trans (by simp [SubcubicEight.profile_edge_count,him])
  have hc : (Q3Fan.model k).edgeFinset.card = R.edgeFinset.card := g.card_edgeFinset_eq
  omega

noncomputable def completed_wagner_of_model {V : Type} {C : SimpleGraph V} {v : V}
    (k : Fin 4) (hk : 2 ≤ k.val) (g : Q3Fan.model k ≃g C.induce (C.neighborSet v)) :
    CompletedWagnerChart C v := by
  by_cases he : k = 2
  · subst k
    exact CompletedWagnerChart.ofEleven g
  · have he' : k = 3 := by
      apply Fin.ext
      have ht := k.isLt
      have hh : k.val ≠ 2 := fun h => he (Fin.ext h)
      change k.val = 3
      omega
    subst k
    apply CompletedWagnerChart.ofWagner
    refine ⟨g.toEquiv,?_⟩
    intro p q
    exact g.map_rel_iff

end FullNeighborhood

end FullQ3Partners64Source


section FullEleven64Source

/- The full eleven-edge link must meet the nonfull vertices in both outer
pairs of its Wagner completion. -/

namespace FullNeighborhood
open Finset SimpleGraph DegreeEight
open scoped Classical

variable {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    {v : Fin n} (hv : G.degree v = 12)
    (e : SubcubicEight.profile 2 ≃g C.induce (C.neighborSet v))

include e in
private theorem eleven_subcubic (z : C.neighborSet v) :
    (C.induce (C.neighborSet v)).degree z ≤ 3 := by
  rw [← e.symm.degree_eq z, CompletedWagner.eleven_degree_three]
  split <;> omega

include hn G hG hCG hno hdeg hcore hbad hdel hv in
/-- At a full eleven-edge center, either outer chord triangle is forbidden
    when both of its other vertices have the relevant eight-vertex charts. -/
theorem eleven_outer_pair_impossible64 (i j : Fin 8)
    (hi : (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6))
    (hi8 : C.degree (e i).val = 8) (hj8 : C.degree (e j).val = 8)
    (hiCommon : G.degree (e i).val = 12 ∨
      (∀ z, C.Adj (e i).val z → C.Adj v z → C.degree z = 8))
    (hjCommon : G.degree (e j).val = 12 ∨
      (∀ z, C.Adj (e j).val z → C.Adj v z → C.degree z = 8)) : False := by
  let a := e i
  let b := e j
  have ha : C.Adj v a.val := a.property
  have hb : C.Adj v b.val := b.property
  have hab : C.Adj a.val b.val := e.map_rel_iff.mpr (CompletedWagner.eleven_outer_adj i j hi)
  have he : (C.induce (C.neighborSet v)).edgeFinset.card = 11 :=
    e.card_edgeFinset_eq.symm.trans (by simp [SubcubicEight.profile_edge_count])
  have hda : (C.induce (C.neighborSet v)).degree a = 3 := by
    change (C.induce (C.neighborSet v)).degree (e i) = 3
    rw [e.degree_eq i,CompletedWagner.eleven_degree_three]
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hdb : (C.induce (C.neighborSet v)).degree b = 3 := by
    change (C.induce (C.neighborSet v)).degree (e j) = 3
    rw [e.degree_eq j,CompletedWagner.eleven_degree_three]
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hports : (e.symm ⟨a.val,ha⟩ = 0 ∧ e.symm ⟨b.val,hb⟩ = 7) ∨
      (e.symm ⟨a.val,ha⟩ = 1 ∧ e.symm ⟨b.val,hb⟩ = 6) := by
    change (e.symm (e i) = 0 ∧ e.symm (e j) = 7) ∨ (e.symm (e i) = 1 ∧ e.symm (e j) = 6)
    simpa only [RelIso.symm_apply_apply] using hi
  obtain ⟨ka,hka,⟨A⟩⟩ := q3_partner_models64 hn G C hG hCG hno hdeg hcore hbad hdel ha hv he.ge
    (eleven_subcubic C e) hda hi8 hiCommon
  obtain ⟨kb,hkb,⟨B⟩⟩ := q3_partner_models64 hn G C hG hCG hno hdeg hcore hbad hdel hb hv he.ge
    (eleven_subcubic C e) hdb hj8 hjCommon
  obtain ⟨hop,hkind⟩ := CompletedWagnerChart.ofEleven_outer_triangle e ha hb hports
  apply (CompletedWagnerChart.ofEleven e).outer_triangle_impossible
    (completed_wagner_of_model ka hka A) (completed_wagner_of_model kb hkb B)
    ha hb hab hop hkind hda ((link_degree_symm C ha).symm.trans hda)
    hdb ((link_degree_symm C hb).symm.trans hdb)
  · exact fun hc => hbad ((triangleEdgeColorable_iff _).mpr hc)
  · exact fun hadj => (triangleEdgeColorable_iff _).mp (hdel _ hadj)

include hn G hG hCG hno hdeg hcore hbad hdel hv e in
theorem full_eleven_not_all_core8 (all8 : ∀ z : C.neighborSet v, C.degree z.val = 8) : False :=
  eleven_outer_pair_impossible64 hn G C hG hCG hno hdeg hcore hbad hdel hv e 0 7
    (Or.inl ⟨rfl,rfl⟩) (all8 (e 0)) (all8 (e 7))
    (Or.inr fun z _ hvz => all8 ⟨z,hvz⟩) (Or.inr fun z _ hvz => all8 ⟨z,hvz⟩)

include hn G hG hCG hno hdeg hcore hbad hdel hv in
/-- The two nonfull neighbors occupy one vertex from each outer chord pair. -/
theorem full_eleven_outsiders64 :
    let R := (C.neighborFinset v).filter (fun u => G.degree u < 12)
    R.card = 2 ∧ (∃ i j : Fin 8, (i = 0 ∨ i = 7) ∧ (j = 1 ∨ j = 6) ∧
      R = {(e i).val,(e j).val}) ∧ (∀ x ∈ R, ∀ y ∈ R, ¬ C.Adj x y) := by
  classical
  let T := C.neighborFinset v
  let R := T.filter (fun u => G.degree u < 12)
  let d := ∑ u ∈ T, (C.degree u - 8)
  have hvpos : 0 < C.degree v := (C.degree_pos_iff_exists_adj v).mpr ⟨(e 0).val,(e 0).property⟩
  have full8 := full_core_degree_eight64 hn G C hG hCG hno hdeg hcore hbad hdel
  have hv8 := full8 v hv hvpos
  have he : (C.induce (C.neighborSet v)).edgeFinset.card = 11 :=
    e.card_edgeFinset_eq.symm.trans (by simp [SubcubicEight.profile_edge_count])
  have hdense := (full_profile64 hn G C hG hCG hno hdeg hcore
    (FullNeighborhood.double_common C hbad hdel) v hv hvpos).2
  rw [← link_edges_eq_incident_triangles,he,hv8] at hdense
  change 22 + 56 + d + 2*R.card ≤ 84 at hdense
  have active (z : C.neighborSet v) : 0 < C.degree z.val :=
    (C.degree_pos_iff_exists_adj z.val).mpr ⟨v,z.property.symm⟩
  have memberT (z : C.neighborSet v) : z.val ∈ T := (C.mem_neighborFinset v z.val).mpr z.property
  have hRmax : R.card ≤ 2 := by
    by_contra! hnR
    have hd0 : d = 0 := by omega
    apply full_eleven_not_all_core8 hn G C hG hCG hno hdeg hcore hbad hdel hv e
    intro z
    have hl := hcore z.val (active z)
    have hu := single_le_sum (f := fun u => C.degree u - 8) (fun _ _ => Nat.zero_le _) (memberT z)
    change C.degree z.val - 8 ≤ d at hu
    omega
  have hit (i j : Fin 8) (hi : (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6)) :
      (e i).val ∈ R ∨ (e j).val ∈ R := by
    by_contra! hR
    have ha : G.degree (e i).val = 12 := by
      have hle := hdeg (e i).val
      by_contra hne
      exact hR.1 (mem_filter.mpr ⟨memberT (e i),lt_of_le_of_ne hle hne⟩)
    have hb : G.degree (e j).val = 12 := by
      have hle := hdeg (e j).val
      by_contra hne
      exact hR.2 (mem_filter.mpr ⟨memberT (e j),lt_of_le_of_ne hle hne⟩)
    exact eleven_outer_pair_impossible64 hn G C hG hCG hno hdeg hcore hbad hdel hv e i j hi
      (full8 _ ha (active (e i))) (full8 _ hb (active (e j))) (Or.inl ha) (Or.inl hb)
  have ⟨i,hi,hRi⟩ : ∃ i : Fin 8, (i = 0 ∨ i = 7) ∧ (e i).val ∈ R :=
    (hit 0 7 (Or.inl ⟨rfl,rfl⟩)).elim (fun h => ⟨0,Or.inl rfl,h⟩) (fun h => ⟨7,Or.inr rfl,h⟩)
  have ⟨j,hj,hRj⟩ : ∃ j : Fin 8, (j = 1 ∨ j = 6) ∧ (e j).val ∈ R :=
    (hit 1 6 (Or.inr ⟨rfl,rfl⟩)).elim (fun h => ⟨1,Or.inl rfl,h⟩) (fun h => ⟨6,Or.inr rfl,h⟩)
  have hij : i ≠ j := by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  have hne : (e i).val ≠ (e j).val := fun he => hij (e.injective (Subtype.ext he))
  have hsubR : ({(e i).val,(e j).val} : Finset (Fin n)) ⊆ R := by simp [insert_subset_iff,hRi,hRj]
  have hpr : R = {(e i).val,(e j).val} := (eq_of_subset_of_card_le hsubR (by rwa [card_pair hne])).symm
  change R.card = 2 ∧ _
  refine ⟨by rw [hpr,card_pair hne],⟨i,j,hi,hj,hpr⟩,?_⟩
  have hnon : ¬ C.Adj (e i).val (e j).val :=
    fun h => CompletedWagner.eleven_outer_antiedges i j hi hj (e.map_rel_iff.mp h)
  intro x hx y hy hAdj
  change x ∈ R at hx
  change y ∈ R at hy
  rw [hpr] at hx hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact C.irrefl hAdj
  · exact hnon hAdj
  · exact hnon hAdj.symm
  · exact C.irrefl hAdj

end FullNeighborhood

end FullEleven64Source


section DiagonalChordConfig64Source

/- A marked triangle with three diagonal fans can be recolored if its two
matched opposite ports are adjacent in a fourth link. -/
namespace DegreeEight
open SimpleGraph

private theorem oddFlip_diag : ∀ ab ac bc t : Bool,
    (ac ^^ !t) ≠ (bc ^^ !(ab ^^ t)) → (ab ^^ ac ^^ bc) = true := by decide +kernel

theorem no_diagonal_quad_of_port_opposites {V : Type} {G : SimpleGraph V}
    {a b c x s t : V} (A : EOuterFan G a b c) (B : EOuterFan G b a c)
    (C : EOuterFan G c a b) (hA : A.kind = true) (hB : B.kind = true)
    (hC : C.kind = true)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hxc : x ≠ c) (hst : G.Adj s t)
    (hopA : ∀ i : Bool, A.port false i = x → A.port true (!i) = s)
    (hopB : ∀ i : Bool, B.port false i = x → B.port true (!i) = t)
    (hcross : ∀ i j : Bool, G.Adj (C.port false i) (C.port true j) → i ≠ j)
    (bad : ¬ ∃ col, Proper G col)
    (hdel : ∃ col, Proper (G.deleteEdges {s(a,b)}) col) : False := by
  obtain ⟨ab,jab⟩ := eOuter_fan_align A B false false rfl rfl rfl
  obtain ⟨ac,jac⟩ := eOuter_fan_align A C true false rfl rfl rfl
  obtain ⟨bc,jbc⟩ := eOuter_fan_align B C true true rfl rfl rfl
  obtain ⟨i,hi⟩ := A.port_cover false hax hbx hxc
  have hBhit : B.port false (ab ^^ i) = x := (jab i).symm.trans hi
  have hs := hopA i hi
  have ht := hopB (ab ^^ i) hBhit
  rw [jac (!i)] at hs
  rw [jbc (!(ab ^^ i))] at ht
  have hh := hcross _ _ (show G.Adj (C.port false (ac ^^ !i)) (C.port true (bc ^^ !(ab ^^ i))) from
    hs.symm ▸ ht.symm ▸ hst)
  have hp := oddFlip_diag ab ac bc i hh
  obtain ⟨old,hold⟩ := hdel
  exact bad (eOuter_triangle_extends_aligned A B C jab jac jbc
    (Or.inr ⟨hA,hB,hC,hp⟩) hold)

end DegreeEight

end DiagonalChordConfig64Source


section CompletedChordBridge64Source

/- The Wagner chord parity argument also works for completed Wagner links
when the three fans are diagonal. -/
namespace DegreeEight.CompletedWagnerChart
open SimpleGraph
open scoped Classical

private theorem opposite_degree_model : ∀ (m : Option (Fin 8)) (i : Fin 8),
    (CompletedWagner.model m).degree i = 3 →
    (CompletedWagner.model m).degree (i+4) = 3 := by decide +kernel

theorem opposite_degree_three {V : Type} [Fintype V] {G : SimpleGraph V}
    {a b c : V} (W : CompletedWagnerChart G a) (hab : G.Adj a b) (hac : G.Adj a c)
    (hopp : W.opposite hab = c)
    (hb : (G.induce (G.neighborSet a)).degree ⟨b,hab⟩ = 3) :
    (G.induce (G.neighborSet a)).degree ⟨c,hac⟩ = 3 := by
  have hi := (W.iso.symm.degree_eq ⟨b,hab⟩).trans hb
  have hmate := opposite_degree_model W.missing (W.index hab) hi
  have hm := (W.iso.degree_eq (W.index hab + 4)).trans hmate
  have hs : W.iso (W.index hab+4) = (⟨c,hac⟩ : G.neighborSet a) := Subtype.ext hopp
  exact hs ▸ hm

private theorem diagonal_neighbor_model : ∀ (m : Option (Fin 8)) (i : Fin 8),
    CompletedWagner.fanKind m = true → (CompletedWagner.model m).Adj 0 i →
    (CompletedWagner.model m).degree i = 3 := by decide +kernel

theorem diagonal_neighbor_degree_three {V : Type} [Fintype V] {G : SimpleGraph V}
    {a b c x : V} (W : CompletedWagnerChart G a) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (opp : W.opposite hab = c)
    (hkind : (W.triangleFan hab hac hbc opp).kind = true) (hax : G.Adj a x)
    (hbx : G.Adj b x) : (G.induce (G.neighborSet a)).degree ⟨x,hax⟩ = 3 := by
  let Q := W.normalize hab
  have hi : (CompletedWagner.model Q.missing).Adj 0 (Q.index hax) := by
    apply (Q.adj_iff _ _).mp
    rw [show Q.vertex 0 = b from W.norm_zero hab, Q.vertex_index]
    exact hbx
  have hdeg := diagonal_neighbor_model Q.missing (Q.index hax) hkind hi
  exact (Q.iso.symm.degree_eq ⟨x,hax⟩).symm.trans hdeg

theorem no_critical_diagonal_quad {V : Type} [Fintype V] {G : SimpleGraph V}
    {a b c x : V} (W : CompletedWagnerChart G a) (M : CompletedWagnerChart G b)
    (N : CompletedWagnerChart G c) (X : CompletedWagnerChart G x)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hxc : x ≠ c)
    (hopA : W.opposite hab = c) (hopB : M.opposite hab.symm = c)
    (hopC : N.opposite hac.symm = b)
    (hA : (W.triangleFan hab hac hbc hopA).kind = true)
    (hB : (M.triangleFan hab.symm hbc hac hopB).kind = true)
    (hC : (N.triangleFan hac.symm hbc.symm hab hopC).kind = true)
    (hA3 : (G.induce (G.neighborSet a)).degree ⟨x,hax⟩ = 3)
    (hB3 : (G.induce (G.neighborSet b)).degree ⟨x,hbx⟩ = 3)
    (hXA3 : (G.induce (G.neighborSet x)).degree ⟨a,hax.symm⟩ = 3)
    (hXB3 : (G.induce (G.neighborSet x)).degree ⟨b,hbx.symm⟩ = 3)
    (bad : ¬ ∃ col, Proper G col)
    (del : ∀ e ∈ G.edgeSet, ∃ col, Proper (G.deleteEdges {e}) col) : False := by
  let A := W.triangleFan hab hac hbc hopA
  let B := M.triangleFan hab.symm hbc hac hopB
  let C := N.triangleFan hac.symm hbc.symm hab hopC
  have hsa := W.opposite_eq_on_critical_q3 X hax hA3 hXA3 bad (del _ hax)
  have hsb := M.opposite_eq_on_critical_q3 X hbx hB3 hXB3 bad (del _ hbx)
  apply no_diagonal_quad_of_port_opposites A B C hA hB hC hax hbx hxc
    (X.shift_adj hax.symm hbx.symm hab) _ _ _ bad (del _ hab)
  · intro i hi
    have hcol := W.triangleFan_opposite hab hac hbc hopA hA i
    subst x
    exact hcol.symm.trans hsa
  · intro i hi
    have hcol := M.triangleFan_opposite hab.symm hbc hac hopB hB i
    subst x
    exact hcol.symm.trans hsb
  · intro i j hAdj heq
    have h := N.triangleFan_adj_forces_neg hac.symm hbc.symm hab hopC hC i j hAdj
    subst j
    cases i <;> contradiction

end DegreeEight.CompletedWagnerChart

end CompletedChordBridge64Source


section FullWagnerTight64Source

/- A full Wagner pivot cannot have two nonfull core neighbors. -/
open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood
open DegreeEight

private theorem wagner_three_fin : ∀ i : Fin 8, Q3Fan.wagner.degree i = 3 := by
  decide +kernel

theorem full_wagner_two_outside_impossible64 {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : G.degree v = 12) (W : WagnerChart C v)
    (he : (C.induce (C.neighborSet v)).edgeFinset.card = 12)
    (hr : ((C.neighborFinset v).filter (fun u => G.degree u < 12)).card = 2) :
    False := by
  classical
  let F := C.induce (C.neighborSet v)
  let f : Q3Fan.wagner ≃g F := ⟨W.label, fun {i j} => W.adj_iff i j⟩
  have qthree (u : C.neighborSet v) : F.degree u = 3 :=
    (f.symm.degree_eq u).symm.trans (wagner_three_fin (f.symm u))
  have hvpos : 0 < C.degree v := (C.degree_pos_iff_exists_adj v).mpr ⟨W.vertex 0,W.adj_vertex 0⟩
  have hv8 := full_core_degree_eight64 hn G C hG hCG hno hdeg hcore hbad hdel v hv hvpos
  have htri := FullNeighborhood.double_common C hbad hdel
  have hdense := (full_profile64 hn G C hG hCG hno hdeg hcore htri v hv hvpos).2
  rw [← link_edges_eq_incident_triangles,he,hv8,hr] at hdense
  have all8 (u : Fin n) (hu : C.Adj v u) : C.degree u = 8 := by
    have h1 := Finset.single_le_sum
      (f := fun w => C.degree w - 8) (fun w (_ : w ∈ C.neighborFinset v) => Nat.zero_le _)
      ((C.mem_neighborFinset v u).mpr hu)
    have h2 := hcore u ((C.degree_pos_iff_exists_adj u).mpr ⟨v,hu.symm⟩)
    omega
  have chart (u : Fin n) (hu : C.Adj v u) : Nonempty (CompletedWagnerChart C u) := by
    obtain ⟨k,hk,⟨g⟩⟩ := q3_partner_models64 hn G C hG hCG hno hdeg hcore hbad hdel
      hu hv (by omega) (fun j => (qthree j).le) (qthree ⟨u,hu⟩) (all8 u hu)
      (Or.inr fun w _ hw => all8 w hw)
    exact ⟨completed_wagner_of_model k hk g⟩
  let b := W.vertex 0
  let c := W.vertex 4
  let x := W.vertex 1
  have hvb : C.Adj v b := W.adj_vertex 0
  have hvc : C.Adj v c := W.adj_vertex 4
  have hvx : C.Adj v x := W.adj_vertex 1
  have hbc : C.Adj b c := (W.adj_vertex_iff 0 4).mpr (by decide)
  have hbx : C.Adj b x := (W.adj_vertex_iff 0 1).mpr (by decide)
  have hxc : x ≠ c := fun h => (by decide : (1 : Fin 8) ≠ 4) (W.vertex_inj h)
  let A := CompletedWagnerChart.ofWagner W
  obtain ⟨B⟩ := chart b hvb
  obtain ⟨D⟩ := chart c hvc
  obtain ⟨X⟩ := chart x hvx
  have hAopp : A.opposite hvb = c := by
    change W.vertex (W.index (W.adj_vertex 0) + 4) = W.vertex 4
    rw [W.index_vertex]
    rfl
  have hAopp' : A.opposite hvc = b := by
    change W.vertex (W.index (W.adj_vertex 4) + 4) = W.vertex 0
    rw [W.index_vertex]
    rfl
  have bad : ¬ ∃ col, Proper C col := fun h => hbad ((triangleEdgeColorable_iff C).mpr h)
  have del (e : Sym2 (Fin n)) (he : e ∈ C.edgeSet) :
      ∃ col, Proper (C.deleteEdges {e}) col := (triangleEdgeColorable_iff _).mp (hdel e he)
  have hBV3 := (link_degree_symm C hvb).symm.trans (qthree ⟨b,hvb⟩)
  have hCV3 := (link_degree_symm C hvc).symm.trans (qthree ⟨c,hvc⟩)
  have hBopp : B.opposite hvb.symm = c :=
    (A.opposite_eq_on_critical_q3 B hvb (qthree ⟨b,hvb⟩) hBV3 bad (del _ hvb)).symm.trans hAopp
  have hCopp : D.opposite hvc.symm = b :=
    (A.opposite_eq_on_critical_q3 D hvc (qthree ⟨c,hvc⟩) hCV3 bad (del _ hvc)).symm.trans hAopp'
  let FA := A.triangleFan hvb hvc hbc hAopp
  let FB := B.triangleFan hvb.symm hbc hvc hBopp
  let FC := D.triangleFan hvc.symm hbc.symm hvb hCopp
  have noOuter : ¬ (FA.kind = false ∨ FB.kind = false ∨ FC.kind = false) := by
    intro hout
    obtain ⟨old,hold⟩ := del s(v,b) hvb
    exact bad (eOuter_triangle_extends FA FB FC hout hold)
  have hFA : FA.kind = true := by cases h : FA.kind <;> simp_all
  have hFB : FB.kind = true := by cases h : FB.kind <;> simp_all
  have hFC : FC.kind = true := by cases h : FC.kind <;> simp_all
  have hBX3 := B.diagonal_neighbor_degree_three hvb.symm hbc hvc hBopp hFB hbx hvx
  exact A.no_critical_diagonal_quad B D X hvb hvc hbc hvx hbx hxc hAopp hBopp hCopp
    hFA hFB hFC (qthree ⟨x,hvx⟩) hBX3
    ((link_degree_symm C hvx).symm.trans (qthree ⟨x,hvx⟩))
    ((link_degree_symm C hbx).symm.trans hBX3) bad del

end FullNeighborhood

end FullWagnerTight64Source


section LocalWeight65Source

/- Local triangle-weight estimates retaining the two-outside-vertices correction. -/
open Finset SimpleGraph
open scoped Classical
namespace Clique151Rank

theorem local_weight_numeric65 (tri r total minimum : ℕ)
    (hr : r ≤ 4) (htri : tri + r ≤ 12)
    (hhigh : total + 2*(8-r) ≤ 2*tri)
    (hlow : minimum ≤ r.choose 2) (hdouble : 2*minimum ≤ total)
    (hzero : r = 0 → total = 0)
    (hone : r = 1 → total ≤ 4)
    (htwo : r = 2 → 0 < minimum → total ≤ 7) :
    2*tri + total + 2*minimum ≤ 24 + 3*r ∧
      (2*tri + total + 2*minimum = 24 + 3*r → r = 0 ∧ tri = 12) := by
  interval_cases r
  · norm_num at *
    omega
  · norm_num at *
    omega
  · norm_num at *
    by_cases hm : minimum = 0
    · omega
    · have ht := htwo (by omega)
      omega
  · norm_num at *
    omega
  · norm_num at *
    omega

theorem triangles_through_edge_card {n : ℕ} (C : SimpleGraph (Fin n))
    (a b : Fin n) (hab : C.Adj a b) :
    (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter (fun t => b ∈ t)).card =
      ((C.neighborFinset a).filter (C.Adj b)).card := by
  classical
  symm
  apply Finset.card_bij (fun z _ => ({a,b,z} : Finset (Fin n)))
  · intro z hz
    obtain ⟨hza, hzb⟩ := mem_filter.mp hz
    have haz := (C.mem_neighborFinset a z).mp hza
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr
      (C.is3Clique_triple_iff.mpr ⟨hab,haz,hzb⟩), by simp⟩, by simp⟩
  · intro x hx y hy hxy
    have hxa := ((C.mem_neighborFinset a x).mp (mem_filter.mp hx).1).ne.symm
    have hxb := (mem_filter.mp hx).2.ne.symm
    have hmem : x ∈ ({a,b,y} : Finset (Fin n)) := hxy ▸ (by simp)
    simpa [hxa,hxb] using hmem
  · intro t ht
    obtain ⟨hta,hbt⟩ := mem_filter.mp ht
    obtain ⟨htC,hat⟩ := mem_filter.mp hta
    have hcl := C.mem_cliqueFinset_iff.mp htC
    have hn : ¬ t ⊆ {a,b} := by
      intro hs
      have hc := card_le_card hs
      rw [hcl.2, card_pair hab.ne] at hc
      omega
    obtain ⟨z,hzt,hz⟩ := not_subset.mp hn
    have hza : z ≠ a := by intro h; apply hz; simp [h]
    have hzb : z ≠ b := by intro h; apply hz; simp [h]
    have haz := hcl.1 hat hzt hza.symm
    have hbz := hcl.1 hbt hzt hzb.symm
    refine ⟨z, mem_filter.mpr ⟨(C.mem_neighborFinset a z).mpr haz,hbz⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcl.2]
      exact (C.is3Clique_triple_iff.mpr ⟨hab,haz,hbz⟩).2.ge

theorem outside_incidence_identity {n : ℕ} (C : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A) :
    (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), (t.filter (· ∉ A)).card) =
      ∑ u ∈ (C.neighborFinset a).filter (· ∉ A),
        ((C.neighborFinset a).filter (C.Adj u)).card := by
  classical
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let B := (C.neighborFinset a).filter (· ∉ A)
  have heq (t : Finset (Fin n)) (ht : t ∈ T) :
      t.filter (· ∉ A) = B.filter (fun u => u ∈ t) := by
    obtain ⟨htC,hat⟩ := mem_filter.mp ht
    have hcl := (C.mem_cliqueFinset_iff.mp htC).1
    ext u
    simp only [B,mem_filter,C.mem_neighborFinset]
    constructor
    · intro ⟨hut,huA⟩
      exact ⟨⟨hcl hat hut (fun he => huA (he ▸ ha)),huA⟩,hut⟩
    · exact fun h => ⟨h.2,h.1.2⟩
  change (∑ t ∈ T, (t.filter (· ∉ A)).card) = _
  rw [sum_congr rfl (fun t ht => congrArg Finset.card (heq t ht))]
  have hdbl : (∑ u ∈ B, (T.filter (fun t => u ∈ t)).card) =
      ∑ t ∈ T, (B.filter (fun u => u ∈ t)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (u : Fin n) (t : Finset (Fin n)) => u ∈ t)
  rw [← hdbl]
  apply sum_congr rfl
  intro u hu
  exact triangles_through_edge_card C a u ((C.mem_neighborFinset a u).mp (mem_filter.mp hu).1)

end Clique151Rank

end LocalWeight65Source


section FullRankBridge64Source

/- The surviving four-port full profile is strictly favorable to the
 restricted triangle-rank inequality. -/
open Finset SimpleGraph
open scoped Classical
namespace Clique151Rank
open DegreeEight

theorem outside_pairs_zero_of_independent {n : ℕ} (C : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (a : Fin n) (ha : a∈A)
    (hind : ∀u∈(C.neighborFinset a).filter (·∉A),
      ∀w∈(C.neighborFinset a).filter (·∉A), ¬C.Adj u w) :
    (((C.cliqueFinset 3).filter (fun t => a∈t)).filter
      (fun t => (t.filter (·∉A)).card=2)).card=0 := by
  classical
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro t ht htwo
  obtain ⟨u,w,huw,heq⟩ := card_eq_two.mp htwo
  have hu : u∈t.filter (·∉A) := by rw [heq]; simp
  have hw : w∈t.filter (·∉A) := by rw [heq]; simp
  have cl := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).1
  have hat := (mem_filter.mp ht).2
  have hB (z : Fin n) (hz : z∈t.filter (·∉A)) :
      z∈(C.neighborFinset a).filter (·∉A) := by
    have hzt := (mem_filter.mp hz).1
    have hza := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨(C.mem_neighborFinset a z).mpr ?_,hza⟩
    exact cl hat hzt (fun hh => hza (hh ▸ ha))
  exact hind u (hB u hu) w (hB w hw) (cl (mem_filter.mp hu).1 (mem_filter.mp hw).1 huw)

theorem q4_ten_weight_lt {n : ℕ} (C : SimpleGraph (Fin n))
    (hC : C.CliqueFree 4) (hbad : ¬OMA.TriangleEdgeColorable C)
    (hdel : ∀e∈C.edgeSet,OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (A : Finset (Fin n)) (a : Fin n) (ha : a∈A) (hc : C.degree a=8)
    (he : ((C.cliqueFinset 3).filter (fun t => a∈t)).card=10)
    (hr : ((C.neighborFinset a).filter (·∉A)).card=2)
    (hfour : ∀u∈(C.neighborFinset a).filter (·∉A),
      ((C.neighborFinset a).filter (C.Adj u)).card=4) :
    (∑t∈(C.cliqueFinset 3).filter (fun t => a∈t),triangleWeight A t)<
      24+3*((C.neighborFinset a).filter (·∉A)).card := by
  classical
  have hind (u) (hu : u∈(C.neighborFinset a).filter (·∉A))
      (w) (hw : w∈(C.neighborFinset a).filter (·∉A)) : ¬C.Adj u w := by
    let u' : C.neighborSet a := ⟨u,(C.mem_neighborFinset a u).mp (mem_filter.mp hu).1⟩
    let w' : C.neighborSet a := ⟨w,(C.mem_neighborFinset a w).mp (mem_filter.mp hw).1⟩
    have hu4 : (C.induce (C.neighborSet a)).degree u'=4 :=
      (link_degree_eq_filter C a u').trans (hfour u hu)
    have hw4 : (C.induce (C.neighborSet a)).degree w'=4 :=
      (link_degree_eq_filter C a w').trans (hfour w hw)
    exact not_adjacent_degree_four ((C.card_neighborSet_eq_degree a).trans hc) _
      (link_triangle_free hC a) (core_link_not_near C hbad hdel a (by omega)) u' w' hu4 hw4
  have hm := outside_pairs_zero_of_independent C A a ha hind
  have ht := outside_incidence_identity C A a ha
  rw [sum_congr rfl hfour] at ht
  simp only [sum_const,smul_eq_mul,hr] at ht
  have hw := local_weight_sum A ((C.cliqueFinset 3).filter (fun t => a∈t))
  rw [he,ht,hm] at hw
  rw [hw,hr]
  omega

theorem q4_ten_weight_add_two_le {n : ℕ} (C : SimpleGraph (Fin n))
    (hC : C.CliqueFree 4) (hbad : ¬OMA.TriangleEdgeColorable C)
    (hdel : ∀e∈C.edgeSet,OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (A : Finset (Fin n)) (a : Fin n) (ha : a∈A) (hc : C.degree a=8)
    (he : ((C.cliqueFinset 3).filter (fun t => a∈t)).card=10)
    (hr : ((C.neighborFinset a).filter (·∉A)).card=2)
    (hfour : ∀u∈(C.neighborFinset a).filter (·∉A),
      ((C.neighborFinset a).filter (C.Adj u)).card=4) :
    (∑t∈(C.cliqueFinset 3).filter (fun t => a∈t),triangleWeight A t)+2≤
      24+3*((C.neighborFinset a).filter (·∉A)).card := by
  have hs := q4_ten_weight_lt C hC hbad hdel A a ha hc he hr hfour
  have ht := outside_incidence_identity C A a ha
  rw [sum_congr rfl hfour] at ht
  simp only [sum_const,smul_eq_mul,hr] at ht
  have hw := local_weight_sum A ((C.cliqueFinset 3).filter (fun t => a∈t))
  rw [he,ht] at hw
  rw [hr] at hs ⊢
  omega

theorem subcubic_eleven_independent_weight {n : ℕ} (C : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (a : Fin n) (ha : a∈A)
    (he : ((C.cliqueFinset 3).filter (fun t => a∈t)).card=11)
    (hmax : ∀u∈(C.neighborFinset a).filter (·∉A),
      ((C.neighborFinset a).filter (C.Adj u)).card≤3)
    (hind : ∀u∈(C.neighborFinset a).filter (·∉A),
      ∀w∈(C.neighborFinset a).filter (·∉A), ¬C.Adj u w) :
    (∑t∈(C.cliqueFinset 3).filter (fun t => a∈t),triangleWeight A t)+2≤
      24+3*((C.neighborFinset a).filter (·∉A)).card := by
  have hm := outside_pairs_zero_of_independent C A a ha hind
  have ht := outside_incidence_identity C A a ha
  have hs := sum_le_sum hmax
  simp only [sum_const,smul_eq_mul] at hs
  have hw := local_weight_sum A ((C.cliqueFinset 3).filter (fun t => a∈t))
  rw [he,ht,hm] at hw
  omega


end Clique151Rank

end FullRankBridge64Source


section SubcubicWeight64Source

/- Exact weighted-rank formulas for the remaining subcubic full links.
 The outside-pair correction is retained explicitly. -/
open Finset SimpleGraph
open scoped Classical
namespace Clique151Rank

theorem subcubic_local_weight_identity {n : ℕ} (C : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A)
    (hdeg : ∀u∈C.neighborFinset a,
      ((C.neighborFinset a).filter (C.Adj u)).card=2 ∨
      ((C.neighborFinset a).filter (C.Adj u)).card=3) :
    let T := (C.cliqueFinset 3).filter (fun t => a∈t)
    let B := (C.neighborFinset a).filter (·∉A)
    let s := (B.filter (fun u => ((C.neighborFinset a).filter (C.Adj u)).card=2)).card
    let m := (T.filter (fun t => (t.filter (·∉A)).card=2)).card
    (∑t∈T,triangleWeight A t)+s = 2*T.card+3*B.card+2*m := by
  classical
  let T := (C.cliqueFinset 3).filter (fun t => a∈t)
  let B := (C.neighborFinset a).filter (·∉A)
  have hpt (u : Fin n) (hu : u∈B) :
      ((C.neighborFinset a).filter (C.Adj u)).card+
        (if ((C.neighborFinset a).filter (C.Adj u)).card=2 then 1 else 0)=3 := by
    rcases hdeg u (mem_filter.mp hu).1 with h|h <;> simp [h]
  have hs := sum_congr rfl hpt
  rw [sum_add_distrib,←sum_filter] at hs
  simp only [sum_const,smul_eq_mul,mul_one] at hs
  have hi := outside_incidence_identity C A a ha
  have hw := local_weight_sum A T
  change (∑t∈T,(t.filter (·∉A)).card) =
    ∑u∈B,((C.neighborFinset a).filter (C.Adj u)).card at hi
  rw [hi] at hw
  change (∑t∈T,triangleWeight A t)+
      (B.filter (fun u => ((C.neighborFinset a).filter (C.Adj u)).card=2)).card =
    2*T.card+3*B.card+2*(T.filter (fun t => (t.filter (·∉A)).card=2)).card
  omega

theorem subcubic_eleven_weight_bound_iff {n : ℕ} (C : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A)
    (hdeg : ∀u∈C.neighborFinset a,
      ((C.neighborFinset a).filter (C.Adj u)).card=2 ∨
      ((C.neighborFinset a).filter (C.Adj u)).card=3)
    (he : ((C.cliqueFinset 3).filter (fun t => a∈t)).card=11) :
    let T := (C.cliqueFinset 3).filter (fun t => a∈t)
    let B := (C.neighborFinset a).filter (·∉A)
    let s := (B.filter (fun u => ((C.neighborFinset a).filter (C.Adj u)).card=2)).card
    let m := (T.filter (fun t => (t.filter (·∉A)).card=2)).card
    ((∑t∈T,triangleWeight A t)≤24+3*B.card ↔ 2*m≤2+s) ∧
    ((∑t∈T,triangleWeight A t)=24+3*B.card ↔ 2*m=2+s) := by
  have hh := subcubic_local_weight_identity C A a ha hdeg
  dsimp only at hh ⊢
  rw [he] at hh
  omega

theorem cubic_twelve_weight_identity {n : ℕ} (C : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A)
    (hdeg : ∀u∈C.neighborFinset a,
      ((C.neighborFinset a).filter (C.Adj u)).card=3)
    (he : ((C.cliqueFinset 3).filter (fun t => a∈t)).card=12) :
    let T := (C.cliqueFinset 3).filter (fun t => a∈t)
    let B := (C.neighborFinset a).filter (·∉A)
    let m := (T.filter (fun t => (t.filter (·∉A)).card=2)).card
    (∑t∈T,triangleWeight A t)=24+3*B.card+2*m := by
  classical
  have hh := subcubic_local_weight_identity C A a ha (fun u hu => Or.inr (hdeg u hu))
  have hzero : (((C.neighborFinset a).filter (·∉A)).filter
      (fun u => ((C.neighborFinset a).filter (C.Adj u)).card=2))=∅ := by
    apply filter_eq_empty_iff.mpr
    intro u hu hh
    have h3 := hdeg u (mem_filter.mp hu).1
    omega
  dsimp only at hh ⊢
  rw [he,hzero,card_empty,add_zero] at hh
  exact hh

end Clique151Rank

end SubcubicWeight64Source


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

private theorem cubic_wagner_model : ∀ i : Fin 8, Q3Fan.wagner.degree i = 3 := by
  decide +kernel

private theorem pure_chart_degree {V : Type} [Fintype V] {G : SimpleGraph V}
    {a : V} (L : WagnerChart G a) (u : G.neighborSet a) :
    (G.induce (G.neighborSet a)).degree u = 3 := by
  let f : Q3Fan.wagner ≃g G.induce (G.neighborSet a) := ⟨L.label, fun {i j} => L.adj_iff i j⟩
  exact (f.symm.degree_eq u).symm.trans (cubic_wagner_model (f.symm u))

theorem wagner_no_chord_config {V : Type} [Fintype V] {G : SimpleGraph V} {a b c x : V}
    (bad : ¬ ∃ col, Proper G col)
    (deletion : ∀ e ∈ G.edgeSet, ∃ col, Proper (G.deleteEdges {e}) col)
    (L : WagnerChart G a) (M : WagnerChart G b) (N : WagnerChart G c) (X : WagnerChart G x)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hxne : x ≠ c)
    (hch : L.chord hab hac = true) : False := by
  let A := CompletedWagnerChart.ofWagner L
  let B := CompletedWagnerChart.ofWagner M
  let C := CompletedWagnerChart.ofWagner N
  let D := CompletedWagnerChart.ofWagner X
  have ha : A.opposite hab = c := (L.opposite_eq_iff hab hac).mpr hch
  have ha' : A.opposite hac = b :=
    (L.opposite_eq_iff hac hab).mpr ((L.chord_symm hac hab).trans hch)
  have hb : B.opposite hab.symm = c :=
    (wagner_pair_opposite_eq L M hab bad (deletion _ hab)).symm.trans ha
  have hc : C.opposite hac.symm = b :=
    (wagner_pair_opposite_eq L N hac bad (deletion _ hac)).symm.trans ha'
  exact A.no_critical_diagonal_quad B C D hab hac hbc hax hbx hxne ha hb hc
    rfl rfl rfl (pure_chart_degree L _) (pure_chart_degree M _) (pure_chart_degree X _)
    (pure_chart_degree X _) bad deletion

theorem wagner_bad_indices {V : Type} [Fintype V] {G : SimpleGraph V} {a : V}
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


section WagnerClassCount64Source

/- Two of a full Wagner vertex's non-Wagner neighbors must remain in the
 full vertex class when at most two core neighbors lie outside it. -/
open Finset SimpleGraph
open scoped Classical
namespace DegreeEight

theorem wagner_two_class_neighbors {n : ℕ} (C : SimpleGraph (Fin n))
    (hbad : ¬OMA.TriangleEdgeColorable C)
    (hdel : ∀e∈C.edgeSet,OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (A E : Finset (Fin n)) (v : Fin n) (hW : WagnerChart C v)
    (hr : ((C.neighborFinset v).filter (·∉A)).card≤2)
    (hclass : ∀u,C.Adj v u → u∈A → ¬Nonempty (WagnerChart C u) → u∈E) :
    2≤(E.filter (C.Adj v)).card := by
  classical
  have hw := wagner_four_nonwagner_neighbors C hbad hdel hW
  have hsub : ((C.neighborFinset v).filter fun u => ¬Nonempty (WagnerChart C u)) ⊆
      E.filter (C.Adj v) ∪ (C.neighborFinset v).filter (·∉A) := by
    intro u hu
    have hvu := (C.mem_neighborFinset v u).mp (mem_filter.mp hu).1
    by_cases hua : u∈A
    · exact mem_union_left _ (mem_filter.mpr ⟨hclass u hvu hua (mem_filter.mp hu).2,hvu⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hu).1,hua⟩)
  have hs := (card_le_card hsub).trans (card_union_le _ _)
  omega

end DegreeEight

end WagnerClassCount64Source


section RankEqualitySource

/- The equality case of the existing restricted triangle-rank inequality. -/
open Finset SimpleGraph
open scoped Classical
namespace Clique151Rank

theorem weighted_rank_equality {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (deg : ∀ a ∈ A, C.degree a = 8)
    (localBound : ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t)
      ≤ 24+3*((C.neighborFinset a).filter (· ∉ A)).card) :
    ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t)
      = 24+3*((C.neighborFinset a).filter (· ∉ A)).card := by
  classical
  intro a ha
  by_contra hne
  have strict := lt_of_le_of_ne (localBound a ha) hne
  have L := Finset.sum_lt_sum localBound ⟨a, ha, strict⟩
  have ec := selected_edge_identity C A
  rw [sum_congr rfl deg] at ec
  rw [sum_add_distrib,global_weight_sum C A,←Finset.mul_sum,crossing_sum_identity C A] at L
  simp only [sum_const,Nat.nsmul_eq_mul] at L ec
  have rank := OMA.ramsey_core_incident_triangle_count C hram hdel A
  omega

theorem twelve_triangles_of_closed_eight_core {n : ℕ}
    (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (deg : ∀ a ∈ A, C.degree a = 8)
    (closed : ∀ a ∈ A, ∀ b, C.Adj a b → b ∈ A)
    (triBound : ∀ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card ≤ 12) :
    ∀ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card = 12 := by
  classical
  have out (a : Fin n) (ha : a ∈ A) : (C.neighborFinset a).filter (· ∉ A) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro b hb hn
    exact hn (closed a ha b ((C.mem_neighborFinset a b).mp hb))
  have wt (a : Fin n) (ha : a ∈ A) :
      (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) =
        2 * ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card := by
    have hw (t : Finset (Fin n)) (ht : t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t)) :
        triangleWeight A t = 2 := by
      obtain ⟨htC, hat⟩ := mem_filter.mp ht
      have cl := (C.mem_cliqueFinset_iff.mp htC).1
      have hemp : t.filter (· ∉ A) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro b hb hn
        by_cases hab : a = b
        · exact hn (hab ▸ ha)
        · exact hn (closed a ha b (cl hat hb hab))
      simp [triangleWeight, hemp]
    rw [sum_congr rfl hw]
    simp [Nat.mul_comm]
  have bound (a : Fin n) (ha : a ∈ A) :
      (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) ≤
        24 + 3 * ((C.neighborFinset a).filter (· ∉ A)).card := by
    rw [wt a ha, out a ha, card_empty]
    have := triBound a ha
    omega
  intro a ha
  have heq := weighted_rank_equality C A hram hdel deg bound a ha
  rw [wt a ha, out a ha, card_empty] at heq
  omega

end Clique151Rank

end RankEqualitySource


section FullClosing64Source

/- Close the full-degree branch at order64 by the exact link classification
 and the restricted triangle-rank inequality. -/
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood.Case53Support
open DegreeEight Clique151Rank

set_option maxHeartbeats 1500000 in
theorem full64_impossible {n : ℕ} (hn : 64 ≤ n)
    (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ u, G.degree u ≤ 12)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (hbad : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (v : Fin n) (hv : G.degree v=12) (hvpos : 0<C.degree v) : False := by
  classical
  let A := univ.filter (fun a : Fin n => 0<C.degree a ∧ G.degree a=12)
  let R (a : Fin n) := (C.neighborFinset a).filter (·∉A)
  let T (a : Fin n) := (C.cliqueFinset 3).filter (fun t => a∈t)
  let wt (a : Fin n) := ∑t∈T a,triangleWeight A t
  have hC : C.CliqueFree 4 := hG.anti hCG
  have hvA : v∈A := mem_filter.mpr ⟨mem_univ _,hvpos,hv⟩
  have hApos (a : Fin n) (ha : a∈A) : 0<C.degree a := (mem_filter.mp ha).2.1
  have hAfull (a : Fin n) (ha : a∈A) : G.degree a=12 := (mem_filter.mp ha).2.2
  have hc (a : Fin n) (ha : a∈A) : C.degree a=8 :=
    full_core_degree_eight64 hn G C hG hCG hno hdeg hcore hbad hdel a (hAfull a ha) (hApos a ha)
  have hR (a : Fin n) : R a=(C.neighborFinset a).filter (fun u => G.degree u<12) := by
    ext u
    simp only [R,mem_filter,A,mem_univ,true_and]
    constructor
    · rintro ⟨hu,hnA⟩
      have hp := (C.degree_pos_iff_exists_adj u).mpr ⟨a,((C.mem_neighborFinset a u).mp hu).symm⟩
      exact ⟨hu,Nat.lt_of_le_of_ne (hdeg u) (fun hh => hnA ⟨hp,hh⟩)⟩
    · rintro ⟨hu,hlt⟩
      exact ⟨hu,fun hh => (Nat.ne_of_lt hlt) hh.2⟩
  have hcase (a : Fin n) (ha : a∈A) :=
    full_class_cases64 hn G C hG hCG hno hdeg hcore hbad hdel a (hAfull a ha) (hApos a ha)
  have hQ (a : Fin n) (ha : a∈A)
      (he : (C.induce (C.neighborSet a)).edgeFinset.card=10)
      (hr : ((C.neighborFinset a).filter (fun u => G.degree u<12)).card=2)
      (hf : ∀u:C.neighborSet a,u.val∈(C.neighborFinset a).filter (fun u => G.degree u<12) ↔
        (C.induce (C.neighborSet a)).degree u=4) : wt a+2≤24+3*(R a).card := by
    have heT := (link_edges_eq_incident_triangles C a).symm.trans he
    have hrA : (R a).card=2 := by rw [hR]; exact hr
    apply q4_ten_weight_add_two_le C hC hbad hdel A a ha (hc a ha) heT hrA
    intro u hu
    let u' : C.neighborSet a := ⟨u,(C.mem_neighborFinset a u).mp (mem_filter.mp hu).1⟩
    have hh : u'.val∈(C.neighborFinset a).filter (fun u => G.degree u<12) := by
      change u∈_
      rw [←hR]
      exact hu
    exact (link_degree_eq_filter C a u').symm.trans ((hf u').mp hh)
  have hE (a : Fin n) (ha : a∈A)
      (he : (C.induce (C.neighborSet a)).edgeFinset.card=11)
      (hsub : ∀u:C.neighborSet a,(C.induce (C.neighborSet a)).degree u≤3) :
      wt a+2≤24+3*(R a).card := by
    obtain ⟨i,⟨f⟩⟩ := SubcubicEight.classify_eight
      ((C.card_neighborSet_eq_degree a).trans (hc a ha)) _ (link_triangle_free hC a)
      (core_link_not_near C hbad hdel a (hApos a ha))
      (fun u => ⟨core_link_min_two C hbad hdel a u,hsub u⟩) (Or.inr he)
    have hi : i=2 := by
      have hh := f.card_edgeFinset_eq
      rw [he,SubcubicEight.profile_edge_count] at hh
      split_ifs at hh with hi
      · exact hi
      · omega
    subst i
    have hout := (full_eleven_outsiders64 hn G C hG hCG hno hdeg hcore hbad hdel
      (hAfull a ha) f.symm).2.2
    apply subcubic_eleven_independent_weight C A a ha
      ((link_edges_eq_incident_triangles C a).symm.trans he)
    · intro u hu
      let u' : C.neighborSet a := ⟨u,(C.mem_neighborFinset a u).mp (mem_filter.mp hu).1⟩
      exact (link_degree_eq_filter C a u').symm.le.trans (hsub u')
    · change ∀u∈R a,∀w∈R a,¬C.Adj u w
      rw [hR]
      exact hout
  have hW (a : Fin n) (ha : a∈A) (chart : WagnerChart C a)
      (he : (C.induce (C.neighborSet a)).edgeFinset.card=12)
      (hr : ((C.neighborFinset a).filter (fun u => G.degree u<12)).card≤2) :
      (R a).card≤1 ∧ wt a=24+3*(R a).card := by
    have hn2 : ((C.neighborFinset a).filter (fun u => G.degree u<12)).card≠2 :=
      fun hh => full_wagner_two_outside_impossible64 hn G C hG hCG hno hdeg hcore hbad hdel
        a (hAfull a ha) chart he hh
    have hr1 : (R a).card≤1 := by rw [hR]; omega
    have hind (u) (hu : u∈R a) (w) (hw : w∈R a) : ¬C.Adj u w := by
      have heq := card_le_one_iff.mp hr1 hu hw
      rw [heq]
      exact C.irrefl
    have hm := outside_pairs_zero_of_independent C A a ha hind
    have hcubic (u) (hu : u∈C.neighborFinset a) :
        ((C.neighborFinset a).filter (C.Adj u)).card=3 := by
      exact (link_degree_eq_filter C a ⟨u,(C.mem_neighborFinset a u).mp hu⟩).symm.trans
        (chart.link_cubic _)
    have hw := cubic_twelve_weight_identity C A a ha hcubic
      ((link_edges_eq_incident_triangles C a).symm.trans he)
    dsimp only at hw
    rw [hm] at hw
    exact ⟨hr1,by simpa only [Nat.mul_zero,Nat.add_zero] using hw⟩
  have hbound (a : Fin n) (ha : a∈A) : wt a≤24+3*(R a).card := by
    rcases hcase a ha with ⟨he,hr,hf⟩|⟨he,hsub⟩|⟨⟨chart⟩,he,hr⟩
    · have hh := hQ a ha he hr hf
      omega
    · have hh := hE a ha he hsub
      omega
    · exact (hW a ha chart he hr).2.le
  have heq := weighted_rank_equality C A hbad hdel hc hbound
  have allW (a : Fin n) (ha : a∈A) : Nonempty (WagnerChart C a) := by
    have hh : wt a=24+3*(R a).card := heq a ha
    rcases hcase a ha with ⟨he,hr,hf⟩|⟨he,hsub⟩|⟨⟨chart⟩,he,hr⟩
    · have hs := hQ a ha he hr hf
      omega
    · have hs := hE a ha he hsub
      omega
    · exact ⟨chart⟩
  obtain ⟨chart⟩ := allW v hvA
  have he := chart.link_edges_twelve
  have hp := (full_profile64 hn G C hG hCG hno hdeg hcore
    (FullNeighborhood.double_common C hbad hdel) v hv hvpos).2
  rw [hc v hvA,chart.incident_triangles_twelve] at hp
  have hr : ((C.neighborFinset v).filter (fun u => G.degree u<12)).card≤2 := by omega
  have hr1 := (hW v hvA chart he hr).1
  have htwo := wagner_two_class_neighbors C hbad hdel A ∅ v chart (by omega : (R v).card≤2)
    (fun u _ hu hn => (hn (allW u hu)).elim)
  simpa using htwo

end FullNeighborhood.Case53Support

end FullClosing64Source


theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1.H3 := by
  exact FullNeighborhood.Case53Support.full64_impossible (n := 64) (by decide)
