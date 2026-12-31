module

public import OAI.NumberTheory.Langlands.EN.RefSpec
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.Langlands.EN.EShift
import Mathlib.Tactic.LinearCombination

/-!
# From places to lists

Convexity and inequalities with reference lists, by selecting a test
per place. Also basic relations for list operations.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

variable {V X : Type} [MetricSpace X] [Zero X]
  {Y : RefSite V → Type} [∀ p, MetricSpace (Y p)] [∀ p, Zero (Y p)]
  {wt : V → ℝ} {height : X → EReal} {R : ∀ p, SunMap X (Y p)} {S : RefSpec V}

lemma augCost_ne_top (z : ∀ i, Y (S.site i)) (x : X) :
    augCost height R S z x ≠ ⊤ ↔ height x ≠ ⊤ :=
  sub_coe_ne_top

lemma augCost_le_iff (z : ∀ i, Y (S.site i)) (x : X) (a : ℝ) :
    augCost height R S z x ≤ ↑a ↔ height x ≤ ↑(a + lossSum R S z x) :=
  sub_coe_le_coe

lemma CostConvex.aug
    (h : CostConvex wt height (fun v => R (.loc v)))
    (hg : ∀ z, GeoConcaveOn Set.univ (fun x => (R .gen).J x z))
    (hs : S.Valid wt) (z : ∀ i, Y (S.site i)) :
    EGeoConvex (augCost height R S z) := by
  intro x a hx y b hy t ht ht'
  rw [augCost_le_iff] at hx hy ⊢
  let m := interp x y t
  let f (p) (r : Y p) := (1-t)*(R p).J x r + t*(R p).J y r - (R p).J m r
  let : ∀ p, Nonempty (Y p) := fun _ => ⟨0⟩
  obtain ⟨s,r,hf⟩ := hs.sum_le z f fun r =>
    sub_nonpos.mpr ((hg r).2 (Set.mem_univ x) (Set.mem_univ y) ht ht')
  let L (x) := ∑ v ∈ s, wt v * (R (.loc v)).J x (r v)
  have he : (1-t)*lossSum R S z x + t*lossSum R S z y - lossSum R S z m ≤
      (1-t)*L x + t*L y - L m := by
    unfold L lossSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    dsimp only [f] at hf
    refine le_of_eq_of_le (Finset.sum_congr rfl ?_) (hf.trans_eq (Finset.sum_congr rfl ?_))
    all_goals intros; ring
  have C : EGeoConvex (fun x => height x - ↑(L x)) := h s r
  have hx' : height x - ↑(L x) ≤ ↑(a + lossSum R S z x - L x) := by
    rwa [sub_coe_le_coe, sub_add_cancel]
  have hy' : height y - ↑(L y) ≤ ↑(b + lossSum R S z y - L y) := by
    rwa [sub_coe_le_coe, sub_add_cancel]
  refine (sub_coe_le_coe.mp (C hx' hy' ht ht')).trans (EReal.coe_le_coe_iff.mpr ?_)
  dsimp only [m] at he
  linear_combination he

lemma GoodHeight.convex_augCost (h : GoodHeight wt height R) (hs : S.Valid wt)
    (z : ∀ i, Y (S.site i)) : EGeoConvex (augCost height R S z) :=
  h.convex.aug h.concaveGen hs z

/-- A comparison (e.g., `x` is the projection of `y`): transfer a bound
from base costs to lists, for references in prescribed subsets. -/
lemma augCost_le_augCost (hs : S.Valid wt)
    (xs : ∀ i, Y (S.site i)) (x y : X) (P : ∀ p, Y p → Prop)
    (hp : ∀ v, ∃ z, P (.loc v) z) (hz : ∀ i, P _ (xs i))
    (hgen : ∀ z, P .gen z → (R .gen).J y z ≤ (R .gen).J x z)
    (hbase : ∀ s z, (∀ v, P (.loc v) (z v)) →
      baseCost wt height (fun v => R (.loc v)) s z x ≤
      baseCost wt height (fun v => R (.loc v)) s z y) :
    augCost height R S xs x ≤ augCost height R S xs y := by
  let : ∀ v, Nonempty (Subtype (P (.loc v))) := fun v => by
    obtain ⟨z,h⟩ := hp v; exact ⟨⟨z,h⟩⟩
  let f (p) (z : Subtype (P p)) := (R p).J y z - (R p).J x z
  obtain ⟨s,z,hf⟩ := hs.sum_le (fun i => ⟨xs i, hz i⟩) f fun z =>
    sub_nonpos.mpr (hgen _ z.prop)
  have hb := sub_coe_le_sub_coe.mp (hbase s (fun v => (z v).val) fun v => (z v).prop)
  refine sub_coe_le_sub_coe.mpr (hb.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)))
  unfold lossSum
  simp only [f, mul_sub, Finset.sum_sub_distrib] at hf
  linear_combination hf

variable (wt height R)

lemma augCost_base (s : Finset V) (z : ∀ v, Y (.loc v)) :
    augCost height R (.base wt s) (fun i => z i.val) =
      baseCost wt height (fun v => R (.loc v)) s z := by
  funext x
  have : lossSum R (.base wt s) (fun i => z i.val) x =
      ∑ v ∈ s, wt v * (R (.loc v)).J x (z v) := by
    simpa only [Finset.attach_eq_univ] using!
      Finset.sum_attach s (fun v => wt v * (R (.loc v)).J x (z v))
  erw [augCost, this, baseCost]

lemma lossSum_oneGen (y : Y .gen) (x : X) :
    lossSum R (.oneGen V) (fun _ => y) x = (R .gen).J x y := by
  change ∑ _i : Unit, (1:ℝ) * (R .gen).J x y = _
  simp

lemma augCost_oneGen (y : Y .gen) :
    augCost height R (.oneGen V) (fun _ => y) = fun x => height x - ↑((R .gen).J x y) := by
  funext x; erw [augCost, lossSum_oneGen]

/-- Concatenate references. -/
@[expose] def appendRefs {Y : RefSite V → Type*} (S T : RefSpec V)
    (u : ∀ i, Y (S.site i)) (v : ∀ i, Y (T.site i)) :
    ∀ i, Y ((S.append T).site i)
  | Sum.inl i => u i
  | Sum.inr i => v i

lemma lossSum_append (S T : RefSpec V) (u : ∀ i, Y (S.site i)) (v : ∀ i, Y (T.site i))
    (x : X) :
    lossSum R (S.append T) (appendRefs S T u v) x = lossSum R S u x + lossSum R T v x := by
  unfold lossSum
  rw [RefSpec.sum_append]
  rfl

lemma augCost_append (S T : RefSpec V) (u : ∀ i, Y (S.site i)) (v : ∀ i, Y (T.site i)) :
    augCost height R (S.append T) (appendRefs S T u v) =
      fun x => augCost height R S u x - ↑(lossSum R T v x) := by
  funext x
  rw [augCost, augCost, lossSum_append, sub_coe_sub]

end OAI.NumberTheory.Langlands.EN
