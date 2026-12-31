module

public import OAI.NumberTheory.Langlands.RankedDegree
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Sums and scales of supermodular degrees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped NNReal

variable {L : Type*} [Lattice L]

theorem Supermodular.add {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {f g : L → β}
    (hf : Supermodular f) (hg : Supermodular g) :
    Supermodular (fun x => f x + g x) := by
  intro x y
  rw [add_add_add_comm (f x), add_add_add_comm (f (x ⊔ y))]
  exact add_le_add (hf x y) (hg x y)

theorem Supermodular.real_mul {f : L → EReal} (hf : Supermodular f)
    {r : ℝ} (hr : 0 ≤ r) : Supermodular (fun x => ↑r * f x) := by
  intro x y
  have hr' := EReal.coe_nonneg.mpr hr
  simp only [← EReal.left_distrib_of_nonneg_of_ne_top hr' (EReal.coe_ne_top _)]
  exact mul_le_mul_of_nonneg_left (hf x y) hr'

namespace Degree

variable [BoundedOrder L] [Ranked L]

instance : Zero (Degree L) where
  zero := {
    toFun := fun _ => 0
    bot := rfl
    top_ne_bot := by simp
    bounded := ⟨0, fun _ => le_rfl⟩
    supermod := fun _ _ => le_rfl
    usc := by let := Ranked.metricSpace L; exact upperSemicontinuous_const
  }

instance : Add (Degree L) where
  add D E := {
    toFun := fun x => D x + E x
    bot := by simp
    top_ne_bot := EReal.add_ne_bot_iff.mpr ⟨D.top_ne_bot, E.top_ne_bot⟩
    bounded := by
      obtain ⟨a, ha⟩ := D.bounded
      obtain ⟨b, hb⟩ := E.bounded
      exact ⟨a + b, fun x => (EReal.coe_add _ _).symm ▸ add_le_add (ha x) (hb x)⟩
    supermod := D.supermod.add E.supermod
    usc := by
      let := Ranked.metricSpace L
      exact D.usc.add' E.usc fun x => EReal.continuousAt_add
        (.inl (D.ne_top x)) (.inr (E.ne_top x))
  }

variable (D E : Degree L) (x : L)

@[simp] theorem zero_apply : (0 : Degree L) x = 0 := rfl
@[simp] theorem add_apply : (D + E) x = D x + E x := rfl

instance : AddCommMonoid (Degree L) where
  nsmul := nsmulRec
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  add_comm _ _ := ext fun _ => add_comm _ _

instance : SMul ℝ≥0 (Degree L) where
  smul r D := {
    toFun := fun x => ↑(r : ℝ) * D x
    bot := by simp
    top_ne_bot := by rw [← coe_total, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    bounded := by
      obtain ⟨a, ha⟩ := D.bounded
      refine ⟨r * a, fun x => ?_⟩
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (ha x) (EReal.coe_nonneg.mpr r.2)
    supermod := D.supermod.real_mul r.2
    usc := by
      let := Ranked.metricSpace L
      have hc : Continuous (fun x : EReal => ↑(r : ℝ) * x) :=
        continuous_iff_continuousAt.mpr fun _ => EReal.Tendsto.const_mul
          Filter.tendsto_id (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
      exact hc.comp_upperSemicontinuous D.usc fun _ _ h =>
        mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr r.2)
  }

@[simp] theorem smul_apply (r : ℝ≥0) : (r • D) x = ↑(r : ℝ) * D x := rfl

@[simp] theorem total_zero : (0 : Degree L).total = 0 := rfl

@[simp] theorem total_add : (D + E).total = D.total + E.total := by
  apply EReal.coe_eq_coe_iff.mp
  simp only [EReal.coe_add, coe_total, add_apply]

@[simp] theorem total_smul (r : ℝ≥0) : (r • D).total = r * D.total := by
  apply EReal.coe_eq_coe_iff.mp
  simp only [EReal.coe_mul, coe_total, smul_apply]

instance : Module ℝ≥0 (Degree L) where
  one_smul D := by ext; simp
  mul_smul a b D := by
    ext
    simp only [smul_apply, NNReal.coe_mul, EReal.coe_mul, mul_assoc]
  smul_zero a := by ext; simp
  smul_add a D E := ext fun _ =>
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr a.2)
      (EReal.coe_ne_top _) _ _
  add_smul a b D := by
    ext
    simp only [add_apply, smul_apply, NNReal.coe_add, EReal.coe_add]
    exact EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr a.2) (EReal.coe_nonneg.mpr b.2)
  zero_smul D := by ext; simp

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Degree L) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (show Degree L →+ EReal from {
    toFun := fun F => F x
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }) _ _

theorem total_sum {ι : Type*} (s : Finset ι) (f : ι → Degree L) :
    (∑ i ∈ s, f i).total = ∑ i ∈ s, (f i).total :=
  map_sum (show Degree L →+ ℝ from {
    toFun := total
    map_zero' := rfl
    map_add' := total_add
  }) _ _

section Flat

variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]

/-- Degree of constant slope `a`. -/
def flat (a : ℝ) : Degree M where
  toFun x := ↑(a * rk x)
  bot := by simp
  top_ne_bot := EReal.coe_ne_bot _
  bounded := by
    refine ⟨|a| * rk (⊤ : M), fun x => EReal.coe_le_coe_iff.mpr ?_⟩
    exact mul_le_mul (le_abs_self a) (rk_mono le_top) (rk_nonneg x) (abs_nonneg a)
  supermod := fun x y => by
    rw [← EReal.coe_add, ← EReal.coe_add, ← mul_add, ← mul_add, rk_sup_add_rk_inf]
  usc := by
    let := Ranked.metricSpace M
    have h : Continuous (rk : M → ℝ) := by
      refine Metric.continuous_iff.mpr fun _ ε hε => ⟨ε, hε, fun {y} hy => ?_⟩
      rw [Real.dist_eq]
      exact (abs_rk_sub_le_rdist y _).trans_lt hy
    exact (continuous_coe_real_ereal.comp (continuous_const.mul h)).upperSemicontinuous

@[simp]
theorem flat_apply (a : ℝ) (x : M) : flat a x = ↑(a * rk x) := rfl

@[simp]
theorem total_flat (a : ℝ) : (flat a : Degree M).total = a * rk (⊤ : M) := rfl

theorem net_eq (D : Degree M) (t : ℝ) :
    D.net t = (D + flat (-t) : Degree M) := by
  funext
  simp only [net, add_apply, flat_apply, neg_mul, EReal.coe_neg, sub_eq_add_neg]

end Flat

end Degree
end OAI.NumberTheory.Langlands
