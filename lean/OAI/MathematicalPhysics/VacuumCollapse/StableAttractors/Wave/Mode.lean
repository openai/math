module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Gen -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Generator as a bilinear map

Here we view para acceleration, or para minus true acceleration, as depending
bilinearly on fields. First input is a spatial coefficient slice, kept in
physical space; second input is the wave state. Estimates in the form of
existence of bounded bilinear realizations; convenient e.g. for differentiating
families of solutions.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Mode

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Torus

variable (ι : Type) [Fintype ι]

/-- Bilinear bound for an acceleration-like operator. -/
abbrev Liftable (r s t : ℝ) (f : (X 3 → Coeff ι) → State ι → ι → D 3) (C : ℝ) :=
  ∃ A : Fld 3 r (Coeff ι) →L[ℝ] (Y ι).Space s →L[ℝ] ((tor 3).pi ι).Space t,
    ‖A‖ ≤ C ∧ ∀ a x, (A a x).val = f a.val x.val

-- begin internal

open Gen

variable {ι} in
private theorem liftable {r s t C : ℝ} {f : (X 3 → Coeff ι) → State ι → ι → D 3}
    (hc : 0 ≤ C)
    (hop : ∀ {a M}, Bd r a M → (Y ι).Op s ((tor 3).pi ι) t (f a) (C*M))
    (hadd : ∀ {a b x}, Has r a → Has r b → (Y ι).Has s x → f (a+b) x = f a x + f b x)
    (hsmul : ∀ (z : ℝ) a x, f (z • a) x = (z : ℂ) • f a x) :
    Liftable ι r s t f C := by
  let A : Fld 3 r (Coeff ι) →ₗ[ℝ] (Y ι).Space s →L[ℝ] ((tor 3).pi ι).Space t := {
    toFun a := (hop a.has.bd).clm.restrictScalars ℝ
    map_add' a b := ContinuousLinearMap.ext fun x =>
      HScale.Space.ext (hadd a.has b.has x.property)
    map_smul' z a := ContinuousLinearMap.ext fun x => HScale.Space.ext (hsmul z a.val _)
  }
  have h (a) : ‖A a‖ ≤ C * ‖a‖ := (hop a.has.bd).norm_clm_le
  exact ⟨A.mkContinuous C h, (A.mkContinuous C h).opNorm_le_bound hc h, fun _ _ => rfl⟩

-- end internal

theorem clm_para (s : ℝ) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ c b,
      Liftable ι 5 s (s-2) (Mode.para c b).acc (C * (Mode.para c b).cost n ^ n) := /-impl-/ by
  obtain ⟨n, C, hC, H⟩ := op_acc ι s 5 (by norm_num)
  refine ⟨n, C, hC, fun c b => ?_⟩
  have := zero_le_one.trans (cost_one (Mode.para c b) n)
  exact liftable (by positivity) (fun ha => H _ (by simp) ha)
    (fun ha hd hx => add_acc ha hd hx (by simp)) (fun _ _ _ => smul_acc ..)

theorem clm_rem (r s t : ℝ) (hr : 1.5 < r) (ht : t ≤ r)
    (hs : t - (s-2) < 0.8 * (r-1.5)) (h : 0 ≤ r + (s-2)) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (c : ConeCover 3) (b : ℕ),
      Liftable ι r s t (fun a x => (Mode.para c b).acc a x - Mode.raw.acc a x)
        (C * c.cost n ^ n) := /-impl-/ by
  obtain ⟨n, C, hC, H⟩ := bd_acc_rem ι s t r hr ht hs h
  refine ⟨n, C, hC, fun c b => ?_⟩
  have := zero_le_one.trans (c.one_le_cost n)
  refine liftable (by positivity) ?_ ?_ ?_
  · intro a M ha
    refine ((hom_acc ha.has (fun _ => h)).sub (hom_acc ha.has (fun _ => h))).op ?_
    intro x R hx
    simpa only [neg_sub] using (H c b ha hx).neg
  · intro a d x ha hd hx
    rw [add_acc ha hd hx (fun _ => h), add_acc ha hd hx (fun _ => h), add_sub_add_comm]
  · intro z a x; rw [smul_acc, smul_acc, smul_sub]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Mode
