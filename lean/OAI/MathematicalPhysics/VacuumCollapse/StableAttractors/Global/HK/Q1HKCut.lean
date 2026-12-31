module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKExtra
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Constraint formula under dilations and cutoffs
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped PD TensRing

section dilate
variable (Λ s : ℝ) (v : CData (X 3)) (x : X 3)

@[expose] def dilate : CData (X 3) :=
  (fun y => v.1 (s • y), fun y => s • v.2 (s • y))

theorem jet_dilate : jet (dilate s v) x = s • jet v (s • x) :=
  Prod.ext (funext fun i => congrFun (pd_comp_smul i v.1 s) x) rfl

theorem L_dilate : L (dilate s v) x = s^2 • L v (s • x) := by
  have h (i : Fin 3) (f : X 3 → Mat 3) : pd i (fun y => s • f y) = s • pd i f :=
    pd_const_real_smul ..
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals simp only [L, dilate, pd_comp_smul, h,
    Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_smul, ← sq, Finset.smul_sum]

theorem N_dilate (H : Mat 3) (p : Polar) :
    N (s^2 * Λ) H (s • p) = s^2 • N Λ H p := by
  rw [N, N, smul_add, map_smul (Q H), smul_apply, map_smul,
    smul_smul, ← sq, add_right_inj, Prod.smul_mk, smul_zero, smul_eq_mul,
    ← mul_assoc (s^2), mul_left_comm (s^2) 2]

/-- Scaling covariance (including the cosmological term). -/
theorem phi_dilate : phi (s^2 * Λ) (dilate s v) x = s^2 • phi Λ v (s • x) := by
  rw [phi, phi, L_dilate, jet_dilate, N_dilate, smul_add]
  rfl

end dilate

@[expose] section

def cut (f : X 3 → ℝ) (v : CData (X 3)) : CData (X 3) :=
  (fun y => f y • v.1 y, fun y => f y • v.2 y)

def cutDrv (f : X 3 → ℝ) (x : X 3) : X 3 × Mat 3 :=
  (fun i => pd i f x, fun i j => pd i (pd j f) x)

def cutRaw (d : X 3 × Mat 3) (p : Mat 3 × Polar) : Y :=
  (∑ i, ∑ j, (d.2 i j * p.1 i j + d.1 i * p.2.1 j i j + d.1 j * p.2.1 i i j),
   fun i => ∑ j, d.1 j * p.2.2 i j)

end

/-- The symbol of the Leibniz remainder; `L_cut`. -/
def cutBracket : (X 3 × Mat 3) →L[ℝ] (Mat 3 × Polar) →L[ℝ] Y := /-impl-/ by
  refine IsBilinearMap.toContinuousBilinearMap (f := cutRaw) ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro x y z
    refine Prod.ext ?_ (funext fun i => ?_)
  all_goals
    simp only [cutRaw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply]
    tens_ring

theorem cutBracket_apply (d : X 3 × Mat 3) (p : Mat 3 × Polar) :
    cutBracket d p = cutRaw d p := /-impl-/ by rfl

variable {v : CData (X 3)} {x : X 3} {f : X 3 → ℝ}

/-- Commuting the principal part past a cutoff costs lower order terms:
the error sees only the 1-jet of H and value of K. -/
theorem L_cut (hf : CAt 2 f x) (h : CAt 2 v.1 x) (k : CAt 1 v.2 x) :
    L (cut f v) x = f x • L v x + cutBracket (cutDrv f x) (valJet v x) := /-impl-/ by
  rw [cutBracket_apply]
  simp only [L, cut, cutRaw, cutDrv, valJet, jet]
  pdiff
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, Pi.add_apply]
    tens_ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK
