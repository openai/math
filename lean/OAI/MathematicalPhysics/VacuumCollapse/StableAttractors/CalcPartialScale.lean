module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Scaling and partial derivatives

The scaling identities need no regularity, thanks to mathlib lemmas for
`fderiv` even on the nondifferentiability locus.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pd_const_real_smul (i : ι) (c : ℝ) (f : E → F) :
    pd i (c • f) = c • pd i f := /-impl-/ by
  funext x
  rw [pd, fderiv_const_smul_field]; rfl

theorem pds_const_real_smul (w : List ι) (c : ℝ) (f : E → F) :
    pds w (c • f) = c • pds w f := /-impl-/ by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change pd i (pds w _) = _
    rw [ih, pd_const_real_smul]; rfl

theorem pd_comp_smul (i : ι) (f : E → F) (c : ℝ) :
    pd i (fun x => f (c • x)) = fun x => c • pd i f (c • x) := /-impl-/ by
  funext x
  rw [pd, fderiv_comp_smul]; rfl

theorem pds_comp_smul (w : List ι) (f : E → F) (c : ℝ) :
    pds w (fun x => f (c • x)) = fun x => c ^ w.length • pds w f (c • x) := /-impl-/ by
  induction w with
  | nil =>
    simp only [List.length_nil, pow_zero, one_smul]
    rfl
  | cons i w ih =>
    change pd i (pds w _) = _
    rw [ih]
    change pd i (c ^ w.length • fun x => pds w f (c • x)) = _
    rw [pd_const_real_smul, pd_comp_smul]
    funext x
    rw [Pi.smul_apply, smul_smul, List.length_cons, pow_succ]
    rfl

theorem pds_comp_affine (w : List ι) (f : E → F) (c : ℝ) (a : E) :
    pds w (fun x => f (c • x + a)) =
      fun x => c ^ w.length • pds w f (c • x + a) := /-impl-/ by
  simpa only [pds_comp_add_right] using pds_comp_smul w (fun y => f (y + a)) c

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
