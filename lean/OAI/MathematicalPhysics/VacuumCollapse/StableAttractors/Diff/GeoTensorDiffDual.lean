module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondBeatDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# First variation via dual numbers

Use the differential ring of dual numbers, with derivatives acting
componentwise (`onDual`, from `Second.Beat.Dual`). The `dRic`, `dEin` etc.
formulas are exactly what comes out in the ε coefficient. So we can vary
an identity by applying the same identity to the dual metric pair.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

set_option autoImplicit false

open scoped TensRing

open scoped DualNumber

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]

/-- Dual-number input. -/
@[expose] def dual2 (g h : ι → ι → R) : ι → ι → R[ε] :=
  fun i j => ⟨g i j, h i j⟩

local notation "idu" gi:max h:max => dual2 gi (dInv gi h)

open TrivSqZeroExt

set_option backward.isDefEq.respectTransparency.types false in
theorem Pair.dual [DecidableEq ι] {g gi h : ι → ι → R} (hg : Pair g gi) (hh : Symm h) :
    Pair (dual2 g h) (idu gi h) := by
  refine ⟨fun i j => ext (hg.symm i j) (hh i j), fun i j => ext (hg.symm_inv i j) ?_, ?_⟩
  · simp only [dual2, snd_mk, dInv]
    tens_ring [hg.symm_inv, hh]
  intro i j
  apply ext
  · simp only [fst_sum, fst_mul, dual2, fst_mk, apply_ite fst, fst_one, fst_zero, hg.mul]
  · simp only [snd_sum, DualNumber.snd_mul, dual2, snd_mk, fst_mk,
      apply_ite snd, snd_one, snd_zero, ite_self, dInv]
    tens_ring [hg.mul]

variable (D : Diff ι R) (g gi h : ι → ι → R)

omit [Fintype ι] in
private theorem rat_dual (r : ℚ) :
    algebraMap ℚ R[ε] r = ⟨algebraMap ℚ R r, 0⟩ := rfl

local macro "dual_proj" : tactic => `(tactic|
  (apply TrivSqZeroExt.ext <;>
    simp only [dual2, rat_dual, fst_sum, snd_sum, onDual_fst, onDual_snd,
      fst_add, snd_add, fst_sub, snd_sub, fst_mul, DualNumber.snd_mul, fst_mk, snd_mk]))

set_option backward.isDefEq.respectTransparency.types false in
private theorem curvature_dual (Γ H : ι → ι → ι → R) (a b i j : ι) :
    D.onDual.curvature (fun k l m => ⟨Γ k l m, H k l m⟩) a b i j =
      ⟨D.curvature Γ a b i j, D.dCurvature Γ H a b i j⟩ := by
  unfold curvature dCurvature
  dual_proj
  tens_ring

set_option backward.isDefEq.respectTransparency.types false in
theorem christ_dual (k i j : ι) :
    D.onDual.christ (dual2 g h) (idu gi h) k i j =
      ⟨D.christ g gi k i j, D.dChrist g gi h k i j⟩ := by
  unfold dChrist christ
  dual_proj
  tens_ring

set_option backward.isDefEq.respectTransparency.types false in
theorem ric_dual :
    D.onDual.ric (dual2 g h) (idu gi h) = dual2 (D.ric g gi) (D.dRic g gi h) := by
  funext i j
  unfold ric dRic
  rw [funext fun k => funext fun i => funext fun j => D.christ_dual g gi h k i j]
  simp only [curvature_dual]
  dual_proj

set_option backward.isDefEq.respectTransparency.types false in
theorem scal_dual :
    D.onDual.scal (dual2 g h) (idu gi h) = ⟨D.scal g gi, D.dScal g gi h⟩ := by
  unfold scal dScal trace
  rw [ric_dual]
  dual_proj
  tens_ring

set_option backward.isDefEq.respectTransparency.types false in
theorem ein_dual :
    D.onDual.ein (dual2 g h) (idu gi h) = dual2 (D.ein g gi) (D.dEin g gi h) := by
  funext i j
  unfold ein dEin
  rw [ric_dual, scal_dual]
  dual_proj
  tens_ring

set_option backward.isDefEq.respectTransparency.types false in
theorem div2_dual (T S : ι → ι → R) (i : ι) :
    D.onDual.div2 (dual2 g h) (idu gi h) (dual2 T S) i =
      ⟨D.div2 g gi T i, D.div2 g gi S i + D.dDiv2 g gi h T i⟩ := by
  unfold div2 dDiv2 nabla2
  simp only [christ_dual]
  dual_proj
  tens_ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff
