module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Room
import OAI.LieTheory.Langlands.Deriv
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.LieInstance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Path derivatives
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]

namespace Frame

open LieTheory.Langlands

variable (F : Frame G)

/-- Move a frame vector into the group including time. -/
def V (j : Fin F.n) : LieAlg (TimeGroup G) :=
  LieAlg.map (ContinuousMonoidHom.inr _ _) (F.v j)

theorem V_eq_zero (j : Fin F.n) : F.V j = 0 ↔ F.v j = 0 :=
  (map_eq_zero_iff _ (LieAlg.map_injective _ fun _ _ h => congrArg Prod.snd h))

theorem path_exp (j : Fin F.n) (s : ℝ) : F.path j s = LieAlg.exp (s • F.V j) := by
  rw [V, ← map_smul, LieAlg.exp_map]
  rfl

@[simp] theorem path_zero (j : Fin F.n) : F.path j 0 = 1 := by simp [path_exp]

theorem path_neg (j : Fin F.n) (s : ℝ) : F.path j (-s) = (F.path j s)⁻¹ := by simp [path_exp]

theorem path_add (j : Fin F.n) (s t : ℝ) : F.path j (s+t) = F.path j s * F.path j t := by
  simp only [path_exp, LieAlg.exp_add_smul]

omit [IsMatrixLie G] in
@[simp] theorem scale_path (j : Fin F.n) (s : ℝ) : scale (F.path j s) = 1 := Real.exp_zero

variable {f : TimeGroup G → ℝ}

theorem left_eq (hf : Smooth f) (j : Fin F.n) (z) :
    F.left j f z = leftD f z (F.V j) := by
  simp only [left, path_exp]
  exact ((hf.isCAt z).hasDerivAt (by simp) _).deriv

theorem left_has (hf : Smooth f) (j : Fin F.n) (z) :
    HasDerivAt (fun s => f (z * F.path j s)) (F.left j f z) 0 := by
  simp only [F.left_eq hf, path_exp]
  exact (hf.isCAt z).hasDerivAt (by simp) _

theorem left_con (hf : Smooth f) (j : Fin F.n) : Continuous (F.left j f) := by
  rw [funext (F.left_eq hf j)]
  exact (hf.smooth_leftDeriv _).continuous

theorem left_inv_has (hf : Smooth f) (j : Fin F.n) (z) :
    HasDerivAt (fun s => f (F.path j s * z)) (-F.left j (fun a => f a⁻¹) z⁻¹) 0 := by
  have h := F.left_has hf.comp_inv j z⁻¹
  rw [← neg_zero (G := ℝ)] at h
  simpa [Function.comp_def, path_neg] using HasDerivAt.comp 0 h (hasDerivAt_id' (0 : ℝ)).neg

theorem right_eq (hf : Smooth f) (j : Fin F.n) (z) :
    F.right j f z = -F.left j (fun a => f a⁻¹) z⁻¹ :=
  (F.left_inv_has hf j z).deriv

theorem right_has (hf : Smooth f) (j : Fin F.n) (z) :
    HasDerivAt (fun s => f (F.path j s * z)) (F.right j f z) 0 := by
  rw [F.right_eq hf]
  exact F.left_inv_has hf j z

theorem reverse_has (hf : Smooth f) (j : Fin F.n) (z) :
    HasDerivAt (fun s => f ((F.path j s)⁻¹ * z)) (-F.right j f z) 0 := by
  rw [F.right_eq hf, neg_neg]
  simpa using F.left_has hf.comp_inv j z⁻¹

theorem right_con (hf : Smooth f) (j : Fin F.n) : Continuous (F.right j f) := by
  rw [funext (F.right_eq hf j)]
  exact ((F.left_con hf.comp_inv j).comp continuous_inv).neg

omit [IsMatrixLie G] in
@[simp] theorem right_one (j : Fin F.n) : F.right j f 1 = F.left j f 1 := by
  simp [right, left]

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
