module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Face
import Mathlib.Analysis.Real.Sqrt

/-!
# Unit tangents to two-color curve faces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.DFace

variable {ι : Bool → Type}

structure Direction (f : DFace ι) (b : Bool) (u : ι b → ℝ) : Prop where
  curve : f.Curve
  dim : (f b).dim = 1
  tangent : (f b).IsTangent (Matrix.of (fun _ : Fin 1 => u))
  unit [Fintype (ι b)] : u ⬝ᵥ u = 1

variable {f : DFace ι} {b : Bool} {u : ι b → ℝ}

namespace Direction

variable (h : f.Direction b u)
include h

theorem ne_zero : u ≠ 0 :=
  h.tangent.indep.ne_zero 0

theorem dim_other {c} (hne : c ≠ b) : (f c).dim = 0 := by
  have h1 : (f false).dim + (f true).dim = 1 := h.curve
  have h2 := h.dim
  cases b <;> cases c <;> first | contradiction | omega

theorem orth [Fintype (ι b)] (w : Wall (ι b)) (hw : w ∈ (f b).support) :
    u ⬝ᵥ w.col.vec ℝ = 0 :=
  congrFun (h.tangent.orth w hw) 0

end Direction

theorem direction_iff [inst : Fintype (ι b)] :
    f.Direction b u ↔
    f.Curve ∧ (f b).dim = 1 ∧ u ⬝ᵥ u = 1 ∧
      ∀ w : Wall (ι b), w ∈ (f b).support → u ⬝ᵥ w.col.vec ℝ = 0 := by
  refine ⟨fun h => ⟨h.curve, h.dim, h.unit, h.orth⟩, ?_⟩
  rintro ⟨hc, hd, hu, ho⟩
  have hn : u ≠ 0 := by
    rintro rfl
    simp at hu
  refine ⟨hc, hd, (Face.isTangent_iff ..).mpr ⟨linearIndependent_unique_iff.mpr hn,
    fun w hw => funext fun _ => ho w hw, by simp [hd]⟩, ?_⟩
  intro i
  obtain rfl : i = inst := Subsingleton.elim ..
  exact hu

theorem Curve.exists_direction_of_dim [Finite (ι b)] (hc : f.Curve) (hd : (f b).dim = 1) :
    ∃ u, f.Direction b u := by
  let := Fintype.ofFinite (ι b)
  obtain ⟨T, hT⟩ := (f b).exists_isTangent (κ := Fin 1) ℝ (by simp [hd])
  let v : ι b → ℝ := T 0
  have hp : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp (hT.indep.ne_zero 0)))
  refine ⟨(Real.sqrt (v ⬝ᵥ v))⁻¹ • v, direction_iff.mpr ⟨hc, hd, ?_, ?_⟩⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two,
      inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · intro w hw
    have : v ⬝ᵥ w.col.vec ℝ = 0 := congrFun (hT.orth w hw) 0
    rw [smul_dotProduct, this, smul_zero]

theorem Curve.exists_direction [∀ b, Finite (ι b)] (hc : f.Curve) :
    ∃ b u, f.Direction b u := by
  by_cases h : (f false).dim = 1
  · exact ⟨_, hc.exists_direction_of_dim h⟩
  · have : (f false).dim + (f true).dim = 1 := hc
    exact ⟨true, hc.exists_direction_of_dim (by omega)⟩

end OAI.NumberTheory.BSD.C05.DFace
