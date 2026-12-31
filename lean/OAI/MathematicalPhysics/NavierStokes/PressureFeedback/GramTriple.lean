module

public import OAI.LinearAlgebra.CrossProduct.Adjugate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Basic
public import OAI.Analysis.AsymptoticField.Vector

/-!
# Three-column geometry

Kinematics at a material frame with two legs `x`, `y` and an
axis `d`. Physical-space Gram coordinates use the plane perpendicular
to that axis (projections `X`, `Y`). Both orientations allowed.
Paper III §§RD.l and RK.
-/

open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField PlaneKinematics Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

/-- Triple (`x`, `y`; `d`) of columns. -/
abbrev GramTriple := (AsymptoticVector3 × AsymptoticVector3) × AsymptoticVector3

namespace GramTriple

def x (R : GramTriple) := R.1.1
def y (R : GramTriple) := R.1.2
def d (R : GramTriple) := R.2

variable (R : GramTriple)

def mat : AsymptoticMatrix3 := (of ![R.x, R.y, R.d])ᵀ

/-- Orientation, `±1` in valid frames. -/
def Ω := R.x ⬝ᵥ (R.y ⨯₃ R.d)

/-- Absolute volume one. -/
def Valid : Prop := R.Ω ^ 2 = 1

/-- Reciprocal basis (for valid triples). -/
def kx := R.Ω • (R.y ⨯₃ R.d)
def ky := R.Ω • (R.d ⨯₃ R.x)
def kd := R.Ω • (R.x ⨯₃ R.y)

def push (F : AsymptoticMatrix3) : GramTriple := ((F *ᵥ R.x, F *ᵥ R.y), F *ᵥ R.d)

def leg (u : 𝓡 × 𝓡) := u.1 • R.x + u.2 • R.y

/-- Change the pair of legs by the given flag, leaving the axis alone. -/
def rotate (f : Flag) : GramTriple := ((R.leg f.x, R.leg f.y), R.d)

def D := clen R.d

/-- axial coefficient -/
def axial (v : AsymptoticVector3) := (R.d ⬝ᵥ v) / (R.d ⬝ᵥ R.d)

def proj (v : AsymptoticVector3) := v - R.axial v • R.d

def X := R.proj R.x
def Y := R.proj R.y

/-- Projected frame. -/
def plane : GramTriple := ((R.X, R.Y), R.d)

def q := clen R.X

def xx := R.X ⬝ᵥ R.X
def xy := R.X ⬝ᵥ R.Y
def yy := R.Y ⬝ᵥ R.Y

def shape := Shape.pack R.xx R.xy R.D

/-! Shape tangent on a relative frame variation (`δv = M *ᵥ v`). -/

def dD (M : AsymptoticMatrix3) := ((M *ᵥ R.d) ⬝ᵥ R.d) / R.D
def dxx (M : AsymptoticMatrix3) := 2 * ((M *ᵥ R.X) ⬝ᵥ R.X)
def dxy (M : AsymptoticMatrix3) := ((M *ᵥ R.X) ⬝ᵥ R.Y) + ((M *ᵥ R.Y) ⬝ᵥ R.X)
def dyy (M : AsymptoticMatrix3) := 2 * ((M *ᵥ R.Y) ⬝ᵥ R.Y)

def dshape (M : AsymptoticMatrix3) :=
  Shape.dpack R.xx R.xy (R.dxx M) (R.dxy M) (R.dD M)

end GramTriple

/-! ## Frame algebra -/

namespace GramTriple

lemma ext {R S : GramTriple} (hx : R.x = S.x) (hy : R.y = S.y) (hd : R.d = S.d) : R = S :=
  Prod.ext (Prod.ext hx hy) hd

export LinearAlgebra.CrossProduct (outer_mulVec)

variable (R : GramTriple)

theorem det_mat : R.mat.det = R.Ω := by
  rw [mat, det_transpose, Ω, triple_product_eq_det]
  rfl

theorem Ω_y : R.y ⬝ᵥ R.d ⨯₃ R.x = R.Ω :=
  (triple_product_permutation ..).symm

theorem Ω_d : R.d ⬝ᵥ R.x ⨯₃ R.y = R.Ω :=
  triple_product_permutation ..

theorem push_x (F) : (R.push F).x = F *ᵥ R.x := rfl
theorem push_y (F) : (R.push F).y = F *ᵥ R.y := rfl
theorem push_d (F) : (R.push F).d = F *ᵥ R.d := rfl

theorem push_push (F G) : (R.push F).push G = R.push (G * F) := by
  apply ext <;> simp only [push_x, push_y, push_d, mulVec_mulVec]

theorem push_mat (F) : (R.push F).mat = F * R.mat := by
  ext _ j
  fin_cases j <;> rfl

theorem push_Ω (F) : (R.push F).Ω = F.det * R.Ω := by
  rw [← det_mat, push_mat, det_mul, det_mat]

theorem rotate_x (f) : (R.rotate f).x = R.leg f.x := rfl
theorem rotate_y (f) : (R.rotate f).y = R.leg f.y := rfl
@[simp] theorem rotate_d (f) : (R.rotate f).d = R.d := rfl

theorem rotate_push (f F) : (R.rotate f).push F = (R.push F).rotate f := by
  apply ext <;> simp only [push_x, push_y, push_d, rotate_x, rotate_y, rotate_d, leg,
                            mulVec_add, mulVec_smul]

theorem rotate_Ω (f) : (R.rotate f).Ω = f.det * R.Ω := by
  have h : R.y ⬝ᵥ R.x ⨯₃ R.d = -(R.x ⬝ᵥ R.y ⨯₃ R.d) := by
    rw [triple_product_permutation, ← dotProduct_neg, cross_anticomm]
  rw [Ω, rotate_x, rotate_y, rotate_d, Ω, leg, leg]
  simp only [LinearMap.map_add₂, LinearMap.map_smul₂, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dot_self_cross, h, smul_eq_mul, Flag.det]
  ring

lemma leg_mul (f : Flag) (u) : R.leg (f.mul u) = (R.rotate f).leg u := by
  simp [leg, Flag.mul, add_smul, mul_smul, rotate_x, rotate_y, smul_add]
  abel

theorem rotate_compose (f g : Flag) :
    R.rotate (f.compose g) = (R.rotate f).rotate g :=
  ext (R.leg_mul ..) (R.leg_mul ..) (by simp only [rotate_d])

theorem rotate_unit : R.rotate Flag.unit = R :=
  ext (by simp [rotate_x, leg, Flag.x, Flag.unit])
    (by simp [rotate_y, leg, Flag.y, Flag.unit]) rfl

theorem rotate_inv {f : Flag} (hf : f.det = 1) : (R.rotate f).rotate f.inv = R := by
  rw [← rotate_compose, Flag.compose_inv hf, rotate_unit]

/-! ### Dual legs -/

private lemma perp (s : 𝓡) (u v : AsymptoticVector3) :
    let w := s • (u ⨯₃ v)
    w ⬝ᵥ u = 0 ∧ w ⬝ᵥ v = 0 := by
  constructor
  · rw [smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]
  · rw [smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]

theorem kx_y : R.kx ⬝ᵥ R.y = 0 := (perp ..).1
theorem kx_d : R.kx ⬝ᵥ R.d = 0 := (perp ..).2
theorem ky_d : R.ky ⬝ᵥ R.d = 0 := (perp ..).1
theorem ky_x : R.ky ⬝ᵥ R.x = 0 := (perp ..).2
theorem kd_x : R.kd ⬝ᵥ R.x = 0 := (perp ..).1
theorem kd_y : R.kd ⬝ᵥ R.y = 0 := (perp ..).2

namespace Valid

variable {R} (h : R.Valid)
include h

theorem Ω_mul : R.Ω * R.Ω = 1 := (sq _).symm.trans h

theorem Ω_ne : R.Ω ≠ 0 := left_ne_zero_of_mul_eq_one h.Ω_mul

theorem norm_Ω : ‖R.Ω‖ = 1 := by
  rcases sq_eq_one_iff.mp h with e | e <;> simp [e]

theorem push {F : AsymptoticMatrix3} (hF : F.det = 1) : (R.push F).Valid := by
  rw [Valid, push_Ω, hF, one_mul]; exact h

theorem rotate {f : Flag} (hf : f.det = 1) : (R.rotate f).Valid := by
  rw [Valid, rotate_Ω, hf, one_mul]; exact h

theorem kx_x : R.kx ⬝ᵥ R.x = 1 := by
  rw [dotProduct_comm, kx, dotProduct_smul, ← Ω, smul_eq_mul, h.Ω_mul]

theorem x_ne : R.x ≠ 0 := by
  intro z
  simpa [z] using h.kx_x

theorem ky_y : R.ky ⬝ᵥ R.y = 1 := by
  rw [dotProduct_comm, ky, dotProduct_smul, Ω_y, smul_eq_mul, h.Ω_mul]

theorem ky_ne : R.ky ≠ 0 := by
  intro z
  simpa [z] using h.ky_y

theorem kd_d : R.kd ⬝ᵥ R.d = 1 := by
  rw [dotProduct_comm, kd, dotProduct_smul, Ω_d, smul_eq_mul, h.Ω_mul]

theorem d_ne : R.d ≠ 0 := by
  intro z
  simpa [z] using h.kd_d

theorem expansion_dual (v : AsymptoticVector3) :
    (v ⬝ᵥ R.x) • R.kx + (v ⬝ᵥ R.y) • R.ky + (v ⬝ᵥ R.d) • R.kd = v := by
  rw [kx, ky, kd, smul_comm _ R.Ω, smul_comm (_ ⬝ᵥ R.y) R.Ω, smul_comm (_ ⬝ᵥ R.d) R.Ω,
    ← smul_add, ← smul_add, ← CrossMatrix.dual_frame, ← Ω, smul_smul, h.Ω_mul, one_smul]

theorem test {u v : AsymptoticVector3}
    (hx : u ⬝ᵥ R.x = v ⬝ᵥ R.x) (hy : u ⬝ᵥ R.y = v ⬝ᵥ R.y)
    (hd : u ⬝ᵥ R.d = v ⬝ᵥ R.d) : u = v := by
  rw [← h.expansion_dual u, hx, hy, hd, h.expansion_dual]

theorem expansion_mat :
    vecMulVec R.x R.kx + vecMulVec R.y R.ky + vecMulVec R.d R.kd = 1 := by
  rw [← transpose_inj, transpose_add, transpose_add, transpose_vecMulVec,
    transpose_vecMulVec, transpose_vecMulVec, transpose_one]
  apply mulVec_injective
  funext v
  simp only [add_mulVec, outer_mulVec, dotProduct_comm _ v, one_mulVec, h.expansion_dual]

theorem expansion (v : AsymptoticVector3) :
    (R.kx ⬝ᵥ v) • R.x + (R.ky ⬝ᵥ v) • R.y + (R.kd ⬝ᵥ v) • R.d = v := by
  rw [← outer_mulVec, ← outer_mulVec, ← outer_mulVec,
    ← add_mulVec, ← add_mulVec, h.expansion_mat, one_mulVec]

theorem trace (M : AsymptoticMatrix3) :
    M.trace = (M *ᵥ R.x) ⬝ᵥ R.kx + (M *ᵥ R.y) ⬝ᵥ R.ky + (M *ᵥ R.d) ⬝ᵥ R.kd := by
  conv_lhs => rw [← mul_one M, ← h.expansion_mat]
  simp only [Matrix.mul_add, mul_vecMulVec, trace_add, trace_vecMulVec]

theorem line {v : AsymptoticVector3} (hx : v ⬝ᵥ R.x = 0) (hd : v ⬝ᵥ R.d = 0) :
    v = (v ⬝ᵥ R.y) • R.ky := by
  simpa [hx, hd] using (h.expansion_dual v).symm

end Valid

lemma duality {F : AsymptoticMatrix3} (hF : F.det = 1) (u v : AsymptoticVector3) :
    (F⁻¹ᵀ *ᵥ u) ⬝ᵥ (F *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec, mulVec_mulVec,
    nonsing_inv_mul _ (by simp [hF]), one_mulVec]

namespace Valid
variable {R} (h : R.Valid) {F : AsymptoticMatrix3} (hF : F.det = 1)
include h hF

theorem push_kx : (R.push F).kx = F⁻¹ᵀ *ᵥ R.kx := by
  apply (h.push hF).test
  · rw [(h.push hF).kx_x, push_x, duality hF, h.kx_x]
  · rw [kx_y, push_y, duality hF, kx_y]
  · rw [kx_d, push_d, duality hF, kx_d]

theorem push_ky : (R.push F).ky = F⁻¹ᵀ *ᵥ R.ky := by
  apply (h.push hF).test
  · rw [ky_x, push_x, duality hF, ky_x]
  · rw [(h.push hF).ky_y, push_y, duality hF, h.ky_y]
  · rw [ky_d, push_d, duality hF, ky_d]

theorem push_kd : (R.push F).kd = F⁻¹ᵀ *ᵥ R.kd := by
  apply (h.push hF).test
  · rw [kd_x, push_x, duality hF, kd_x]
  · rw [kd_y, push_y, duality hF, kd_y]
  · rw [(h.push hF).kd_d, push_d, duality hF, h.kd_d]

end Valid
end GramTriple
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
