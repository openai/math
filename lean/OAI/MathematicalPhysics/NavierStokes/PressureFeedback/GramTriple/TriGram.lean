module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple
public import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Matrix

/-!
# The Gram shape of a triple

Project along the axial leg; exploit the dual legs of the projected
triple to study Gram coordinates (and their evolution).
Finally we derive an orthonormal frame.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.GramTriple

open Analysis.AsymptoticField PlaneKinematics Matrix Set
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

variable [Scale]

section
variable (R : GramTriple) (u v : AsymptoticVector3)

theorem D_sq : R.D ^ 2 = R.d ⬝ᵥ R.d := sq_clen _
theorem q_sq : R.q ^ 2 = R.xx := sq_clen _

theorem proj_add : R.proj (u + v) = R.proj u + R.proj v := by
  simp only [proj, axial, dotProduct_add, add_div, add_smul]
  abel

theorem proj_smul (a : 𝓡) : R.proj (a • u) = a • R.proj u := by
  simp only [proj, axial, dotProduct_smul, smul_eq_mul, mul_div_assoc,
             mul_smul, smul_sub]

theorem dot_proj {u : AsymptoticVector3} (h : u ⬝ᵥ R.d = 0) : u ⬝ᵥ R.proj v = u ⬝ᵥ v := by
  rw [proj, dotProduct_sub, dotProduct_smul, h, smul_zero, sub_zero]

@[simp] theorem plane_x : R.plane.x = R.X := rfl
@[simp] theorem plane_y : R.plane.y = R.Y := rfl
@[simp] theorem plane_d : R.plane.d = R.d := rfl

theorem proj_leg (a) : R.proj (R.leg a) = R.plane.leg a := by
  rw [leg, proj_add, proj_smul, proj_smul]
  rfl

theorem rotate_X (f) : (R.rotate f).X = R.plane.leg f.x := R.proj_leg _
theorem rotate_Y (f) : (R.rotate f).Y = R.plane.leg f.y := R.proj_leg _

theorem cross_Y_d : R.Y ⨯₃ R.d = R.y ⨯₃ R.d := by
  simp [Y, proj]

theorem cross_d_X : R.d ⨯₃ R.X = R.d ⨯₃ R.x := by simp [X, proj]

@[simp] theorem plane_Ω : R.plane.Ω = R.Ω := by
  rw [Ω, plane_x, plane_y, plane_d, cross_Y_d, X, dotProduct_comm, dot_proj]
  exact dotProduct_comm ..
  rw [dotProduct_comm, dot_cross_self]

@[simp] theorem plane_kx : R.plane.kx = R.kx := by
  rw [kx, plane_Ω, plane_y, plane_d, cross_Y_d, kx]

@[simp] theorem plane_ky : R.plane.ky = R.ky := by
  rw [ky, plane_Ω, plane_x, plane_d, cross_d_X, ky]

theorem kx_Y : R.kx ⬝ᵥ R.Y = 0 := by simpa using R.plane.kx_y
theorem ky_X : R.ky ⬝ᵥ R.X = 0 := by simpa using R.plane.ky_x

theorem norm_D : ‖R.D‖ = ‖R.d‖ := norm_clen _
theorem norm_q : ‖R.q‖ = ‖R.X‖ := norm_clen _
theorem norm_xx : ‖R.xx‖ = ‖R.X‖ ^ 2 := norm_dotProduct_self _

namespace Valid

variable {R} (h : R.Valid)
include h

theorem plane : R.plane.Valid := by rw [Valid, plane_Ω]; exact h

theorem kx_X : R.kx ⬝ᵥ R.X = 1 := by simpa using h.plane.kx_x
theorem ky_Y : R.ky ⬝ᵥ R.Y = 1 := by simpa using h.plane.ky_y

theorem D_pos : 0 < R.D := clen_pos.mpr h.d_ne
theorem dd_pos : 0 < R.d ⬝ᵥ R.d := asymptoticVector_dot_self_pos h.d_ne
theorem X_ne : R.X ≠ 0 := h.plane.x_ne
theorem q_pos : 0 < R.q := clen_pos.mpr h.X_ne
theorem xx_pos : 0 < R.xx := asymptoticVector_dot_self_pos h.X_ne

theorem shape_pos : R.shape.Pos := ⟨inv_pos.mpr h.xx_pos, h.D_pos⟩

theorem proj_dot_d (w : AsymptoticVector3) : R.proj w ⬝ᵥ R.d = 0 := by
  rw [proj, axial, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    div_mul_cancel₀ _ h.dd_pos.ne', dotProduct_comm, sub_self]

theorem proj_d : R.proj R.d = 0 := by
  rw [proj, axial, div_self h.dd_pos.ne', one_smul, sub_self]

theorem X_d : R.X ⬝ᵥ R.d = 0 := h.proj_dot_d _
theorem Y_d : R.Y ⬝ᵥ R.d = 0 := h.proj_dot_d _

theorem proj_expansion (w : AsymptoticVector3) :
    R.proj w = (R.kx ⬝ᵥ w) • R.X + (R.ky ⬝ᵥ w) • R.Y := by
  conv_lhs => rw [← h.expansion w, proj_add, proj_add, proj_smul, proj_smul,
    proj_smul, h.proj_d, smul_zero, add_zero]
  rfl

theorem proj_expansion' {w : AsymptoticVector3} (hw : w ⬝ᵥ R.d = 0) :
    w = (R.kx ⬝ᵥ w) • R.X + (R.ky ⬝ᵥ w) • R.Y := by
  rw [← h.proj_expansion, proj, axial, dotProduct_comm, hw, zero_div, zero_smul, sub_zero]

/-! ### Gram coordinates via the dual legs -/

private lemma sign_dot (a b : AsymptoticVector3) :
    (R.Ω • a) ⬝ᵥ (R.Ω • b) = a ⬝ᵥ b := by
  rw [smul_dotProduct, dotProduct_smul, smul_smul, h.Ω_mul, one_smul]

theorem kx_kx : R.kx ⬝ᵥ R.kx = R.D ^ 2 * R.yy := by
  rw [kx, h.sign_dot, ← cross_Y_d, cross_dot_cross, h.Y_d, zero_mul, sub_zero, yy, D_sq, mul_comm]

theorem ky_ky : R.ky ⬝ᵥ R.ky = R.D ^ 2 * R.xx := by
  rw [ky, h.sign_dot, ← cross_d_X, cross_dot_cross, h.X_d, mul_zero, sub_zero, xx, D_sq]

theorem kx_ky : R.kx ⬝ᵥ R.ky = -(R.D ^ 2 * R.xy) := by
  rw [kx, ky, h.sign_dot, ← cross_d_X, ← cross_Y_d, cross_dot_cross, h.Y_d, zero_mul,
      zero_sub, xy, D_sq, dotProduct_comm, mul_comm]

theorem kx_exp : R.kx = (R.D ^ 2 * R.yy) • R.X - (R.D ^ 2 * R.xy) • R.Y := by
  have := h.proj_expansion' R.kx_d
  rwa [h.kx_kx, dotProduct_comm, h.kx_ky, neg_smul, ← sub_eq_add_neg] at this

theorem ky_exp : R.ky = (R.D ^ 2 * R.xx) • R.Y - (R.D ^ 2 * R.xy) • R.X := by
  have := h.proj_expansion' R.ky_d
  rwa [h.ky_ky, h.kx_ky, neg_smul, add_comm, ← sub_eq_add_neg] at this

theorem clen_ky : clen R.ky = R.D * R.q := by
  apply (sq_eq_sq₀ (clen_nonneg _) (mul_nonneg h.D_pos.le h.q_pos.le)).mp
  rw [sq_clen, h.ky_ky, mul_pow, q_sq]

theorem norm_ky : ‖R.ky‖ = ‖R.d‖ * ‖R.X‖ := by
  rw [← norm_clen, h.clen_ky, norm_mul, norm_D, norm_q]

theorem plane_kd : R.plane.kd = (R.D ^ 2)⁻¹ • R.d := by
  apply h.plane.test
  · rw [kd_x, smul_dotProduct, plane_x, dotProduct_comm, h.X_d, smul_zero]
  · rw [kd_y, smul_dotProduct, plane_y, dotProduct_comm, h.Y_d, smul_zero]
  · rw [h.plane.kd_d, smul_dotProduct, plane_d, D_sq, smul_eq_mul, inv_mul_cancel₀ h.dd_pos.ne']

theorem gram_det : R.xx * R.yy - R.xy ^ 2 = R.D⁻¹ ^ 2 := by
  have e := h.ky_Y
  rw [h.ky_exp, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← yy, ← xy,
    smul_eq_mul, smul_eq_mul] at e
  rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero 2 h.D_pos.ne')]
  linear_combination e

theorem dgram_det {M : AsymptoticMatrix3} (hM : M.trace = 0) :
    R.xx * R.dyy M + R.dxx M * R.yy - 2 * R.xy * R.dxy M =
      -2 * R.D⁻¹ ^ 3 * R.dD M := by
  rw [h.plane.trace, plane_x, plane_y, plane_d, plane_kx, plane_ky,
    h.kx_exp, h.ky_exp, h.plane_kd] at hM
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hM
  have hd : -2 * R.D⁻¹ ^ 3 * R.dD M * R.D ^ 2 =
      -2 * (R.D ^ 2)⁻¹ * ((M *ᵥ R.d) ⬝ᵥ R.d) := by
    rw [dD]; field_simp [h.D_pos.ne']
  apply mul_right_cancel₀ (pow_ne_zero 2 h.D_pos.ne')
  rw [hd]
  unfold dyy dxx dxy
  linear_combination 2 * hM

omit h in
theorem gram11 : R.shape.gram11 = R.xx := Shape.pack_gram11 ..

theorem gram12 : R.shape.gram12 = R.xy := Shape.pack_gram12 h.xx_pos.ne' ..

theorem gram22 : R.shape.gram22 = R.yy := Shape.pack_gram22 h.xx_pos.ne' h.gram_det

theorem dgram11 (M : AsymptoticMatrix3) : R.shape.dgram11 (R.dshape M) = R.dxx M :=
  Shape.dpack_dgram11 h.xx_pos.ne' ..

theorem dgram12 (M : AsymptoticMatrix3) : R.shape.dgram12 (R.dshape M) = R.dxy M :=
  Shape.dpack_dgram12 h.xx_pos.ne' ..

theorem dgram22 {M : AsymptoticMatrix3} (hM : M.trace = 0) : R.shape.dgram22 (R.dshape M) = R.dyy M :=
  Shape.dpack_dgram22 h.xx_pos.ne' h.gram_det (h.dgram_det hM)

theorem gram (a b) : R.shape.gram a b = R.plane.leg a ⬝ᵥ R.plane.leg b := by
  rw [Shape.gram, Valid.gram11, h.gram12, h.gram22, xx, xy, yy]
  simp only [Shape.bil, leg, plane_x, plane_y, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm R.Y R.X]
  ring

theorem dgram {M : AsymptoticMatrix3} (hM : M.trace = 0) (a b) :
    R.shape.dgram (R.dshape M) a b =
      (M *ᵥ R.plane.leg a) ⬝ᵥ R.plane.leg b + (M *ᵥ R.plane.leg b) ⬝ᵥ R.plane.leg a := by
  rw [Shape.dgram, h.dgram11, h.dgram12, h.dgram22 hM, dxx, dxy, dyy]
  simp only [Shape.bil, leg, plane_x, plane_y, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem rotate_shape (f : Flag) : (R.rotate f).shape = f.rotate R.shape := by
  rw [Flag.rotate, h.gram, h.gram, shape, xx, xy, rotate_X, rotate_Y]
  rfl

theorem rotate_dshape {M : AsymptoticMatrix3} (hM : M.trace = 0) (f : Flag) :
    (R.rotate f).dshape M = f.drotate R.shape (R.dshape M) := by
  rw [Flag.drotate, h.gram, h.gram, h.dgram hM, h.dgram hM,
    dshape, xx, xy, dxx, dxy, rotate_X, rotate_Y, two_mul]
  rfl

theorem rotate_push_shape (f : Flag) {F : AsymptoticMatrix3} (hF : F.det = 1) :
    ((R.rotate f).push F).shape = f.rotate (R.push F).shape := by
  rw [rotate_push]; exact (h.push hF).rotate_shape f

theorem rotate_push_dshape (f : Flag) {F M : AsymptoticMatrix3} (hF : F.det = 1) (hM : M.trace = 0) :
    ((R.rotate f).push F).dshape M = f.drotate (R.push F).shape ((R.push F).dshape M) := by
  rw [rotate_push]; exact (h.push hF).rotate_dshape hM f

end Valid
end

lemma norm_axial (z : GramTriple) (v) : ‖z.axial v‖ ≤ ‖v‖ / ‖z.d‖ := by
  unfold GramTriple.axial
  rw [norm_div, norm_dotProduct_self]
  by_cases h : ‖z.d‖ = 0
  · simp [h]
  · rw [sq, ← div_div]
    have d : 0 < ‖z.d‖ := lt_of_le_of_ne' (norm_nonneg _) h
    exact div_le_div_of_nonneg_right ((div_le_iff₀' d).mpr (norm_dotProduct_le ..)) d.le

lemma norm_proj (z : GramTriple) (v) : ‖z.proj v‖ ≤ ‖v‖ := by
  unfold GramTriple.proj
  refine um_sub le_rfl ?_
  rw [norm_smul]
  rcases (norm_nonneg z.d).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  · exact (le_div_iff₀ h).mp (z.norm_axial v)

/-!
## Differentiating the shape

The derivative varies the whole triple with direction `R.push M`.
For use on paths, compose with the path of triples.
-/

abbrev ValidSet : Set GramTriple := {R | R.Valid}

theorem reg_x : RegularOn x ValidSet := RegularOn.id.fst.fst
theorem reg_y : RegularOn y ValidSet := RegularOn.id.fst.snd
theorem reg_d : RegularOn d ValidSet := RegularOn.id.snd

theorem reg_axial {u : GramTriple → AsymptoticVector3} (hu : RegularOn u ValidSet) :
    RegularOn (fun R => R.axial (u R)) ValidSet :=
  (reg_d.dot hu).div (reg_d.dot reg_d) fun _ h => (asymptoticVector_dot_self_pos (Valid.d_ne h)).ne'

theorem reg_proj {u : GramTriple → AsymptoticVector3} (hu : RegularOn u ValidSet) :
    RegularOn (fun R => R.proj (u R)) ValidSet :=
  hu.sub ((reg_axial hu).smul reg_d)

theorem reg_X : RegularOn X ValidSet := reg_proj reg_x
theorem reg_Y : RegularOn Y ValidSet := reg_proj reg_y
theorem reg_xx : RegularOn xx ValidSet := reg_X.dot reg_X
theorem reg_xy : RegularOn xy ValidSet := reg_X.dot reg_Y

theorem reg_D : RegularOn D ValidSet := reg_d.clen fun _ h => Valid.d_ne h
theorem reg_q : RegularOn q ValidSet := reg_X.clen fun _ h => Valid.X_ne h

theorem reg_shape : RegularOn shape ValidSet :=
  let hQ := reg_xx.inv fun _ h => (Valid.xx_pos h).ne'
  (hQ.prod (hQ.mul reg_xy)).prod reg_D

/-- Derivative of axial component, expressed axially. -/
def daxial (R : GramTriple) (v : AsymptoticVector3) (M : AsymptoticMatrix3) :=
  R.axial ((M + Mᵀ) *ᵥ R.proj v)

/-- Derivative of projected vector. -/
def dproj (R : GramTriple) (v : AsymptoticVector3) (M : AsymptoticMatrix3) :=
  M *ᵥ R.proj v - R.daxial v M • R.d

namespace Valid

variable {R : GramTriple} (h : R.Valid) (M : AsymptoticMatrix3)

theorem cd_x : HasRegularDerivAlongAt R (R.push M) x (M *ᵥ R.x) := HasRegularDerivAlongAt.id.fst.fst
theorem cd_y : HasRegularDerivAlongAt R (R.push M) y (M *ᵥ R.y) := HasRegularDerivAlongAt.id.fst.snd
theorem cd_d : HasRegularDerivAlongAt R (R.push M) d (M *ᵥ R.d) := HasRegularDerivAlongAt.id.snd

include h

theorem cd_axial {u : GramTriple → AsymptoticVector3}
    (hu : HasRegularDerivAlongAt R (R.push M) u (M *ᵥ u R)) :
    HasRegularDerivAlongAt R (R.push M) (fun T => T.axial (u T)) (R.daxial (u R) M) := by
  have d2 := asymptoticVector_dot_self_pos h.d_ne
  refine (((cd_d M).dot hu).div ((cd_d M).dot (cd_d M)) d2.ne').of_eq ?_
  rw [daxial, proj, axial, axial, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec,
      mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul]
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (u R),
      dotProduct_comm (M *ᵥ R.d) R.d]
  field_simp
  ring

theorem cd_proj {u : GramTriple → AsymptoticVector3}
    (hu : HasRegularDerivAlongAt R (R.push M) u (M *ᵥ u R)) :
    HasRegularDerivAlongAt R (R.push M) (fun T => T.proj (u T)) (R.dproj (u R) M) := by
  refine (hu.sub ((h.cd_axial M hu).smul (cd_d M))).of_eq ?_
  rw [dproj, proj, mulVec_sub, mulVec_smul]
  abel

theorem cd_X : HasRegularDerivAlongAt R (R.push M) X (R.dproj R.x M) :=
  h.cd_proj M (cd_x M)

theorem cd_Y : HasRegularDerivAlongAt R (R.push M) Y (R.dproj R.y M) :=
  h.cd_proj M (cd_y M)

-- Hence the simple formulae for Gram velocities: the correction is
-- axial, so disappears against projected vectors.
omit h in
private lemma dproj_dot (w : AsymptoticVector3) {z : AsymptoticVector3} (hz : z ⬝ᵥ R.d = 0) :
    R.dproj w M ⬝ᵥ z = (M *ᵥ R.proj w) ⬝ᵥ z := by
  rw [dproj, sub_dotProduct, smul_dotProduct, dotProduct_comm R.d, hz, smul_zero, sub_zero]

theorem cd_xx : HasRegularDerivAlongAt R (R.push M) xx (R.dxx M) := by
  refine ((h.cd_X M).dot (h.cd_X M)).of_eq ?_
  rw [dotProduct_comm R.X, ← two_mul, dproj_dot M _ h.X_d]
  rfl

theorem cd_xy : HasRegularDerivAlongAt R (R.push M) xy (R.dxy M) := by
  refine ((h.cd_X M).dot (h.cd_Y M)).of_eq ?_
  rw [dotProduct_comm R.X, dproj_dot M _ h.Y_d, dproj_dot M _ h.X_d]
  rfl

theorem cd_D : HasRegularDerivAlongAt R (R.push M) D (R.dD M) :=
  HasRegularDerivAlongAt.comp (g := clen)
    ⟨regularAt_clen h.d_ne, by rw [dirDerivWithin_clen h.d_ne, dotProduct_comm]; rfl⟩ (cd_d M)

theorem cd_q : HasRegularDerivAlongAt R (R.push M) q (((M *ᵥ R.X) ⬝ᵥ R.X) / R.q) := by
  refine HasRegularDerivAlongAt.comp (g := clen) ⟨regularAt_clen h.X_ne, ?_⟩ (h.cd_X M)
  rw [dirDerivWithin_clen h.X_ne, dotProduct_comm, dproj_dot M _ h.X_d]
  rfl

theorem cd_shape : HasRegularDerivAlongAt R (R.push M) shape (R.dshape M) := by
  have dQ : HasRegularDerivAlongAt R (R.push M) (fun T => T.xx⁻¹) (-(R.xx⁻¹) ^ 2 * R.dxx M) :=
    ((h.cd_xx M).inv h.xx_pos.ne').of_eq (by ring)
  exact (dQ.prod (dQ.mul (h.cd_xy M))).prod (h.cd_D M)

end Valid

lemma reg_push {Z : Type} {Z₀} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    {S : Set Z} {P : Z → GramTriple} (d : RegularOn P S) {F} (f : RegularOn F S) :
    RegularOn (fun z => (P z).push (F z)) S :=
  ((f.mulVec d.fst.fst).prod (f.mulVec d.fst.snd)).prod (f.mulVec d.snd)

lemma dshape_ni {D : Set 𝓡} {r : 𝓡 → GramTriple} {m : 𝓡 → AsymptoticMatrix3}
    (v : MapsTo r D GramTriple.ValidSet) (h : NearlyInternalOn r D) (k : NearlyInternalOn m D) :
    NearlyInternalOn (fun t => (r t).dshape (m t)) D := by
  have d := h.snd
  have X := GramTriple.reg_X.ni.comp h v
  have Y := GramTriple.reg_Y.ni.comp h v
  have D' := ((k.mulVec d).dot d).div (GramTriple.reg_D.ni.comp h v) fun _ ht =>
    (Valid.D_pos (v ht)).ne'
  have q := (X.dot X).inv fun _ ht => (Valid.xx_pos (v ht)).ne'
  have q' := (q.pow 2).neg.mul ((NearlyInternalOn.const (2 : 𝓡)).mul ((k.mulVec X).dot X))
  exact (q'.prod ((q'.mul (X.dot Y)).add
    (q.mul (((k.mulVec X).dot Y).add ((k.mulVec Y).dot X))))).prod D'

/-!
## Instantaneous orthonormal frame

Paper III §§RO.p,.w. We take the first unit vector along
the first projected column.
-/

def hat (R : GramTriple) : GramTriple :=
  let x := R.q⁻¹ • R.X
  ((x, (R.Ω / R.D) • (R.d ⨯₃ x)), R.D⁻¹ • R.d)

theorem reg_hat : RegularOn hat ValidSet := by
  have hx := (reg_q.inv (fun _ h => (Valid.q_pos h).ne')).smul reg_X
  have hp : ∀ R ∈ ValidSet, D R ≠ 0 := fun _ h => (Valid.D_pos h).ne'
  have hy := ((reg_x.dot (reg_y.cross reg_d)).div reg_D hp).smul (reg_d.cross hx)
  exact (hx.prod hy).prod ((reg_D.inv hp).smul reg_d)

namespace Valid

variable {R : GramTriple} (h : R.Valid)
include h

theorem hat_X : R.X = R.q • R.hat.x :=
  (smul_inv_smul₀ h.q_pos.ne' _).symm

theorem hat_d : R.d = R.D • R.hat.d :=
  (smul_inv_smul₀ h.D_pos.ne' _).symm

theorem hat_xx : R.hat.x ⬝ᵥ R.hat.x = 1 := by
  change (_ • R.X) ⬝ᵥ (_ • R.X) = _
  rw [smul_dotProduct, dotProduct_smul, ← xx, ← q_sq]
  simp only [smul_eq_mul, sq, inv_mul_cancel_left₀ h.q_pos.ne', inv_mul_cancel₀ h.q_pos.ne']

theorem hat_dd : R.hat.d ⬝ᵥ R.hat.d = 1 := by
  change (_ • R.d) ⬝ᵥ (_ • R.d) = _
  rw [smul_dotProduct, dotProduct_smul, ← D_sq]
  simp only [smul_eq_mul, sq, inv_mul_cancel_left₀ h.D_pos.ne', inv_mul_cancel₀ h.D_pos.ne']

omit h in
private theorem hat_normal : R.hat.y = R.Ω • (R.hat.d ⨯₃ R.hat.x) := by
  change (_ / _) • (R.d ⨯₃ R.hat.x) = _ • ((_ • R.d) ⨯₃ _)
  simp [smul_smul, div_eq_mul_inv]

theorem hat_xd : R.hat.x ⬝ᵥ R.hat.d = 0 := by
  change (_ • R.X) ⬝ᵥ (_ • R.d) = _
  rw [smul_dotProduct, dotProduct_smul, h.X_d, smul_zero, smul_zero]

theorem hat_dx : R.hat.d ⬝ᵥ R.hat.x = 0 := by rw [dotProduct_comm, h.hat_xd]

theorem hat_Ω : R.hat.Ω = R.Ω := by
  rw [← R.hat.Ω_y, hat_normal, smul_dotProduct, cross_dot_cross, h.hat_dd, h.hat_xx, h.hat_xd]
  simp

theorem hat : R.hat.Valid := by rw [Valid, h.hat_Ω]; exact h

theorem hat_ky : R.hat.ky = R.hat.y := by rw [ky, h.hat_Ω, ← hat_normal]

theorem hat_yy : R.hat.y ⬝ᵥ R.hat.y = 1 := by
  simpa only [h.hat_ky] using h.hat.ky_y

theorem hat_xy : R.hat.x ⬝ᵥ R.hat.y = 0 := by
  rw [dotProduct_comm, ← h.hat_ky, ky_x]

theorem hat_yx : R.hat.y ⬝ᵥ R.hat.x = 0 := by rw [dotProduct_comm, h.hat_xy]

theorem hat_dy : R.hat.d ⬝ᵥ R.hat.y = 0 := by
  rw [dotProduct_comm, ← h.hat_ky, ky_d]

theorem hat_yd : R.hat.y ⬝ᵥ R.hat.d = 0 := by rw [dotProduct_comm, h.hat_dy]

theorem hat_kx : R.hat.kx = R.hat.x :=
  h.hat.test (by rw [h.hat.kx_x, h.hat_xx]) (by rw [kx_y, h.hat_xy]) (by rw [kx_d, h.hat_xd])

theorem hat_kd : R.hat.kd = R.hat.d :=
  h.hat.test (by rw [kd_x, h.hat_dx]) (by rw [kd_y, h.hat_dy]) (by rw [h.hat.kd_d, h.hat_dd])

theorem hat_expansion (v : AsymptoticVector3) :
    (R.hat.x ⬝ᵥ v) • R.hat.x + (R.hat.y ⬝ᵥ v) • R.hat.y + (R.hat.d ⬝ᵥ v) • R.hat.d = v := by
  simpa only [h.hat_kx, h.hat_ky, h.hat_kd] using h.hat.expansion v

theorem hat_trace (M : AsymptoticMatrix3) : M.trace = R.hat.x ⬝ᵥ (M *ᵥ R.hat.x) +
    R.hat.y ⬝ᵥ (M *ᵥ R.hat.y) + R.hat.d ⬝ᵥ (M *ᵥ R.hat.d) := by
  rw [h.hat.trace, h.hat_kx, h.hat_ky, h.hat_kd, dotProduct_comm R.hat.x,
    dotProduct_comm R.hat.y, dotProduct_comm R.hat.d]

theorem hat_cross : R.hat.x ⨯₃ R.hat.y = R.Ω • R.hat.d := by
  have e := h.hat_kd
  rw [kd, h.hat_Ω] at e
  rw [← e, smul_smul, h.Ω_mul, one_smul]

theorem hat_ky_eq : R.ky = (R.D * R.q) • R.hat.y := by
  rewrite [ky, ← R.cross_d_X, h.hat_d, h.hat_X, hat_normal]
  rewrite [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul, smul_smul]
  rw [_root_.mul_assoc, mul_comm R.q R.D, mul_comm R.Ω]

theorem hat_xY : R.hat.x ⬝ᵥ R.Y = R.q * R.shape.η := by
  change (R.q⁻¹ • R.X) ⬝ᵥ _ = _ * (R.xx⁻¹ * R.xy)
  rw [smul_dotProduct, smul_eq_mul, ← q_sq, ← xy]
  field_simp [h.q_pos.ne']

theorem hat_yY : R.hat.y ⬝ᵥ R.Y = R.q * R.shape.r := by
  have e := h.ky_Y
  rw [h.hat_ky_eq, smul_dotProduct, smul_eq_mul] at e
  apply mul_left_cancel₀ (mul_ne_zero h.D_pos.ne' h.q_pos.ne')
  rw [e]
  change 1 = _ * (_ * (R.xx⁻¹ / R.D))
  rw [← q_sq]
  field_simp [h.q_pos.ne', h.D_pos.ne']

theorem hat_dY : R.hat.d ⬝ᵥ R.Y = 0 := by
  change (_ • R.d) ⬝ᵥ _ = _
  rw [smul_dotProduct, dotProduct_comm, h.Y_d, smul_zero]

theorem hat_Y : R.Y = (R.q * R.shape.η) • R.hat.x + (R.q * R.shape.r) • R.hat.y := by
  have e := h.hat_expansion R.Y
  rw [h.hat_xY, h.hat_yY, h.hat_dY, zero_smul, add_zero] at e
  exact e.symm

theorem hat_mat :
    vecMulVec R.hat.x R.hat.x + vecMulVec R.hat.y R.hat.y + vecMulVec R.hat.d R.hat.d = 1 := by
  simpa only [h.hat_kx, h.hat_ky, h.hat_kd] using h.hat.expansion_mat

theorem hat_columns (M : AsymptoticMatrix3) : M =
    vecMulVec (M *ᵥ R.hat.x) R.hat.x +
    vecMulVec (M *ᵥ R.hat.y) R.hat.y +
    vecMulVec (M *ᵥ R.hat.d) R.hat.d := by
  simp only [← mul_vecMulVec, ← Matrix.mul_add, h.hat_mat, mul_one]

theorem hat_symm (M : AsymptoticMatrix3) (hM : Mᵀ = M) :
    let x := R.hat.x
    let y := R.hat.y
    let d := R.hat.d
    let w := M *ᵥ d
    M =
      (x ⬝ᵥ (M *ᵥ x)) • vecMulVec x x +
      (y ⬝ᵥ (M *ᵥ y)) • vecMulVec y y +
      (x ⬝ᵥ (M *ᵥ y)) • (vecMulVec x y + vecMulVec y x) +
      vecMulVec w d + vecMulVec d w -
      (d ⬝ᵥ w) • vecMulVec d d := by
  dsimp only
  have e (x y : AsymptoticVector3) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    simpa only [hM] using Matrix.dotProduct_transpose_mulVec M x y
  conv_lhs =>
    rw [h.hat_columns M, ← h.hat_expansion (M *ᵥ R.hat.x), ← h.hat_expansion (M *ᵥ R.hat.y)]
    rw [e R.hat.y R.hat.x, e R.hat.d R.hat.x, e R.hat.d R.hat.y]
  conv_rhs =>
    arg 1; arg 2
    rw [← h.hat_expansion (M *ᵥ R.hat.d)]
  simp only [add_vecMulVec, smul_vecMulVec, vecMulVec_add, vecMulVec_smul, smul_add]
  abel

end Valid

end PressureFeedback.GramTriple

end

end OAI.MathematicalPhysics.NavierStokes
