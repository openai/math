module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Child
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriGram

/-!
# Axial algebra

Adapt the label basis (`Axis`) to a stroke. In particular, for
a `Flash` stroke, the stroke forces exactly
a shape translation of the form (RD7), controlled by an
amplitude constant and a `Shape.clock` computed from the
parent path. We derive both the shape formula and the tangent
formula for a carried test.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField PlaneKinematics Matrix
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

variable [Scale]

namespace Stroke
open Set
variable {D : Set 𝓡} {a b e t : 𝓡}
variable {s : Stroke} {ν M : 𝓡 → AsymptoticMatrix3}

namespace Axis

/-! ## Geometry of the adapted frame -/

section
variable {R : GramTriple} {k g : AsymptoticVector3} (p : Axis R k g)
include p

theorem wave : k = (k ⬝ᵥ R.y) • R.ky := p.valid.line p.kx p.kd

theorem ky_ne : k ⬝ᵥ R.y ≠ 0 := by
  intro e
  apply p.nonzero
  conv_lhs => rw [p.wave, e, zero_smul]

theorem expansion {v : AsymptoticVector3} (hv : k ⬝ᵥ v = 0) :
    v = (R.kx ⬝ᵥ v) • R.x + (R.kd ⬝ᵥ v) • R.d := by
  rw [p.wave, smul_dotProduct, smul_eq_mul] at hv
  conv_lhs => rw [← p.valid.expansion v, (mul_eq_zero.mp hv).resolve_left p.ky_ne,
    zero_smul, add_zero]

theorem cross : k ⨯₃ g = (-(R.Ω * amp R k g)) • R.d := by
  conv_lhs => rw [p.wave, GramTriple.ky]
  rw [LinearMap.map_smul₂, LinearMap.map_smul₂,
    cross_cross_eq_smul_sub_smul, dotProduct_comm R.d, p.gd, dotProduct_comm R.x]
  unfold amp; module

theorem plane_tangent {v : AsymptoticVector3} (hv : k ⬝ᵥ v = 0)
    (F : AsymptoticMatrix3) (hd : F.det = 1) :
    (R.push F).proj (F *ᵥ v) = (R.kx ⬝ᵥ v) • (R.push F).X := by
  conv_lhs => rw [p.expansion hv, mulVec_add, mulVec_smul, mulVec_smul,
    GramTriple.proj_add, GramTriple.proj_smul,
      GramTriple.proj_smul, ← GramTriple.push_d, (p.valid.push hd).proj_d,
    smul_zero, add_zero]
  rfl

end

variable {R : GramTriple} {g : AsymptoticVector3} (p : Axis R s.k g)
include p

/-! ## Inverse metric and explicit planar stroke -/

omit p in
private lemma level (R : GramTriple) (F : AsymptoticMatrix3) :
    let Y := R.push F
    F *ᵥ (R.x - Y.axial Y.x • R.d) = Y.X := by
  intro Y
  rw [mulVec_sub, mulVec_smul]
  rfl

section
variable (hd : (s.F t).det = 1)
include hd

theorem wave_K : s.K t = (s.k ⬝ᵥ R.y) • (R.push (s.F t)).ky := by
  rw [K, p.valid.push_ky hd, ← mulVec_smul, ← p.wave]

/-- Invert in an orthogonal basis for the tangent plane, pulled
back through F. -/
theorem L_vec (v : AsymptoticVector3) :
    let T := R.push (s.F t)
    let w := R.x - T.axial T.x • R.d
    s.L t *ᵥ v = ((T.D ^ 2)⁻¹ * (R.d ⬝ᵥ v)) • R.d + (T.shape.Q * (w ⬝ᵥ v)) • w := by
  intro T w
  have vt : T.Valid := p.valid.push hd
  have hw : s.k ⬝ᵥ w = 0 := by
    rw [dotProduct_sub, p.kx, dotProduct_smul, p.kd, smul_zero, sub_self]
  have fx : s.F t *ᵥ w = T.X := level ..
  have y := test_L hd p.kd v
  have x := test_L hd hw v
  have plane := p.plane_tangent (L_tan s t v) _ hd
  rw [G_dot] at y
  rw [G_dot, fx, ← GramTriple.dot_proj T _ vt.X_d, plane, dotProduct_smul, ← GramTriple.xx] at x
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det (s.F t)).mpr (by simp [hd]))
  change s.F t *ᵥ _ = s.F t *ᵥ _
  have Q : T.shape.Q = T.xx⁻¹ := rfl
  rw [mulVec_add, mulVec_smul, mulVec_smul, fx, ← x, smul_eq_mul, Q, mul_left_comm T.xx⁻¹,
    inv_mul_cancel₀ vt.xx_pos.ne', mul_one, ← plane, ← GramTriple.push_d,
      GramTriple.proj, GramTriple.axial,
    ← y, ← GramTriple.push_d, GramTriple.D_sq, inv_mul_eq_div, add_sub_cancel]

/-- Instantaneous velocity in label coordinates. -/
theorem instant_g :
    let Y := R.push (s.F t)
    s.L t *ᵥ g = (g ⬝ᵥ R.x) • Y.shape.Q • (R.x - Y.axial Y.x • R.d) := by
  intro Y
  rw [p.L_vec hd, sub_dotProduct, smul_dotProduct, dotProduct_comm R.d, p.gd,
    smul_zero, mul_zero, sub_zero, zero_smul, zero_add, dotProduct_comm R.x,
    mul_comm, mul_smul]

theorem slip :
    s.F t *ᵥ (s.L t *ᵥ g) =
      ((g ⬝ᵥ R.x) * (R.push (s.F t)).shape.Q) • (R.push (s.F t)).X := by
  rw [p.instant_g hd, smul_smul, mulVec_smul, level]

/-- Variation with parent relative velocity M. -/
theorem dinstant_g (M : AsymptoticMatrix3) :
    let Y := R.push (s.F t);
    -(s.L t *ᵥ (((s.F t)ᵀ * (M + Mᵀ) * s.F t) *ᵥ (s.L t *ᵥ g))) =
      (g ⬝ᵥ R.x) • ((Y.dshape M).Q • (R.x - Y.axial Y.x • R.d) -
        Y.shape.Q • Y.axial ((M + Mᵀ) *ᵥ Y.X) • R.d) := by
  intro Y
  let z := (M + Mᵀ) *ᵥ Y.X
  have Q : (Y.dshape M).Q = -(Y.shape.Q ^ 2 * (z ⬝ᵥ Y.X)) := by
    dsimp only [z]
    rw [add_mulVec, add_dotProduct, dotProduct_comm (_ᵀ *ᵥ _),
      dotProduct_transpose_mulVec, dotProduct_comm Y.X, ← two_mul, ← neg_mul]
    rfl
  rw [Q, ← mulVec_mulVec, ← mulVec_mulVec, p.slip hd, mulVec_smul, mulVec_smul,
    mulVec_smul, p.L_vec hd, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec, level]
  dsimp only [Y, z]
  generalize R.x - (_ : 𝓡) • R.d = w
  rw [GramTriple.axial, ← GramTriple.D_sq, ← GramTriple.push_d, dotProduct_comm _ (R.push _).d,
    div_eq_mul_inv]
  module

variable (hn : s.n t = s.L t *ᵥ g)
include hn

theorem coeff_n :
    R.kx ⬝ᵥ s.n t = (g ⬝ᵥ R.x) * (R.push (s.F t)).shape.Q := by
  rw [hn, p.instant_g hd]
  simp [dotProduct_smul, dotProduct_sub, p.valid.kx_x, R.kx_d]

theorem N_eq :
    s.N t = ((g ⬝ᵥ R.x) * (R.push (s.F t)).shape.Q) • (R.push (s.F t)).X := by
  rw [N, hn, p.slip hd]

theorem N_dot : (s.F t *ᵥ R.d) ⬝ᵥ s.N t = 0 := by
  rw [p.N_eq hd hn, dotProduct_smul, dotProduct_comm (s.F t *ᵥ _), ← GramTriple.push_d,
    (p.valid.push hd).X_d, smul_zero]

theorem coeff_dn (M : 𝓡 → AsymptoticMatrix3) :
    R.kx ⬝ᵥ s.dn M t = (g ⬝ᵥ R.x) * ((R.push (s.F t)).dshape (M t)).Q := by
  have e := p.dinstant_g hd (M t)
  rw [← mulVec_mulVec, ← mulVec_mulVec] at e
  rw [dn, N, hn, e]
  simp [dotProduct_smul, dotProduct_sub, p.valid.kx_x, R.kx_d]

end

/-! ## Shape clocks and child updates -/

omit p in
private theorem clk {f : 𝓡 → AsymptoticVector3} {gx : 𝓡} {q : 𝓡 → 𝓡} {w : AsymptoticVector3}
    (hf : NearlyInternalOn f (uIcc a b)) (hq : ∀ t ∈ uIcc a b, w ⬝ᵥ f t = gx * q t) :
    w ⬝ᵥ intervalIntegral a b f = gx * intervalIntegral a b q := by
  rw [dot_intervalIntegral w hf]
  by_cases z : gx = 0
  · subst gx
    rw [zero_mul]
    exact intervalIntegral_eq_zero_of_uIcc fun t ht => (hq t ht).trans (zero_mul _)
  rw [← inv_mul_eq_iff_eq_mul₀ z]
  rw [← smul_eq_mul, ← intervalIntegral_smul ((NearlyInternalOn.const w).dot hf)]
  exact intervalIntegral_congr fun t ht => by rw [smul_eq_mul, hq t ht, inv_mul_cancel_left₀ z]

variable (h : s.Good D)

theorem child_d (a t) : s.child a t *ᵥ R.d = s.F t *ᵥ R.d :=
  s.child_tangent a t p.kd

theorem child_X (a t) : (R.push (s.child a t)).X = (R.push (s.F t)).X := by
  simp only [GramTriple.X, GramTriple.proj, GramTriple.axial,
    GramTriple.push_x, GramTriple.push_d, p.child_d,
    s.child_tangent a t p.kx]

include h

theorem child_Y (ha : a ∈ D) (ht : t ∈ D) :
    (R.push (s.child a t)).Y = (R.push (s.F t)).Y +
      ((s.k ⬝ᵥ R.y) * (R.kx ⬝ᵥ s.l a t)) • (R.push (s.F t)).X := by
  have hz (v) : (R.push (s.child a t)).proj v = (R.push (s.F t)).proj v := by
    simp only [GramTriple.proj, GramTriple.axial, GramTriple.push_d, p.child_d]
  rw [GramTriple.Y, hz, GramTriple.push_y, child_vec, GramTriple.proj_add, GramTriple.proj_smul,
    p.plane_tangent (h.l_tan ha ht) _ (h.det _ ht), smul_smul]
  rfl

theorem carry_d (e : 𝓡) (M : 𝓡 → AsymptoticMatrix3) (ht : t ∈ D) :
    s.carry e M t *ᵥ (s.F t *ᵥ R.d) = M t *ᵥ (s.F t *ᵥ R.d) := by
  rw [carry, add_mulVec, GramTriple.outer_mulVec, K_dot (h.det _ ht), p.kd, zero_smul, add_zero]

theorem carry_X (e : 𝓡) (M : 𝓡 → AsymptoticMatrix3) (ht : t ∈ D) :
    s.carry e M t *ᵥ (R.push (s.F t)).X = M t *ᵥ (R.push (s.F t)).X := by
  rw [carry, add_mulVec, GramTriple.outer_mulVec, p.wave_K (h.det _ ht),
    smul_dotProduct, GramTriple.ky_X, smul_zero, zero_smul, add_zero]

private theorem carry_Y_dot (he : e ∈ D) (hM : NearlyInternalOn M D) (ht : t ∈ D) :
    let T := R.push (s.F t)
    (s.carry e M t *ᵥ T.Y) ⬝ᵥ T.X = (M t *ᵥ T.Y) ⬝ᵥ T.X +
        ((s.k ⬝ᵥ R.y) * (R.kx ⬝ᵥ s.dl e M t)) * T.xx := by
  have vt := p.valid.push (h.det _ ht)
  dsimp only
  rw [carry, add_mulVec, GramTriple.outer_mulVec, p.wave_K (h.det _ ht),
    smul_dotProduct, vt.ky_Y, smul_eq_mul, mul_one, add_dotProduct, smul_dotProduct,
    dotProduct_comm (s.F t *ᵥ _), ← GramTriple.dot_proj _ _ vt.X_d,
    p.plane_tangent (h.dl_tan he hM ht) _ (h.det _ ht)]
  rw [dotProduct_smul, smul_smul, smul_eq_mul, ← GramTriple.xx]

private theorem child_dxy (ha : a ∈ D) (he : e ∈ D) (hM : NearlyInternalOn M D) (ht : t ∈ D) :
    let T := R.push (s.F t)
    (R.push (s.child a t)).dxy (s.carry e M t) =
      T.dxy (M t) + ((s.k ⬝ᵥ R.y) * (R.kx ⬝ᵥ s.l a t)) * T.dxx (M t) +
        ((s.k ⬝ᵥ R.y) * (R.kx ⬝ᵥ s.dl e M t)) * T.xx := by
  dsimp only
  rw [GramTriple.dxy, p.child_X, p.child_Y h ha ht, mulVec_add, mulVec_smul,
    p.carry_X h e M ht, add_dotProduct, p.carry_Y_dot h he hM ht,
    dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, GramTriple.dxy, GramTriple.dxx]
  ring

variable (hn : s.Flash D g)
include hn

theorem coeff_l (ha : a ∈ D) (ht : t ∈ D) :
    R.kx ⬝ᵥ s.l a t =
      (g ⬝ᵥ R.x) * Shape.clock (fun t => (R.push (s.F t)).shape) a t :=
  have sub := h.ord.uIcc_subset ha ht
  clk (h.nreg.ni.mono sub) (fun _ hu => p.coeff_n (h.det _ (sub hu)) (hn _ (sub hu)))

theorem coeff_dl (he : e ∈ D) (hM : NearlyInternalOn M D) (ht : t ∈ D) :
    R.kx ⬝ᵥ s.dl e M t =
      (g ⬝ᵥ R.x) * Shape.clock (fun t => (R.push (s.F t)).dshape (M t)) e t :=
  have sub := h.ord.uIcc_subset he ht
  clk ((h.dn_ni hM).mono sub)
    (fun _ hu => p.coeff_dn (h.det _ (sub hu)) (hn _ (sub hu)) M)

/-- Equation (RD7). -/
theorem child_shape (ha : a ∈ D) (ht : t ∈ D) :
    (R.push (s.child a t)).shape =
      Shape.hor (amp R s.k g) a (fun t => (R.push (s.F t)).shape) t := by
  have hx := inv_mul_cancel₀ (p.valid.push (h.det _ ht)).xx_pos.ne'
  rw [Shape.hor, GramTriple.shape, GramTriple.xx, GramTriple.xy, p.child_X, p.child_Y h ha ht,
    dotProduct_add, dotProduct_smul, ← GramTriple.xx, ← GramTriple.xy, smul_eq_mul,
    p.coeff_l h hn ha ht]
  refine Shape.ext rfl ?_ ?_
  · change _ = (R.push (s.F t)).xx⁻¹ * (R.push (s.F t)).xy + _
    rw [Shape.pack, Shape.η, amp]
    dsimp only
    linear_combination (s.k ⬝ᵥ R.y) * (g ⬝ᵥ R.x) *
      Shape.clock (fun t => (R.push (s.F t)).shape) a t * hx
  · change clen (s.child a t *ᵥ R.d) = clen (s.F t *ᵥ R.d)
    rw [p.child_d]

omit h p hn in
private theorem dpack_shift {a b l da db dl dz : 𝓡} (ha : a ≠ 0) :
    Shape.dpack a (b + l * a) da (db + l * da + dl * a) dz =
      (Shape.dpack a b da db dz).shift dl := by
  simp only [Shape.shift, Shape.dpack, Shape.Q, Shape.D, Shape.η, Prod.mk.injEq, true_and,
    and_true]
  linear_combination (dl - l * da * a⁻¹) * inv_mul_cancel₀ ha

/-- Tangent update, including with endpoint different from the launch. -/
theorem child_dshape (ha : a ∈ D) (he : e ∈ D) (hM : NearlyInternalOn M D) (ht : t ∈ D) :
    (R.push (s.child a t)).dshape (s.carry e M t) =
      Shape.hor (amp R s.k g) e (fun t => (R.push (s.F t)).dshape (M t)) t := by
  have hD : (R.push (s.child a t)).dD (s.carry e M t) = (R.push (s.F t)).dD (M t) := by
    simp only [GramTriple.dD, GramTriple.D, GramTriple.push_d, p.child_d, p.carry_d h e M ht]
  rw [Shape.hor, GramTriple.dshape, hD, p.child_dxy h ha he hM ht]
  have hx : (R.push (s.child a t)).dxx (s.carry e M t) = (R.push (s.F t)).dxx (M t) := by
    rw [GramTriple.dxx, p.child_X, p.carry_X h e M ht, GramTriple.dxx]
  rw [hx, GramTriple.xx, GramTriple.xy, p.child_X, p.child_Y h ha ht, dotProduct_add,
    dotProduct_smul, ← GramTriple.xy, ← GramTriple.xx, smul_eq_mul,
    dpack_shift (p.valid.push (h.det _ ht)).xx_pos.ne', ← GramTriple.dshape,
    p.coeff_dl h hn he hM ht, amp, mul_comm (g ⬝ᵥ R.x) (s.k ⬝ᵥ R.y),
    _root_.mul_assoc]

end Axis
end Stroke
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
