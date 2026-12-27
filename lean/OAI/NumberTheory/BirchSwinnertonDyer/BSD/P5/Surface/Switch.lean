module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Signs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Differential
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# The explicit twist and its period calculation (horizontal cubic)

Use coordinates based on the parameter -x/y at infinity on E and D. Get
the two axes for E using the two positive real widths on E and D. Take
their ratio at the second embedding (b negative); then this is also the
ratio of periods for D and E.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface

open Common BSDSpec.Ratio CategoryTheory Module

variable {K L : Type} [Field K] [Field L]

section Theory

open Curve BSDSpec.Abelian

private theorem minj (A B : Curve K) (i : K →+* ℂ) :
    Function.Injective (A.multiplier B) := by
  intro x y h
  apply GS.bc_injective_ff (ff_field i)
  apply (A.bc i).multiplier_injective (B.bc i)
  rw [multiplier_bc, multiplier_bc, h]

private theorem mgal (A B : Curve K) (f g : K →+* L) (u : A.toGS.bc f ⟶ B.toGS.bc f)
    (i : L →+* L) (h : i.comp f = g) :
    (A.bc g).multiplier (B.bc g) (u.bcMap i h) =
      i ((A.bc f).multiplier (B.bc f) u) := by
  subst g; exact multiplier_bc_bc ..

private theorem twist_of [CharZero K] (i : K →+* ℂ) (A D : Curve K)
    (a : K) (ha : a ≠ 0) (r : AlgebraicClosure K) (hr : r^2 = algebraMap K _ a)
    (f : A.omega.toGS ≅ D.omega.toGS)
    (hf : A.omega.multiplier D.omega f.hom = r⁻¹) :
    Twist A.spec D.spec a := by
  let u : A.toGS.HomOver D.toGS (AlgebraicClosure K) := f.hom
  refine ⟨D.elliptic,ha,r,(Points.homEquiv _ _).symm f.hom,hr,
    fun i => (GS.isoPt f i).bijective, fun σ e h x => ?_⟩
  have e1 : A.omega.multiplier D.omega (u.gal σ) = σ (A.omega.multiplier D.omega u) :=
    mgal A D _ _ u _ σ.toAlgHom.comp_algebraMap
  obtain ⟨j,_⟩ := extend_embedding i
  have e2 : u.gal σ = e • u := by
    apply minj A.omega D.omega j
    change A.omega.multiplier D.omega u = r⁻¹ at hf
    rw [e1, multiplier_zsmul, hf, map_inv₀, h]
    rcases sign_root ha hr h with rfl | rfl <;> simp
  change A.pts (AlgebraicClosure K) at x
  change σ • u.onBase x = e • u.onBase (σ • x)
  rw [← u.gal_naturality, e2]
  rfl

private theorem grid_switch (X Y : Curve ℂ) (r : ℂ) (hr : r ≠ 0)
    (f : X.toGS ≅ Y.toGS) (hf : X.multiplier Y f.hom = r⁻¹) (z) :
    z ∈ Y.grid ↔ r * z ∈ X.grid := by
  constructor
  · intro hz
    have h := X.multiplier_comp Y X f.hom f.inv
    rw [f.hom_inv_id, multiplier_id, hf, ← div_eq_mul_inv, eq_div_iff hr, one_mul] at h
    rw [h]
    exact Y.maps_grid X _ hz
  · intro hz
    have h := X.maps_grid Y f.hom hz
    rwa [hf, inv_mul_cancel_left₀ hr] at h

end Theory

open P6.Star

namespace Roots

variable [CharZero K] (r : Roots K)

/-- Curve in differential coordinates. -/
@[instance_reducible]
def curve : Curve K :=
  ⟨r.E.toAV, (Basis.singleton (Fin 1) K).map (dt r.W).symm⟩

theorem vec_symm (x) : r.curve.vec.symm x = dt r.W x := by
  rw [LinearEquiv.symm_apply_eq, Curve.vec_eq]
  apply (dt r.W).injective
  simp [curve]
  erw [(dt r.W).apply_symm_apply 1, mul_one]

theorem vec_bc (i : K →+* L) (x) :
    dt (r.W.map i) ((r.curve.bc i).vec x) = x := by
  rw [Curve.vec_eq, Curve.bc_b]
  erw [map_smul, dt_bc]
  simp [curve]
  erw [(dt r.W).apply_symm_apply 1, map_one, mul_one]

theorem real_factor (i : K →+* ℝ) :
    Factor (r.curve.bc i) (2 * (r.curve.bc i).width) := by
  let A := r.curve.bc i
  have h : 4 = 2 ^ A.dim * A.numComponents :=
    (r.card_two i).symm.trans (components A.toAV)
  rw [A.dim_eq_one] at h
  have he : A.numComponents = 2 := by norm_num at h; omega
  simpa [he, mul_comm] using Surface.real_factor A

theorem realTwo (i : K →+* ℝ) : RealTwo (r.curve.bc i) := by
  let R := r.curve.bc i
  intro P hP
  obtain ⟨Q,_,rfl⟩ := r.lift_two _ (algebraMap ℝ ℂ) (j := i) rfl P hP
  change R.mapPts _ (R.extend ℝ ℂ Q) = R.extend ℝ ℂ Q
  simp

end Roots

namespace BaseField

variable [NumberField K] (s : BaseField K)

/-- Scaling the D equation by a square root of b gives E. -/
private theorem switch (i : K →+* L) (r : L) (hr : r^2 = i s.b) :
    ∃ f : s.E.toGS.bc i ≅ s.D.toGS.bc i,
      (s.er.curve.bc i).multiplier (s.dr.curve.bc i) f.hom = r⁻¹ := by
  have hre : r ≠ 0 := fun h => (map_ne_zero i).mpr s.b_ne_zero (by rw [← hr,h]; ring)
  let u := Units.mk0 r hre
  have eq : scale u • s.dr.W.map i = s.er.W.map i := by
    unfold dr er
    dsimp only
    rw [map_form, map_form, map_pow, map_one, ← hr]
    ext <;> simp [form, scale, u, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆] <;>
      field_simp
  let f := changeIso (scale u) eq
  refine ⟨f, ?_⟩
  rw [Curve.multiplier, LinearEquiv.symm_apply_eq]
  apply (dt (s.dr.W.map i)).injective
  rw [s.dr.vec_bc]
  have h := dt_change (scale u) eq ((s.er.curve.bc i).vec 1)
  rw [s.er.vec_bc, mul_one] at h
  exact h

open ComplexConjugate

abbrev plus := (algebraMap ℝ ℂ).comp s.pos
abbrev minus := (algebraMap ℝ ℂ).comp s.neg

theorem pm : s.plus ≠ s.minus := fun e =>
  s.pos_ne_neg (RingHom.ext (fun x => (algebraMap ℝ ℂ).injective
    (DFunLike.congr_fun e x)))

theorem twist : Twist s.E.spec s.D.spec s.b := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) s.b) (n := 2) (by decide)
  obtain ⟨f,hf⟩ := s.switch _ _ hr
  exact twist_of s.plus s.er.curve s.dr.curve _ s.b_ne_zero _ hr f hf

private theorem grid (i : K →+* ℝ) (r : ℂ) (hr : r^2 = i s.b) :
    ∀ z, z ∈ (s.dr.curve.bc i).c.grid ↔ r*z ∈ (s.er.curve.bc i).c.grid := by
  let j := (algebraMap ℝ ℂ).comp i
  obtain ⟨f,hf⟩ := s.switch j r hr
  rw [Curve.c,Curve.c,Curve.bc_bc,Curve.bc_bc]
  have h : r ≠ 0 := fun e => (map_ne_zero j).mpr s.b_ne_zero
    (hr.symm.trans (by rw [e]; ring))
  exact grid_switch _ _ _ h _ hf

/-! ## Widths -/

def kp := Real.sqrt (s.pos s.b)
def kn := Real.sqrt (-s.neg s.b)

theorem kp_pos : 0 < s.kp := Real.sqrt_pos.mpr s.pos_b_pos
theorem kn_pos : 0 < s.kn := Real.sqrt_pos.mpr (neg_pos.mpr s.neg_b_neg)

theorem kpkn : s.kp * s.kn = 1 := by
  have e : s.pos s.b * -s.neg s.b = 1 := by
    rw [pos_b,neg_b]
    linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [kp,kn, ← Real.sqrt_mul s.pos_b_pos.le, e, Real.sqrt_one]

/-- Width at b positive. -/
def u := (s.er.curve.bc s.pos).width

/-- Width at b negative. -/
def w := (s.er.curve.bc s.neg).width

/-- Height at b negative. -/
def h := s.kn * (s.dr.curve.bc s.neg).width

/-- Absolute ratio. -/
def T := s.h/s.w

theorem u_eq : s.u = s.kp * (s.dr.curve.bc s.pos).width := by
  refine real_scale _ _ s.kp_pos (s.grid _ _ ?_)
  exact_mod_cast Real.sq_sqrt s.pos_b_pos.le

theorem box : Box (s.er.curve.bc s.neg).c s.w s.h := by
  refine imaginary_box _ _ (s.er.realTwo _) s.kn_pos (s.grid _ _ ?_)
  have hs : s.kn^2 = -s.neg s.b := Real.sq_sqrt (neg_nonneg.mpr s.neg_b_neg.le)
  rw [mul_pow, ← Complex.ofReal_pow, hs, Complex.I_sq, Complex.ofReal_neg]
  ring

theorem rectangle : Rectangle (s.E.spec.bc s.neg) s.T := s.box.rectangle _

theorem u_pos : 0 < s.u := (s.er.curve.bc s.pos).width_pos
theorem w_pos : 0 < s.w := s.box.width
theorem h_pos : 0 < s.h := s.box.height
theorem T_pos : 0 < s.T := div_pos s.h_pos s.w_pos

theorem twist_factors :
    (2 * (s.dr.curve.bc s.pos).width) * (2 * (s.dr.curve.bc s.neg).width) =
      (2*s.u) * (2*s.w) * s.T := by
  conv_lhs => rw [← one_mul (_*_ : ℝ), ← s.kpkn]
  rw [u_eq,T,h]
  field_simp [s.w_pos.ne']

theorem complex_factor :
    Factor (s.er.curve.bc s.minus) (2*s.w*s.h) := by
  rw [minus, ← Curve.bc_bc]
  exact s.box.factor

theorem extension_factors :
    (2*s.u)^3 * (2*s.w) * (2*s.w*s.h) =
      ((2*s.u) * (2*s.w))^3 * (s.T / 2) := by
  rw [T]
  field_simp [s.w_pos.ne']

end BaseField
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
