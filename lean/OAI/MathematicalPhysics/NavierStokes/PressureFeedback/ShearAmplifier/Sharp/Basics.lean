module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Arena
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriGram
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.Length

/-!
# Through pulses; ellipse geometry

* Physical increment and orientation of the induced normal.
* Agreement of all the strokes (and the clock) on the long and short
  paths. Surviving synchronization/carry (`ClockAgreement.Agreement`) through
  any of our pulse sequences.
* Two-dimensional shape readout and estimates via dual columns.
* Clock prices and basic regularity for the last-slot profile state.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set Matrix GramTriple Loom
open scoped FastCol Matrix.Norms.Elementwise Estimates

variable [Scale]

/-! ## The physical increment -/

namespace Rules

attribute [scoped trop_rule] norm_matMul_le norm_transpose norm_mulVec_le
  norm_crossProduct_le norm_dotProduct_le norm_dotProduct_self norm_asymptoticUnitVec norm_mk3

@[scoped trop_rule] lemma outer (x y : AsymptoticVector3) : ‖vecMulVec x y‖ ≤ ‖x‖ * ‖y‖ := by
  exact norm_vecMulVec_le x y

end Rules

open scoped Rules

section
variable {A : AsymptoticMatrix3}

-- Shorthands specialized to our 3×3 matrices.

lemma du (h : A.det = 1) : IsUnit A.det := h.symm ▸ isUnit_one

lemma mi (h : A.det = 1) : A * A⁻¹ = 1 := mul_inv_of_det_one h
lemma im (h : A.det = 1) : A⁻¹ * A = 1 := inv_mul_of_det_one h

lemma unimod (h : A.det = 1) : ‖A⁻¹‖ ≤ ‖A‖ ^ 2 :=
  norm_inv_matrix_unit (by simp [h]) le_rfl

lemma idet (h : A.det = 1) : A⁻¹.det = 1 := by simp [det_nonsing_inv, h]

lemma co_nonzero (h : A.det = 1) {k : AsymptoticVector3} (hk : k ≠ 0) : A⁻¹ᵀ *ᵥ k ≠ 0 :=
  mt (eq_zero_of_mulVec_eq_zero (by rw [det_transpose, idet h]; exact one_ne_zero)) hk

private lemma dual_cross (h : A.det = 1) (u v : AsymptoticVector3) :
    (A⁻¹ᵀ *ᵥ u) ⨯₃ (A⁻¹ᵀ *ᵥ v) = A *ᵥ (u ⨯₃ v) := by
  rw [CrossMatrix.cross_mulVec, transpose_transpose, ← inv_of_det_one (idet h),
    nonsing_inv_nonsing_inv _ (du h)]

end

-- Crude cost for the tangent solve.
lemma norm_L {s : Stroke} {t : 𝓡} (d : (s.F t).det = 1) : ‖s.L t‖ ≤ ‖s.F t‖ ^ 4 := by
  rw [Stroke.L, Stroke.projector]
  trop [unimod d]

/-- Formula for the physical increment vector of a stroke. -/
lemma impulse {s : Stroke} {t : 𝓡} {g : AsymptoticVector3} (h : (s.F t).det = 1)
    (hk : s.k ≠ 0) (flash : s.n t = s.L t *ᵥ g) :
    s.N t = (s.K t ⬝ᵥ s.K t)⁻¹ • ((s.F t *ᵥ (s.k ⨯₃ g)) ⨯₃ s.K t) := by
  rw [← dual_cross h]
  change _ = _ • ((s.K t ⨯₃ _) ⨯₃ _)
  rw [cross_cross_eq_smul_sub_smul, Stroke.N, flash, Stroke.L, ← mulVec_mulVec g,
    ← mulVec_mulVec, mulVec_mulVec _ (s.F t), mi h, one_mulVec]
  have nz : s.K t ≠ 0 := co_nonzero h hk
  rw [Stroke.projector, sub_mulVec, one_mulVec, smul_mulVec, GramTriple.outer_mulVec, smul_sub,
    inv_smul_smul₀ (asymptoticVector_dot_self_pos nz).ne', dotProduct_comm (_ *ᵥ g) (s.K t)]

section Pulse
variable {e : AsymptoticVector2}

private lemma cross_vertical (e : AsymptoticVector2) (z b : 𝓡) :
    mk3 e z ⨯₃ (b • asymptoticUnitVec 2) = -b • axis e := by
  ext i; fin_cases i <;> simp [asymptoticUnitVec, cross_apply, axis, mount_d, mul_comm]

variable [p : Params]

lemma final_sub : final e = asymptoticUnitVec 2 - α₂ • EW e := by
  ext i; fin_cases i <;> simp [final, asymptoticUnitVec]

lemma final_ky (h : e ⬝ᵥ e = 1) : (mount e α₂).ky = final e := by
  rw [final_sub, mount_ky h]

lemma final_scale : final e = -α₂ • mk3 e (-α₂⁻¹) := by
  rw [final, ← mk3_smul, neg_mul_neg, mul_inv_cancel₀ α₂_pos.ne']

namespace Address

variable (q : Address)

lemma k_last : q.k e 14 = final e := rfl
lemma k_cast (i) : q.k e i.castSucc = mk3 e (q.1 i).slope :=
  Fin.lastCases_castSucc ..

omit p in
lemma dose_cast (i) : q.dose i.castSucc = (q.1 i).dose :=
  Fin.lastCases_castSucc ..

lemma g_cast (i) : q.g i.castSucc = -(q.1 i).dose • asymptoticUnitVec 2 :=
  Fin.lastCases_castSucc ..

lemma k_ne (h : e ⬝ᵥ e = 1) (i) : q.k e i ≠ 0 := by
  induction i using Fin.lastCases
  · change final e ≠ 0
    rw [← final_ky h]; exact (mount_valid h _).ky_ne
  · rw [k_cast]; exact normal_ne h _

lemma k_d (e : AsymptoticVector2) (i) : q.k e i ⬝ᵥ axis e = 0 := by
  induction i using Fin.lastCases
  · change final e ⬝ᵥ _ = _
    rw [final_scale, smul_dotProduct, normal_dot_d, smul_zero]
  · rw [k_cast, normal_dot_d]

lemma cross (e : AsymptoticVector2) (i) : q.k e i ⨯₃ q.g i = q.dose i • axis e := by
  induction i using Fin.lastCases
  · change final e ⨯₃ ((q.2 / α₂) • asymptoticUnitVec 2) = q.2 • axis e
    rw [final_scale, map_smul crossProduct, LinearMap.smul_apply, cross_vertical, smul_smul,
      neg_mul_neg, mul_div_cancel₀ _ α₂_pos.ne']
  · rw [k_cast, g_cast, dose_cast, cross_vertical, neg_neg]

/-- Axial strength: accumulates the doses. -/
def strength : Fin 16 → 𝓡 := Fin.induction 0 fun i s => s + q.dose i

omit p in
lemma strength_zero : q.strength 0 = 0 := rfl
omit p in
lemma strength_succ (i : I) :
    q.strength i.succ = q.strength i.castSucc + q.dose i := rfl

attribute [irreducible] strength

lemma axial (e i) : q.k e i ⬝ᵥ (q.strength i.castSucc • axis e) = 0 := by
  rw [dotProduct_smul, q.k_d, smul_zero]

lemma film_cast (e a F) (i : Fin 14) :
    q.film e a F i.castSucc.succ =
      (q.1 i).move e a (q.film e a F i.castSucc.castSucc) := by
  rw [film_succ, stroke, k_cast, g_cast]; rfl

lemma film_axis (e a F) (n t) :
    q.film e a F n t *ᵥ axis e = F t *ᵥ axis e := by
  induction n using Fin.induction with
  | zero => rw [film_zero]
  | succ i ih =>
    rw [film_succ, Stroke.child_tangent]
    · exact ih
    · exact q.k_d ..

lemma pushed_cross (e a F i t) :
    let s := q.stroke e a F i
    s.F t *ᵥ (s.k ⨯₃ q.g i) = q.dose i • (F t *ᵥ axis e) := by
  change q.film _ _ _ _ _ *ᵥ (q.k e i ⨯₃ _) = _
  rw [q.cross, mulVec_smul, q.film_axis]

/-- Physical increment. -/
lemma impulse_eq (he : e ⬝ᵥ e = 1) {a F i t}
    (h : (q.film e a F i.castSucc t).det = 1) :
    let s := q.stroke e a F i
    s.N t = (s.K t ⬝ᵥ s.K t)⁻¹ • ((q.dose i • (F t *ᵥ axis e)) ⨯₃ s.K t) := by
  intro s
  rewrite [← q.pushed_cross e a F i t]
  exact impulse (s := s) h (q.k_ne he i) rfl

lemma impulse_le (he : e ⬝ᵥ e = 1) {a F i t}
    (h : (q.film e a F i.castSucc t).det = 1) :
    let s := q.stroke e a F i
    ‖s.N t‖ * ‖s.K t‖ ≤ ‖q.dose i‖ * ‖F t *ᵥ axis e‖ := by
  dsimp only
  rw [impulse_eq q he h]
  trop []

lemma kEW (h : e ⬝ᵥ e = 1) (i) : ‖q.k e i ⬝ᵥ EW e‖ = ‖hor (q.k e i)‖ := by
  induction i using Fin.lastCases
  · change ‖final e ⬝ᵥ EW e‖ = ‖hor (final e)‖
    simp [final, smul_dotProduct, h, norm_smul, norm_unit h]
  · simp [k_cast, h, norm_unit h]

variable [Separated p] {q}

lemma k_h (q : Address) (h : e ⬝ᵥ e = 1) (i) :
    kp (-1.642) ≤ ‖hor (q.k e i)‖ ∧ ‖hor (q.k e i)‖ ≤ 1 := by
  induction i using Fin.lastCases
  · change kp _ ≤ ‖hor (final e)‖ ∧ ‖hor (final e)‖ ≤ 1
    rw [final, hor_mk3, norm_smul, norm_neg, norm_unit h, mul_one]
    constructor <;> trop []
  · rw [k_cast, hor_mk3, norm_unit h]
    exact ⟨by tfast, le_rfl⟩

lemma Ordinary.steep (l : q.Ordinary) (h : e ⬝ᵥ e = 1) (i) :
    ‖q.k e i 2‖ ≤ kp 1.642 * ‖hor (q.k e i)‖ := by
  induction i using Fin.lastCases with
  | last =>
    have z : q.k e (Fin.last 14) 2 = 1 := rfl
    rw [z, norm_one]
    trop [q.k_h h (Fin.last 14)]
  | cast i =>
    rw [k_cast, hor_mk3, norm_unit h, mul_one]
    exact l.slope i

end Address

/-! ## Synchronization -/
section
omit p

variable {U : Set 𝓡} {a : 𝓡} {F : Path}

structure PathOK (F : Path) (a : 𝓡) (U : Set 𝓡) : Prop extends ClockAgreement.PathOK U F where
  mem : a ∈ U
  ord : OrdConnected U
  unique : UniqueDiffOn 𝓡 U

namespace PathOK
variable (h : PathOK F a U)
include h

lemma flash (k g) : (Stroke.flash F k g).Good U := h.good h.ord h.unique k g

lemma child (k g) : PathOK ((Stroke.flash F k g).child a) a U :=
  let hg := h.flash k g
  ⟨⟨hg.child_reg h.mem, fun _ => hg.child_det h.mem⟩, h.mem, h.ord, h.unique⟩

lemma move (e) (b : Shot) : PathOK (b.move e a F) a U := h.child ..

include p

lemma film (e) (q : Address) (i) : PathOK (q.film e a F i) a U := by
  induction i using Fin.induction with
  | zero => rw [Address.film_zero]; exact h
  | succ i ih => rw [Address.film_succ]; exact ih.child ..

lemma stroke (e) (q : Address) (i) : (q.stroke e a F i).Good U :=
  (h.film e q _).flash ..

end PathOK

end

namespace Arena.Ready
variable {w : Arena} {x : AsymptoticVector3} (r : w.Ready) (hx : x ∈ w.patch)
include r hx

lemma long_ok : PathOK (w.V x) w.c.a w.c.U :=
  ⟨(r.sync x hx).valid.long, r.ok.mem, r.ok.ord, r.ok.unique⟩

lemma short_ok : PathOK (w.N x) w.c.a' w.c.U' :=
  ⟨(r.sync x hx).valid.short, r.ok.mem', r.ok.ord', r.ok.unique'⟩

lemma long_det (q : Address) (i) : ∀ t ∈ w.c.U, (q.film w.e w.c.a (w.V x) i t).det = 1 :=
  ((r.long_ok hx).film w.e q i).det

lemma short_det (q : Address) (i) : ∀ t ∈ w.c.U', (w.shortFilm x q i t).det = 1 :=
  ((r.short_ok hx).film w.e q i).det

/-! Agreement: the curl remains axial, so use the instantaneous
version of the through-stroke invariant. At the end this also
matches the two clocks by testing the final flag. -/

variable [Separated p] {q : Address} (hq : q.Ordinary)
include hq

omit hx in
private lemma license (i) : ClockAgreement.Licensed w.c (q.k w.e i) (q.g i) := by
  refine ⟨⟨q.k_ne r.unit i, (hq.steep r.unit i).trans
    (mul_le_mul_of_nonneg_right r.tilt (norm_nonneg _))⟩, ?_, ?_⟩
  · rw [q.cross, Pi.smul_apply, show axis w.e 2 = 0 from rfl, smul_zero]
  · rw [q.cross, norm_smul, norm_axis r.unit, mul_one]
    exact (hq.dose i).trans (le_trans (by tfast) r.fee)

private lemma agree (i : Fin 16) :
    ClockAgreement.Agreement w.c (128 - i.val) (q.strength i • axis w.e)
      (q.film w.e w.c.a (w.V x) i) (q.film w.e w.c.a' (w.N x) i) := by
  induction i using Fin.induction with
  | zero =>
    rw [q.strength_zero, zero_smul, q.film_zero, q.film_zero]
    exact r.sync x hx
  | succ i ih =>
    rw [show 128 - i.castSucc.val = 128 - i.succ.val + 1 by simp; omega] at ih
    rw [q.film_succ, q.film_succ, q.strength_succ, add_smul, ← q.cross]
    exact (ih.flash (r.license hq i) (q.axial ..)).2.2

lemma matched : w.Match x q := by
  have film i := (r.agree hx hq i).eq
  refine ⟨film, ?_⟩
  intro t ht
  have hb := r.agree hx hq 14
  apply Prod.ext
  · exact congrArg (fun A => ((mount w.e α₂).push A).shape) (film 14 ht)
  · exact (hb.mono (m := 0 + 1) (by decide)).clock (mount_valid r.unit α₂) rfl
      (by rw [final_ky r.unit]; exact (r.license hq 14).toAngleOK)
      (by rw [final_ky r.unit, ← q.k_last]; exact q.axial ..)
      ht

end Arena.Ready

end Pulse

/-!
## Ellipse estimates

Useful to read the shape by the **dual** columns (covectors K).
If ky is unchanged in norm through a relative perturbation, so is
its denominator. For the shape offset η (which can be large),
orthogonalize first at the comparison point: the difference is
then cheap, even for a perturbation of norm one. This also gives a
convenient estimate in any nearby flag.
-/

def gramY (R : GramTriple) : 𝓡 := R.ky ⬝ᵥ R.ky

def side (R : GramTriple) (b : 𝓡) := R.kx + b • R.ky

namespace Rules
attribute [scoped trop_rule] norm_clen
@[scoped trop_rule] lemma normD (R : GramTriple) : ‖R.shape.D‖ = ‖R.d‖ := R.norm_D
@[scoped trop_rule] lemma normY (R : GramTriple) : ‖gramY R‖ = ‖R.ky‖ ^ 2 := norm_dotProduct_self _
end Rules

namespace Ellipse
variable {R : GramTriple} (h : R.Valid)
include h

lemma kk_ne : gramY R ≠ 0 := (asymptoticVector_dot_self_pos h.ky_ne).ne'

lemma Q : R.shape.Q = R.shape.D ^ 2 * (gramY R)⁻¹ := by
  change R.xx⁻¹ = R.D ^ 2 * _
  rw [gramY, h.ky_ky]
  field_simp [h.D_pos.ne']

lemma r : R.shape.r = R.shape.D * (gramY R)⁻¹ := by
  have d := h.shape_pos.2
  rw [PlaneKinematics.Shape.r, Q h]
  field_simp

lemma eta (b : 𝓡) :
    R.shape.η - b = -(R.ky ⬝ᵥ side R b) * (gramY R)⁻¹ := by
  change R.xx⁻¹ * R.xy - b = _
  rw [side, dotProduct_add, dotProduct_comm, h.kx_ky, dotProduct_smul,
    smul_eq_mul, gramY, h.ky_ky]
  field_simp [h.D_pos.ne', h.xx_pos.ne']
  ring

lemma perp : R.ky ⬝ᵥ side R R.shape.η = 0 := by
  have := (eta h R.shape.η).symm
  rw [sub_self, mul_eq_zero, neg_eq_zero, inv_eq_zero] at this
  exact this.resolve_right (kk_ne h)

private lemma center : side R R.shape.η = R.xx⁻¹ • R.X := by
  rw [← h.plane.expansion_dual R.X, plane_x, plane_y, plane_d, plane_kx, plane_ky,
    h.X_d, zero_smul, add_zero, smul_add, smul_smul, ← xx, inv_mul_cancel₀ h.xx_pos.ne',
    one_smul, smul_smul]
  rfl

lemma norm_center : ‖side R R.shape.η‖ = ‖R.ky‖ * ‖R.shape.r‖ := by
  rw [center h, r h]
  trop [h.norm_ky, norm_pos_iff.mpr h.ky_ne, R.norm_xx]

lemma norm_side (b : 𝓡) :
    ‖side R b‖ = ‖R.ky‖ * max ‖R.shape.r‖ ‖R.shape.η - b‖ := by
  have eq : side R R.shape.η - side R b = (R.shape.η - b) • R.ky := by
    rw [side, side, add_sub_add_left_eq_sub, sub_smul]
  trop [congrArg norm eq, norm_center h, congrArg norm (eta h b), norm_pos_iff.mpr h.ky_ne]

lemma norm_Q : ‖R.shape.Q‖ = (‖R.d‖ / ‖R.ky‖) ^ 2 := by rw [Q h]; trop []

lemma norm_r : ‖R.shape.r‖ = ‖R.d‖ / ‖R.ky‖ ^ 2 := by rw [r h]; trop []

lemma push_side {F : AsymptoticMatrix3} (d : F.det = 1)
    (b) : side (R.push F) b = F⁻¹ᵀ *ᵥ side R b := by
  rw [side, side, h.push_ky d, h.push_kx d, mulVec_add, mulVec_smul]

lemma kx_le : ‖R.kx‖ ≤ ‖R.y‖ * ‖R.d‖ := by
  rw [kx]; trop [h.norm_Ω]

lemma ky_le : ‖R.ky‖ ≤ ‖R.x‖ * ‖R.d‖ := by
  rw [ky]; trop [h.norm_Ω]

lemma kd_le : ‖R.kd‖ ≤ ‖R.x‖ * ‖R.y‖ := by
  rw [kd]; trop [h.norm_Ω]

lemma ky_ge : 1 ≤ ‖R.ky‖ * ‖R.y‖ := by trop [congrArg norm h.ky_y]

lemma matrix_le {P : AsymptoticMatrix3} {c : ℝ}
    (x : ‖P *ᵥ R.x‖ * ‖R.y‖ * ‖R.d‖ ≤ c)
    (y : ‖P *ᵥ R.y‖ * ‖R.x‖ * ‖R.d‖ ≤ c)
    (d : ‖P *ᵥ R.d‖ * ‖R.x‖ * ‖R.y‖ ≤ c) :
    ‖P‖ ≤ c := by
  rw [← mul_one P, ← h.expansion_mat, Matrix.mul_add, Matrix.mul_add,
    mul_vecMulVec, mul_vecMulVec, mul_vecMulVec]
  trop [x, y, d, kx_le h, ky_le h, kd_le h]

end Ellipse

section Price
variable {R : GramTriple} (h : R.Valid)
include h

structure Priced (u : PlaneKinematics.Shape) (p : ℝ) : Prop where
  D : ‖u.D‖ ≤ p
  Q : ‖u.Q‖ ≤ p
  r : ‖u.r‖ ≤ p
  eta : ‖u.η‖ ≤ p
  Di : ‖u.D⁻¹‖ ≤ p
  Qi : ‖u.Q⁻¹‖ ≤ p

open Ellipse in
lemma priced {p : ℝ} (hp : 1 ≤ p) (hx : ‖R.x‖ ≤ p) (hy : ‖R.y‖ ≤ p) (hd : ‖R.d‖ ≤ p) :
    Priced R.shape (p ^ 4) where
  D := by trop [hd, hp]
  Q := by trop [hd, hy, norm_Q h, ky_ge h]
  r := by trop [hd, hy, hp, norm_r h, ky_ge h]
  eta := by
    have n := norm_side h 0
    rw [side, zero_smul, add_zero, sub_zero] at n
    trop [hy, hd, hp, kx_le h, ky_ge h, n]
  Di := by trop [hx, hy, hp, ky_ge h, ky_le h]
  Qi := by trop [hx, hp, norm_Q h, ky_le h]

end Price

lemma shape_norm (u : PlaneKinematics.Shape) : ‖u‖ = max (max ‖u.Q‖ ‖u.η‖) ‖u.D‖ := rfl

/-! ## Clock prices -/
variable {U : Set 𝓡} {F : Path} {a t : 𝓡}

abbrev figure (R : GramTriple) (A : AsymptoticMatrix3) := (R.push A).shape

lemma PathOK.reg_figure (hf : PathOK F a U) {R : GramTriple} (hr : R.Valid) :
    RegularOn (fun t => figure R (F t)) U :=
  reg_shape.comp (GramTriple.reg_push (.const R) hf.reg) fun _ ht => hr.push (hf.det _ ht)

lemma PathOK.niQ (hf : PathOK F a U) {R : GramTriple} (hr : R.Valid) :
    NearlyInternalOn (fun t => (figure R (F t)).Q) U :=
  (hf.reg_figure hr).ni.fst.fst

lemma PathOK.span (hf : PathOK F a U) (ht : t ∈ U) : uIcc a t ⊆ U :=
  hf.ord.uIcc_subset hf.mem ht

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma diff_intervalIntegral {f g : 𝓡 → Y} {c : ℝ}
    (hf : NearlyInternalOn f (uIcc a t)) (hg : NearlyInternalOn g (uIcc a t))
    (ht : ‖t - a‖ ≤ 1)
    (h : ∀ x ∈ uIcc a t, ‖f x - g x‖ ≤ c) :
    ‖intervalIntegral a t f - intervalIntegral a t g‖ ≤ c := by
  rw [← intervalIntegral_sub hf hg]
  exact norm_intervalIntegral_le_short (hf.sub hg) ht h

end

variable [p : Params] {e : AsymptoticVector2}

abbrev mount2 (e : AsymptoticVector2) := mount e α₂
lemma flag_valid (h : e ⬝ᵥ e = 1) : (mount2 e).Valid := mount_valid h α₂

-- Loading the last pulse for dose w: its normal is the second dual
-- of the mounted frame (see final_ky), while the vertical covector
-- is scaled to pair as w with the first leg.
lemma load_x (e : AsymptoticVector2) (w : 𝓡) :
    (w / α₂) • asymptoticUnitVec 2 ⬝ᵥ (mount2 e).x = w := by
  simp [mount2, smul_dotProduct, asymptoticUnitVec, mount_x, α₂_pos.ne']

lemma load_axis (he : e ⬝ᵥ e = 1) (w : 𝓡) :
    Stroke.Axis (mount2 e) (mount2 e).ky ((w / α₂) • asymptoticUnitVec 2) :=
  ⟨flag_valid he, (flag_valid he).ky_ne, ky_x _, ky_d _, vertical_dot_d ..⟩

namespace PathOK
variable (hf : PathOK F a U) (he : e ⬝ᵥ e = 1)
include hf he

lemma ni_Q : NearlyInternalOn (fun t => (state e a F t).Q) U := hf.niQ (flag_valid he)

lemma ni_state : NearlyInternalOn (state e a F) U :=
  (hf.reg_figure (flag_valid he)).ni.prod (.ci
    ((hf.ni_Q he).comp NearlyInternalOn.id.snd fun _ h => hf.span h.1 h.2) (.const _) .id)

lemma clock {c} (ht : t ∈ U) (hl : ‖t - a‖ ≤ 1)
    (hc : ∀ x ∈ uIcc a t, ‖(state e a F x).Q‖ ≤ c) : ‖(state e a F t).T‖ ≤ c :=
  norm_intervalIntegral_le_short ((hf.ni_Q he).mono (hf.span ht)) hl hc

lemma clock_diff {G : Path} (hg : PathOK G a U) {c} (ht : t ∈ U) (hl : ‖t - a‖ ≤ 1)
    (hc : ∀ x ∈ uIcc a t, ‖(state e a G x).Q - (state e a F x).Q‖ ≤ c) :
    ‖(state e a G t).T - (state e a F t).T‖ ≤ c :=
  diff_intervalIntegral ((hg.ni_Q he).mono (hg.span ht)) ((hf.ni_Q he).mono (hf.span ht)) hl hc

lemma price [Separated p] {c} (hc : 1 ≤ c) (ht : t ∈ U) (h : ‖F t‖ ≤ c) :
    Priced (state e a F t).1 (c ^ 4) := by
  change Priced (figure (mount2 e) (F t)) _
  apply priced ((flag_valid he).push (hf.det t ht)) hc
  · rw [push_x, mount_x]; trop [norm_unit he, h]
  · rw [push_y, mount_y]; trop [h]
  · rw [push_d, mount_axis]; trop [norm_axis he, h]

end PathOK
end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
