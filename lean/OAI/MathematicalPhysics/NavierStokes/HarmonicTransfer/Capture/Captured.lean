module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.Weight


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Capture

open Analysis.AsymptoticField MovingLoop Meridian Set Filter
open scoped Topology FastNormed FastCol FastAv

variable [Scale]

/-! ## Basic algebra of variations -/

/-- Metric, up to common scalar. -/
def pair (y u v : Pt) := u.1 * v.1 + y.1 * (u.2 * v.2)

lemma area_left (u v w : Pt) (c : 𝓡) :
    areaForm (c • u + v) w = c * areaForm u w + areaForm v w := by
  simp only [areaForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma area_right (u v w : Pt) (c : 𝓡) :
    areaForm w (c • u + v) = c * areaForm w u + areaForm w v := by
  simp only [areaForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

section
variable {b v : Frame}

private lemma pair_cd {f g : Frame → Pt} {u w}
    (hf : HasRegularDerivAlongAt b v f u) (hg : HasRegularDerivAlongAt b v g w) :
    HasRegularDerivAlongAt b v (fun x => pair x.loc (f x) (g x))
      (pair b.loc u (g b) + pair b.loc (f b) w + v.loc.1 * (f b).2 * (g b).2) := by
  have hr : HasRegularDerivAlongAt b v (fun x => x.loc.1) v.loc.1 := .fst (.snd (.fst .id))
  refine ((hf.fst.mul hg.fst).add (hr.mul (hf.snd.mul hg.snd))).of_eq ?_
  unfold pair
  ring

private lemma denom {f g : Frame → 𝓡} {u w} (hf : HasRegularDerivAlongAt b v f u)
    (hg : HasRegularDerivAlongAt b v g w) (hn : g b ≠ 0) :
    HasRegularDerivAlongAt b v (fun x => f x / g x) ((u - (f b / g b) * w) / g b) :=
  (hf.div hg hn).of_eq (by field_simp)

end

/-! ## Speed -/

variable [Score] [Session] [Params] [Sea]

namespace Part

/-- Squared speed in the above metric (it uses a weight comparable to
radius squared since we're off axial directions). -/
def speedSq (p : Part) (e : Event) := pair e.2 (p.vel e) (p.vel e)

namespace Caught

variable {p : Part} {e : Event}

/-- Speed when cap small: if velocity were small, the homogeneous
guard alone would also have to have small velocity, contradicting `heated`. -/
private lemma small_ratio (h : Caught p e) (sm : ratio e.2 ≺ₐ 1)
    (a : (p.vel e).1 ≺ₐ unit e.2 * rad e.2)
    (z : (p.vel e).2 ≺ₐ unit e.2) : False := by
  rw [p.vel_split h.toAboard, wind_solo] at a z
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at a z
  have c := (stroke_cost h.toZone h.clock).wind_cost h.valid
  have b := (p.lo_cost e.1 h.valid).wind_cost h.valid
  have a' : (lead voice e.2).1 ≺ₐ unit e.2 * rad e.2 := by
    ctrop [a, b.1, c.1, h.hot.high, bills h.valid, costs, beta_ok, sm]
  have z' : (lead voice e.2).2 ≺ₐ unit e.2 := by
    ctrop [z, b.2, c.2, h.hot.high, bills h.valid, costs, beta_ok, sm]
  have f := heated h.valid h.hot.large
  rw [heat, dd] at f
  have nz := h.positive.ne'
  ctrop [a', z', f, ((pot_cost h.valid).first nz).val, ((pot_cost h.valid).second nz).val,
    bills h.valid]

/-- Approximate Euler identity, with defect from the degree mismatch. -/
private lemma radial (h : Caught p e) :
    let v := (2 * e.2.1, e.2.2)
    D (p.F e.1) e.2 v - voice * p.F e.1 e.2 -
      (Sea.degree - voice : 𝓡) * stroke e.1 e.2 ≺ₐ unit e.2 := by
  intro v
  have j : HasRegularDerivAlongAt e.2 v solo (voice * solo e.2) := by
    unfold solo high
    refine ((HasRegularDerivAlongAt.const _).mul
      (((top_regular voice).regAt univ_mem).cdat v)).of_eq ?_
    rw [← D, scale_top]
    ring
  have g := p.lo_cost e.1 h.valid
  have de := ((j.add (g.reg.cdat v)).add
    ((HasRegularDerivAlongAt.const (clock e.1)).mul (h.lid_ok.reg.cdat v))).eqn
  change D (p.F e.1) e.2 v = _ at de
  rw [de, ← D, ← D]
  unfold F stroke
  convert show (D (p.lo e.1) e.2 v - voice * p.lo e.1 e.2) +
      clock e.1 * (D lid e.2 v - Sea.degree * lid e.2) ≺ₐ unit e.2 from ?_ using 1
  · ring
  have gl := g.dir h.positive.ne' (B := 1) (v := v)
    (by dsimp [v]; constructor <;> ctrop [bills h.valid])
  have dl : D lid e.2 v - Sea.degree * lid e.2 ≺ₐ unit e.2 := by ctrop [h.euler, h.shelf]
  ctrop [gl, g.val, vc_one, clock_ok h.clock, dl, h.hot.high, costs, bills h.valid]

/-- Both stream and velocity cannot be small when that defect is large. -/
private lemma large_ratio (h : Caught p e) (big : 1 ≼ₐ ratio e.2)
    (a : (p.vel e).1 ≺ₐ unit e.2 * rad e.2)
    (z : (p.vel e).2 ≺ₐ unit e.2) : False := by
  have r : wall ≼ₐ rad e.2 := by
    by_contra hr
    ctrop [big, h.ratio_small hr]
  have bb : fee ≼ₐ bill e.2 := by rw [bill_pow]; exact Arch.pow r _
  have f : p.F e.1 e.2 ≺ₐ unit e.2 := by
    have c := h.light
    unfold stream flux at c
    ctrop [c, bb, h.fat, bills h.valid]
  let v := (2 * e.2.1, e.2.2)
  have df : D (p.F e.1) e.2 v ≺ₐ unit e.2 := by
    have j : areaForm v (p.vel e) =
        v.1 * p.F e.1 e.2 + e.2.1 * D (p.F e.1) e.2 v := by
      rw [← d_mulA h.jet.reg v, dd, areaForm, Part.vel, wind]
      unfold flux
      ring
    unfold areaForm at j
    have b : v.1 ≼ₐ rad e.2 ^ 2 ∧ v.2 ≼ₐ rad e.2 := by
      dsimp [v]; constructor <;> ctrop [bills h.valid]
    ctrop [j, b, a, z, f, h.fat, bills h.valid]
  have hi : 1 ≤ (Sea.degree - voice : 𝓡) := by
    rw [le_sub_iff_add_le']; exact_mod_cast Sea.high
  have c : unit e.2 ≼ₐ stroke e.1 e.2 := by
    unfold stroke; ctrop [clock_ok h.clock, big, h.lid_lower h.hot.large]
  have k := h.radial
  dsimp only at k
  ctrop [k, f, df, c, hi, vc_one]

/-- Velocity lower bound in the natural shell scale. -/
lemma lower (h : Caught p e) : (unit e.2 * rad e.2) ^ 2 ≼ₐ p.speedSq e := by
  rw [speedSq, pair, ← sq, ← sq]
  by_contra hh
  have a : (p.vel e).1 ≺ₐ unit e.2 * rad e.2 := by ctrop [hh, h.fat, h.off]
  have z : (p.vel e).2 ≺ₐ unit e.2 := by ctrop [hh, h.fat, h.off]
  by_cases r : 1 ≼ₐ ratio e.2
  · exact h.large_ratio r a z
  exact h.small_ratio r a z

lemma sp_ne (h : Caught p e) : p.speedSq e ≠ 0 := by ctrop [h.lower, bills h.valid]

end Caught

/-! ## Metric after capture -/

variable (p : Part)

/-- Projection coefficient along velocity. -/
def alpha (b : Frame) := pair b.loc b.mer (p.vel b.1) / p.speedSq b.1

/-- Residual perpendicular to flow. -/
def slip (b : Frame) := b.mer - p.alpha b • p.vel b.1

/-- Variation of stream. -/
def beta (b : Frame) := areaForm b.mer (p.vel b.1)
/-- Slow-time correction. -/
def gamma (b : Frame) := p.beta b - p.alpha b * p.dt b.1
/-- In local units given by corrected stream (and a further small factor). -/
def xi (b : Frame) := p.gamma b / (ζ ^ 8 * p.weight b.1)

/-- Variation energy. Besides α and ξ, include a share for the
transverse variation; divide by `a` to cancel radial drift. -/
def action (b : Frame) :=
  p.alpha b ^ 2 + p.xi b ^ 2 + b.sw / b.loc.1

lemma action_ni : NearlyInternalOn p.action {b | p.Caught b.1} := by
  let S := {b : Frame | p.Caught b.1}
  have hs : MapsTo Prod.fst S deck := fun _ (h : Caught ..) => ⟨trivial, h.mem⟩
  have v := p.vel_reg.ni.comp (.fst .id) hs
  have m : NearlyInternalOn Frame.mer S := .fst (.snd .id)
  have y : NearlyInternalOn (fun b : Frame => b.loc.1) S := .fst (.snd (.fst .id))
  have a : NearlyInternalOn p.alpha S :=
    ((m.fst.mul v.fst).add (y.mul (m.snd.mul v.snd))).div
      ((v.fst.mul v.fst).add (y.mul (v.snd.mul v.snd))) fun _ (h : Caught ..) => h.sp_ne
  have w := p.weight_ni.comp (.fst .id) (S := S) (fun _ (h : Caught ..) => h.toAboard)
  have g : NearlyInternalOn p.gamma S :=
    .sub (.sub (m.fst.mul v.snd) (m.snd.mul v.fst))
      (a.mul (p.dt_reg.ni.comp (.fst .id) hs))
  have x : NearlyInternalOn p.xi S :=
    g.div (.mul (.const _) w) (fun _ (h : Caught ..) =>
      (mul_pos (pow_pos ζ_pos _) h.pos).ne')
  exact .add ((a.pow _).add (x.pow _))
    (.div (.snd (.snd .id)) y fun _ (h : Caught ..) => h.off.ne')

namespace Caught

variable {p} {b : Frame}

lemma xi_eq (h : Caught p b.1) :
    p.xi b * (ζ ^ 8 * p.weight b.1) = p.gamma b :=
  div_mul_cancel₀ _ (mul_pos (pow_pos ζ_pos _) h.pos).ne'

lemma alpha_eq (h : Caught p b.1) :
    p.alpha b * p.speedSq b.1 = pair b.loc b.mer (p.vel b.1) :=
  div_mul_cancel₀ _ h.sp_ne

/-- Inverting the projection + area coordinates. -/
lemma slip_speed (h : Caught p b.1) :
    (p.slip b).1 * p.speedSq b.1 = b.loc.1 * p.beta b * (p.vel b.1).2 ∧
    (p.slip b).2 * p.speedSq b.1 = -p.beta b * (p.vel b.1).1 := by
  simp only [slip, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub, Prod.smul_snd,
    smul_eq_mul, beta, areaForm]
  constructor
  all_goals
    rw [sub_mul, mul_right_comm, h.alpha_eq]
    unfold speedSq pair
    ring

end Caught

/-- Price for perpendicular residual. First term from the slow-time
correction, second from γ itself. -/
def loss (e : Event) := ζ ^ 16 + ζ ^ 8 * p.weight e / bill e.2

lemma Caught.loss_budget {p} {e} (h : Caught p e) :
    ζ ^ 16 ≼ₐ p.loss e ∧ ζ ^ 8 * p.weight e ≼ₐ p.loss e * bill e.2 ∧ p.loss e ≼ₐ ζ ^ 8 := by
  unfold loss
  refine ⟨?_, ?_, ?_⟩ <;> ctrop [bills h.valid, h.ok, costs]

def size (b : Frame) := csqrt (p.action b)

/-- One step (point and infinitesimal tangent) after capture. -/
structure Flew (p : Part) (b v : Frame) : Prop extends Caught p b.1, Brake p b v

namespace Flew

variable {p} {b v : Frame}

lemma action_sq (h : Flew p b v) : 0 ≤ p.action b ∧ p.size b ^ 2 = p.action b := by
  have h0 : 0 ≤ p.action b :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (div_nonneg h.nn h.off.le)
  exact ⟨h0, sq_csqrt h0⟩

lemma budget (h : Flew p b v) :
    p.alpha b ≼ₐ p.size b ∧ p.xi b ≼ₐ p.size b ∧
    b.sw / b.loc.1 ≼ₐ p.action b := by
  have j := h.action_sq.2
  unfold Part.action at j ⊢
  refine ⟨?_, ?_, ?_⟩ <;> ctrop [j, h.off, h.nn]

lemma beta (h : Flew p b v) :
    p.beta b ≼ₐ p.loss b.1 * p.size b * bill b.loc := by
  have j := h.xi_eq
  unfold gamma at j
  ctrop [j, h.dt, h.budget, h.loss_budget]

lemma slip (h : Flew p b v) :
    (p.slip b).1 ≼ₐ p.loss b.1 * p.size b * rad b.loc ^ 2 ∧
    (p.slip b).2 ≼ₐ p.loss b.1 * p.size b * rad b.loc := by
  constructor <;> ctrop [h.slip_speed, h.beta, h.lower, h.vel, bills h.valid]

lemma mer_cost (h : Flew p b v) :
    b.mer.1 ≼ₐ p.size b * fee ∧ b.mer.2 ≼ₐ p.size b * fee := by
  have s := h.slip
  simp only [Part.slip, Prod.fst_sub, Prod.smul_fst, Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at s
  constructor <;> ctrop [s, h.vel, h.budget.1, h.loss_budget.2.2, h.ok, bills h.valid, ζ_neg]

/-- Coercivity of variation energy; consequently the brake errors
will be cheap compared to it. -/
lemma coarse (h : Flew p b v) :
    b.crude ≼ₐ fee ^ 2 * p.action b := by
  unfold Frame.crude
  ctrop [h.budget.2.2, h.ok, bills h.valid, h.action_sq, h.mer_cost]

lemma action_coarse (h : Flew p b v) : p.action b ≼ₐ fee ^ 20 * b.crude := by
  have a : p.alpha b ^ 2 ≼ₐ b.crude := by
    unfold alpha pair
    ctrop [h.vel, h.lower, Frame.powers h.nn, bills h.valid]
  have g : p.beta b ^ 2 ≼ₐ fee ^ 2 * b.crude := by
    unfold Part.beta areaForm
    ctrop [h.vel, h.ok, bills h.valid, Frame.powers h.nn]
  have x : p.xi b ^ 2 ≼ₐ fee ^ 4 * b.crude := by
    unfold xi gamma
    ctrop [a, g, h.dt, h.ok, costs]
  unfold action
  ctrop [a, x, costs, Frame.powers h.nn, h.ok, bills h.valid]

end Flew

/-! ## Along-flow coordinate α -/

/-- Slow contribution to change of V (including the effect of tracking error). -/
def pushV (e d : Event) :=
  d.1 • p.dotVel e + matrix (p.F e.1) e.2 (p.miss e d)

/-- Rate of change of the meridian velocity in an event direction. -/
def changeV (e d : Event) :=
  d.1 • matrix (p.F e.1) e.2 (p.vel e) + p.pushV e d

/-- Rate of residual, holding α frozen. -/
def slide (b v : Frame) := v.mer - p.alpha b • p.changeV b.1 v.1

/-- Leading cancellation in that rate. -/
lemma slide_split (b v : Frame) :
    p.slide b v =
      (v.atT • matrix (p.F b.atT) b.loc (p.slip b) - p.alpha b • p.pushV b.1 v.1)
      + p.merErr b v := by
  have s : b.mer = p.alpha b • p.vel b.1 + p.slip b := by rw [slip]; abel
  rw [slide, p.actual_mer b v, changeV, matrix_linear _ _ s, smul_add, smul_add]
  rw [smul_comm v.atT (p.alpha b)]
  abel

namespace Flew

variable {p} {b v : Frame}

lemma changeV_cd (h : Flew p b v) :
    HasRegularDerivAlongAt b v (fun b => p.vel b.1) (p.changeV b.1 v.1) := by
  refine ((p.vel_cd h.toAboard _ _).comp (.fst .id)).of_eq ?_
  rw [matrix_linear _ _ (p.actual b.1 v.1), add_left_comm]
  rfl

/-- Projection rate; essentially differentiating orthogonality. -/
private lemma alpha_cd (h : Flew p b v) :
    HasRegularDerivAlongAt b v p.alpha
      ((pair b.loc (p.slide b v) (p.vel b.1) +
        pair b.loc (p.slip b) (p.changeV b.1 v.1) +
        v.loc.1 * (p.slip b).2 * (p.vel b.1).2) / p.speedSq b.1) := by
  have m : HasRegularDerivAlongAt b v Frame.mer v.mer := .fst (.snd .id)
  refine (denom (pair_cd m h.changeV_cd) (pair_cd h.changeV_cd h.changeV_cd) h.sp_ne).of_eq
    (congrArg (· / _) ?_)
  rw [show pair b.loc b.mer (p.vel b.1) / pair b.loc (p.vel b.1) (p.vel b.1) =
    p.alpha b from rfl]
  simp only [slide, Part.slip, pair, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

lemma mer_err (h : Flew p b v) :
    (p.merErr b v).1 ≼ₐ fee⁻¹ ^ 590 * p.size b ∧
    (p.merErr b v).2 ≼ₐ fee⁻¹ ^ 590 * p.size b := by
  constructor <;> ctrop [h.mer, h.coarse, (Frame.powers h.nn).1, h.action_sq, costs]

lemma deflect (h : Flew p b v) :
    (matrix (p.F b.atT) b.loc (p.miss b.1 v.1)).1 ≼ₐ fee⁻¹ ^ 790 ∧
    (matrix (p.F b.atT) b.loc (p.miss b.1 v.1)).2 ≼ₐ fee⁻¹ ^ 790 := by
  have t := h.jet.matrix_cost h.valid (r := fee⁻¹ ^ 800) (v := p.miss b.1 v.1)
    (by constructor <;> ctrop [h.err, bills h.valid])
  constructor <;> ctrop [t, bills h.valid, h.ok, costs]

private lemma push_price (h : Flew p b v) :
    (p.pushV b.1 v.1).1 ≼ₐ pulse v * ζ ^ 16 * rad b.loc * unit b.loc ∧
    (p.pushV b.1 v.1).2 ≼ₐ pulse v * ζ ^ 16 * unit b.loc := by
  simp only [pushV, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> ctrop [h.deflect, h.dotVel, h.pulse, bills h.valid, costs]

private lemma change_price (h : Flew p b v) :
    (p.changeV b.1 v.1).1 ≼ₐ pulse v * rate b.loc * (rad b.loc * unit b.loc) ∧
    (p.changeV b.1 v.1).2 ≼ₐ pulse v * rate b.loc * unit b.loc := by
  have vel := h.jet.matrix_cost h.valid (r := rate b.loc) (v := p.vel b.1)
    (by constructor <;> ctrop [h.vel, bills h.valid])
  simp only [changeV, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> ctrop [vel, h.push_price, h.pulse, bills h.valid, costs]

private lemma slide_price (h : Flew p b v) :
    (p.slide b v).1 ≼ₐ pulse v * p.loss b.1 * p.size b * rad b.loc * unit b.loc ∧
    (p.slide b v).2 ≼ₐ pulse v * p.loss b.1 * p.size b * unit b.loc := by
  rw [slide_split]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have m := h.jet.matrix_cost h.valid h.slip
  constructor <;>
    ctrop [m, h.push_price, h.mer_err, h.budget.1, h.loss_budget.1, h.pulse, bills h.valid, costs]

private lemma rad_price (h : Flew p b v) :
    v.loc.1 ≼ₐ pulse v * rad b.loc * unit b.loc := by
  unfold Frame.loc
  rw [p.actual_a b.1 v.1]
  ctrop [h.vel, h.err, h.pulse, bills h.valid, costs]

/-- Version of first guard variation inequality (Paper II, A3.guard-var).
Even the changing-metric term only sees the perpendicular residual. -/
lemma alpha_cost (h : Flew p b v) :
    dirDerivWithin univ v p.alpha b ≼ₐ pulse v * p.loss b.1 * p.size b := by
  rw [h.alpha_cd.eqn]
  let M := pulse v * p.loss b.1 * p.size b * p.speedSq b.1
  have j1 : pair b.loc (p.slide b v) (p.vel b.1) ≼ₐ M := by
    unfold pair
    ctrop [bills h.valid, h.slide_price, h.vel, h.lower]
  have j2 : pair b.loc (p.slip b) (p.changeV b.1 v.1) ≼ₐ M := by
    unfold pair
    ctrop [bills h.valid, h.slip, h.change_price, h.lower]
  ctrop [j1, j2, h.rad_price, h.slip.2, h.vel.2, h.lower, h.sp_ne]

end Flew

/-! ## Across-flow coordinate γ -/

/-- Rate of change of `dt` after accounting for coupling to `pushV`;
would just be beat times `dtt` if no errors. -/
def lag (e d : Event) := dirDerivWithin univ d p.dt e - areaForm (p.vel e) (p.pushV e d)

namespace Flew

variable {p} {b v : Frame}

/-- Fast contributions cancel by Hamiltonian structure. -/
lemma beta_cd (h : Flew p b v) :
    HasRegularDerivAlongAt b v p.beta
      (areaForm b.mer (p.pushV b.1 v.1) + areaForm (p.merErr b v) (p.vel b.1)) := by
  have m : HasRegularDerivAlongAt b v Frame.mer v.mer := .fst (.snd .id)
  have diff : HasRegularDerivAlongAt b v p.beta
      (areaForm v.mer (p.vel b.1) + areaForm b.mer (p.changeV b.1 v.1)) :=
    ((m.fst.mul h.changeV_cd.snd).sub (m.snd.mul h.changeV_cd.fst)).of_eq (by
      unfold areaForm; ring)
  refine diff.of_eq ?_
  rw [changeV, area_right, p.actual_mer b v, area_left]
  linear_combination v.atT * matrix_skew h.jet.reg b.mer (p.vel b.1)

/-- Crucial cancellation: the term from `pushV` now sees only the residual. -/
lemma gamma_dirDerivWithin (h : Flew p b v) :
    HasRegularDerivAlongAt b v p.gamma
      (areaForm (p.slip b) (p.pushV b.1 v.1) +
       areaForm (p.merErr b v) (p.vel b.1) -
       dirDerivWithin univ v p.alpha b * p.dt b.1 - p.alpha b * p.lag b.1 v.1) := by
  refine (h.beta_cd.sub ((h.alpha_cd.reg.cdat v).mul
    (HasRegularDerivAlongAt.id.fst.after _ (p.dt_reg.regAt h.nhds)))).of_eq ?_
  have s : b.mer = p.alpha b • p.vel b.1 + p.slip b := by rw [Part.slip]; abel
  rw [lag, s, area_left]
  ring

lemma lag_cost (h : Flew p b v) :
    p.lag b.1 v.1 ≼ₐ pulse v * ζ ^ 32 * bill b.loc := by
  rw [lag, (p.dt_cd h.toAboard _ _).eqn, p.actual b.1 v.1, area_left, pushV,
    area_right, add_sub_assoc, add_sub_add_left_eq_sub]
  unfold areaForm
  ctrop [h.dtt, h.err, h.dotVel, h.vel, h.deflect, bills h.valid, costs, h.pulse]

/-- Version of second inequality of A3.guard-var: after the
pulse (time units), bill (stream units), and variation size factors,
the charge here is weakening times loss. I.e. weakening squared
plus a charge from the γ allowance. -/
lemma gamma_cost (h : Flew p b v) :
    dirDerivWithin univ v p.gamma b ≼ₐ
      pulse v * ζ ^ 16 * bill b.loc * p.loss b.1 * p.size b := by
  let M := pulse v * ζ ^ 16 * bill b.loc * p.loss b.1 * p.size b
  have a : areaForm (p.slip b) (p.pushV b.1 v.1) ≼ₐ M := by
    unfold areaForm
    ctrop [h.slip, h.push_price]
  have e : areaForm (p.merErr b v) (p.vel b.1) ≼ₐ M := by
    unfold areaForm
    ctrop [h.mer_err, h.vel, h.pulse, h.loss_budget.1, bills h.valid, costs]
  rw [h.gamma_dirDerivWithin.eqn]
  ctrop [a, e, h.alpha_cost, h.dt, h.budget.1, h.lag_cost, h.loss_budget.1]

end Flew

/-! ## Paying for the energy variation -/

def logRate (b v : Frame) := dirDerivWithin univ v.1 p.weight b.1 / p.weight b.1

/-- Rate against which we charge action variation; global primitive
is program time + tiny slot-time trend + log(weight). -/
def bank (b v : Frame) := v.atT + ζ + p.logRate b v

namespace Flew

variable {p} {b v : Frame}

/-- Costs covered thanks to gain of the weight (corrected stream). -/
lemma funded (h : Flew p b v) :
    0 < p.bank b v ∧ |p.logRate b v| ≤ p.bank b v ∧ pulse v ≼ₐ p.bank b v ∧
    pulse v * ζ ^ 21 * bill b.loc ≤ p.bank b v * p.weight b.1 := by
  have d : pulse v * ζ ^ 21 * bill b.loc ≤
      (p.logRate b v + ζ / 2) * p.weight b.1 := by
    rw [pulse, logRate, add_mul (_ / p.weight _), div_mul_cancel₀ _ h.pos.ne']
    have er : fee⁻¹ ^ 500 + fee⁻¹ ^ 50 * ζ ^ 21 * bill b.loc ≤ ζ / 2 * p.weight b.1 := by
      ctrop [costs, h.ok]
    linear_combination h.weight_ge + mul_le_mul_of_nonneg_left h.warm h.forward + er
  have nn : 0 ≤ p.logRate b v + ζ / 2 := by
    apply nonneg_of_mul_nonneg_left _ h.pos
    exact le_trans (mul_nonneg (mul_nonneg h.pulse.1.le (pow_pos ζ_pos _).le)
      (mul_nonneg (unit_pos h.valid).le (sq_nonneg _))) d
  have pb : pulse v ≤ v.atT + ζ / 2 :=
    add_le_add le_rfl (by ctrop [costs])
  have lo := h.pulse.1.trans_le pb
  rw [show p.bank b v = (v.atT + ζ / 2) + (p.logRate b v + ζ / 2) by rw [bank]; ring]
  refine ⟨add_pos_of_pos_of_nonneg lo nn, ?_,
    Arch.of_le h.pulse.1.le (le_add_of_le_of_nonneg pb nn),
    d.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left lo.le) h.pos.le)⟩
  have t := (half_pos ζ_pos).le
  exact abs_le.mpr ⟨neg_le.mpr
    (le_add_of_le_of_nonneg ((neg_le_iff_add_nonneg'.mpr nn).trans
      (le_add_of_nonneg_left h.forward)) nn),
    le_add_of_nonneg_of_le lo.le (le_add_of_nonneg_right t)⟩

lemma xi_dirDerivWithin (h : Flew p b v) :
    HasRegularDerivAlongAt b v p.xi
      (dirDerivWithin univ v p.gamma b / (ζ ^ 8 * p.weight b.1) - p.xi b * p.logRate b v) := by
  have dw := (HasRegularDerivAlongAt.const (ζ ^ 8)).mul
    ((HasRegularDerivAlongAt.id.fst (x := b) (v := v)).after _
    (p.weight_at h.toAboard))
  refine (denom (h.gamma_dirDerivWithin.reg.cdat v) dw
    (mul_pos (pow_pos ζ_pos _) h.pos).ne').of_eq ?_
  rw [← xi, logRate, zero_mul, zero_add, sub_div, mul_left_comm (p.xi b),
    mul_div_mul_left _ _ (pow_pos ζ_pos _).ne', mul_div_assoc]

/-- After normalization cost is small vs bank. -/
lemma gamma_normal (h : Flew p b v) :
    dirDerivWithin univ v p.gamma b / (ζ ^ 8 * p.weight b.1) ≼ₐ ζ ^ 2 * p.bank b v * p.size b := by
  have bound := h.gamma_cost
  unfold loss at bound
  ctrop [bound, h.funded, h.ok, h.pulse, ζ_pos, bills h.valid, ζ_neg]

end Flew

/-- Rate of the transverse share. Only errors remain. -/
def spinTax (b v : Frame) :=
  (p.swErr b v * b.loc.1 - b.sw * (p.miss b.1 v.1).1) / b.loc.1 ^ 2

namespace Flew
variable {p} {b v : Frame}

lemma tax_cd (h : Flew p b v) :
    HasRegularDerivAlongAt b v (fun b => b.sw / b.loc.1) (p.spinTax b v) := by
  have s : HasRegularDerivAlongAt b v Frame.sw v.sw := .snd (.snd .id)
  have a : HasRegularDerivAlongAt b v (fun b => b.loc.1) v.loc.1 := .fst (.snd (.fst .id))
  refine (s.div a h.off.ne').of_eq ?_
  have u : v.loc.1 = v.atT * (b.loc.1 * (2 * drift (p.F b.atT) b.loc)) +
      (p.miss b.1 v.1).1 := by
    rw [← wind_radial h.jet.reg]
    exact p.actual_a b.1 v.1
  rw [p.actual_sw b v, u, spinTax]
  ring

lemma tax_cost (h : Flew p b v) :
    p.spinTax b v ≼ₐ ζ ^ 2 * p.bank b v * p.action b := by
  rw [spinTax]
  ctrop [h.swirl, h.coarse, (Frame.powers h.nn).2.2.2, h.err.1, h.pulse, h.funded.2.2.1, h.ok,
    bills h.valid, costs]

lemma action_dirDerivWithin (h : Flew p b v) :
    HasRegularDerivAlongAt b v p.action
      (2 * p.alpha b * dirDerivWithin univ v p.alpha b +
       2 * p.xi b * (dirDerivWithin univ v p.gamma b / (ζ ^ 8 * p.weight b.1)) +
       p.spinTax b v -
       2 * p.logRate b v * p.xi b ^ 2) := by
  refine ((((h.alpha_cd.reg.cdat v).pow 2).add (h.xi_dirDerivWithin.pow 2)).add h.tax_cd).of_eq ?_
  push_cast; ring

/-- In the action differential, the last term can spend two thirds
of this budget envelope. All else is cheap. -/
lemma action_budget (h : Flew p b v) :
    |dirDerivWithin univ v p.action b| ≤ 3 * p.bank b v * p.action b := by
  have two : (0 : 𝓡) ≤ 2 := zero_le_two
  have b₁ := h.funded.1
  rw [h.action_dirDerivWithin.eqn, show (3:𝓡) = 1 + 2 by norm_num, add_mul, add_mul, one_mul]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · ctrop [h.alpha_cost, h.loss_budget.2.2, h.funded.2.2.1, h.gamma_normal,
      h.budget.1, h.budget.2.1, h.tax_cost, h.action_sq, ζ_neg, b₁]
  · have x : p.xi b ^ 2 ≤ p.action b :=
      le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (div_nonneg h.nn h.off.le)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (p.xi b)), abs_of_nonneg two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h.funded.2.1 two)
      x (sq_nonneg _) (mul_nonneg two b₁.le)

end Flew

def fund (b : Frame) := 3 * (b.atT + clog (p.weight b.1))

private lemma fund_ni : NearlyInternalOn p.fund {b | p.Caught b.1} :=
  .mul (.const _) (.add (.fst (.fst .id))
    ((p.weight_ni.comp (.fst .id) fun _ (h : Caught ..) => h.toAboard).clog
      fun _ (h : Caught ..) => h.pos.ne'))

/-- So we can pay for the variation in the captured phase. -/
theorem caught_paid : Paid p (p.Caught) (3 * (1e102 + 2)) := by
  refine ⟨p.action, p.fund, p.action_ni, p.fund_ni, fun b v hh hb => ?_⟩
  have h : p.Flew b v := { hh, hb with }
  have c : HasRegularDerivAlongAt b v p.fund (3 * (v.atT + p.logRate b v)) :=
    ((HasRegularDerivAlongAt.const _).mul
      ((HasRegularDerivAlongAt.id.fst.fst).add ((log_cd h.pos.ne' _).comp
      (f := fun b : Frame => p.weight b.1)
      ((HasRegularDerivAlongAt.id.fst).after _ (p.weight_at h.toAboard))))).of_eq
        (by rw [zero_mul, zero_add]; rfl)
  have e : dirDerivWithin univ v p.fund b + 3 * ζ = 3 * p.bank b v := by rw [c.eqn, bank]; ring
  refine ⟨h.action_dirDerivWithin.reg, c.reg, h.action_sq.1,
    ⟨h.coarse, h.action_coarse⟩, ?_, fun hm => ?_⟩
  · rw [e]
    exact h.action_budget
  · have hn : (0 : 𝓡) ≤ 3 := by norm_num
    rw [fund, abs_mul, abs_of_nonneg hn, fixed_mul, fixed_add,
      show fixed (3:ℝ) = (3:𝓡) from map_ofNat fixedHom 3, mul_assoc, add_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add hm ?_)) hn
    apply log_bound h.pos <;> ctrop [h.ok, fee_upper, fee_pos]

end Part

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
