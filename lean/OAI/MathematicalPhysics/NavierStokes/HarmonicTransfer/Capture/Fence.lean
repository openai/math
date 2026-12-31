module

public import OAI.Analysis.AsymptoticField.NI
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.Weight
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZJet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Realize


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Capture
open Analysis.AsymptoticField MovingLoop Meridian Set Filter Function
open scoped Topology FastNormed FastCol FastAv

variable [Scale]

/-! ## Effective coordinates, for use at limited radius -/

lemma ticks_big : 0 < ticks ∧ 1 ≺ₐ ticks :=
  ⟨ticks_pos, by ctrop [show clogN ≼ₐ ticks ^ 2 from ticks_squared]⟩

lemma field_regular {b} (c : Fin (b + 1) → 𝓡) : Regular (Avg.fieldPoly c).eval := by
  rw [fieldPoly_eval]
  exact RegularOn.sum (fun i _ => (RegularOn.const _).mul (top_regular i.val))

namespace Part

lemma tube_nhds {e : Event} (h : Limited e.2) : Avg.tube ∈ 𝓝 e :=
  Avg.tube_open.mem_nhds h

variable (p : Part)

/-- From program time to one song's time (disk runs in reverse). -/
def faceMap (e : Event) : Event := (p.sign * e.1, e.2)

lemma face_regular : Regular p.faceMap := .prod (.mul (.const _) (.fst .id)) (.snd .id)

lemma face_cd (e : Event) (q v) :
    HasRegularDerivAlongAt e (q, v) p.faceMap (p.sign * q, v) :=
  (((HasRegularDerivAlongAt.const _).mul HasRegularDerivAlongAt.id.fst).prod
    HasRegularDerivAlongAt.id.snd).of_eq (by simp)

variable [Score] [Session]

/-- The guard profile per unit program-time (before adding the cap). -/
def raw (t : 𝓡) := (Avg.fieldPoly (p.sign • p.song.cmd (p.sign * t))).eval

lemma raw_regular (t) : Regular (p.raw t) := field_regular _

lemma raw_eq (t x) : p.raw t x = solo x + p.lo t x := by
  rw [raw, fieldPoly_eval]
  change (∑ i, p.coeff i t * top i.val x) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tip), coeff_tip]
  rfl

lemma raw_wind (t x) :
    wind (p.raw t) x = p.sign • p.song.velocity (p.sign * t) x := by
  rw [raw, fieldPoly_eval_smul, wind_mul ((field_regular _).regAt univ_mem)]
  unfold wind dz da
  rw [dirDerivWithin_univ, dirDerivWithin_univ]
  rfl

lemma F_raw [Params] [Sea] (t) :
    p.F t = fun x => p.raw t x + stroke t x := by funext x; rw [F, raw_eq]

/-- Pull the intertwining relation through the inverse. -/
lemma G_intertwine (t) {x} (hx : Limited x) :
    dirDerivWithin univ (1, p.song.velocity t x) (uncurry p.song.G) (t, x) =
      p.song.drift t (p.song.G t x) := by
  let y := p.song.G t x
  have hl : Limited y := p.works.limited_G _ _ hx
  have he : p.song.F t y = x := p.works.right_inv _ _ hx
  have f : HasRegularDerivAlongAt (t, y) (1, p.song.drift t y)
    (uncurry p.song.F) (p.song.velocity t x) :=
    ⟨p.works.reg_F.regAt (tube_nhds hl), by rw [dirDerivWithin_univ, p.works.intertwine _ _ hl, he]⟩
  have d := ((HasRegularDerivAlongAt.id.fst.prod f).after _
    (p.works.reg_G.regAt (tube_nhds (p.works.limited_F _ _ hl)))).eqn
  have eq : (fun e : Event => p.song.G e.1 (p.song.F e.1 e.2)) =ᶠ[𝓝 (t, y)] Prod.snd := by
    filter_upwards [tube_nhds (e := (t, y)) hl] with _ hy
    exact p.works.left_inv _ _ hy
  nth_rw 2 [← he]
  exact d.symm.trans ((cds_congr_nhds eq [_]).trans HasRegularDerivAlongAt.id.snd.eqn)

/-- Coordinates in which the drift due to the command is averaged. -/
def eff := (uncurry p.song.G) ∘ p.faceMap

lemma eff_reg : RegularOn p.eff Avg.tube :=
  p.works.reg_G.comp (p.face_regular.mono (subset_univ _)) fun _ h => h

def averaged (e : Event) := p.sign • p.song.drift (p.sign * e.1) (p.eff e)

lemma advect {e : Event} (h : Limited e.2) :
    dirDerivWithin univ (1, wind (p.raw e.1) e.2) p.eff e = p.averaged e := by
  refine ((p.face_cd e 1 _).after _ (p.works.reg_G.regAt (tube_nhds h))).eqn.trans ?_
  rw [p.raw_wind, show (p.sign * 1, p.sign • p.song.velocity _ e.2) =
      p.sign • ((1 : 𝓡), p.song.velocity (p.sign * e.1) e.2) by rfl,
    dirDerivWithin_smul_dir, faceMap, p.G_intertwine _ h]
  rfl

lemma eff_shift {e : Event} (h : Limited e.2) :
    (p.eff e).1 - (p.softY e).1 ≼ₐ ticks⁻¹ ∧
    (p.eff e).2 - (p.softY e).2 ≼ₐ ticks⁻¹ :=
  have j := p.works.error_G (p.faceMap e) h
  ⟨j.fst.scalar, j.snd.scalar⟩

lemma eff_zero {x} (h : Limited x) : p.eff (0, x) = x := by
  change p.song.G (p.sign * 0) x = x
  rw [mul_zero]
  simpa [p.works.zero_F x h] using p.works.left_inv 0 x h

variable {e : Event}

lemma eff_valid (h : Limited e.2) (he : 0 ≤ e.2.1) : 0 ≤ (p.eff e).1 := by
  let t := p.sign * e.1
  have hy : Limited (p.eff e) := p.works.limited_G _ _ h
  have eq : e.2.1 = (p.eff e).1 * p.song.scale t (p.eff e) :=
    (congrArg Prod.fst (p.works.right_inv t _ h)).symm.trans (p.works.scale_F t _ hy)
  rw [eq] at he
  exact nonneg_of_mul_nonneg_left he (p.works.scale_pos (by ctrop [ticks_big]) _ hy)

def cross (e : Event) (v : Pt) := dirDerivWithin univ (0, v) p.eff e

lemma cross_cost (h : Limited e.2) {v : Pt} {r} (hv : v.1 ≼ₐ r ∧ v.2 ≼ₐ r) :
    (p.cross e v).1 ≼ₐ r ∧ (p.cross e v).2 ≼ₐ r := by
  have sp : VSpan .arch (Avg.frame ticks) r (0, v) := by
    rw [show ((0 : 𝓡), v) = v.1 • ((0, (1, 0)) : Event) + v.2 • ((0, (0, 1)) : Event) by
      ext <;> simp]
    exact .add (.smul hv.1 ⟨Avg.zero_step _, limited_one.prod limited_zero⟩)
      (.smul hv.2 ⟨Avg.zero_step _, limited_zero.prod limited_one⟩)
  have j := p.works.jet_G (by ctrop [ticks_big]) (p.faceMap e) h
  rw [cross, eff, Function.comp_def, ((p.face_cd _ _ _).after _ j.reg).eqn, mul_zero]
  have d := j.offset.dirDerivWithin_span sp
  rw [mul_one] at d
  exact ⟨d.fst.scalar, d.snd.scalar⟩

variable [Params] [Sea] {p} {d : Event}

/-- The effective-coordinate velocity is averaged, plus the cap
velocity and tracking error passed through a controlled spatial Jacobian. -/
lemma Ride.eff_cd (hr : p.Ride e d) (h : Limited e.2) :
    HasRegularDerivAlongAt e d p.eff (d.1 • (p.averaged e + p.cross e (wind (stroke e.1) e.2))
      + p.cross e (p.miss e d)) := by
  have split : d =
      d.1 • ((1, wind (p.raw e.1) e.2) + (0, wind (stroke e.1) e.2)) + (0, p.miss e d) := by
    apply Prod.ext
    · simp
    · refine (p.actual e d).trans ?_
      rw [vel, F_raw, wind_add ((p.raw_regular _).regAt univ_mem)
        (stroke_cost hr.toZone hr.clock).reg]
      rfl
  refine ((p.eff_reg.regAt (tube_nhds h)).cdat d).of_eq ?_
  nth_rw 1 [split]
  rw [dirDerivWithin_add_dir, dirDerivWithin_smul_dir, dirDerivWithin_add_dir, p.advect h]
  rfl

end Part

/-! ## Fence geometry -/

section
variable [Score] [Session]

def aperture := Session.cone⁻¹

lemma width : 0 < aperture ∧ aperture ≼ₐ 1 ∧ 1 ≼ₐ aperture ∧
    0 < Session.high ∧ Session.high ≼ₐ 1 ∧ 1 ≼ₐ Session.high := by
  obtain ⟨p, a, b⟩ := Session.cone_ok
  unfold aperture
  exact ⟨inv_pos.mpr p, by ctrop [b], by ctrop [a, p], Session.high_ok⟩

def limitCone := cone aperture Session.high

def step := normal aperture

lemma limitCone_regular : Regular limitCone := by unfold limitCone cone; fun_prop

lemma cone_cd (x v) : HasRegularDerivAlongAt x v limitCone (step x v) := by
  unfold limitCone cone step normal
  jets; ring

lemma step_add (x v w) : step x (v + w) = step x v + step x w := by
  simp only [step, normal, Prod.fst_add, Prod.snd_add]; ring

lemma step_smul (x v) (a : 𝓡) : step x (a • v) = a * step x v := by
  simp only [step, normal, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Negative means outside. -/
def fence (x : Pt) := min x.2 (limitCone x)

lemma fence_ni : NearlyInternal fence := NearlyInternalOn.min (.snd .id) limitCone_regular.ni

lemma cone_change (x y) :
    limitCone y - limitCone x =
      (y.2 + x.2) * (y.2 - x.2) - aperture * (y.1 - x.1) := by
  unfold limitCone cone
  ring

lemma fence_far {y : Pt} (hy : 0 ≤ y.1) (h : fence y ≤ 0) (high : 1 ≺ₐ rad y)
    (ax : y.1 ≺ₐ rad y ^ 2) : y.2 ≤ 0 := by
  rcases min_le_iff.mp h with z | h
  · exact z
  rw [limitCone, cone, sub_nonpos, sub_le_iff_le_add] at h
  ctrop [width, ax, high, h, rad_sq hy]

end

/-- Square-distance threshold in local argument. Compared with
`ticks⁻¹`, large (to overcome positional errors of averaging); compared
with one, small (to allow qualitative guard hypotheses). -/
def gap := csqrt ticks⁻¹

lemma gap_size : 0 < gap ∧ gap ≺ₐ 1 ∧ ticks⁻¹ ≺ₐ gap := by
  unfold gap
  refine ⟨csqrt_pos.mpr (inv_pos.mpr ticks_big.1), ?_, ?_⟩ <;> ctrop [ticks_big]

def threshold (x) := gap * rad x ^ 2

/-- Square-distance penalty (in Q units). Compare to `threshold`. -/
def expense (x y : Pt) := (y.1 - x.1) ^ 2 / rad x ^ 2 + (y.2 - x.2) ^ 2

/-- Rate of expense. -/
def cost (x y v : Pt) := 2 * (y.1 - x.1) * v.1 / rad x ^ 2 + 2 * (y.2 - x.2) * v.2

lemma cost_split (x y v w) (a : 𝓡) : cost x y (a • v + w) = a * cost x y v + cost x y w := by
  simp only [cost, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma expense_regular (x) : Regular
    (expense x) := by unfold expense; simp_rw [div_eq_mul_inv]; fun_prop

lemma expense_cd (x y v) : HasRegularDerivAlongAt y v (expense x) (cost x y v) := by
  unfold expense cost; simp_rw [div_eq_mul_inv]; jets; ring

lemma expense_self (x) : expense x x = 0 := by simp [expense]

variable [Score] [Session]

structure Touch (x : Pt) : Prop where
  valid : 0 ≤ x.1
  hit : fence x = 0

/-- Y within approach distance of X, a cone touch point. -/
structure Close (x y : Pt) : Prop extends Touch x where
  y_valid : 0 ≤ y.1
  close : expense x y ≤ threshold x

namespace Touch

variable {x : Pt}

lemma threshold_pos (h : Touch x) : 0 < threshold x :=
  mul_pos gap_size.1 (pow_pos (rad_pos h.valid) _)

lemma data (h : Touch x) :
    limitCone x = 0 ∧ 0 < x.2 ∧ rad x ≼ₐ x.2 := by
  obtain ⟨z, c⟩ := le_min_iff.mp h.hit.ge
  have fat : rad x ≼ₐ x.2 := by
    rw [limitCone, cone, sub_nonneg, le_sub_iff_add_le] at c
    ctrop [width, c, h.valid, rad_sq h.valid]
  have p := lt_of_le_of_ne z (by ctrop [fat, rad_pos h.valid])
  exact ⟨((min_le_iff.mp h.hit.le).resolve_left p.not_ge).antisymm c, p, fat⟩

end Touch

namespace Close

variable {x y : Pt}

lemma diff (h : Close x y) :
    y.1 - x.1 ≺ₐ rad x ^ 2 ∧ y.2 - x.2 ≺ₐ rad x := by
  have q := h.close
  unfold expense threshold at q
  constructor <;> ctrop [q, gap_size, rad_pos h.valid]

lemma z (h : Close x y) : 0 < y.2 ∧ rad x ≼ₐ y.2 :=
  stout h.data.2.1.le h.data.2.2 h.diff.2

lemma scale (h : Close x y) : rad y ≼ₐ rad x ∧ rad x ≼ₐ rad y := by
  constructor
  · ctrop [rad_sq h.y_valid, bills h.valid, h.diff]
  · ctrop [h.z, bills h.y_valid]

lemma cone_small (h : Close x y) : limitCone y ≺ₐ rad y ^ 2 := by
  have c := cone_change x y
  rw [h.data.1, sub_zero] at c
  ctrop [c, h.scale, h.diff, width, bills h.y_valid, bills h.valid]

lemma nonpos (h : Close x y) (initial : fence y ≤ 0) :
    limitCone y ≤ 0 := (min_le_iff.mp initial).resolve_left h.z.1.not_ge

end Close

/-- The initial margin in strained coordinates. -/
def Low (y : Pt) := y.2 ≤ 0 ∨ y.2 ^ 2 + limitCone y ≤ 0

lemma Low.fence_le {y} (h : Low y) : fence y ≤ 0 :=
  min_le_iff.mpr (h.imp_right fun g => (le_add_of_nonneg_left (sq_nonneg _)).trans g)

/-- Plenty of room to run the approach. -/
lemma Touch.low_far {x y} (h : Touch x) (hy : 0 ≤ y.1) (l : Low y) :
    threshold x < expense x y := by
  by_contra! n
  have c : Close x y := ⟨h, hy, n⟩
  have g := le_neg_iff_add_nonpos_right.mpr (l.resolve_left c.z.1.not_ge)
  ctrop [c.cone_small, c.z, g, c.scale]

namespace Part
variable (p : Part)

/-! ## Rate tests near touch -/

lemma soft_zero (x) : p.softY (0, x) = x := by simp [softY, strain, p.d_zero]

/-- Leading-order cone test scaled out to physical radius. -/
lemma ray {x y} (c : Close x y) (h : 1 ≺ₐ rad y) (t) :
    step y (strainedLead voice (p.d t) y) < 0 ∧
    unit y * rad y ≼ₐ step y (strainedLead voice (p.d t) y) := by
  let s := rad y
  let u := dil s⁻¹ y
  have nz := (rad_pos c.y_valid).ne'
  have small : cone aperture 0 u ≺ₐ 1 := by
    rw [show cone aperture 0 u = s⁻¹ ^ 2 * (limitCone y + Session.high ^ 2) by
      simp only [u, dil, limitCone, cone]
      ring]
    ctrop [width, c.cone_small, h]
  have r := spherical c.y_valid h
  have k : step u (strainedLead voice (p.d t) u) < 0 ∧
      1 ≼ₐ step u (strainedLead voice (p.d t) u) :=
    p.guarded.large (p.sign * t) u (shrink (rad_shell c.y_valid)) (by ctrop [r.2.1])
      r.1 (mul_nonneg (inv_pos.mpr (rad_pos c.y_valid)).le c.z.1.le) small
  have eq : step y (strainedLead voice (p.d t) y) =
      unit y * rad y * step u (strainedLead voice (p.d t) u) := by
    conv => lhs; rw [← show dil (rad y) u = y from dil_cancel nz y]
    rw [strained_dil voice nz, step_smul]
    simp only [step, normal, dil, unit]
    field_simp
  rw [eq]
  exact ⟨mul_neg_of_pos_of_neg (mul_pos (unit_pos c.y_valid) (rad_pos c.y_valid)) k.1,
    by ctrop [k]⟩

variable [Params] [Sea]

/-- Within Near, softened coordinate close to touch. -/
structure Around (x : Pt) (e : Event) : Prop extends Near e where
  next : Close x (p.softY e)

namespace Around
variable {p} {x : Pt} {e : Event}

lemma scale (h : p.Around x e) : rad e.2 ≼ₐ rad x ∧ rad x ≼ₐ rad e.2 := by
  constructor <;> ctrop [h.next.scale, p.soft_rad h.valid]

lemma softWind (h : p.Around x e) :
    (p.softWind e).1 ≼ₐ rad x * unit e.2 ∧ (p.softWind e).2 ≼ₐ unit e.2 := by
  rw [Part.softWind, p.wind_base h.toAboard]
  simp only [strain, Prod.fst_add, Prod.snd_add]
  constructor <;> ctrop [h.scale, h.small, (p.air_cost e.1 h.valid).wind_cost h.valid,
    (stroke_cost h.toZone h.clock).wind_cost h.valid, p.d_range e.1]

/-- Infinitesimal in the rate units for Q (thanks to using squared distance). -/
lemma cost_small (h : p.Around x e) :
    cost x (p.softY e) (p.softWind e) ≺ₐ rad x * unit e.2 := by
  unfold cost; ctrop [h.softWind, h.next.diff, unit_pos h.valid]

lemma cost_err (h : p.Around x e) {d} (r : p.Ride e d) :
    cost x (p.softY e) (p.softMiss e d) ≼ₐ fee⁻¹ ^ 700 := by
  unfold cost
  ctrop [r.soft_err, h.next.diff, h.scale, rad_one h.valid, costs, h.within]

lemma step_price (h : p.Around x e) {f k} (hf : Gust (rad e.2) e.2 f k) :
    step (p.softY e) (strain (p.d e.1) (wind f e.2)) ≼ₐ rad x * k := by
  simp only [step, normal, strain]
  ctrop [h.scale, width, p.softZ h.valid, p.d_range e.1, hf.wind_cost h.valid]

lemma step_err (h : p.Around x e) {d} (r : p.Ride e d) :
    step (p.softY e) (p.softMiss e d) ≼ₐ fee⁻¹ ^ 700 := by
  unfold step normal
  ctrop [r.soft_err, width, p.softZ h.valid, costs, h.within]

/-- Unlimited radius: definite ray test, all other terms cheap. -/
lemma large (h : p.Around x e) (g : 1 ≺ₐ rad x) :
    step (p.softY e) (p.softWind e) ≤ cost x (p.softY e) (p.softWind e) := by
  have k := p.ray h.next (by ctrop [h.next.scale, g]) e.1
  have a : step (p.softY e) (strain (p.d e.1) (wind solo e.2)) < 0 ∧
      rad x * unit e.2 ≼ₐ step (p.softY e) (strain (p.d e.1) (wind solo e.2)) := by
    rw [strainedLead,
      show strain (p.d e.1)⁻¹ (p.softY e) = e.2 from strain_inv (p.d_pos _).ne' _] at k
    rw [wind_solo, strain_smul, step_smul]
    exact ⟨mul_neg_of_pos_of_neg beta_ok.1 k.1,
      by ctrop [beta_ok, k, h.next.scale, p.soft_cost h.valid]⟩
  conv =>
    lhs
    rw [Part.softWind, p.wind_base h.toAboard]
    unfold air
    rw [wind_add (solo_cost h.valid).reg (p.quiet_cost e.1 h.valid).reg, strain_add, strain_add,
      step_add, step_add, add_assoc]
  rw [← le_sub_iff_add_le, ← neg_le_neg_iff]
  ctrop [a, neg_pos.mpr a.1, h.cost_small, h.step_price (stroke_cost h.toZone h.clock), h.small,
    h.step_price (p.quiet_cost e.1 h.valid), h.scale, g]

lemma finite (h : p.Around x e) (g : rad x ≼ₐ 1) :
    Limited e.2 ∧ unit e.2 ≼ₐ 1 := by
  have r : rad e.2 ≼ₐ 1 := by ctrop [h.scale, g]
  exact ⟨.prod (by actrop [bills h.valid, r]) (by actrop [bills h.valid, r]), Arch.pow_unit r _⟩

lemma eff_lim (h : p.Around x e) (g : rad x ≼ₐ 1) : Limited (p.eff e) :=
  p.works.limited_G _ _ (h.finite g).1

lemma shift (h : p.Around x e) (g : rad x ≼ₐ 1) :
    limitCone (p.eff e) - limitCone (p.softY e) ≼ₐ ticks⁻¹ := by
  rw [cone_change]
  ctrop [width, p.eff_shift (h.finite g).1, p.softZ h.valid, h.scale, g, ticks_big]

lemma inward (h : p.Around x e) (g : rad x ≼ₐ 1) :
    step (p.eff e) (p.averaged e) < 0 ∧ 1 ≼ₐ step (p.eff e) (p.averaged e) := by
  have z := h.next.z
  have positive : 0 < (p.eff e).2 := (stout z.1.le z.2
    (by ctrop [p.eff_shift (h.finite g).1, rad_one h.next.valid, ticks_big])).1
  have near : limitCone (p.eff e) ≺ₐ 1 := by
    ctrop [h.shift g, ticks_big, h.next.cone_small, h.next.scale, g]
  obtain ⟨a, b⟩ := p.guarded.small (p.sign * e.1) _ (h.eff_lim g)
    (p.eff_valid (h.finite g).1 h.valid) positive.le near
  rw [averaged, step_smul]
  exact ⟨a, (by unfold step aperture; ctrop [b, p.sign_mul])⟩

lemma cross_step (h : p.Around x e) (g : rad x ≼ₐ 1)
    {v : Pt} {k} (hv : v.1 ≼ₐ k ∧ v.2 ≼ₐ k) :
    step (p.eff e) (p.cross e v) ≼ₐ k := by
  unfold step normal
  actrop [width, (h.eff_lim g).snd, p.cross_cost (h.finite g).1 hv]

/-- Limited radius: definite averaged test; cheap cap. -/
lemma small_case (h : p.Around x e) (g : rad x ≼ₐ 1) :
    step (p.eff e) (p.averaged e + p.cross e (wind (stroke e.1) e.2))
      ≤ cost x (p.softY e) (p.softWind e) := by
  have j := h.cross_step g (v := wind (stroke e.1) e.2) (k := ratio e.2) (by
    constructor <;> ctrop [(stroke_cost h.toZone h.clock).wind_cost h.valid,
      g, h.scale, (h.finite g).2])
  rw [step_add, ← le_sub_iff_add_le, ← neg_le_neg_iff]
  ctrop [h.inward g, neg_pos.mpr (h.inward g).1, j, h.small, h.cost_small, g, (h.finite g).2]

end Around

/-! ## Local barrier and application to axial sign -/

open Classical in
/-- Coordinates for the rate test. Choice depends only on the touch point. -/
def tested (x : Pt) := if rad x ≼ₐ 1 then p.eff else p.softY

/-- Penalized test, run on a final approach. -/
def barrier (x : Pt) (e : Event) :=
  limitCone (p.tested x e) - expense x (p.softY e)

lemma barrier_ni (x) : NearlyInternalOn (p.barrier x) {e | p.Around x e} := by
  apply NearlyInternalOn.sub _ ((expense_regular x).ni.after (p.soft_regular.ni.after .id))
  apply limitCone_regular.ni.after
  unfold tested
  split
  · next g => exact p.eff_reg.ni.mono (fun _ (h : Around ..) => (h.finite g).1)
  · exact p.soft_regular.ni.after .id

namespace Around
variable {p} {x : Pt} {e d : Event}

/-- For matching at join: independent of part. -/
lemma barrier_zero {y} (h : p.Around x (0, y)) :
    p.barrier x (0, y) = limitCone y - expense x y := by
  rw [barrier, p.soft_zero, tested]
  split
  · next g => rw [p.eff_zero (h.finite g).1]
  · rw [p.soft_zero]

lemma barrier_shift (h : p.Around x e) :
    p.barrier x e - (limitCone (p.softY e) - expense x (p.softY e)) ≼ₐ ticks⁻¹ := by
  rw [barrier, sub_sub_sub_cancel_right, tested]
  split
  · next g => exact h.shift g
  · rw [sub_self]; ctrop

/-- Rate is cheap: nonpositive contribution times clock rate; plus errors. -/
lemma ceiling (h : p.Around x e) (r : p.Ride e d) :
    RegularAt (p.barrier x) e ∧ dirDerivWithin univ d (p.barrier x) e ≤ ζ := by
  have charge {f : Event → Pt} {v w : Pt} (j : HasRegularDerivAlongAt e d f (d.1 • v + w))
      (pay : step (f e) v ≤ cost x (p.softY e) (p.softWind e))
      (err : step (f e) w ≼ₐ fee⁻¹ ^ 700) :
      let b t := limitCone (f t) - expense x (p.softY t)
      RegularAt b e ∧ dirDerivWithin univ d b e ≤ ζ := by
    have d := ((cone_cd _ _).comp j).sub ((expense_cd x _ _).comp r.soft_cd)
    refine ⟨d.reg, d.eqn.trans_le ?_⟩
    rw [cost_split, step_add, step_smul, add_sub_add_comm]
    exact add_le_of_nonpos_of_le (sub_nonpos.mpr (mul_le_mul_of_nonneg_left pay r.forward))
      (by ctrop [err, h.cost_err r, costs])
  unfold barrier tested
  split
  · next g =>
    exact charge (r.eff_cd (h.finite g).1) (h.small_case g)
      (by ctrop [h.cross_step g r.err, costs])
  · next g => exact charge r.soft_cd (h.large g) (h.step_err r)

end Around

/-- For approach to crossing radius: axial sign for the radial argument
(`ascent` in Weight). -/
lemma far_sign {e} (h : Near e) (low : fence (p.softY e) ≤ 0)
    (high : ‖wall‖ ≤ ‖rad e.2‖) (ax : e.2.1 ≺ₐ rad e.2 ^ 2) :
    e.2.2 ≤ 0 := by
  have r : 1 ≺ₐ rad e.2 := by
    ctrop (mode := fine) [high, costs, ζ_small]
  have s := fence_far (p.soft_valid h.valid) low (by ctrop [p.soft_rad h.valid, r]) (by
    change p.d _ * _ ≺ₐ _
    ctrop [ax, p.d_range e.1, p.soft_rad h.valid])
  exact nonpos_of_mul_nonpos_right s (inv_pos.mpr (p.d_pos _))

end Part

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
