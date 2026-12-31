module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.Fence


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Capture

open Analysis.AsymptoticField MovingLoop Meridian Set Filter
open scoped Topology FastNormed FastCol FastAv

variable [Scale]

/-! ## Projection calculus -/

/-- Meridian variation read off a Cartesian position and variation. -/
def project (x m : AsymptoticVector3) : Pt := (dArea x m, m 2)

lemma cyl_cd (x v) : HasRegularDerivAlongAt x v cyl (project x v) :=
  (Asymptotic.CDAt.area HasRegularDerivAlongAt.id).prod (HasRegularDerivAlongAt.id.apply _)

lemma cyl_valid (x) : 0 ≤ (cyl x).1 := area_nonneg x

lemma cyl_regular : Regular cyl := (Asymptotic.RegOn.area RegularOn.id).prod (RegularOn.id.apply _)

lemma x_cost (x : AsymptoticVector3) :
    x 0 ≼ₐ cmag x ∧ x 1 ≼ₐ cmag x ∧ x 2 ≼ₐ cmag x ∧
    cmag x ^ 2 ≼ₐ x 2 ^ 2 + area x := by
  have one (i) : x i ≼ₐ cmag x := by ctrop [abs_le_cmag x i]
  refine ⟨one _, one _, one _, ?_⟩
  obtain ⟨i, e⟩ := cmag_exists x
  rw [e, area]
  fin_cases i <;> simp <;> ctrop

lemma cyl_bill (x) :
    cmag x ≼ₐ rad (cyl x) ∧ rad (cyl x) ≼ₐ 1 + cmag x := by
  have j := rad_sq (cyl_valid x)
  change rad (cyl x) ^ 2 = 1 + 2 * ((x 0 ^ 2 + x 1 ^ 2) / 2) + x 2 ^ 2 at j
  have c := x_cost x
  unfold area at c
  constructor <;> ctrop [j, c, cmag_nonneg x]

lemma project_linear (x m n) (q : 𝓡) :
    project x (q • m + n) = q • project x m + project x n := by
  rw [← (cyl_cd ..).eqn, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, (cyl_cd ..).eqn, (cyl_cd ..).eqn]

/-- Cartesian velocity from a profile generating meridian velocity,
and an angular rate. -/
def cart (f g : Profile) (x : AsymptoticVector3) :=
  polarVec x (wind f (cyl x)).2 (g (cyl x)) (drift f (cyl x))

section

variable {f g : Profile} {x : AsymptoticVector3}

lemma cart_project (g) (hf : RegularAt f (cyl x)) :
    project x (cart f g x) = wind f (cyl x) := by
  apply Prod.ext
  · rw [wind_radial hf, ← mul_assoc, mul_comm _ 2]
    exact dArea_polarVec ..
  · rfl

lemma drift_at {y} (hf : RegularAt f y) : RegularAt (drift f) y :=
  (hf.cd _).neg.div (.const _) (by norm_num)

/-- Spatial derivative of `cart`. -/
def lineCart (f g : Profile) (x m : AsymptoticVector3) :=
  polarVec x (matrix f (cyl x) (project x m)).2
    (D g (cyl x) (project x m)) (D (drift f) (cyl x) (project x m)) +
    polarVec m 0 (g (cyl x)) (drift f (cyl x))

lemma cart_cd (hf : RegularAt f (cyl x)) (hg : RegularAt g (cyl x)) (m) :
    HasRegularDerivAlongAt x m (cart f g) (lineCart f g x m) := by
  have a := ((cyl_cd x m).after _ (wind_at hf)).snd
  have b := (cyl_cd x m).after _ hg
  have c := (cyl_cd x m).after _ (drift_at hf)
  exact Asymptotic.CDAt.polarVec HasRegularDerivAlongAt.id a b c

/-- For the transverse energy. The angular rate itself drops out. -/
lemma line_dot (f g x m) :
    dArea m (lineCart f g x m) =
      2 * drift f (cyl x) * area m +
        (D g (cyl x) (project x m) * angular x m +
         D (drift f) (cyl x) (project x m) * dArea x m) := by
  simp [dArea, angular, lineCart, polarVec, area]
  ring

def dotProjected (x m dx dm) := project x dm + ((dArea dx m, 0) : Pt)

lemma project_cd (x m dx dm) : HasRegularDerivAlongAt (x, m) (dx, dm) (Function.uncurry project)
    (dotProjected x m dx dm) := by
  unfold Function.uncurry dotProjected project dArea
  jets
  simp; ring

/-- Linearization projects too: differentiate `cart_project`. -/
lemma line_project (hf : RegularAt f (cyl x)) (hg : RegularAt g (cyl x)) (m) :
    dotProjected x m (cart f g x) (lineCart f g x m) =
      matrix f (cyl x) (project x m) := by
  have d := ((project_cd _ _ _ _).comp (f := fun z => (z, cart f g z))
    (HasRegularDerivAlongAt.id.prod (cart_cd hf hg m))).eqn
  have eq : (fun z => project z (cart f g z)) =ᶠ[𝓝 x] fun z => wind f (cyl z) :=
    ((cyl_regular.regAt univ_mem).diff.continuousAt.eventually hf.eventually).mono
      fun _ h => cart_project g h
  have commute : dotProjected x m (cart f g x) (lineCart f g x m) =
      dotProjected x (cart f g x) m (lineCart f g x m) := by
    simp [dotProjected, dArea, mul_comm]
  rw [commute, ← d]
  exact (cds_congr_nhds eq [m]).trans ((cyl_cd x m).after _ (wind_at hf)).eqn

lemma dot_linear (x m dx dm dx' dm') (q : 𝓡) :
    dotProjected x m (q • dx + dx') (q • dm + dm') =
      q • dotProjected x m dx dm + dotProjected x m dx' dm' := by
  rw [← (project_cd ..).eqn,
    show (q • dx + dx', q • dm + dm') = q • (dx, dm) + (dx', dm') by rfl,
    dirDerivWithin_add_dir, dirDerivWithin_smul_dir, (project_cd ..).eqn, (project_cd ..).eqn]

end

section
variable [Tempo]

/-- Event in program time and meridian space. -/
def watch (t : 𝓡) (x : AsymptoticVector3) : Event := (play t, cyl x)

def dotWatch (t : 𝓡) (x dx : AsymptoticVector3) : Event :=
  (beat t, project x dx)

lemma watch_regular : Regular (Function.uncurry watch) :=
  (regular_play.after RegularOn.id.fst).prod (cyl_regular.after RegularOn.id.snd)

lemma watch_cd (t x dx) :
    HasRegularDerivAlongAt (t, x) (1, dx) (Function.uncurry watch) (dotWatch t x dx) :=
  (HasRegularDerivAlongAt.id.fst.after _ (regular_play.regAt univ_mem)).prod
    ((cyl_cd x dx).comp HasRegularDerivAlongAt.id.snd)

end

/-! ## Recognizing the model field during each part -/

lemma polar_add (x a b c d e f) :
    polarVec x a b c + polarVec x d e f = polarVec x (a + d) (b + e) (c + f) := by
  ext i; fin_cases i <;> simp [polarVec] <;> ring

lemma polar_smul (q : 𝓡) (x a b c) :
    q • polarVec x a b c = polarVec x (q * a) (q * b) (q * c) := by
  ext i; fin_cases i <;> simp [polarVec] <;> ring

lemma polar_scale {r : 𝓡} (hr : r ≠ 0) (x a b c) :
    r • polarVec (r⁻¹ • x) a b c = polarVec x (r * a) b c := by
  have e (z w : 𝓡) : r * (z * (r⁻¹ * w)) = z * w := by rw [mul_left_comm, mul_inv_cancel_left₀ hr]
  ext i; fin_cases i <;> simp [polarVec, mul_sub, mul_add, e]

lemma drift_mul {y : Pt} {f : Profile} (h : RegularAt f y) (a : 𝓡) :
    drift (fun z => a * f z) y = a * drift f y := by
  unfold drift dz
  rw [((HasRegularDerivAlongAt.const _).mul (h.cdat _)).eqn]
  ring

namespace Part

/-- Slot times on which this part gives the field (both work at join). -/
def Plays (p : Part) : Set 𝓡 :=
  match p with
  | disk => Iic ChargingGeometry.join
  | neck => Ici ChargingGeometry.join

end Part

variable [Score]

lemma field_pair [HarmTheory] [HarmCol] (c : Part.Idx → 𝓡) (x : AsymptoticVector3) :
    VJet.ceval (zjet c) x =
      cart (Avg.fieldPoly c).eval (fun _ => 0) x := by
  ext i
  fin_cases i
  · rw [ceval_zjet_horizontal c (by decide)]
    simp [cart, polarVec, drift, dz, dirDerivWithin_univ]
  · rw [ceval_zjet_horizontal c (by decide)]
    simp [cart, polarVec, drift, dz, dirDerivWithin_univ]
  · change _ = da (Avg.fieldPoly c).stream (cyl x)
    rw [da, dirDerivWithin_univ]
    exact ceval_zjet_vertical c x

variable [Params] [Sea]

/-- Angular rate, from the cap. -/
def whirl (t : 𝓡) : Profile := fun x => clock t * spin x

lemma lid_pair {x : Pt} (h : Zone x) :
    (wind lid x).2 = Rc * Cap.axial Sea.cap.F (lens x) ∧
    drift lid x = drift Sea.cap.F (lens x) := by
  rw [wind_eq h.lid_ok.reg]
  constructor
  · change lid x + x.1 * D lid x (1, 0) = Rc * (Sea.cap.F (lens x)
      + (lens x).1 * da Sea.cap.F (lens x))
    rw [h.lid_dir, dd, lid]
    simp only [lens, dil]
    ring
  · change -D lid x (0, 1) / 2 = -dz Sea.cap.F (lens x) / 2
    rw [h.lid_dir, dd]
    simp [lens, dil]
    have := rc_pos.ne'; field_simp

lemma cap_pair {x : AsymptoticVector3} (h : Zone (cyl x)) (t : 𝓡) :
    (clock t * Rc) • Cap.vel Sea.cap.F Sea.cap.spin (Rc⁻¹ • x) =
      cart (stroke t) (whirl t) x := by
  have e : Cap.rz (Rc⁻¹ • x) = lens (cyl x) := by
    ext <;> simp [Cap.rz, area, cyl, lens, dil]
    ring
  rw [Cap.vel, e]
  change _ • polarVec _ _ _ (drift _ _) = _
  unfold cart stroke whirl spin
  rw [wind_mul h.lid_ok.reg, Prod.smul_snd, drift_mul h.lid_ok.reg,
    (lid_pair h).1, (lid_pair h).2]
  rw [mul_smul, polar_scale rc_pos.ne', polar_smul, smul_eq_mul]

lemma whirl_cost [Session] {e} (h : Aboard e) : Gust (rad e.2) e.2 (whirl e.1) (fee ^ 4) :=
  ((gust_const ..).mul h.spin_ok).mono (show _ ≼ₐ _ by ctrop [clock_ok h.clock])

section
variable [Tempo]

lemma aboard {x} (h : Zone (cyl x)) (t) : Aboard (watch t x) :=
  ⟨h, (jet_play t).norm⟩

lemma aboard_locally {t x} (h : Aboard (watch t x)) :
    ∀ᶠ z in 𝓝 x, Aboard (watch t z) := by
  have j := (rad_cd (cyl_valid x) _).comp (cyl_cd x 0)
  filter_upwards [j.reg.diff.continuousAt.eventually
    (Metric.ball_mem_nhds _ (norm_pos_iff.mpr wall_pos.ne'))] with z hz
  rw [dist_eq_norm] at hz
  refine aboard ⟨cyl_valid _, ?_⟩ _
  rw [← sub_add_cancel (rad (cyl z)) (rad (cyl x))]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hz.le h.radius)

variable [Session] [Track] [Playback]

namespace Part
variable {p : Part} {t : 𝓡} {x : AsymptoticVector3}

omit [Params] [Sea] in
lemma Plays.tone (w : t ∈ p.Plays) :
    tone t = beat t • (p.sign • p.song.cmd (p.sign * play t)) := by
  cases p
  · rw [Playback.tone_disk w]
    simp [song, sign]
  · rw [Playback.tone_neck w]
    simp [song, sign]

variable [HarmTheory] [HarmCol]

/-- Cartesian model is as intended in this region. -/
lemma model_eq (w : t ∈ p.Plays) (h : Aboard (watch t x)) :
    model Sea.cap t x = beat t • cart (p.F (play t)) (whirl (play t)) x := by
  rw [model, field_pair, Plays.tone w, fieldPoly_eval_smul, ← raw, mul_assoc]
  change _ + (beat t * (clock (play t) * Rc)) • _ = _
  rw [mul_smul, cap_pair h.toZone, F_raw]
  have a : RegularAt (p.raw (play t)) (cyl x) := (p.raw_regular _).regAt univ_mem
  have b : RegularAt (stroke (play t)) (cyl x) := (stroke_cost h.toZone h.clock).reg
  unfold cart
  rw [polar_smul, polar_add, polar_smul, wind_add a b, wind_mul a, drift_add a b, drift_mul a]
  simp [mul_add]

lemma model_dirDerivWithin (w : t ∈ p.Plays) (h : Aboard (watch t x)) (m) :
    dirDerivWithin univ m (model Sea.cap t) x =
      beat t • lineCart (p.F (play t)) (whirl (play t)) x m := by
  refine (cds_congr_nhds ((aboard_locally h).mono fun _ h => model_eq w h) [m]).trans ?_
  have a : RegularAt (p.F (play t)) (cyl x) := (p.F_cost h).reg
  have b : RegularAt (whirl (play t)) (cyl x) := (whirl_cost h).reg
  exact ((HasRegularDerivAlongAt.const (beat t)).smul (cart_cd a b m)).eqn.trans (by simp)

end Part

end

/-! ## Projected variations with disturbances -/

lemma error_price : error Sea.degree < ‖fee⁻¹ ^ 950‖ := by
  rw [fee, wall, crossing, pow_n, ← cpowN_neg, pow_n, norm_cpowN]
  apply Real.exp_lt_exp.mpr
  push_cast
  nlinarith [Sea.pos]

section
variable [Tempo]

/-- Read frame including suppressed transverse energy. -/
def pack (t : 𝓡) (x m : AsymptoticVector3) : Frame :=
  (watch t x, project x m, fee⁻¹ ^ 100 * area m)

def dotPack (t : 𝓡) (x m dx dm : AsymptoticVector3) : Frame :=
  (dotWatch t x dx, dotProjected x m dx dm, fee⁻¹ ^ 100 * dArea m dm)

def readPack (w : 𝓡 × AsymptoticVector3 × AsymptoticVector3) := pack w.1 w.2.1 w.2.2

lemma read_regular : Regular readPack :=
  (watch_regular.after (RegularOn.id.fst.prod RegularOn.id.snd.fst)).prod
    (.prod (by unfold project dArea; fun_prop) (.mul (.const _) (Asymptotic.RegOn.area RegularOn.id.snd.snd)))

lemma read_cd (t x m dx dm) :
    HasRegularDerivAlongAt (t, x, m) (1, dx, dm) readPack (dotPack t x m dx dm) := by
  have i := HasRegularDerivAlongAt.id (x := (t, x, m)) (v := ((1 : 𝓡), dx, dm))
  exact ((watch_cd t x dx).comp
    (f := fun w : 𝓡 × AsymptoticVector3 × AsymptoticVector3 => (w.1, w.2.1))
    (i.fst.prod i.snd.fst)).prod
    (.prod ((project_cd x m dx dm).comp (f := Prod.snd) i.snd)
      (((HasRegularDerivAlongAt.const _).mul (Asymptotic.CDAt.area i.snd.snd)).of_eq
        (by rw [zero_mul, zero_add])))

lemma pack_nn (t x m) : 0 ≤ (pack t x m).sw :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr fee_pos.le) _) (area_nonneg _)

variable [Session]

/-- Energy still controls variation up to polynomial loss. -/
lemma pack_price (t x m) :
    0 ≤ (pack t x m).crude ∧
    cmag m ^ 2 ≼ₐ fee ^ 100 * (pack t x m).crude ∧
    (project x m).1 ^ 2 ≼ₐ (pack t x m).crude ∧
    (project x m).2 ^ 2 ≼ₐ (pack t x m).crude := by
  obtain ⟨a, i, j, k⟩ := Frame.powers (pack_nn t x m)
  refine ⟨a, ?_, i, j⟩
  change m 2 ^ 2 ≼ₐ _ at j
  change fee⁻¹ ^ 100 * area m ≼ₐ _ at k
  ctrop [j, k, costs, x_cost m]

namespace Part

variable {p : Part} {t : 𝓡} {x m dx dm : AsymptoticVector3}

lemma space_price (h : Aboard (watch t x)) : cmag x ≼ₐ fee := by
  have r : ζ * rad (cyl x) ≺ₐ wall := h.within.1
  ctrop [r, cyl_bill x, costs]

lemma pack_upper (h : Aboard (watch t x)) (m) :
    (pack t x m).crude ≼ₐ fee ^ 2 * cmag m ^ 2 := by
  dsimp [Frame.crude, Frame.mer, Frame.sw, pack, project, dArea, area]
  ctrop [space_price h, x_cost x, x_cost m, costs]

lemma small_grad (h : Aboard (watch t x)) {f}
    (hf : Gust (rad (cyl x)) (cyl x) f (fee ^ 4)) :
    D f (cyl x) (project x m) ≼ₐ fee ^ 4 * csqrt (pack t x m).crude :=
  hf.dir h.positive.ne' (by constructor <;> ctrop [pack_price t x m, rad_one (cyl_valid x)])

/-- Coupling via change in polar rates sees controlled meridian variation,
so we pay for only one factor of the expensive transverse component.
Hence this term will gain a power in suppressed energy. -/
lemma turn_err (p : Part) (h : Aboard (watch t x)) :
    dArea m (lineCart (p.F (play t)) (whirl (play t)) x m) -
      2 * drift (p.F (play t)) (cyl x) * area m ≼ₐ fee ^ 60 * (pack t x m).crude := by
  have f : Gust (rad (cyl x)) (cyl x) (p.F (play t)) (fee ^ 4) :=
    (p.F_cost h).raise (by ctrop [h.within, costs, bills h.valid])
  have a := small_grad (m := m) h (f := whirl (play t)) (whirl_cost (e := (play t, cyl x)) h)
  have ff := (f.second h.positive.ne').neg
  have d : Gust (rad (cyl x)) (cyl x) (drift (p.F (play t))) (fee ^ 4) := by
    unfold drift
    simp_rw [div_eq_mul_inv]
    exact (ff.mul (gust_const ..)).mono (show _ ≼ₐ _ by ctrop [rad_one (cyl_valid x)])
  rw [line_dot, add_sub_cancel_left, dArea, angular]
  ctrop [small_grad (m := m) h d, a, space_price h, x_cost x, x_cost m, pack_price t x m, costs]

lemma local_brake (h : Aboard (watch t x)) {v n : AsymptoticVector3}
    (a : dx = beat t • cart (p.F (play t)) (whirl (play t)) x + v)
    (b : dm = beat t • lineCart (p.F (play t)) (whirl (play t)) x m + n)
    (ev : cmag v ≼ₐ fee⁻¹ ^ 950)
    (en : cmag n ≼ₐ fee⁻¹ ^ 950 * cmag m) :
    p.Brake (pack t x m) (dotPack t x m dx dm) := by
  have px := pack_price t x m
  have rf : RegularAt (p.F (play t)) (cyl x) := (p.F_cost h).reg
  refine ⟨?_, pack_nn _ _ _, ?_, ?_⟩
  -- State velocity projects. Disturbances are cheap.
  · change p.Ride (watch t x) (dotWatch t x dx)
    refine ⟨h, beat_nonneg t, ?_⟩
    have e : p.miss (watch t x) (dotWatch t x dx) = project x v := by
      change project x dx - beat t • wind (p.F (play t)) (cyl x) = _
      rw [a, project_linear, cart_project _ rf, add_sub_cancel_left]
    rw [e, project, dArea]
    constructor <;> dsimp <;> ctrop [ev, space_price h, x_cost x, x_cost v, costs]
  -- Meridian variation. Only error from disturbances.
  · have rg : RegularAt (whirl (play t)) (cyl x) := (whirl_cost h).reg
    have e : p.merErr (pack t x m) (dotPack t x m dx dm) = dotProjected x m v n := by
      change dotProjected x m dx dm -
        beat t • matrix (p.F (play t)) (cyl x) (project x m) = _
      rw [a, b, dot_linear, line_project rf rg, add_sub_cancel_left]
    rw [e]
    simp only [dotProjected, project, dArea, Prod.fst_add, Prod.snd_add]
    constructor <;> ctrop [px, ev, en, space_price h, x_cost x, x_cost m, x_cost v, x_cost n, costs]
  -- Suppressed component. Use `turn_err`; separately pay disturbances.
  · change fee⁻¹ ^ 100 * dArea m dm -
      beat t * (2 * drift (p.F (play t)) (cyl x)) * (fee⁻¹ ^ 100 * area m) ≼ₐ
      (beat t + fee⁻¹ ^ 50) * fee⁻¹ ^ 35 * (pack t x m).crude
    rw [b]
    convert show fee⁻¹ ^ 100 * (beat t *
        (dArea m (lineCart (p.F (play t)) (whirl (play t)) x m) -
         2 * drift (p.F (play t)) (cyl x) * area m) + dArea m n) ≼ₐ _ from ?_ using 1
    · simp [dArea]; ring
    nth_rw 2 [dArea]
    ctrop [px, en, beat_nonneg t, x_cost m, x_cost n, p.turn_err (m := m) h, costs]

variable [HarmTheory] [HarmCol] [Track] [Playback]

/-- Passage under projection for the perturbed position and variation. -/
lemma pack_brake (w : t ∈ p.Plays) (h : Aboard (watch t x))
    (err : ‖dx - model Sea.cap t x‖ ≤ error Sea.degree)
    (lin : ‖dm - dirDerivWithin univ m (model Sea.cap t) x‖ ≤ error Sea.degree * ‖m‖) :
    p.Brake (pack t x m) (dotPack t x m dx dm) := by
  refine local_brake h (v := dx - model Sea.cap t x)
    (n := dm - dirDerivWithin univ m (model Sea.cap t) x)
    (by rw [model_eq w h, add_sub_cancel]) (by rw [model_dirDerivWithin w h, add_sub_cancel]) ?_ ?_
  · ctrop (mode := fine) [error_price, err, norm_cmag (dx - model Sea.cap t x)]
  · ctrop (mode := fine)
      [error_price, lin, norm_cmag (dm - dirDerivWithin univ m (model Sea.cap t) x),
      norm_cmag m]

lemma watch_ride (w : t ∈ p.Plays) (h : Aboard (watch t x))
    (err : ‖dx - model Sea.cap t x‖ ≤ error Sea.degree) :
    p.Ride (watch t x) (dotWatch t x dx) :=
  (pack_brake w h err (m := 0) (dm := 0) (by simp [dirDerivWithin_zero_dir])).toRide

end Part

end

variable [Session]

/-! ## Translating the initial condition -/

/-- Starting radius, stream budget and cone margin. -/
structure Seed (e : Event) : Prop extends Near e where
  tiny : rad e.2 < brink / 2
  budget : ‖bill e.2‖ ≤ ‖wall‖
  margin (p : Part) : Low (p.softY e)

omit [Params] [Sea] in
lemma low_strained {d} (hd : 1 / 2 ≤ d)
    {y : Pt} (hy : 0 ≤ y.1)
    (h : y.2 ≤ 0 ∨ y.2 ^ 2 ≤ (Session.high ^ 2 + y.1 / Session.cone) / 100) :
    Low (strain d y) := by
  have pos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  rcases h with h | h
  · exact .inl (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr pos).le h)
  rw [div_eq_mul_inv y.1, ← aperture] at h
  right
  simp only [limitCone, cone, strain, mul_pow]
  have dd : d⁻¹ ^ 2 ≤ 4 :=
    calc
      _ ≤ (1 / 2 : 𝓡)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr pos.le)
        (inv_anti₀ (by norm_num) hd) _
      _ = _ := by norm_num
  have a := mul_nonneg hy width.1.le
  linear_combination 8 * h + 2 * mul_le_mul_of_nonneg_right dd (sq_nonneg y.2)
    + mul_le_mul_of_nonneg_right hd a + 23 / 25 * sq_nonneg Session.high + 21 / 50 * a

lemma seeded [Tempo] {x} (h : Start Sea.degree x) (t) : Seed (watch t x) := by
  have u : ‖bill (cyl x)‖ ≤ ‖wall‖ := by
    rw [bill_pow, norm_pow]
    rcases le_total ‖x‖ 1 with a | a
    · exact (pow_le_one₀ (norm_nonneg _) (by
        ctrop (mode := fine) [cyl_bill x, norm_cmag x, a])).trans one_lt_wall.le
    · have b : ‖rad (cyl x)‖ ≤ ‖x‖ := by
        ctrop (mode := fine) [cyl_bill x, norm_cmag x, a]
      rw [wall, crossing, norm_cpowN]
      exact (pow_le_pow_left₀ (norm_nonneg _) b _).trans h.1
  have r : ‖rad (cyl x)‖ < ‖wall‖ := by
    ctrop (mode := fine) [u, bills (cyl_valid x), one_lt_wall]
  have s : rad (cyl x) < brink / 2 := by ctrop (mode := fine) [r, brink_norm, brink_pos]
  exact ⟨⟨aboard ⟨cyl_valid x, r.le⟩ _, s.le.trans (half_le_self brink_pos.le)⟩,
    s, u, fun p => low_strained (p.d_range _).1 (cyl_valid x) h.2⟩

lemma Seed.weight {e} (h : Seed e) (p : Part) :
    p.weight e ≺ₐ wall ^ 2 := by
  ctrop (mode := fine) [h.budget, p.weight_cost h.toAboard, ζ_small, costs]

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
