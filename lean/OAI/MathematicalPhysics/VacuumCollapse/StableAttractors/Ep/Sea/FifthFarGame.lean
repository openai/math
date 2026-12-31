module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo.FifthFarOptics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Path
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysCapture
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Adm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-! # Unwanted paths (Far.3): states and angles

Part of the proof of `Ep.pathCriterion`.

* `Along`: signed frequency of specified magnitude and direction.
  Pairings control null angles; three-wave
  interaction forces coalescence of directions.
* Carriers: openings (allowed as in Far.1) and tracks.
* Games (`Match`): fix either frequency mode. Characteristic states
  `State`, continuous legs `Trip`, full frequency `F` and residual
  `r` for any opening. `State.good_iff`: unified cap test.
* `Open.nearest`: small residual implies charge low or on a wave
  (track harmonic).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea

set_option autoImplicit false

open scoped EvRW VDom

open Purify FarGeo Far Filter Topology Kit
open scoped Accelerate

variable [Epoch]

def g : ℋ (X 4 → Mat 4) := ER.tensor g0
def B : ℋ (X 4 → Mat 4) := fun x => (g x).inv

abbrev Q := ℋ Charge
abbrev Vec := ℋ (X 4)

variable {q p : Q} {x : Vec}

/-! ## Null angles -/

section

def tip [Cur] (x : X 4) (d : X 3) := Ray.cov (g x) 0 d

/-- Null covector along this future direction, up to sign. -/
structure Along (x P : Vec) (d : ℋ (X 3)) (i : ℝ) : Prop where
  mag : K.Mag i P
  unit : Ev (len d = 1)
  prop : ∃ t : ℋ ℝ, Ev (P = t • tip x d)

variable {v y w : Vec} {d e : ℋ (X 3)} {i j k : ℝ}

omit [Epoch] in
lemma unit_mag (h : Ev (len d = 1)) : K.Mag 0 d := .of_len (by vdom [h])

omit [Epoch] in
lemma dir_unit (u : ℋ Scan.Node) (hu : Ev u.ok) : Ev (len u.dir = 1) :=
  hu.mono Scan.Node.len_dir

lemma cov_normalize (x : Vec) (u : ℋ Scan.Node) (hu : Ev u.ok) :
    Ev (Ray.cov (g x) 0 u.p = u.freq • tip x u.dir) := by
  evt [hu]
  simpa only [tip, mul_zero, Scan.Node.freq_smul_dir hu] using
    Ray.cov_dil (g x) 0 hu.pos.le u.dir

lemma Along.smul (h : Along x v d i) {r : ℋ ℝ} (a : K.Mag (j - i) r) (eq : Ev (w = r • v)) :
    Along x w d j := by
  obtain ⟨t, e⟩ := h.prop
  exact ⟨by vdom [eq, a, h.mag], h.unit, r * t, by evt [eq, e]; rw [eq, e, mul_smul]⟩

variable [LowBook]

lemma metric (x : Vec) : K.g.Sym ⊤ g x (fun _ => K.val ^ z) 1 :=
  (LowBook.sym x).clm ER.unpackCLM

lemma temporal : Ev (∀ x, TemporalAt 1 g x) := by
  refine Ev.forall_iff.mpr fun x => ?_
  evt [(metric x).uc 1 le_top, LowBook.temporal] with h f
  exact ⟨h, .of_forall f⟩

lemma adm (x : Vec) : K.g.Adm (g x) := by
  refine ⟨LowBook.temporal.mono fun t => t _, ?_⟩
  obtain ⟨C, b⟩ := LowBook.size
  exact .of_temporalSize_le (C := C) (b.mono fun m => m _)

lemma det (x : Vec) : Ev ((g x).det ≠ 0) :=
  (adm x).temporal.mono fun h => h.lorentz.det

lemma inv (x : Vec) : K.g.Sym ⊤ B x (fun _ => K.val ^ z) 1 :=
  (metric x).mat_inv (det x) (adm x).inv

lemma inv_bd (x : Vec) : K.Bd 0 (B x) := by vdom [(inv x).val]

lemma symm (x : Vec) : Ev (B x).Symm :=
  (adm x).temporal.mono fun t => t.lorentz.symm.inv

lemma tip_raised (x : Vec) (h : Ev (len d = 1)) :
    K.Mag 0 ((B x).mv (tip x d) 0) := by
  have t := adm x
  change K.Mag 0 (Ray.vel (g x) 0 d 0)
  vdom [unit_mag h, t.lo_vel d, (t.vel d).coord 0]

lemma tip_mag (x : Vec) (h : Ev (len d = 1)) : K.Mag 0 (tip x d) := by
  have t := adm x
  have e : Ev ((g x).mv (Ray.vel (g x) 0 d) = tip x d) := by
    evt [t.temporal] with ht; exact Ray.mv_vel ht _ _
  constructor
  · vdom [e, t.bd.mv (t.vel d), unit_mag h]
  · vdom [tip_raised x h, ((inv_bd x).dom_mv (tip x d)).coord 0]

lemma tip_lip (a : Ev (len d = 1)) (b : Ev (len e = 1))
    (met : K.Bd k (g x - g y)) (dir : K.Bd k (d - e)) :
    K.Bd k (tip x d - tip y e) := by
  unfold tip
  vdom [met, dir, ((adm x).direction_lip (adm y) (unit_mag a) (unit_mag b)).1]

lemma square_diff {v' : Vec}
    (m : K.Bd k (g x - g y))
    (h : K.Bd i v) (h' : K.Bd i v') (d : K.Bd (i + k) (v - v')) :
    K.Bd (2 * i + k) ((B x).bil v v - (B y).bil v' v') := by
  have delta : K.Bd _ (B x - B y) :=
    (inv_bd x).mat_inv_sub (inv_bd y) (det x) (det y) m
  have a := (inv_bd x).bil d h
  have b := (inv_bd x).bil h' d
  have c := delta.bil h' h'
  simp only [Mat.bil_sub_left] at a
  simp only [Mat.bil_sub_right] at b
  simp only [Mat.sub_bil] at c
  vdom [a, b, c]

namespace Along
open scoped Dominance
variable (h : Along x v d i)
include h

lemma line {t : ℋ ℝ} (eq : Ev (v = t • tip x d)) : K.Mag i t := by
  vdom [h.mag, tip_mag x h.unit, eq]

lemma coeff : ∃ t : ℋ ℝ, K.Mag i t ∧ Ev (v = t • tip x d) := by
  obtain ⟨t, e⟩ := h.prop
  exact ⟨t, h.line e, e⟩

lemma raised : K.Mag i ((B x).mv v 0) := by
  obtain ⟨t, m, e⟩ := h.coeff
  evrw [e]; simp only [Mat.mv_smul, Pi.smul_apply, smul_eq_mul]
  vdom [m, tip_raised x h.unit]

lemma null : Ev ((B x).bil v v = 0) := by
  obtain ⟨t, e⟩ := h.prop
  evt [e, (adm x).temporal] with e hg
  rw [e, Mat.bil_smul_left, Mat.bil_smul_right, B, tip,
    Ray.inv_bil_cov hg (Ray.radicand_nonneg hg le_rfl _)]
  simp

/-- Small pairing forces close directions (square root). -/
lemma angle (f : Along y w e j)
    (pair : K.Bd (i + j + 2 * k) ((B x).bil v w)) (met : K.Bd (2 * k) (g x - g y)) :
    K.Bd k (d - e) := by
  obtain ⟨t, m, a⟩ := h.coeff
  obtain ⟨s, n, b⟩ := f.coeff
  evrw [a, b] at pair
  simp only [Mat.bil_smul_left, Mat.bil_smul_right] at pair
  have q : K.Bd (2 * k) ((B x).bil (tip x d) (tip y e)) := by vdom [m, n, pair]
  have u := tip_lip f.unit f.unit met (by vdom [])
  have diff := (inv_bd x).bil (tip_mag x h.unit).bd u
  simp only [Mat.bil_sub_right] at diff
  have g : K.g.Dom (dist d e ^ 2) ((B x).bil (tip x d) (tip x e)) :=
    (adm x).bil_gap (h.unit.and f.unit)
  simp only [pow_two, dist_eq_norm] at g
  vdom [q, diff, g]

/-- Close directions give approximate proportionality. -/
lemma parallel (f : Along y w e j)
    (dir : K.Bd k (d - e)) (met : K.Bd k (g x - g y)) :
    ∃ r : ℋ ℝ, K.Mag (i - j) r ∧ K.Bd (i + k) (v - r • w) := by
  obtain ⟨t, m, a⟩ := h.coeff
  obtain ⟨s, n, b⟩ := f.coeff
  refine ⟨t / s, by dominance only [m, n], ?_⟩
  have u := tip_lip h.unit f.unit met dir
  have eq : Ev (v - (t / s) • w = t • (tip x d - tip y e)) := by
    evt [a, b, n.lo.ne_zero] with a b h
    rw [a, b, smul_smul, div_mul_cancel₀ _ h, smul_sub]
  vdom [eq, m, u]

lemma angle_line {c : ℋ ℝ} (f : Along y w e j)
    (line : K.Bd (j + 2 * k) (w - c • v)) (met : K.Bd (2 * k) (g x - g y)) :
    K.Bd k (d - e) := by
  apply h.angle f _ met
  have p := (inv_bd x).bil h.mag.bd line
  simp only [Mat.bil_sub_right, Mat.bil_smul_right] at p
  evrw [h.null] at p
  simpa [add_assoc] using p

lemma oriented {c : ℋ ℝ} (f : Along y w e j)
    (line : ¬ K.Lo j (w - c • v)) (met : ¬ K.Lo 0 (g x - g y)) :
    ¬ K.Lo 0 (d - e) := by
  obtain ⟨b, n, l⟩ := Scale.not_lo_iff.mp line
  obtain ⟨b', n', m⟩ := Scale.not_lo_iff.mp met
  have t := h.angle_line (k := (max (b - j) b') / 2) (c := c) f (by vdom [l]) (by vdom [m])
  vdom [t, n, n']

/-- Three-wave test: null + null ≈ null implies directions
coalesce (with square-root loss). The error is measured relative
to the *lower* frequency, which is why relative transfer matters
for kicks. -/
lemma three {u : Vec} (f : Along y w e j) (null : Ev ((B x).bil u u = 0))
    (low : j ≤ i) (cost : k ≤ 0) (met : K.Bd (2 * k) (g x - g y))
    (err : K.Bd (j + 2 * k) ((u - v) - w)) :
    K.Bd k (d - e) ∧ K.Bd (i + j + 2 * k) ((B x).bil v u) := by
  have sq := square_diff met (by vdom [err, f.mag, cost]) f.mag.bd err
  have id : Ev (2 * (B x).bil v u = -(B x).bil (u - v) (u - v)) := by
    evt [symm x, null, h.null] with m n q
    rw [Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_sub_right, n, q, m.bil u v]
    ring
  have pair : K.Bd (i + j + 2 * k) ((B x).bil v u) := by vdom [id, sq, f.null, low]
  refine ⟨h.angle f ?_ met, pair⟩
  have b := (inv_bd x).bil h.mag.bd err
  simp only [Mat.bil_sub_right] at b
  vdom [b, pair, h.null]

end Along

end

/-! ## Openings and tracks -/

def Open (q : Q) (x : Vec) := K.Allowed carrier q x

lemma low_open (x : Vec) : Open .lf x := FarGeo.low x

lemma grad_flip [Cur] (q : Charge) (x : X 4) :
    carrier.grad q.flip x = -carrier.grad q x := by
  funext i
  simp only [Carrier.grad, carrier_phase_flip, Pi.neg_apply]
  exact pd_neg _

def Small (n : ℋ ℤ) := tightWord n.natAbs

def freq [Cur] (n : ℤ) := n * K.val

variable {n : ℋ ℤ}

lemma small_zero : Small 0 := by intro _; evt []; simp

lemma Small.bd (h : Small n) : K.Bd 0 (n : ℋ ℝ) := tone_bd (tightWord.le h)

lemma freq_mag (h : Tone n) : K.Mag 1 (freq n) := by
  unfold freq
  vdom [Small.bd h.tight, tone_lo h.nonzero]

def course [Cur] (p : Port) (i : ℤ) (x : X 4) :=
  (Ray.dir ((duct p i).pose x)).2

variable {P : ℋ Port} {I : ℋ ℤ}

/-- Opening by a *nonzero* harmonic of this track. -/
structure OnWave (x : Vec) (q : Q) (P : ℋ Port) (I n : ℋ ℤ) : Prop where
  foot : Foot (-a) P I x
  eq : Ev (q = .harmonic P n)
  tone : Tone n

section
variable [Incidence]

lemma wave_germ (f : Foot (-a) P I x) (h : Small n) (eq : Ev (q = .harmonic P n)) :
    Ev (carrier.grad q =ᶠ[𝓝 x] fun y => freq n • (duct P I).cov y) := by
  rcases evsplit (n = 0) with z | z
  · evt [z, eq]
    simp only [eq, z, Charge.harmonic, grad_lf, freq, ite_true, Int.cast_zero, zero_mul, zero_smul]
    rfl
  evt [z, eq, f.grad ⟨z, h⟩] with z eq germ
  rw [eq, Charge.harmonic, ite_eq_right z]
  exact germ

lemma OnWave.grad (h : OnWave x q P I n) :
    Ev (carrier.grad q x = freq n • (duct P I).cov x) := by
  exact (wave_germ h.foot h.tone.tight h.eq).mono Filter.EventuallyEq.eq_of_nhds

lemma course_along {b : ℝ} (h : Strip b P I x) :
    Along x ((duct P I).cov x) (course P I x) 0 := by
  let u : ℋ Scan.Node := (x 0, (duct P I).pose x)
  have e : Ev ((duct P I).cov x = Ray.cov (g x) 0 u.p) := by
    evt [h.sound.works, h.inside.eq] with w r
    change _ = Ray.cov (ER.tensor g0 x) 0 ((duct P I).cov x).tail
    simpa [Ray.momentum, Duct.cyl, Duct.pose, r, Ray.event] using w.cov
  have fr := h.sound.freq.lo.ne_zero
  evrw [h.inside.eq] at fr
  change Ev (len u.p ≠ 0) at fr
  have v : Ev u.ok := fr.mono fun f => (len_nonneg u.p).lt_of_ne f.symm
  exact ⟨h.cov, dir_unit u v, u.freq, by evrw [e]; exact cov_normalize x u v⟩

lemma OnWave.along (h : OnWave x q P I n) :
    Along x (carrier.grad q x) (course P I x) 1 := by
  exact (course_along h.foot.toStrip).smul (by simpa using freq_mag h.tone) h.grad

end

section
open scoped Price
variable [Ladder] [SetUp]

lemma Open.grad (h : Open q x) : K.Bd 1 (carrier.grad q x) := by
  vdom [(active_grad (live h)).val]

lemma Open.unique (h : Open q x) (f : Open p x)
    (small : ¬ K.Lo 1 (carrier.grad q x - carrier.grad p x)) :
    Ev (q = p) := (evsplit _).resolve_right (fun ne => small (active_sep (live h) (live f) ne))

lemma Open.mag (h : Open q x) (ne : Ev (q ≠ Charge.lf)) :
    K.Mag 1 (carrier.grad q x) := by
  refine ⟨h.grad, ?_⟩
  simpa only [grad_lf, Pi.zero_apply, sub_zero] using active_sep (live h) (live (low_open x)) ne

lemma Open.cases (o : Open q x) :
    Ev (q = .lf) ∨ (∃ P I n, OnWave x q P I n) ∨
      K.Lo 2 ((B x).bil (carrier.grad q x) (carrier.grad q x)) ∧
      ∃ v j, Spot (-a) v j x := by
  unfold Open at o
  rcases split_charge q with h | ⟨p, n, e⟩ | ⟨v, w, e⟩
  · exact .inl h
  · evrw [e] at o
    obtain ⟨I, f⟩ := allowed_copy o
    refine .inr (.inl ⟨p, I, n, f.foot (by price only), ?_, tone o⟩)
    evt [e, (tone o).nonzero] with e h; rwa [Charge.harmonic, ite_eq_right h]
  · evrw [e] at o
    obtain ⟨I, f⟩ := allowed_copy o
    exact .inr (.inr ⟨by evrw [e]; exact mixed_gap o, v, I, f.spot⟩)

end

/-! ## Games and states -/

/-- Geometry and scanner inputs. -/
class Season : Prop where
  stage : SetUp
  low : LowBook
  rims : Rims
  capture : Scan.Capture
  rates : Scan.Rates
  knots : Scan.Knots
  scanner : Scan.Scanner
  /-- Where to apply the scanner's print-axis tests. -/
  axis (l : ℋ Bool) (i : ℋ ℤ) :
    Ev (nominal (.print l) i = station.mark.x (printTime l + mark i))

attribute [instance] Season.stage Season.low
  Season.capture Season.rates Season.scanner Season.knots

/-- Fix a game, for analysis under our scanner/geometry hypotheses
and the standard ladder condition. Latter as a parameter (not
otherwise used here: we include it intentionally in the context
for the game, so `price` can always access the bounds).
Like `Epoch`, this is for a single local instance (construct it at
the call site, in Criterion). -/
class Match [Ladder] extends Season where
  zone : ℋ (Set (X 4))
  sub : Ev (zone ⊆ work 30)
  cap : ℝ
  mode : Test

variable [Ladder] [Match]

abbrev mode := Match.mode

abbrev game : Game Charge := ⟨K, carrier, g, Match.zone, Match.cap⟩

lemma mode_cases : mode = .coarse ∨ mode = .fine := by cases mode <;> simp

lemma target : 0.05 ≤ mode.target ∧ mode.target ≤ 0.92 := by
  cases mode <;> norm_num [Test.target]

lemma d_lb : 0.01 ≤ mode.d := by cases mode <;> norm_num [Test.d]

abbrev ceiling := max 1 (game.cap mode + 0.001)

/-- Distinguished opening `q`, residual `ξ`; full covector null
with a definite orientation. -/
structure State extends Node Charge where
  sign : ℝ
  abs_sign : |sign| = 1
  ok : game.Admissible mode toNode
  cov : Ev (let f := ξ + carrier.grad q x; sign • f =
    Ray.cov (g x) 0 (sign • X.tail f))
  ne : Ev (sign • X.tail (ξ + carrier.grad q x) ≠ 0)

namespace State
variable (s : State)

def F : Vec := s.ξ + carrier.grad s.q s.x
def r [Cur] (q : Charge) : X 4 := s.F - carrier.grad q s.x
def node : ℋ Scan.Node := Scan.Node.mk s.x (s.sign • X.tail s.F)
def dir : ℋ (X 3) := s.node.dir

def Good : Prop := game.Good mode s.toNode

lemma openQ : Open s.q s.x := s.ok.allowed

lemma lf (h : mode = .coarse) : Ev (s.q = .lf) := s.ok.label h

lemma full_lf (h : Ev (s.q = .lf)) : Ev (s.F = s.ξ) := by
  evt [h]; simp only [F, h, grad_lf, Pi.zero_apply, add_zero]

lemma own : Ev (s.r s.q = s.ξ) := by evt []; simp [r, F]
lemma zero : Ev (s.r .lf = s.F) := by evt []; simp [r, grad_lf]

lemma fine (h : mode = .fine) : K.Bd 0.921 s.ξ := by
  have m := s.ok.hi
  rw [h] at m
  exact m.mono (by norm_num [Game.cap])

/-- Candidate residual that, in fine mode, must be distinguished
if tiny (below carrier size). Works even for certain virtual
residuals (see Current). -/
def Valid (v : Vec) := mode = .fine → (¬ K.Lo 1 v) → Ev (v = s.ξ)

lemma valid_r (o : Open q s.x) : s.Valid (s.r q) := by
  intro e tiny
  unfold r F at tiny
  have eq := s.openQ.unique o (by vdom [tiny, s.fine e])
  evt [eq, s.own] with a b; rwa [← a]

/-- Both tests: some opening achieves the target. -/
lemma good_iff : s.Good ↔ ∃ q : Q, Open q s.x ∧ K.Bd mode.target (s.r q) := by
  unfold Good
  cases h : mode with
  | coarse =>
    unfold r
    have e := s.full_lf (s.lf h)
    unfold Game.Good
    refine exists_congr fun q => and_congr_right fun _ => ?_
    evrw [e]
    rfl
  | fine =>
    constructor
    · exact fun b => ⟨_, s.openQ, by evrw [s.own]; exact b⟩
    · rintro ⟨q, o, b⟩
      change K.Bd 0.05 _ at b
      evrw [s.valid_r o h (by vdom [b])] at b
      exact b

lemma bad_lo (bad : ¬ s.Good) (o : Open q s.x) : K.Lo mode.target (s.r q) := by
  by_contra m
  exact bad (s.good_iff.mpr ⟨q, o, by vdom [m]⟩)

lemma fine_of (ne : ¬ Ev (s.q = .lf)) : mode = .fine :=
  mode_cases.resolve_left (fun h => ne (s.lf h))

lemma floor : K.Lo (mode.target - 0.001) s.F := by
  rcases evsplit (s.q = Charge.lf) with e | n
  · evrw [s.full_lf e]; exact s.ok.lo
  have h := s.fine_of (Ev.not_iff.mp n)
  unfold F
  vdom [s.openQ.mag n, s.fine h, target]

lemma hi : K.Bd ceiling s.F := by
  unfold ceiling F
  have hi : K.Bd (game.cap mode + 0.001) s.ξ := s.ok.hi
  vdom [s.openQ.grad, hi]

/-- Exponent of full frequency (as opposed to the residual). -/
def level : ℝ := (s.hi.modt.mag s.floor.not_negl).choose
lemma mag : K.Mag s.level s.F := (s.hi.modt.mag s.floor.not_negl).choose_spec
lemma levels : 0 ≤ s.level ∧ s.level ≤ ceiling := by
  constructor
  · vdom [s.floor, s.mag, target]
  · vdom [s.mag, s.hi]

lemma region : Ev (s.x ∈ work 30) := by
  have m : Ev (s.x ∈ Match.zone) := s.ok.inside
  evt [m, Match.sub] with m sub; exact sub m

lemma node_ok : Ev s.node.ok := by evt [s.ne] with h; exact Scan.Node.ok_iff.mpr h

lemma point : Ev (s.node.pt = s.x) := Ev.all (Scan.Node.pt_mk ..)

lemma normal :
    Ev (s.F = (s.sign * s.node.freq) • tip s.x s.node.dir) := by
  have e : Ev (s.sign • s.F = Ray.cov (g s.x) 0 s.node.p) := s.cov
  evt [e, cov_normalize s.x s.node s.node_ok] with e f
  rw [mul_smul, ← f, ← e, smul_smul, ← pow_two, ← sq_abs, s.abs_sign, one_pow, one_smul]

lemma along : Along s.x s.F s.dir s.level :=
  ⟨s.mag, dir_unit _ s.node_ok, _, s.normal⟩

lemma frequency : K.Mag s.level s.node.freq := by
  vdom [s.along.line s.normal, s.abs_sign]

/-- Residual to a possibly virtual wave at signed frequency w. -/
def off [Cur] (d : Duct) (w : ℝ) := s.F - w • d.cov s.x

end State

variable {s : State}

lemma wave_off (f : Foot (-a) P I s.x) (h : Small n) (eq : Ev (q = .harmonic P n)) :
    Ev (s.r q = s.off (duct P I) (freq n)) := by
  evt [wave_germ f h eq] with g
  rw [State.r, g.eq_of_nhds]
  rfl

/-- By mixed gap. -/
lemma Open.nearest (o : Open q s.x) (b : ¬ K.Lo 1 (s.r q)) :
    Ev (q = .lf) ∨ ∃ P I n, OnWave s.x q P I n := by
  rcases o.cases with f | h | ⟨m, -⟩
  · exact .inl f
  · exact .inr h
  exfalso
  unfold State.r at b
  obtain ⟨k, n, d⟩ := Scale.not_lo_iff.mp b
  have e := square_diff (x := s.x) (y := s.x) (v := s.F) (k := k - 1)
    (by vdom []) (by vdom [b, o.grad]) o.grad (by vdom [d])
  vdom [e, m, n, s.along.null]

/-- Leg of approximately free travel. -/
structure Trip extends Purify.Leg Charge where
  free : game.Free mode toLeg

namespace Trip
variable (L : Trip)

abbrev In (t : ℋ ℝ) := Ev (t ∈ Set.Icc L.a L.b)
lemma left : L.In L.a := L.free.le.mono Set.left_mem_Icc.mpr
lemma right : L.In L.b := L.free.le.mono Set.right_mem_Icc.mpr

variable {t : ℋ ℝ}

def here (ht : L.In t) : State :=
  let v := L.free.valid t ht
  ⟨_, L.sign, by rcases L.free.sign with h | h <;> rw [h] <;> norm_num, v.ok, v.cov, v.ne⟩

lemma time (ht : L.In t) : Ev ((L.here ht).time = t) := (L.free.valid t ht).time

def first := L.here L.left
def last := L.here L.right

end Trip

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea
