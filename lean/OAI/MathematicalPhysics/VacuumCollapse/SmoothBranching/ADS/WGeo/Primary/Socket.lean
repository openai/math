module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Front
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Balance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemBudOps

/-!
# Tracks in primary KT

Part of reflecting proof, ADS §H. At our equilibrium, the membrane
technology gives invertibility for the KT system. We want a different
linear inverse, with modified constraints and radial compensation.
Here we set up intermediate systems.

* `wire`: KT system.
* `cable`: the gradient part of the output (includes columns).
* The constraint slots of the output give energy, pin and phase readings.
  We'll say they are on track if compatible with some infinitesimal pose
  motion and fixed phase slice. We can then read that pose velocity.
* Unknowns: `Frame` (basic restrictions like axiality), `Rail`
  (also output on track), `Safe` (also pose velocity zero).
* We'll invert for cable and (linearized) miss on the safe sector,
  then also allow true pose derivatives to meet all the restrictions.

Includes bookkeeping, sector linearity, slice identities and closure.

Solving on the safe sector:

* For given cable and scalar field, we have the KT inverse.
* To prescribe linearized miss instead, include a feedback of
  field to field via KT inverse then linearized compensator.
* That feedback contracts. In fact, KT-forcing by field contributes
  just carrier forcing by a density operator, so the KT response of
  packets is controlled using the stronger carrier estimate of
  `PrimeKT`. It is itself carrier-only, and has zero energy
  variations. So we get the gain of equal-energy cancellation in
  the linearized compensator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
open ZoomCalc Wave Wave.Mem Pack

-- Shared assumptions throughout these internal lemmas.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Through]
  [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
  [KIPTheory] [FitTheory] [PoseTheory]
  [UniformPair] [Preset] [PresetOK] [WeatherTheory]
variable [QuadTheory] [SobTheory] [CLogTheory]
  [AFTheory] [WeaveTheory] [Kinematics] [TubeTheory] [MomentTheory] [RibbonTheory]
  [SingleTheory] [WardLaw] [ThroughTheory]
open Wave.SingleTheory Pose
variable {p : Pose} {w : ℝ} {x y : Sheaf}

variable [CellarTheory] [HighCellarTheory] [FrontTheory] [BalanceTheory] [CrossingTheory]
variable [Prime] [Selection] [PrimeLaws] [PrimeOK] [PrimeKT]

open WGeo.Prime hiding delta
open Selection
variable {a b : Aux}

/-! ## Environment -/

lemma prime_seated : Seated pose stem :=
  cell_eq ▸ seated tuned.valid

lemma Range.perfect (hw : Range w) : stem.Perfect true w :=
  PrimeKT.perfect.up hw.1 hw.2

lemma Range.ex (hw : Range w) : stem.Exam false w :=
  CellarTheory.exam hw.perfect.toReady le_top

lemma Range.kit (hw : Range w) : stem.Kit true false false w :=
  hw.perfect.atKit le_top le_rfl

lemma Range.group (hw : Range w) : Bud.Sky stem.can false w :=
  CellarTheory.sky hw.perfect.deck le_top

lemma Range.tests (hw : Range w) : stem.ColumnTests false w :=
  WardLaw.tests hw.perfect.toReady le_top

lemma Range.variations (hw : Range w) : stem.Variations false w :=
  HighCellarTheory.variations hw.perfect.toReady le_top

lemma Range.nice (hw : Range w) : Nice pose w stem.X :=
  (posed_nice tuned.valid posed_prime).widen hw hw.1

lemma Range.here (hw : Range w) : Here pose w := ⟨tuned.valid, hw⟩

abbrev Fit := Sheaf.Fits stem.can false
abbrev BFit := Bud.Fits stem.can false
abbrev AFit := Aux.Fits stem.can false

lemma Range.test (hw : Range w) (hx : Fit w x) : Test pose w x :=
  hw.here.test (PrimeLaws.can ▸ hx)

lemma Test.fit (hx : Test pose w x) : Fit w x := by rw [Fit, PrimeLaws.can]; exact hx.fits

lemma active (i) : stem.Active i ↔ i ∈ Set.range clr := by
  rw [Stem.Active, PrimeLaws.can, PoseTheory.active]

lemma active_clr (e) : stem.Active (clr e) := (active _).mpr ⟨_, rfl⟩

lemma pin_first : stem.Pin 1 := PrimeKT.perfect.pin_one

lemma peg_first : peg 0 = 1 := PoseTheory.first

lemma log_ne : logPlume ≠ 0 := by
  rw [PoseTheory.logPlume_eq]
  exact mul_ne_zero ((map_ne_zero _).mpr positive_base.ne') K.logSize_pos.ne'

/-! ## Wire -/

def wire := stem.ktMap

def cable (a : Aux) := (wire a).y.X

lemma cable_eq (a) : cable a = stem.dG a.y + stem.cols a := rfl

lemma wire_add (hw : Range w) (ha : AFit w a) (hb : AFit w b) :
    wire (a+b) = wire a + wire b :=
  hw.ex.out_add false ha hb

lemma wire_smul (hw : Range w) (ha : AFit w a) (t : K) :
    wire (t • a) = t • wire a :=
  hw.ex.out_smul false ha t

lemma wire_neg (hw : Range w) (ha : AFit w a) : wire (-a) = -wire a := by
  simpa using wire_smul hw ha (-1)

lemma wire_sub (hw : Range w) (ha : AFit w a) (hb : AFit w b) :
    wire (a-b) = wire a - wire b := by
  rw [sub_eq_add_neg, wire_add hw ha hb.neg, wire_neg hw hb, ←sub_eq_add_neg]

lemma wire_zero : wire 0 = 0 := by simpa using wire_smul range_base (a:=0) .zero 0

lemma wire_fit (hw : Range w) (ha : AFit w a) : AFit w (wire a) :=
  hw.ex.out false ha

lemma wire_price (hw : Range w) (ha : AFit w a) {q} (hq : Price q a) :
    Price (q - c 27) (wire a) :=
  hw.ex.out_price false ha hq

lemma wire_limit (hw : Range w) {s : ℕ → Aux} (hs : ∀ n, AFit w (s n)) (ha : AFit w a)
    (h : Convs s a) : Convs (fun n => wire (s n)) (wire a) :=
  fun q => (h (q+c 27)).mono fun n hn => by
    rw [←wire_sub hw (hs n) ha]
    simpa only [add_sub_cancel_right] using wire_price hw ((hs n).sub ha) hn

open Classical in
lemma wire_slots (a i) :
    (wire a).y.nu i = (if stem.Active i then stem.dEars a.y i else a.y.nu i) ∧
    (wire a).geo i = (if stem.Pin i then stem.dPins a.y i else a.geo i) ∧
    (wire a).phase i = (if stem.Active i then stem.phaseTest a.y.X i else a.phase i) :=
  ⟨rfl, rfl, rfl⟩

lemma ear_wire (a e) : (wire a).y.nu (clr e) = stem.dEars a.y (clr e) :=
  (wire_slots ..).1.trans (ite_eq_left (active_clr _))

/-! ## Slots on track -/

def heading : Aux →ₗ[K] Pose where
  toFun a := (fun i => a.geo (peg i) 0, fun i => a.y.nu (clr (minor i)) * (logPlume / mass i))
  map_add' _ _ := Prod.ext rfl (funext fun _ => add_mul ..)
  map_smul' _ _ := Prod.ext rfl (funext fun _ => mul_assoc ..)

structure Slack (a : Aux) : Prop where
  vacant (i) : ¬stem.Active i → a.y.nu i = 0
  mass (i) : a.y.nu (clr (major i)) + a.y.nu (clr (minor i)) = 0
  scale (i k) : k ≠ 0 → a.geo i k = 0
  blank (i) : ¬stem.Pin i → a.geo i = 0

structure Track (a : Aux) : Prop extends Slack a where
  phase : a.phase = 0

structure Mask (a : Aux) : Prop extends Track a where
  first : a.geo 1 0 = 0

lemma Slack.add (ha : Slack a) (hb : Slack b) : Slack (a+b) where
  vacant i h := by simp [ha.vacant i h, hb.vacant i h]
  mass i := by
    simp only [Aux.add_y, Bud.add_nu, Pi.add_apply]
    rw [add_add_add_comm, ha.mass, hb.mass, zero_add]
  scale i k h := by simp [ha.scale i k h, hb.scale i k h]
  blank i h := by simp [ha.blank i h, hb.blank i h]

lemma Track.add (ha : Track a) (hb : Track b) : Track (a+b) :=
  ⟨ha.toSlack.add hb.toSlack, by simp [ha.phase, hb.phase]⟩

lemma Mask.add (ha : Mask a) (hb : Mask b) : Mask (a+b) :=
  ⟨ha.toTrack.add hb.toTrack, by simp [ha.first, hb.first]⟩

lemma Slack.smul (ha : Slack a) (t : K) : Slack (t • a) where
  vacant i h := by simp [ha.vacant i h]
  mass i := by simp [←mul_add, ha.mass]
  scale i k h := by simp [ha.scale i k h]
  blank i h := by simp [ha.blank i h]

lemma Track.smul (ha : Track a) (t : K) : Track (t • a) :=
  ⟨ha.toSlack.smul _, by simp [ha.phase]⟩

lemma Mask.smul (ha : Mask a) (t : K) : Mask (t • a) :=
  ⟨ha.toTrack.smul _, by simp [ha.first]⟩

lemma slack_still_iff : Slack a ∧ heading a = 0 ↔ a.y.nu = 0 ∧ a.geo = 0 := by
  constructor
  · rintro ⟨h, e⟩
    have he i : a.y.nu (clr (minor i)) = 0 :=
      (mul_eq_zero.mp (congrFun (congrArg Prod.snd e) i)).resolve_right
        (div_ne_zero log_ne (PoseTheory.mass_pos i).ne')
    constructor
    · funext j
      by_cases hj : stem.Active j
      · obtain ⟨⟨i, _|_⟩, rfl⟩ := (active _).mp hj
        · simpa [he, major] using h.mass i
        exact he i
      exact h.vacant _ hj
    · funext j
      by_cases hj : stem.Pin j
      · obtain ⟨i, rfl⟩ := (prime_seated.pin _).mp hj
        funext k
        rcases eq_or_ne k 0 with rfl|hk
        · exact congrFun (congrArg Prod.fst e) i
        exact h.scale _ k hk
      exact h.blank _ hj
  · rintro ⟨h, g⟩
    exact ⟨⟨by simp [h], by simp [h], by simp [g], by simp [g]⟩, by simp [heading, h, g];rfl⟩

lemma track_still_iff : Track a ∧ heading a = 0 ↔ a.y.nu = 0 ∧ a.geo = 0 ∧ a.phase = 0 :=
  ⟨fun ⟨h, e⟩ => let ⟨g, k⟩ := slack_still_iff.mp ⟨h.toSlack, e⟩;⟨g, k, h.phase⟩,
   fun ⟨g, k, p⟩ => let ⟨h, e⟩ := slack_still_iff.mpr ⟨g, k⟩;⟨⟨h, p⟩, e⟩⟩

lemma Mask.zero : Mask 0 := ⟨(track_still_iff.mpr ⟨rfl, rfl, rfl⟩).1, rfl⟩

lemma heading₀ (a : Aux) : (heading a).1 0 = a.geo 1 0 :=
  congrArg (fun i => a.geo i 0) peg_first

open Filter in
lemma Mask.limit {s} (h : Convs s a) (hs : ∀ n, Mask (s n)) : Mask a := by
  have g := (Aux.eye_geo.convs h).limZ
  have u := (Bud.eye_nu.convs (Aux.eye_y.convs h)).limZ
  exact {
    vacant i hi := ((u.apply i).congr (.of_forall fun n => (hs n).vacant _ hi)).uniq (.const 0)
    mass i := (((u.apply _).add (u.apply _)).congr (.of_forall fun n => (hs n).mass i)).uniq (.const 0)
    blank i hi := ((g.apply i).congr (.of_forall fun n => (hs n).blank _ hi)).uniq (.const 0)
    scale i k hk := (((g.apply i).apply k).congr (.of_forall fun n => (hs n).scale _ _ hk)).uniq (.const 0)
    first := (((g.apply 1).apply 0).congr (.of_forall fun n => (hs n).first)).uniq (.const 0)
    phase := ((Aux.eye_phase.convs h).limZ.congr (.of_forall fun n => (hs n).phase)).uniq (.const 0)
  }

/-! ## Slice -/

structure Tidy (a : Aux) : Prop where
  geo (i) : ¬stem.Pin i → a.geo i = 0
  phase (i) : ¬stem.Active i → a.phase i = 0

lemma tidy (h : Track (wire a)) : Tidy a where
  geo i hi := by simpa only [(wire_slots a i).2.1, ite_eq_right hi] using h.blank _ hi
  phase i hi := by simpa only [(wire_slots a i).2.2, ite_eq_right hi, Pi.zero_apply] using congrFun h.phase i

lemma ear_delta (hla : a.y.lam = 0) :
    stem.dEars (Prime.delta a.y.X a.y.nu) = stem.dEars a.y :=
  difZ_congr_line (.of_forall fun _ => by
    funext i
    simp only [Stem.ears, Stem.put, Bud.σ, Stem.wave, Bud.add_lam, Bud.smul_lam, hla]; rfl)

lemma pin_delta (a : Aux) : stem.dPins (Prime.delta a.y.X a.y.nu) = stem.dPins a.y :=
  difZ_congr_line (.of_forall fun _ => rfl)

lemma Tidy.phase_wire (h : Tidy a) : (wire a).phase = stem.phaseTest a.y.X := by
  funext i
  rw [(wire_slots ..).2.2]
  split
  · rfl
  · rename_i hi
    rw [h.phase i hi]
    simp [Stem.phaseTest, Stem.phCol, hi]

lemma Tidy.geo_wire (h : Tidy a) (hw : Range w) (ha : AFit w a) :
    (wire a).geo = stem.dPins (Prime.delta a.y.X a.y.nu) := by
  rw [pin_delta]
  funext i
  rw [(wire_slots ..).2.1]
  split
  · rfl
  · rename_i hi
    rw [h.geo i hi]
    funext k
    rw [←hw.tests.dPins ha]
    simp [Stem.geoCol, hi, budPair_bilinear.zero_left]

lemma mask_iff (hw : Range w) (ha : AFit w a) (hl : a.y.lam = 0) (h : Tidy a) :
    Mask (wire a) ↔ slice a.y.X a.y.nu := by
  constructor
  · intro g
    exact {
      phase := h.phase_wire ▸ g.phase
      ears i := by rw [ear_delta hl, ←ear_wire, ←ear_wire]; exact g.mass i
      time := h.geo_wire hw ha ▸ g.first
      space := h.geo_wire hw ha ▸ g.scale
      inactive i hi := by simpa only [(wire_slots a i).1, ite_eq_right hi] using g.vacant i hi
    }
  · intro g
    exact {
      vacant i hi := by rw [(wire_slots ..).1, ite_eq_right hi, g.inactive i hi]
      mass i := by rw [ear_wire, ear_wire, ←ear_delta hl]; exact g.ears i
      scale := h.geo_wire hw ha ▸ g.space
      blank i hi := by rw [(wire_slots ..).2.1, ite_eq_right hi, h.geo i hi]
      phase := h.phase_wire ▸ g.phase
      first := h.geo_wire hw ha ▸ g.time
    }

private def part0 (x : Sheaf) (u : Word) : Aux := ⟨Prime.delta x u, 0, 0⟩

private lemma part_fit (hx : Fit w x) (u) : AFit w (part0 x u) :=
  ⟨.zero, .zero, hx⟩

variable {r s : Word}

private lemma part_mask (hw : Range w) (hx : Fit w x) :
    Mask (wire (part0 x r)) ↔ slice x r :=
  mask_iff hw (part_fit hx _) rfl ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma slice_zero : slice 0 0 := by
  refine (part_mask range_base .zero).mp ?_
  rw [show part0 0 0 = 0 from rfl, wire_zero]
  exact .zero

lemma slice_add (hw : Range w) (hx : Fit w x) (hy : Fit w y)
    (h : slice x r) (g : slice y s) : slice (x+y) (r+s) := by
  have eq : part0 (x+y) (r+s) = part0 x r + part0 y s := by
    apply Aux.ext; apply Bud.ext
    all_goals simp [part0, Prime.delta]
  rw [←part_mask hw (hx.add hy), eq, wire_add hw (part_fit hx _) (part_fit hy _)]
  exact ((part_mask hw hx).mpr h).add ((part_mask hw hy).mpr g)

lemma slice_smul (hw : Range w) (hx : Fit w x) (t : K)
    (h : slice x r) : slice (t • x) (t • r) := by
  have eq : part0 (t • x) (t • r) = t • part0 x r := by
    apply Aux.ext; apply Bud.ext
    all_goals simp [part0, Prime.delta]
  rw [←part_mask hw (hx.smul _), eq, wire_smul hw (part_fit hx _)]
  exact ((part_mask hw hx).mpr h).smul _

lemma slice_limit (hw : Range w) {x : ℕ → Sheaf} {r : ℕ → Word}
    (hx : ∀ n, Fit w (x n)) (hy : Fit w y) (hs : ∀ n, slice (x n) (r n))
    (cx : Convs x y) (cr : Convs r s) : slice y s := by
  have h : Convs (fun n => part0 (x n) (r n)) (part0 y s) := by
    intro q
    filter_upwards [cx q, cr q] with n hn h
    rw [Aux.price_iff, Bud.price_iff]
    simp [part0, Prime.delta, hn, h]
  exact (part_mask hw hy).mp (.limit
    (wire_limit hw (fun n => part_fit (hx n) _) (part_fit hy _) h)
    (fun n => (part_mask hw (hx n)).mpr (hs n)))

/-! ## Slice and mass -/

lemma sum_clr (f : Clr → K) (h : ∀ i, ¬stem.Active i → f i = 0) :
    ∑ i, f i = ∑ e, f (clr e) := by
  rw [←PoseTheory.sum_color]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Set.range clr
  · obtain ⟨e, rfl⟩ := hi
    rw [PoseTheory.color_clr]
  · rw [PoseTheory.color_off _ i hi]
    exact h i (mt (active _).mp hi)

open Classical in
lemma slice_mass (hw : Range w) {z : Bud}
    (hl : z.lam = 0) (hx : Fit w z.X) (h : slice z.X z.nu) :
    difZ Bud.σ stem.toBud z = 0 := by
  let u := Prime.delta z.X z.nu
  have e : difZ Bud.σ stem.toBud z = difZ Bud.σ stem.toBud u :=
    difZ_congr_line (.of_forall fun _ => by
      simp only [Bud.σ, Bud.add_lam, Bud.smul_lam, hl];rfl)
  have hu : BFit w u := part_fit hx z.nu
  rw [e, hw.ex.mass hu, show u.lam = 0 from rfl, zero_mul, add_zero]
  have hn : ¬stem.Active 0 := by rw [Stem.Active, PrimeLaws.can, no_sat]; simp
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), ite_eq_right hn, sub_zero,
    sum_clr _ (fun _ h => ite_eq_right h), Fintype.sum_prod_type]
  simp only [active_clr, ite_true, Fintype.sum_bool]
  exact Finset.sum_eq_zero fun i _ => (add_comm ..).trans (h.ears i)

/-! ## Tangent sectors -/

def backlight (a : Aux) := feedback stem.X a.y.X
def targetMiss (a : Aux) := difZ miss stem.toBud a.y
def breeze' (a : Aux) := difZ afWind stem.X a.y.X

structure Frame (w : ℝ) (a : Aux) : Prop where
  range : Range w
  fits : AFit w a
  lam : a.y.lam = 0
  speed : a.y.w = 0
  axial : Axial a.y.X
  mean : mean a.y.W = 0
  axial_W : KS2.Axial a.y.W
  tilt2 (i) : a.geo i 2 = 0
  tilt3 (i) : a.geo i 3 = 0

/-- Constraint slots of the wire are on track and read pose
velocity `p`. -/
structure Rail (w : ℝ) (p : Pose) (a : Aux) : Prop extends Frame w a where
  track : Track (wire a)
  read : heading (wire a) = p

abbrev Safe (w : ℝ) := Rail w 0

namespace Frame

lemma zero (hw : Range w) : Frame w 0 :=
  ⟨hw, .zero, rfl, rfl, axial_zero, mean_const 0, .const 0, fun _ => rfl, fun _ => rfl⟩

variable (ha : Frame w a)
include ha

lemma test : Test pose w a.y.X := ha.range.test ha.fits.X

lemma field_cap : Cap w (field a.y) :=
  (Cap.mk ha.fits.W ha.axial_W).sub (.const _)

lemma field_mean : Primary.mean (field a.y) = -a.y.b := by
  change Primary.mean (a.y.W - fun _ => a.y.b) = _
  rw [mean_sub, mean_const, ha.mean, zero_sub]

lemma field_free : free (field a.y) = a.y.W := by
  funext n
  rw [free, ha.field_mean]
  exact (sub_neg_eq_add ..).trans (sub_add_cancel ..)

lemma feedback_cap : Cap w (backlight a) :=
  ha.range.nice.feedback ha.test PrimeLaws.axial ha.axial

lemma miss : targetMiss a = field a.y - backlight a :=
  dmiss_eq PrimeLaws.lam ha.lam ha.range.nice.toTest ha.test

lemma widen {w'} (h : Range w') (hw : w ≤ w') : Frame w' a :=
  {ha with range := h, fits := ha.fits.mono hw}

lemma add (hb : Frame w b) : Frame w (a+b) where
  range := ha.range
  fits := ha.fits.add hb.fits
  lam := by simp [ha.lam, hb.lam]
  speed := by simp [ha.speed, hb.speed]
  axial := axial_add ha.axial hb.axial
  mean := by simp [mean_add, ha.mean, hb.mean]
  axial_W := ha.axial_W.add hb.axial_W
  tilt2 i := by simp [ha.tilt2, hb.tilt2]
  tilt3 i := by simp [ha.tilt3, hb.tilt3]

lemma smul (t : K) : Frame w (t • a) where
  range := ha.range
  fits := ha.fits.smul _
  lam := by simp [ha.lam]
  speed := by simp [ha.speed]
  axial := axial_smul ha.axial _
  mean := by simp [mean_smul, ha.mean]
  axial_W := ha.axial_W.smul _
  tilt2 i := by simp [ha.tilt2]
  tilt3 i := by simp [ha.tilt3]

lemma neg : Frame w (-a) := by simpa using ha.smul (-1)
lemma sub (hb : Frame w b) : Frame w (a-b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

lemma cable_add (hb : Frame w b) : cable (a+b) = cable a + cable b :=
  congrArg (fun c => c.y.X) (wire_add ha.range ha.fits hb.fits)

lemma cable_smul (t : K) : cable (t • a) = t • cable a :=
  congrArg (fun c => c.y.X) (wire_smul ha.range ha.fits _)

lemma cable_neg : cable (-a) = -cable a := by simpa using ha.cable_smul (-1)

lemma cable_sub (hb : Frame w b) : cable (a-b) = cable a - cable b := by
  rw [sub_eq_add_neg, ha.cable_add hb.neg, hb.cable_neg, ←sub_eq_add_neg]

lemma backlight_add (hb : Frame w b) : backlight (a+b) = backlight a + backlight b :=
  ha.range.here.gamma.add ha.range.nice.toTest ha.test hb.test

lemma backlight_smul (t : K) : backlight (t • a) = t • backlight a :=
  ha.range.here.gamma.smul ha.range.nice.toTest ha.test _

lemma backlight_neg : backlight (-a) = -backlight a := by simpa using ha.backlight_smul (-1)

lemma backlight_sub (hb : Frame w b) : backlight (a-b) = backlight a - backlight b := by
  rw [sub_eq_add_neg, ha.backlight_add hb.neg, hb.backlight_neg, ←sub_eq_add_neg]

lemma breeze'_add (hb : Frame w b) : breeze' (a+b) = breeze' a + breeze' b :=
  ha.range.here.velocity.add ha.range.nice.toTest ha.test hb.test

lemma breeze'_smul (t : K) : breeze' (t • a) = t • breeze' a :=
  ha.range.here.velocity.smul ha.range.nice.toTest ha.test _

lemma breeze'_neg : breeze' (-a) = -breeze' a := by simpa using ha.breeze'_smul (-1)

lemma breeze'_sub (hb : Frame w b) : breeze' (a-b) = breeze' a - breeze' b := by
  rw [sub_eq_add_neg, ha.breeze'_add hb.neg, hb.breeze'_neg, ←sub_eq_add_neg]

lemma targetMiss_add (hb : Frame w b) : targetMiss (a+b) = targetMiss a + targetMiss b :=
  by rw [(ha.add hb).miss, ha.miss, hb.miss, Aux.add_y, field.add, ha.backlight_add hb, add_sub_add_comm]

lemma targetMiss_smul (t : K) : targetMiss (t • a) = t • targetMiss a :=
  by rw [(ha.smul t).miss, ha.miss, Aux.smul_y, field.smul, ha.backlight_smul, smul_sub]

lemma targetMiss_neg : targetMiss (-a) = -targetMiss a := by simpa using ha.targetMiss_smul (-1)

lemma targetMiss_sub (hb : Frame w b) : targetMiss (a-b) = targetMiss a - targetMiss b := by
  rw [sub_eq_add_neg, ha.targetMiss_add hb.neg, hb.targetMiss_neg, ←sub_eq_add_neg]

lemma backlight_price {q} (hq : Price q a) : Price (q-c 30) (backlight a) :=
  (ha.range.here.gamma.derivative ha.range.nice.toTest ha.test ha.range.nice.price
    (Bud.eye_X.price hq.1)).mono (by unfold charge;price [])

end Frame

lemma cable_zero : cable 0 = 0 := by simpa using (Frame.zero range_base).cable_smul 0
lemma backlight_zero : backlight 0 = 0 := by simpa using (Frame.zero range_base).backlight_smul 0
lemma breeze'_zero : breeze' 0 = 0 := by simpa using (Frame.zero range_base).breeze'_smul 0
lemma targetMiss_zero : targetMiss 0 = 0 := by simpa using (Frame.zero range_base).targetMiss_smul 0

namespace Rail

lemma zero (hw : Range w) : Rail w 0 0 :=
  ⟨.zero hw, by rw [wire_zero]; exact Mask.zero.toTrack, by rw [wire_zero, map_zero]⟩

variable (ha : Rail w p a) {v : Pose}
include ha

lemma tidy : Tidy a := Primary.tidy ha.track

lemma widen {w'} (h : Range w') (hw : w ≤ w') : Rail w' p a :=
  ⟨ha.toFrame.widen h hw, ha.track, ha.read⟩

lemma add (hb : Rail w v b) : Rail w (p+v) (a+b) := by
  refine ⟨ha.toFrame.add hb.toFrame, ?_, ?_⟩ <;> rw [wire_add ha.range ha.fits hb.fits]
  · exact ha.track.add hb.track
  rw [map_add, ha.read, hb.read]

lemma smul (t : K) : Rail w (t • p) (t • a) := by
  refine ⟨ha.toFrame.smul _, ?_, ?_⟩ <;> rw [wire_smul ha.range ha.fits]
  · exact ha.track.smul _
  rw [map_smul, ha.read]

lemma neg : Rail w (-p) (-a) := by simpa using ha.smul (-1)
lemma sub (hb : Rail w v b) : Rail w (p-v) (a-b) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

end Rail

lemma safe_add (ha : Safe w a) (hb : Safe w b) : Safe w (a+b) :=
  by simpa using ha.add hb

lemma safe_smul (ha : Safe w a) (t : K) : Safe w (t • a) :=
  by simpa using ha.smul t

lemma safe_sub (ha : Rail w p a) (hb : Rail w p b) : Safe w (a-b) :=
  by simpa using ha.sub hb

lemma safe_slots (ha : Safe w a) :
    (wire a).y.nu = 0 ∧ (wire a).geo = 0 ∧ (wire a).phase = 0 :=
  track_still_iff.mp ⟨ha.track, ha.read⟩

/-! ## Lock

On a rail we just need to kill all but one time column to be allowed
(provided also the velocity has first time component zero).
-/

def knob : Aux →ₗ[K] Pose where
  toFun a := readKnobs a.geo
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma knob_price {q} (ha : Price q a) : Price q (knob a) :=
  ⟨fun _ => ha.2.1 _ _, fun _ => ha.2.1 _ _⟩

def lock (p : Pose) (a : Aux) : Pose :=
  (Function.update (knob a).1 0 (-p.1 0), (knob a).2)

lemma lock_first (p a) : (lock p a).1 0 = -p.1 0 := by simp [lock]
lemma lock_other {i} (hi : i ≠ 0) : (lock p a).1 i = (knob a).1 i :=
  Function.update_of_ne hi ..

lemma lock_add (p v a b) : lock (p+v) (a+b) = lock p a + lock v b := by
  refine Prod.ext (funext fun i => ?_) rfl
  rcases eq_or_ne i 0 with rfl|hi
  · simp [lock_first, add_comm]
  simp [lock_other hi]

lemma lock_smul (p a) (t : K) : lock (t • p) (t • a) = t • lock p a := by
  refine Prod.ext (funext fun i => ?_) rfl
  rcases eq_or_ne i 0 with rfl|hi
  · simp [lock_first]
  simp [lock_other hi]

lemma lock_price {q} (ha : Price q (knob a)) : Price q (lock 0 a) := by
  refine ⟨fun i => ?_, ha.2⟩
  rcases eq_or_ne i 0 with rfl|hi
  · simp [lock_first]
  rw [lock_other hi]
  exact ha.1 _

lemma Rail.allowed (ha : Rail w p a) (e : lock p a = 0) : Allowed w a where
  lam := ha.lam
  w := ha.speed
  fits := ha.fits.X
  axial := ha.axial
  even := ⟨ha.fits.W, ha.mean⟩
  axial_W := ha.axial_W
  slice := (mask_iff ha.range ha.fits ha.lam ha.tidy).mp
    ⟨ha.track, by
      rw [←heading₀, ha.read, ←neg_eq_zero, ←lock_first _ a, e];rfl⟩
  dormant := ha.tidy.phase
  time i k h := by
    by_cases hi : stem.Pin i
    · obtain ⟨j, rfl⟩ := (prime_seated.pin _).mp hi
      fin_cases k
      · have hj : j ≠ 0 := fun eq => h.elim (fun f => f (eq ▸ peg_first)) (fun f => f rfl)
        change (knob a).1 j = 0
        rw [←lock_other (p:=p) hj, e];rfl
      · exact congrFun (congrArg Prod.snd e) j
      · exact ha.tilt2 _
      · exact ha.tilt3 _
    rw [ha.tidy.geo _ hi];rfl

lemma to_frame (hw : Range w) (ha : Allowed w a) : Frame w a where
  range := hw
  fits := ⟨ha.lam ▸ Canopy.Mobile.zero, ha.even.1, ha.fits⟩
  lam := ha.lam
  speed := ha.w
  axial := ha.axial
  mean := ha.even.2
  axial_W := ha.axial_W
  tilt2 i := ha.time i _ (.inr (by decide))
  tilt3 i := ha.time i _ (.inr (by decide))

lemma to_rail (hw : Range w) (ha : Allowed w a) :
    ∃ p, Rail w p a ∧ lock p a = 0 := by
  have f := to_frame hw ha
  have h : Tidy a :=
    ⟨fun _ hi => funext fun k => ha.time _ k (.inl fun e => hi (e ▸ pin_first)), ha.dormant⟩
  have g := (mask_iff hw f.fits f.lam h).mpr ha.slice
  refine ⟨_, ⟨f, g.toTrack, rfl⟩, Prod.ext (funext fun i => ?_)
    (funext fun i => ha.time _ 1 (.inr (by decide)))⟩
  rcases eq_or_ne i 0 with rfl|hi
  · simp [lock_first, heading₀, g.first]
  rw [lock_other hi]
  exact ha.time _ _ (.inl fun e => hi (peg_injective (e.trans peg_first.symm)))

lemma allowed_add (hw : Range w) (ha : Allowed w a) (hb : Allowed w b) :
    Allowed w (a+b) :=
  let ⟨_, f, e⟩ := to_rail hw ha
  let ⟨_, g, d⟩ := to_rail hw hb
  (f.add g).allowed (by rw [lock_add, e, d, zero_add])

lemma allowed_smul (hw : Range w) (ha : Allowed w a) (t : K) : Allowed w (t • a) :=
  let ⟨_, f, e⟩ := to_rail hw ha
  (f.smul t).allowed (by rw [lock_smul, e, smul_zero])

lemma allowed_neg (hw : Range w) (ha : Allowed w a) : Allowed w (-a) := by
  simpa using allowed_smul hw ha (-1)

lemma allowed_sub (hw : Range w) (ha : Allowed w a) (hb : Allowed w b) :
    Allowed w (a-b) :=
  sub_eq_add_neg a b ▸ allowed_add hw ha (allowed_neg hw hb)

variable {q : ℝ} {g : Sheaf} {v : Sky}

/-! ## Energy condition and cancellation -/

lemma pure_ears {s : Stem} (hx : CarrierOnly s.X) (i) :
    s.ears i = waveMass (s.wave i) := by
  have off (j) (hj : ¬stem.Active j) : waveMass (s.wave j) = 0 := by
    rw [Stem.wave, carrier_iff.mp hx, waveMass_zero]
    rintro ⟨e, h⟩
    have n : j ≠ clr e := fun d => hj (d ▸ active_clr e)
    simpa [Stem.car, poseLabel, n] using congrFun h j
  have e : s.σ = ∑ j, waveMass (s.wave j) := by
    rw [Bud.σ, SparseCopy.mass (carrier_iff.mp hx), sum_clr _ off];rfl
  rw [Stem.ears]
  split
  · rename_i h; subst i
    rw [e, sub_eq_iff_eq_add', ←Finset.sum_erase_add _ _ (Finset.mem_univ (1:Clr))]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split
    · rename_i h; subst j
      have hn : ¬stem.Active 0 := by rw [Stem.Active, PrimeLaws.can, no_sat];simp
      rw [off 0 hn, mul_zero]
    exact (one_mul _).symm
  · rfl

lemma pure_dears {z : Bud} (hz : CarrierOnly z.X) :
    stem.dEars z = fun i => mixed (stem.wave i) (z.X (Stem.car i)) := by
  refine HasDifZ.difZ (hasDifZ_line_iff.mp (hasDifZ_pi_iff.mpr (fun i =>
    (mass_dif _ _).congr (.of_forall (fun t => ?_)))))
  exact (pure_ears (s:=stem.put (stem.toBud + t • z)) (carrier_add PrimeLaws.carrier (carrier_smul hz t)) _).symm

lemma safe_mixed (ha : Safe w a) (hy : CarrierOnly a.y.X) (v) :
    mixed (stem.X v) (a.y.X v) = 0 := by
  by_cases hv : v ∈ Set.range poseLabel
  · obtain ⟨e, rfl⟩ := hv
    have d := ear_wire a e
    rw [(safe_slots ha).1, pure_dears hy] at d
    exact d.symm
  rw [carrier_iff.mp PrimeLaws.carrier v hv, carrier_iff.mp hy v hv]
  simp [mixed]

lemma nice_backlight (ha : Safe w a) (hy : Nice pose w a.y.X) : Price 0.7 (backlight a) :=
  ha.range.nice.gain hy (safe_mixed ha hy.carrier)

/-! ## Solving with prescribed field -/

def given (g : Sheaf) (v : Sky) : Aux :=
  ⟨{(0 : Bud) with X:=g, W:=free v, b:= -mean v}, 0, 0⟩

def plug (g v) := stem.back true false (given g v)

lemma given_zero (g) : given g 0 = { (0 : Aux) with y.X := g } := by
  have e : mean 0 = 0 := mean_const 0
  have f : free 0 = 0 := funext fun _ => by simp [free, e]
  rw [given, e, f, neg_zero];rfl

lemma given_fit (hg : Fit w g) (hv : Cap w v) : AFit w (given g v) :=
  ⟨.zero, hv.free.even, hg⟩

lemma given_price (hv : Cap w v) (pv : Price q v) (pg : Price q g) : Price q (given g v) :=
  ⟨⟨.zero, (price_mean hv.even.lifts pv).neg, .zero, price_free hv.even.lifts pv, .zero, pg⟩, .zero, .zero⟩

lemma field_given (g v) : field (given g v).y = v := by
  funext n
  change free v n - -mean v = v n
  simp [free]

lemma safe_wire (ha : Safe w a) : wire a = given (cable a) (field a.y) :=
  let ⟨e, d, p⟩ := safe_slots ha
  Aux.ext (Bud.ext ha.lam ((congrArg Neg.neg ha.field_mean).trans (neg_neg _)).symm
    ha.speed ha.field_free.symm e rfl) d p

lemma safe_unplug (ha : Safe w a) : plug (cable a) (field a.y) = a :=
  show stem.back true false (given (cable a) (field a.y)) = a from
    safe_wire ha ▸ ha.range.kit.back_out ha.fits

lemma safe_price (ha : Safe w a) (hg : Price q (cable a)) (hv : Price q (field a.y)) :
    Price (q - c 29) a := by
  have h : Price q (wire a) := safe_wire ha ▸ given_price ha.field_cap hv hg
  exact ha.range.kit.back_out ha.fits ▸ ha.range.kit.price (wire_fit ha.range ha.fits) h

lemma rot_pair (r : KS3) (n : KS2) : KS2.rotate r (KS2.rotate r⁻¹ n) = n :=
  ((Reads.rep r).ks2_rotate ((Reads.rep r).ks3_inv.ks2_rotate (.rep n))).eq (.rep n)
    (.of_forall (by intro; rw [←S2.rotate_mul, mul_inv_cancel, S2.rotate_one]))

lemma frame_given (hw : Range w) (hg : Fit w g) (hx : Axial g) (hv : Cap w v) :
    Frame w (given g v) :=
  ⟨hw, given_fit hg hv, rfl, rfl, hx, mean_free _, hv.free.axial, fun _ => rfl, fun _ => rfl⟩

lemma Frame.turn (ha : Frame w a) (θ : K) :
    a.y.act (KS3.az θ) (θ • wind) = a.y :=
  Bud.ext rfl rfl
    (show Matrix.mulVec _ a.y.w = _ from by rw [ha.speed, Matrix.mulVec_zero])
    (funext fun n => (ha.axial_W θ _).symm.trans (congrArg _ (rot_pair _ n)))
    rfl (ha.axial θ)

lemma Frame.sharp (ha : Frame w a) (q) : a.Tilt q 0 wind :=
  ⟨fun θ => priceTilt_zero_iff.mpr (sub_eq_zero.mpr (ha.turn θ)),
    fun i => priceTilt_zero_iff.mpr (ha.tilt2 i),
    fun i => priceTilt_zero_iff.mpr (ha.tilt3 i)⟩

lemma Range.sharp (hw : Range w) : stem.Sharp true false false w 0 wind :=
  CellarTheory.sharp hw.perfect hw.perfect posed_prime.pole (by simp) le_top le_rfl

lemma plug_spec (hw : Range w) (hg : Fit w g) (hx : Axial g) (hv : Cap w v) :
    Safe w (plug g v) ∧ cable (plug g v) = g ∧ field (plug g v).y = v := by
  let a := plug g v
  have f := frame_given hw hg hx hv
  have e : wire a = given g v := hw.kit.out_back f.fits
  obtain ⟨q, p⟩ := hw.group.finite f.fits
  have h : a.Tilt (q - c 34) 0 wind :=
    hw.sharp.back f.fits ⟨p, .zero, .zero⟩ (f.sharp _)
  have ax : Frame w a := {
    range := hw
    fits := hw.kit.back f.fits
    lam := congrArg (fun d => d.y.lam) e
    speed := congrArg (fun d => d.y.w) e
    mean := (congrArg (fun d => mean d.y.W) e).trans f.mean
    axial_W := show KS2.Axial (wire a).y.W from e ▸ f.axial_W
    axial := fun θ => congrArg Bud.X (sub_eq_zero.mp (priceTilt_zero_iff.mp (h.y θ)))
    tilt2 := fun i => priceTilt_zero_iff.mp (h.geo2 i)
    tilt3 := fun i => priceTilt_zero_iff.mp (h.geo3 i)
  }
  obtain ⟨ht, he⟩ := (track_still_iff (a:= wire a)).mpr (by rw [e];exact ⟨rfl, rfl, rfl⟩)
  exact ⟨⟨ax, ht, he⟩, congrArg (fun d => d.y.X) e,
    (congrArg (fun d => field d.y) e).trans (field_given ..)⟩

/-! ## Pure forcing, including from a sky perturbation -/

lemma field_safe (hw : Range w) (hv : Cap w v) : Safe w (given 0 v) := by
  have f := frame_given hw .zero axial_zero hv
  have h : Tidy (given 0 v) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have g := (mask_iff hw f.fits f.lam h).mpr slice_zero
  refine ⟨f, g.toTrack, (track_still_iff.mpr ⟨?_, ?_, g.phase⟩).2⟩
  · funext i
    by_cases hi : stem.Active i
    · have e := (wire_slots 0 i).1
      rw [wire_zero, ite_eq_left hi] at e
      rw [(wire_slots ..).1, ite_eq_left hi, ←ear_delta f.lam]
      exact e.symm
    exact g.vacant i hi
  · have z : Tidy 0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    rw [h.geo_wire hw f.fits]
    exact (z.geo_wire hw .zero).symm.trans (congrArg Aux.geo wire_zero)

lemma Frame.dG_axial (ha : Frame w a) : Axial (stem.dG a.y) := by
  intro θ
  have e := ha.range.variations.dG_act ha.fits (KS3.az θ) (θ • wind)
  rw [Stem.dG, ha.turn, show (stem.act _ _).toBud = stem.toBud from posed_prime.pole.axial θ] at e
  exact e.symm

lemma cable_given (g v) : cable (given g v) = stem.dG (given g v).y := by
  simp [cable_eq, Stem.cols, given]

lemma field_dens (v : Sky) (u) :
    cable (given 0 v) u = mADens (fun n => (v n : KC)) (stem.X u) := by
  let z := (given 0 v).y
  let F : Sheaf := fun u => mADens (fun n => (v n : KC)) (stem.X u)
  have line (t : K) : (stem.toBud+t • z).G = stem.G + t • F := by
    have pot n : (stem.toBud+t • z).pot n = stem.pot n + t * v n := by
      simp [Bud.pot, Bud.ρ, z, given, free]
      karith
    funext w s
    simp only [Bud.G, pot, Bud.add_lam, Bud.add_X, Bud.add_w, Bud.add_nu, F]
    simp [z, given, Bud.G, mADens, add_smul, mul_smul]
    rw [smul_comm t, ←smul_assoc t, KC.smul_def, mul_smul]
    abel
  have d : HasDifZ (fun t : K => (stem.toBud+t • z).G) 0 1 F := by
    simp only [line]
    exact (hasDifZ_line_iff (f:=id) (x:=stem.G) (v:=F)).mpr .id
  rw [cable_given, Stem.dG, (hasDifZ_line_iff.mp d).difZ]

lemma field_force (hw : Range w) (hv : Cap w v) (hp : Price q v) :
    Pure pose w (cable (given 0 v)) ∧ N (q-base) (cable (given 0 v)) := by
  have h := field_safe hw hv
  have g : Test pose w (cable (given 0 v)) := hw.test (wire_fit hw h.fits).X
  have off u (hu : u ∉ Set.range poseLabel) : cable (given 0 v) u = 0 := by
    rw [field_dens, carrier_iff.mp PrimeLaws.carrier u hu]
    funext; simp [mADens]
  refine ⟨⟨g, cable_given _ _ ▸ h.dG_axial, carrier_iff.mpr off⟩, fun u => ?_⟩
  by_cases hu : u ∈ Set.range poseLabel
  · obtain ⟨e, rfl⟩ := hu
    have i := g.int (poseLabel e)
    rw [field_dens] at i ⊢
    exact add_zero q ▸ (range_base.nice.fine e).dens_wide (p:=q)
      (fun n => by zprice [hp n]) i
  rw [off u hu, knorm2_zero]; exact .zero

private lemma bare_response (ha : Safe w a) (hg : Pure pose w (cable a))
    (hn : N (-base) (cable a)) (hv : field a.y = 0) :
    CarrierOnly a.y.X ∧ N (base-0.01) a.y.X := by
  have e := safe_unplug ha
  rw [plug, hv, given_zero] at e
  obtain ⟨hc, _, hp⟩ := PrimeKT.response (hg.fit.mono ha.range.2) hg.carrier hg.axial hn
  rw [e] at hc hp
  exact ⟨hc, hp⟩

private lemma unit_response (ha : Safe w a) (hg : Pure pose w (cable a))
    (hn : N (-base) (cable a)) (hp : Price 0 (field a.y)) :
    CarrierOnly a.y.X ∧ N (base-0.01) a.y.X := by
  let b := given 0 (field a.y)
  have hb : Safe w b := field_safe ha.range ha.field_cap
  have hz : field (a-b).y = 0 := by rw [Aux.sub_y, field.sub, field_given (v:=field a.y), sub_self]
  obtain ⟨h, p⟩ := field_force ha.range ha.field_cap hp
  rw [zero_sub] at p
  have e : (a-b).y.X = a.y.X := sub_zero _
  rw [←e]
  apply bare_response (safe_sub ha hb) _ _ hz <;> rw [ha.cable_sub hb.toFrame]
  · exact hg.sub h
  · exact hg.subN h.toTest hn p

private lemma undo {A : Type} [AddCommGroup A] [Module K A] (r) (x : A) :
    mon r • mon (-r) • x = x := by rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne']

lemma wire_response (ha : Safe w a) (hg : Pure pose w (cable a))
    (hn : N (q-base) (cable a)) (hp : Price q (field a.y)) :
    Pure pose w a.y.X ∧ N (q+base-0.01) a.y.X := by
  let t := mon (-q)
  obtain ⟨h, p⟩ := unit_response (safe_smul ha t)
    (ha.cable_smul t ▸ hg.smul _)
    (ha.cable_smul t ▸ (hn.smul (.mon _)).mono (by karith))
    (by rw [Aux.smul_y, field.smul]; exact neg_add_cancel q ▸ (Price.mon _).smul hp)
  rw [Aux.smul_y, Bud.smul_X] at h p
  exact ⟨⟨ha.test, ha.axial, undo q a.y.X ▸ carrier_smul h _⟩,
    undo q a.y.X ▸ (p.smul (.mon _)).mono (by karith)⟩

lemma wire_gain (ha : Safe w a) (hg : Pure pose w (cable a))
    (hn : N (q-base) (cable a)) (hp : Price q (field a.y)) :
    Price (q+0.69) (backlight a) := by
  obtain ⟨h, p⟩ := wire_response ha hg hn hp
  let t := mon (-(q-0.01))
  have k := nice_backlight (safe_smul ha t) ((h.smul _).nice ((p.smul (.mon _)).mono (by karith)))
  rw [ha.backlight_smul] at k
  exact undo (q-0.01) (backlight a) ▸ ((Price.mon _).smul k).mono (by karith)

/-! ## Feedback inversion -/

lemma plug_dark (hw : Range w) (hv : Cap w v) :
    Safe w (plug 0 v) ∧ cable (plug 0 v) = 0 ∧ field (plug 0 v).y = v :=
  plug_spec hw .zero axial_zero hv

def feed v := backlight (plug 0 v)

lemma feed_zero : feed 0 = 0 := by
  have h := safe_unplug (Rail.zero range_base)
  rw [cable_zero, Aux.zero_y, field.zero] at h
  rw [feed, h, backlight_zero]

lemma lip (hw : Range w) : PriceLip 0.69 feed {v | Cap w v} := by
  intro u hu v hv q hp
  obtain ⟨hx, cx, fx⟩ := plug_dark hw hu
  obtain ⟨hy, cy, fy⟩ := plug_dark hw hv
  have e : cable (plug 0 u - plug 0 v) = 0 := by rw [hx.cable_sub hy.toFrame, cx, cy, sub_self]
  rw [feed, feed, ←hx.backlight_sub hy.toFrame]
  exact wire_gain (safe_sub hx hy) (by rw [e]; exact Pure.zero hw.here) (by rw [e]; exact N.zero)
    (by rwa [Aux.sub_y, field.sub, fx, fy])

lemma residual (hw : Range w) (hv : Cap w v) :
    Price q v ↔ Price q (v - feed v) := by
  have h := (lip hw).price_iff (p:=q) (by norm_num) hv (Cap.zero (w:=w))
    ((solid_cap w).priced (hv.sub .zero))
  rw [feed_zero, sub_zero, sub_zero, sub_zero] at h
  exact h.trans ⟨Price.sub_symm, Price.sub_symm⟩

lemma feedback_surj (hw : Range w) {m : Sky} (hm : Cap w m) :
    ∃ v, Cap w v ∧ v - feed v = m := by
  have h : BasinZ (fun v => m + feed v) {v | Cap w v} := {
    nonempty := ⟨0, Cap.zero⟩
    complete := .of_closed (fun _ _ g hc => (solid_cap w).limit hc (.of_forall g))
    finite := fun _ hu _ hv => (solid_cap w).priced (Cap.sub hu hv)
    mapsTo := fun _ hv => hm.add (plug_dark hw hv).1.feedback_cap
    contraction := ⟨0.69, by norm_num, fun u hu v hv q hp => by
      rw [add_sub_add_left_eq_sub]; exact lip hw _ hu _ hv _ hp⟩
  }
  exact ⟨_, h.mem, sub_eq_iff_eq_add.mpr h.fixed.symm⟩

private lemma unplug (ha : Safe w a) :
    ∃ b, Safe w b ∧ cable b = cable a ∧ field b.y = 0 ∧
      (∀ q, Price q (field a.y) ↔ Price q (targetMiss a + backlight b)) := by
  obtain ⟨h, e, d⟩ := plug_dark ha.range ha.field_cap
  exact ⟨_, safe_sub ha h,
    by rw [ha.cable_sub h.toFrame, e, sub_zero],
    by rw [Aux.sub_y, field.sub, d, sub_self],
    fun q => by
      rw [residual ha.range ha.field_cap, ha.miss, ha.backlight_sub h.toFrame, feed, sub_add_sub_cancel]⟩

/-! ## Socket results -/

lemma socket (hw : Range w) {g m} (hg : Fit w g) (hx : Axial g) (hm : Cap w m) :
    ∃ a, Safe w a ∧ cable a = g ∧ targetMiss a = m := by
  obtain ⟨hb, cb, fb⟩ := plug_spec hw hg hx .zero
  obtain ⟨v, hv, e⟩ := feedback_surj hw (hm.add hb.feedback_cap)
  obtain ⟨ha, ca, fa⟩ := plug_dark hw hv
  exact ⟨_, safe_add ha hb,
    by rw [ha.cable_add hb.toFrame, ca, cb, zero_add],
    by rw [ha.targetMiss_add hb.toFrame, ha.miss, hb.miss, fb, fa, ←feed, e]; simp⟩

attribute [local irreducible] cable targetMiss field backlight
lemma socket_cost (ha : Safe w a) (hg : Price q (cable a)) (hm : Price q (targetMiss a)) :
    Price (q-c 31) a := by
  obtain ⟨b, hb, e, d, h⟩ := unplug ha
  have gb : Price q (cable b) := e ▸ hg
  have pb := hb.backlight_price (safe_price hb gb (d ▸ Price.zero))
  have hv := (h _).mpr ((hm.mono (by price [])).add pb)
  exact (safe_price ha (hg.mono (by price [])) hv).mono (by price [])

lemma socket_response (ha : Safe w a) (hg : Pure pose w (cable a))
    (hn : N (q-base) (cable a)) (hm : Price q (targetMiss a)) :
    Pure pose w a.y.X ∧ N (q+base-0.01) a.y.X :=
  let ⟨_, hb, e, d, h⟩ := unplug ha
  let p := wire_gain hb (e ▸ hg) (q:=q) (e ▸ hn) (d ▸ Price.zero)
  wire_response ha hg hn ((h _).mpr (hm.add (p.mono (by karith))))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
