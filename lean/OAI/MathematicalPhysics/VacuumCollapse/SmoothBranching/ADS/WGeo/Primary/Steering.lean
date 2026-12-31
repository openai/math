module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Mer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Toys
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryOar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeHull

/-!
# Steering the primary

Reflecting proof; astroid micromanipulation of ADS. We examine
the response to a dipolar command at primary level. Control of
the feedback on steering is important: it must stay small in a
Lipschitz-type norm (the gradient in this norm also gives control
of packet actions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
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

open KS2 (grad)

/-! ## Commands -/

/-- Time pattern (at twice the normalization of `Turn.cmd`),
impact pattern. -/
abbrev Cmd := Sky × Sky

/-- Adjust time pattern by a constant so the pairing against energy
vanishes. -/
def offset (u : Cmd) := -(weigh stem.X u.1 / budMass 0 stem.X)

def clock (u : Cmd) : Sky := u.1 + fun _ => offset u

def command (u : Cmd) := Trio.mk 0 (clock u) (grad u.2)

def drive (u : Cmd) := -(command u).bend stem.X

structure Cmd.Good (u : Cmd) : Prop where
  time : Cap base u.1
  hit : Cap base u.2

variable {u v : Cmd}

abbrev purse := cash.prod cash

lemma purse_good {q} (h : purse q u) : u.Good := ⟨h.1.1, h.2.1⟩

lemma boat : Nice pose base stem.X := range_base.nice

lemma boat_mass : ExactPrice 0 (budMass 0 stem.X) := by
  rw [boat.sparse.mass]
  simp_rw [posed_prime.energy]
  have g := PoseTheory.energy_price tuned.valid
  refine ⟨Price.sum (fun e _ => (g e).price), (g (major 0)).low.of_abs_le ?_⟩
  have p (e) := (PoseTheory.energy_pos tuned.valid e).le
  rw [abs_of_nonneg (p _)]
  exact (Finset.single_le_sum (fun e _ => p e) (Finset.mem_univ _)).trans (le_abs_self _)

lemma weigh_clock (u) : weigh stem.X (clock u) = 0 := by
  rw [clock, weigh_add, boat.weigh_const, offset, neg_mul, div_mul_cancel₀ _ boat_mass.ne_zero,
    add_neg_cancel]

namespace Cmd.Good
variable (h : u.Good)
include h

lemma cap : Cap base (clock u) := h.time.add (.const _)

lemma trio : (command u).Good base :=
  let s := Mer.gradient_stream h.hit
  ⟨.const 0, h.cap.even, s.odd, s.reg⟩

omit h in
private lemma rot (r : KS3) (n : KS2) : KS2.rotate r (KS2.rotate r⁻¹ n) = n :=
  let a := Reads.rep r
  let b := Reads.rep n
  (a.ks2_rotate (a.ks3_inv.ks2_rotate b)).eq b (.of_forall (by intro; rw [←S2.rotate_mul,
    mul_inv_cancel, S2.rotate_one]))

lemma act (θ) : (command u).act (KS3.az θ) = command u := by
  funext n
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact (h.cap.axial θ _).symm.trans (congrArg (clock u) (rot _ n))
  · exact ((Mer.gradient_stream h.hit).axial θ _).symm.trans (congrArg (grad u.2) (rot _ n))

lemma pure : Pure pose base (drive u) := by
  suffices Pure pose base ((command u).bend stem.X) from this.neg
  constructor
  · exact boat.here.test (bends.fits boat.here.firm.housed h.trio boat.fits)
  · intro θ
    exact (bends.act _ _ h.trio boat.plain).symm.trans
      (congr (congrArg Trio.bend (h.act θ)) (boat.axial θ))
  · intro i hi
    exact boat.carrier _ (fun e => hi
      ((congrArg (command u).applyRad e).trans (congrFun (bends.zero _) i)))

lemma sub (g : v.Good) : (u-v).Good := ⟨h.time.sub g.time, h.hit.sub g.hit⟩
lemma smul (a : K) : (a • u).Good := ⟨h.time.smul a, h.hit.smul a⟩

lemma drive_sub (g : v.Good) : drive (u-v) = drive u - drive v := by
  have e : command (u-v) = command u - command v := by
    refine Trio.ext (show 0 = (0:Sky) - 0 from (sub_self _).symm) ?_ (grad_sub h.hit.reg g.hit.reg)
    change clock (u-v) = _
    funext n
    simp [command, clock, offset, weigh_sub, sub_div]
    abel
  apply eq_sub_of_add_eq
  unfold drive
  rw [←neg_add, ←bends.add_left (h.sub g).trio g.trio boat.plain, e, sub_add_cancel]

lemma drive_smul (a : K) : drive (a • u) = a • drive u := by
  have e : command (a • u) = a • command u := by
    refine Trio.ext (show (0:Sky) = a • 0 from (smul_zero a).symm) ?_ (grad_smul h.hit.reg a)
    funext n
    simp [command, clock, offset, weigh_smul, mul_div_assoc, mul_add]
  rw [drive, e, bends.smul_left _ h.trio boat.plain, drive, smul_neg]

end Cmd.Good

/-! ## Small patterns -/

namespace Small
variable (h : purse 0 u)
include h

lemma cost_offset : Price 0 (offset u) :=
  by unfold offset; zprice [boat.weigh_raw (cash_raw.mp h.1), boat_mass]

lemma cost_clock : cash 0 (clock u) :=
  h.1.add ⟨.const _, fun _ => cost_offset h, grad_const _ ▸ .zero⟩

lemma cost_trio : Price 0 (command u) :=
  Trio.price_iff.mpr ⟨Price.zero (A := Sky), (cost_clock h).2.1, h.2.2.2⟩

lemma thin (φ z) (hz : Price base z) : Price base (clock u (KS2.longitude φ z)) := by
  have c := cash_raw.mp (cost_clock h)
  have g := boat.weigh_estimate c
  rw [weigh_clock, zero_sub] at g
  have p : Price base (clock u rim) := by zprice [g, boat_mass]
  simpa only [sub_add_cancel] using (rim_variation c hz φ).add p

omit h in
lemma pose_price (i) : Price 0 (pose.T i) :=
  (Wrap.pose_valid tuned.valid (major i)).τ

lemma probe_drive : Price base (probe pose stem.X (drive u)) := by
  rw [drive, map_neg, boat.recoil (purse_good h).trio]
  simp only [command, Trio.mk_first, Trio.mk_second, weigh_zero, neg_zero, zero_sub]
  have q (i) := (boat.focus i).weigh_price (cost_clock h).1.even (thin h)
  exact Price.neg ⟨q, fun i => (zero_add base ▸ (pose_price i).mul (q i)).neg⟩

private abbrev wrist (u : Cmd) : KS2 → Fin 3 → KC := fun n i => grad u.2 n i

omit h in
private lemma wt (i n) : impactWt (wrist u) i n = ↑(Mer.spin (grad u.2) n i) := by
  fin_cases i <;> simp [impactWt, wrist, Mer.spin, cross3]

private lemma weight (i) :
    Wrap.Reg (impactWt (wrist u) i) ∧ Wrap.OnBand 0 (impactWt (wrist u) i) := by
  rw [funext (wt i)]
  refine ⟨((Mer.spin_good (Mer.gradient_stream (purse_good h).hit)).at_slot i).ofK,
    fun φ z _ => Price.ofK ?_⟩
  let n := KS2.longitude φ z
  have a := (exactPrice_ksph_val n).price
  have b := h.2.2.2 n
  rw [←zero_add (0:ℝ)]
  fin_cases i <;> exact ((a _).mul (b _)).sub ((a _).mul (b _))

private lemma vertical : impactWt (wrist u) 2 = 0 := by
  funext n; rw [wt, Mer.spin, Mer.vertical_spin (purse_good h).hit]
  simp

lemma apply_fine {r : Wrap} {x : Rad} (g : r.Fine 0 x) :
    r.Fine (-base) ((command u).applyRad x) := by
  have c : RegularZ base (wrist u) Set.univ :=
    .pi (fun i => ((Mer.gradient_stream (purse_good h).hit).reg.apply i).ofK)
  have i := g.impact c (fun _ => (weight h _).1) (fun _ => (weight h _).2) (vertical h)
  have t := g.time (cost_clock h).1.reg.ofK (fun _ _ hz => (thin h _ _ hz).ofK)
  have d : mADens (fun n => ↑((command u).first n)) x = 0 := by
    funext; simp [mADens, command]
  rw [Trio.applyRad, d, zero_add]
  exact (t.mono (by change -base ≤ base+(0-2*base);karith)).add
    (i.mono (by simp))

lemma cost_drive : N 0 (drive u) := by
  intro i
  by_cases hi : i ∈ Set.range poseLabel
  · obtain ⟨e, rfl⟩ := hi
    rw [drive, Pi.neg_apply, knorm2_neg]
    exact ((apply_fine h (boat.fine e)).norm).mono (by change 0 ≤ -base+base;karith)
  rw [carrier_iff.mp (purse_good h).pure.carrier i hi, knorm2_zero]; exact .zero

end Small

/-! ## Cable response -/

lemma echoes : stem.Echoes false base :=
  WardLaw.echoes range_base.perfect.toReady le_top PrimeLaws.packet

lemma no_phase (h : u.Good) (ha : Rail base p a) (e : cable a = drive u) : a.phase = 0 := by
  funext i
  have t := congrArg (fun z => phaseTap stem.lam z stem.X i) e
  simp only [cable_eq, drive, phaseTap_bilinear.add_left, phaseTap_bilinear.neg_left,
    echoes.phase ha.fits, wards.bend_tap _ (h.trio.weaken range_base.tier.2) boat.cased, neg_zero,
    zero_add] at t
  have k (j) : a.phase j * phaseTap stem.lam (stem.phCol j) stem.X i =
      if j = i then a.phase j else 0 := by
    by_cases hj : stem.Active j
    · rw [range_base.tests.phCol_phase hj]; split <;> simp
    · simp [ha.tidy.phase j hj]
  simpa [Stem.cols, phaseTap_bilinear.add_left, phaseTap_bilinear.sum_left, phaseTap_bilinear.smul_left, k,
    range_base.tests.geoCol_phase] using t

structure Reply (u : Cmd) (a : Aux) : Prop where
  good : u.Good
  allow : Allowed base a
  cable_eq : cable a = drive u
  miss : targetMiss a = 0

def reply (u : Cmd) := Classical.epsilon (Reply u)

lemma reply_spec (h : u.Good) : Reply u (reply u) :=
  let ⟨_, a, b, c⟩ := solve range_base h.pure.fit h.pure.axial .zero
  Classical.epsilon_spec (p := Reply u) ⟨_, h, a, b, c⟩

namespace Reply
variable (h : Reply u a)
include h

lemma eq_reply : a = reply u :=
  let g := reply_spec h.good
  unique range_base h.allow g.allow (h.cable_eq.trans g.cable_eq.symm) (h.miss.trans g.miss.symm)

lemma frame : Frame base a := to_frame range_base h.allow

lemma sub (g : Reply v b) : Reply (u-v) (a-b) :=
  ⟨h.good.sub g.good, allowed_sub range_base h.allow g.allow,
   by rw [h.frame.cable_sub g.frame, h.cable_eq, g.cable_eq, h.good.drive_sub g.good],
   by rw [h.frame.targetMiss_sub g.frame, h.miss, g.miss, sub_self]⟩

lemma smul (t : K) : Reply (t • u) (t • a) :=
  ⟨h.good.smul _, allowed_smul range_base h.allow _,
   by rw [h.frame.cable_smul, h.cable_eq, h.good.drive_smul],
   by rw [h.frame.targetMiss_smul, h.miss, smul_zero]⟩

lemma phase : a.phase = 0 :=
  let ⟨_, g, _⟩ := to_rail range_base h.allow
  no_phase h.good g h.cable_eq

lemma geo : a.geo = 0 := by
  have c : stem.cols a = a.geo 1 0 • stem.geoCol 1 0 := by
    simp only [Stem.cols, h.phase, Pi.zero_apply, zero_smul, add_zero]
    rw [Finset.sum_eq_single 1, Finset.sum_eq_single 0]
    · intro _ _ g;rw [h.allow.time _ _ (.inr g), zero_smul]
    · simp
    · intro _ _ g; exact Finset.sum_eq_zero fun _ _ => by rw [h.allow.time _ _ (.inl g), zero_smul]
    · simp
  funext i k
  rcases eq_or_ne i 1 with rfl|g
  case inr => exact h.allow.time _ _ (.inl g)
  rcases eq_or_ne k 0 with rfl|g
  case inr => exact h.allow.time _ _ (.inr g)
  have e := congrArg (fun z => budPair stem.lam z (stem.X.rTime 0)) h.cable_eq
  rw [Primary.cable_eq, c, budPair_bilinear.add_left, echoes.time h.frame.fits, zero_add,
    budPair_bilinear.smul_left, range_base.tests.time pin_first, drive, budPair_bilinear.neg_left,
    PrimeLaws.lam, wards.bend_time _ (h.good.trio.weaken range_base.tier.2) boat.cased] at e
  change a.geo 1 0 * 1 = -weigh stem.X (clock u) at e
  rw [mul_one, weigh_clock, neg_zero] at e
  exact e

lemma respond : stem.dG a.y = drive u := by
  rw [←h.cable_eq, Primary.cable_eq]; simp [Stem.cols, h.phase, h.geo]

lemma cost (g : purse 0 u) : Price (-c 33) a := by
  have p : Price (-c 29) (drive u) := by
    have k := bends.price h.good.trio boat.plain (Small.cost_trio g) boat.price
    rw [max_eq_left (by unfold base; price [])] at k
    exact k.neg.mono (by unfold Single.fee; price [])
  exact (Primary.cost range_base h.allow (h.cable_eq ▸ p) (h.miss ▸ .zero)).mono (by price [])

end Reply

/-! ## Differentiating the chamber Ward bound

It applies all along this curve because the packet motion is
small in carrier L², and we move the potential by compensation.
The fact that the unperturbed packet gradient vanishes kills
the test-variation term.
-/

namespace ShiftField

def insert : Eye Sky Bud where
  view v := { (0:Bud) with W := v }
  add _ _ := by ext <;> simp
  smul _ _ := by ext <;> simp
  price h := ⟨Price.zero, Price.zero, Price.zero, h, Price.zero, Price.zero⟩
  arc h := ⟨Arc.const _, Arc.const _, Arc.const _, h, Arc.const _, Arc.const _⟩

def line (a : Aux) (t : K) := stem.toBud + t • a.y

def path (a : Aux) (t : K) :=
  let z := line a t
  z + insert (compensator z.X - field z)

lemma z (a) : path a 0 = stem.toBud := by
  have e := PrimeLaws.miss
  rw [miss_eq PrimeLaws.lam, sub_eq_zero] at e
  simp [path, line, e, insert.zero]

lemma X (a t) : (path a t).X = (line a t).X := add_zero _

lemma path_lam (a t) : (path a t).lam = (line a t).lam := add_zero _

lemma path_field (a t) : field (path a t) = compensator (path a t).X := by
  have e (v) : field (insert v) = v := funext (fun _ => sub_zero _)
  rw [X, path, field.add, e, add_sub_cancel]

structure Good (a : Aux) : Prop where
  frame : Frame base a
  miss : targetMiss a = 0
  nice : Nice pose base a.y.X

namespace Good

variable (h : Good a) {t : K}
include h

lemma nice_t (ht : t ∈ delta) : Nice pose base (line a t).X := boat.line h.nice ht

lemma lam_t (t) : (path a t).lam = 0 := by
  simp [path_lam, line, h.frame.lam, PrimeLaws.lam]

lemma trial (ht : t ∈ delta) : Trial pose (path a t) := by
  have c : Nice pose base (path a t).X := X .. ▸ h.nice_t ht
  refine ⟨c, h.lam_t _, ?_⟩
  have e : WGeo.miss (path a t) = 0 := by rw [miss_eq (h.lam_t t), path_field, sub_self]
  have k : (path a t).pot = -air (path a t).X := eq_neg_of_add_eq_zero_right e
  rw [k]
  exact raw_neg c.air_raw

lemma fit (ht : t ∈ delta) : BFit base (path a t) := by
  have f : BFit base (line a t) := range_base.perfect.fits.add (h.frame.fits.smul _)
  have v : EvenZ base (compensator (line a t).X - field (line a t)) :=
    (h.nice_t ht).even.sub (f.W.sub (.const _))
  have e : BFit base 0 := .zero
  exact f.add ⟨e.lam, v, e.X⟩

lemma arc : Arc (path a) :=
  let b : Arc (line a) := .gline _ _
  b.gadd (insert.arc ((boat.arc h.nice).gsub (field.arc b)))

lemma price : ∃ q, ∀ t ∈ delta, Price q (path a t) := by
  obtain ⟨p, s⟩ := range_base.group.finite range_base.perfect.fits
  obtain ⟨r, y⟩ := range_base.group.finite h.frame.fits
  let q := min 0 (min p r)
  refine ⟨q, fun t ht => ?_⟩
  have b : Price q (line a t) :=
    (s.mono (by simp [q])).add (((show High 0 t from ht).price.smul y).mono (by simp [q]))
  exact b.add (insert.price (((FrontTheory.raw (h.nice_t ht)).price.mono
    (min_le_left ..)).sub (field.price b)))

lemma dif : HasDifZ (path a) 0 1 a.y := by
  have b : HasDifZ (line a) 0 1 a.y := (hasDifZ_line_iff (f := id)).mpr .id
  have c : HasDifZ (fun t => compensator (line a t).X) 0 1 (backlight a) :=
    hasDifZ_line_iff.mpr (boat.here.gamma.dif boat.toTest h.nice.toTest)
  have e := h.miss
  rw [h.frame.miss, sub_eq_zero] at e
  exact (b.add (insert.hasDifZ (c.sub (field.hasDifZ b)))).congr_value (by
    rw [e, sub_self, insert.zero, add_zero])

lemma g_arc : Arc (fun t => (path a t).G) :=
  let ⟨_, p⟩ := h.price
  (range_base.group.arc (fun _ => h.fit) h.arc p).1

lemma g_plain (ht : t ∈ delta) : (path a t).G.Plain :=
  (range_base.test (range_base.group.G (h.fit ht))).plain

lemma g_dif : HasDifZ (fun t => (path a t).G) 0 1 (stem.dG a.y) :=
  let ⟨_, p⟩ := h.price
  range_base.G_path h.arc (z _) (fun _ => h.fit) p h.dif

lemma focus_plain (i) (ht : t ∈ delta) : (focus i (path a t).X).Plain :=
  ((h.trial ht).nice.focus i).plain

lemma focus_arc (i) : Arc (fun t => focus i (path a t).X) :=
  fun _ => (Arc.const _).gsmul ((Bud.eye_X.arc h.arc).apply _)

lemma test_plain (i k) (ht : t ∈ delta) : (test pose (path a t).X i k).Plain :=
  let x := h.focus_plain i ht
  let b := x.retain.time 0
  match k with
  | false => b
  | true => (moves.rDil.plain x).sub (b.smul _)

lemma test_arc (i k) : Arc (fun t => test pose (path a t).X i k) :=
  let b := (Sheaf.arc_actions (h.focus_arc i) (fun _ => h.focus_plain i)).time (.const 0)
  match k with
  | false => b
  | true => (moves.rDil_arc (fun _ => h.focus_plain i) (h.focus_arc i)).gsub
      ((Arc.const _).gsmul b)

variable [Degree.PairTheory]

lemma force_grade : Price 0 (probe pose stem.X (stem.dG a.y)) := by
  suffices ∀ i k, Price 0 (budPair 0 (stem.dG a.y) (test pose stem.X i k)) from
    ⟨fun i => this i _, fun i => this i _⟩
  intro i k
  have ar := arc_budPair (fun _ => h.g_plain) (fun _ => h.test_plain i k) h.g_arc (h.test_arc i k)
    (.const 0)
  have d := hasDifZ_budPair (fun _ => h.g_plain) (fun _ => h.test_plain i k)
    h.g_arc (h.test_arc i k) 0 zero_mem_delta
  rw [h.g_dif.difZ, z, PrimeLaws.packet, budPair_bilinear.zero_left, add_zero] at d

  rw [←d.difZ, ←zero_add (0:ℝ)]
  refine ar.price_difZ (fun t ht => ?_) zero_mem_delta .one
  cases k
  · exact (h.trial ht).price.1 i
  · exact (h.trial ht).price.2 i

end Good
end ShiftField

variable [Degree.PairTheory]

/-! ## Steering gain

A small pattern produces a small velocity response. We split it
into the direct socket reply, where we use the packet estimate
plus the chamber probes, and a tiny toy correction.
-/

/-- The change in the wind. -/
def changeWind (u : Cmd) := breeze' (reply u)

lemma wind_sub (h : u.Good) (g : v.Good) :
    changeWind (u-v) = changeWind u - changeWind v := by
  unfold changeWind
  rw [←((reply_spec h).sub (reply_spec g)).eq_reply]
  exact (reply_spec h).frame.breeze'_sub (reply_spec g).frame

lemma wind_smul (h : u.Good) (t : K) :
    changeWind (t • u) = t • changeWind u := by
  unfold changeWind
  rw [←((reply_spec h).smul t).eq_reply]
  exact (reply_spec h).frame.breeze'_smul t

private lemma cancel_neg {E : Type} [AddCommGroup E] [Module K E] (q : ℝ) (x : E) :
    mon q • mon (-q) • x = x := by rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne']

lemma socket_gain (h : purse 0 u) (s : Safe base a) (d : cable a = drive u)
    (m : targetMiss a = 0) : Price 0.8 (knob a) ∧ flux 0.8 (breeze' a) := by
  have g := purse_good h
  obtain ⟨y, n⟩ := socket_response (q := base) s (d ▸ g.pure)
    (by rw [d, sub_self]; exact Small.cost_drive h) (m ▸ .zero)
  have large : ShiftField.Good (mon (-0.8) • a) :=
    ⟨s.toFrame.smul _, by rw [s.targetMiss_smul, m, smul_zero],
      (y.smul _).nice ((n.smul (.mon _)).mono (by unfold base;price []))⟩
  have f := large.force_grade
  rw [Aux.smul_y, range_base.variations.dG_smul s.fits, map_smul] at f
  have k := (Price.mon 0.8).smul f
  rw [add_zero, cancel_neg] at k
  have e := congrArg (probe pose stem.X) d
  rw [cable_eq, map_add, prime_seated.column (no_phase g s d)] at e
  constructor
  · change Price 0.8 (readKnobs _)
    rw [eq_sub_of_add_eq' e]
    exact ((Small.probe_drive h).mono (by unfold base; price [])).sub k
  · have l : flux 0 (breeze' _) := boat.flux_change large.nice
    rw [s.breeze'_smul] at l
    simpa only [add_zero, cancel_neg] using l.smul (.mon 0.8)

lemma unit_gain (h : purse 0 u) : flux 0.7 (changeWind u) := by
  have g := purse_good h
  obtain ⟨a, s, d, m⟩ := socket range_base g.pure.fit g.pure.axial .zero
  obtain ⟨k, l⟩ := socket_gain h s d m
  obtain ⟨p, e⟩ := tuned.rank.surj (lock 0 a)
  obtain ⟨b, t⟩ := toy p
  have hp := tuned.rank.cost 0.8 p (e.symm ▸ lock_price k)
  have r : Reply u (a+b) :=
    ⟨g, attach s t e,
      by rw [s.cable_add t.toFrame, d, t.cable_zero, add_zero],
      by rw [s.targetMiss_add t.toFrame, m, t.miss_zero, add_zero]⟩
  rw [changeWind, ←r.eq_reply, s.breeze'_add t.toFrame]
  exact (l.mono (by norm_num)).add ((t.flux_bound hp).mono (by norm_num))

lemma gain {q} (h : purse q u) : flux (q+0.7) (changeWind u) := by
  have k := (unit_gain (neg_add_cancel q ▸ h.smul (.mon (-q)))).smul (.mon q)
  rwa [wind_smul (purse_good h), cancel_neg] at k

/-! ## Steering by feedback -/

def returnPattern (u : Cmd) : Cmd :=
  (free (radial (changeWind u)), Mer.potential (changeWind u))

lemma return_purse {q} (h : purse q u) : purse (q+0.7) (returnPattern u) :=
  let ⟨s, p, c⟩ := gain h
  ⟨cash_free c, Mer.potential_price s p⟩

lemma return_sub (h : purse 0 u) (g : purse 0 v) :
    returnPattern u - returnPattern v = returnPattern (u-v) := by
  unfold returnPattern
  rw [wind_sub (purse_good h) (purse_good g), radial.sub,
      Mer.potential_sub (gain h).1 (gain g).1, Prod.mk_sub_mk]
  congr 1
  funext; simp only [Pi.sub_apply, free, mean_sub]; abel

lemma purse_loss (h : u.Good) {q} (p : Price q u) : purse (q-base) u :=
  ⟨⟨h.time, p.1.mono (sub_le_self _ positive_base.le), grad_price h.time.reg positive_base.le p.1⟩,
   h.hit, p.2.mono (sub_le_self _ positive_base.le), grad_price h.hit.reg positive_base.le p.2⟩

/-- Picard at natural tier; every two steps we also gain on the
ordinary (value-only) valuation. -/
lemma steer {target : Cmd} (h : purse 0 target) :
    ∃ u, purse 0 u ∧ returnPattern u - target = u := by
  let f := fun x => returnPattern x - target
  have m {x} (hx : purse 0 x) : purse 0 (f x) :=
    ((return_purse hx).mono (by norm_num)).sub h
  have l {x y} (hx : purse 0 x) (hy : purse 0 y) {q} (p : purse q (x-y)) :
      purse (q+0.7) (f x - f y) := by
    unfold f
    rw [sub_sub_sub_cancel_right, return_sub hx hy]
    exact return_purse p

  have b : BasinZ (fun x => f (f x)) {x | purse 0 x} := {
    nonempty := ⟨0, show purse 0 0 from .zero⟩
    mapsTo := fun _ hx => m (m hx)
    finite := fun _ x _ y => ⟨_, (Wallet.val.sub (W := purse) (p := 0) x y).price⟩
    complete := .of_closed (fun _ _ g c => Wallet.val.limit (W := purse) (p := 0) c (.of_forall g))
    contraction := ⟨0.3, by norm_num, fun _ x _ y _ p =>
      (l (m x) (m y) (l x y (purse_loss (purse_good (Wallet.val.sub (W := purse) (p := 0) x y)) p))).price.mono
        (by unfold base;price [])⟩
  }
  exact ⟨_, b.mem, b.uniq (m b.mem) b.mem (congrArg f b.fixed) b.fixed⟩

/-! ## Installing the steering -/

variable [Stencil]

def shape : Sky := fun n => Stencil.poly (n.val 2)

lemma shape_cash : cash 0 shape := by
  have r : Reg 0 shape := RegularZ.sum (t := Finset.univ)
    (fun i _ => (RegularZ.const (Stencil.b i)).mul ((((tightZ_ksph_val 2).regularZ le_rfl).apply 2).pow (2*(i.val+1))))
  have p : Price 0 shape := by
    intro n
    unfold shape Stencil.poly
    refine Price.sum fun i _ => ?_
    have b : Price 0 (Stencil.b i) := Price.one.of_abs_le (by rw [abs_one];exact Stencil.bound i)
    zprice [b, (exactPrice_ksph_val n).price 2]
  refine ⟨⟨⟨fun n => ?_, r.weaken positive_base.le⟩, fun θ n => ?_⟩, p,
    sub_zero (0:ℝ) ▸ grad_price r le_rfl p⟩
  · simp [shape, Stencil.poly, show (-n).val = -n.val from rfl, pow_mul]
  · simp [shape, KS2.rotate, KS3.az_mulVec]

def goalPattern : Cmd := (free shape, 0)

lemma goal_cost : purse 0 goalPattern := ⟨cash_free shape_cash, .zero⟩

structure TunedCmd (u : Cmd) : Prop where
  cost : purse 0 u
  eq : returnPattern u - goalPattern = u

namespace TunedCmd
variable (h : TunedCmd u)
include h

lemma fst : free (radial (changeWind u)) - free shape = u.1 := congrArg Prod.fst h.eq

lemma snd : Mer.potential (changeWind u) = u.2 :=
  (sub_zero _).symm.trans (congrArg Prod.snd h.eq)

lemma wind : flux 0 (changeWind u) := (unit_gain h.cost).mono (by norm_num)

lemma reply_ok : Reply u (reply u) := reply_spec (purse_good h.cost)

lemma mean_time : mean u.1 = 0 := by
  rw [←h.fst, mean_sub, mean_free, mean_free, sub_self]

lemma mean_hit : mean u.2 = 0 := by rw [←h.snd, Mer.potential_mean h.wind.1]

def shift (u : Cmd) := mean (radial (changeWind u)) - mean shape - offset u

lemma price_shift : Price 0 (shift u) :=
  let c := h.wind.2.2
  ((price_mean c.1.even.lifts c.2.1).sub (price_mean shape_cash.1.even.lifts shape_cash.2.1)).sub
    (Small.cost_offset h.cost)

lemma velocity (n) :
    let z := Oar.response (command u) (reply u).y n
    z ⬝ᵥ n.val = Stencil.poly (n.val 2) + shift u ∧ z 2 - (z ⬝ᵥ n.val) * n.val 2 = 0 := by
  let w := changeWind u
  let t := u.1 n + offset u
  let z := w n - t • n.val - grad u.2 n
  change z ⬝ᵥ n.val = shape n + _ ∧ z 2 - (z ⬝ᵥ n.val) * n.val 2 = 0
  have e : z ⬝ᵥ n.val = radial w n - t := by
    unfold z
    rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, n.property,
        dotProduct_comm (grad u.2 n), Mer.grad_tan, sub_zero, smul_eq_mul, mul_one];rfl
  rw [e]
  constructor
  · unfold t
    rw [←h.fst]
    simp only [free, Pi.sub_apply, w, shift]
    karith
  · unfold z
    have f : grad u.2 n 2 = w n 2 - radial w n * n.val 2 := h.snd ▸ Mer.defect h.wind.1 n
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f]
    karith

abbrev asTurn (u : Cmd) : Turn := ⟨(1/2 : K) • u.1, u.2⟩

lemma law : letI := asTurn u; TurnLaw := by
  let := asTurn u
  have hg : cash 0 Turn.cmd :=
    add_zero (0:ℝ) ▸ h.cost.1.smul (show Price 0 (1/2 : K) by zprice [])

  have e : mean Turn.cmd = 0 := by
    change mean ((1/2 : K) • u.1) = 0;rw [mean_smul, h.mean_time, smul_zero]
  have k : base ≤ baseTier := by unfold base baseTier; price []
  exact ⟨⟨hg.1.even.weaken k, e⟩, ⟨h.cost.2.1.even.weaken k, h.mean_hit⟩,
    hg.price.mono (by price []), h.cost.2.price.mono (by price []), hg.1.axial, h.cost.2.1.axial⟩

lemma oar : letI := asTurn u; OarTheory := by
  let := asTurn u
  have e : Oar.oar (offset u) = command u := by
    refine Trio.ext rfl (funext fun n => ?_) rfl
    change 2 * ((1/2 : K) * u.1 n) + offset u = u.1 n + offset u
    karith
  have r := h.reply_ok
  have a : ({ (0 : Aux) with y := (reply u).y }) = reply u :=
    Aux.ext rfl r.geo.symm r.phase.symm
  have neg : -(c 34 : ℝ) ≤ 0 := by price []
  refine ⟨(reply u).y, offset u, shift u, ?_⟩
  rw [e, a]
  refine ⟨r.allow,
    ⟨(r.cost h.cost).1.mono (by price []), (Small.cost_offset h.cost).mono neg,
      h.price_shift.mono neg, (Small.cost_trio h.cost).mono neg⟩,
    ?_, r.respond, r.miss, h.velocity⟩
  unfold Bud.ρ; rw [PrimeLaws.lam]; exact weigh_clock u

end TunedCmd

def program : Cmd := Classical.epsilon TunedCmd

lemma program_ok : TunedCmd program :=
  let ⟨_, c, e⟩ := steer goal_cost
  Classical.epsilon_spec (p := TunedCmd) ⟨_, c, e⟩

@[instance_reducible]
def turn : Turn := TunedCmd.asTurn program

attribute [local instance] turn

theorem turn_law : TurnLaw := program_ok.law
theorem oar : OarTheory := program_ok.oar

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.WGeo.Primary.turn
  SmoothBranching.ADS.WGeo.Primary.turn_law
  SmoothBranching.ADS.WGeo.Primary.oar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
