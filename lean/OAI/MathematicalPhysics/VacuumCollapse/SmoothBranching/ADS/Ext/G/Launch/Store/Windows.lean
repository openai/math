module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store.Depot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilAperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrandAPI

/-!
# Wave fronts in the lot

Reflecting proof (ADS G end). What near the windows of the body
pencil? We need the waves there (support), and we need a good phase
throughout these windows (matching to the launch pencil, approximate
nullity). Here we verify this geometry from the individual leg calculations.

Think of three pulse coordinates:

* `lag`: on the nominal body pencil, relative to an encounter time;
* `pitchLabel`: on the matching pencil in the cell;
* `offset`: a fixture there (localization by reference front, not ray-traced).

Cell quantities are available both at the lot dial and the nominal dial,
linked by palette calculus. At nominal, near the encounter ray family
(small `lag`), we follow a ray out of the cell, identifying its label and
lag. The offset is close, even for the lot dial. We also need a converse,
for support. Doesn't require any global coverage by the local charts:
we only work on small offsets or small lags, depending on direction.
Here the encounter time index `j` ranges even over zoom integers. Leg
charts are addressed via the `portal`, with stamp basepoint `hue`
(including a deck translation).

Two balances:

* Nullity can't afford a crude phase approximation. Along the way we
  compare the null form by full gradient transformation; then we can
  use small **metric** changes. See `Lot.null`.
* For matching the gradient we can work with phase values first.
  We couldn't simply compare to the offset, since proximity isn't that
  strong! Instead, dial variation is very small and at the nominal
  dial we have exact matching of ray labels. See `Lot.phase_error`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

/-!
## Counting chord windows

Pulse offset on the body pencil; compatibility with spacing.
-/

section

/-! ### Clock -/

section
variable [Aria] [Aurora] [Aria.Sound]

theorem lam_pos : 0 < ticks.lam :=
  (by norm_num : (0:K) < 0.999).trans_le good.lam_mem.1

theorem step : ticks.step = ticks.lam * K.pi :=
  (div_eq_iff (zero_lt_two.trans_le good.beats_ge).ne').mpr
    (by rw [good.period_eq]; ring)

theorem pitch_price : Price 0 ticks.pitch :=
  Price.one.of_abs_le ((abs_of_pos good.pitch_pos).le.trans
    (good.pitch_le.trans ((by norm_num : (0.001:K) ≤ 1).trans (le_abs_self _))))

theorem center_plus (j i : K) :
    ticks.center (j + i * ticks.beats) = ticks.center j + i * ticks.period := by
  unfold Ticks.center; rw [step, good.period_eq]; ring

end

theorem scalar_two : Price 0 (2 : K) := by
  simpa only [one_add_one_eq_two] using (Price.one (A:=K)).add Price.one

theorem bump {a b : K} (h : High 0 (a - b)) :
    |a| < |b| + 1/100 := by
  nth_rw 1 [← add_sub_cancel b a]
  apply lt_of_le_of_lt (abs_add_le ..)
  gcongr
  simpa only [abs_of_pos (by norm_num : (0:K)<1/100)] using h.abs_lt
    (show Low 0 (1/100 : K) by zprice [])

/-! ### The nominal body pencil -/

variable [Nest]

abbrev pen := Nest.seed.pen

section
open Metro
variable [Loom] [Dress] [Aria] [Wire] [Tor.Actual] [Nest.OK]

omit [Loom] [Dress] [Aria] [Wire] [Tor.Actual] [Nest.OK] [Nest] in
theorem allowance : 0 < deposit ∧ 2*deposit + cost < R := by
  unfold deposit R cost; constructor <;> price []

theorem Q_token (i x) : Token deposit (-deposit) (fun y => Nest.seed.recv y i) x :=
  ⟨(Nest.OK.ready.recv.hol x).apply i, fun y _ => Nest.OK.ready.recv.price y i⟩

theorem Q_hol (i x) : Hol (pen.Q i) (disc R x) :=
  Hol.id.add ((Q_token i x).narrow (by rarith [allowance, base])).hol

theorem Q_at (i x) : HolAt (pen.Q i) x := ⟨_, Q_hol i x⟩
theorem q_hol (i x) : Hol (pen.q i) (disc R x) := (Q_hol i x).apply _

variable [ArcTheory]

theorem dif_Q (i x) {p v} (h : Price p v) :
    Price (p - 2*deposit) (difZ (pen.Q i) x v) := by
  change Price _ (difZ (fun y => y + Nest.seed.recv y i) _ _)

  let a := Q_token i x
  rw [HolAt.id.difZ_add a.holAt, difZ_id]
  exact (h.mono (by rarith [allowance])).add ((a.dif h).price.mono (by rarith))

theorem dif_q (i x) {v} (h : Price 0 v) :
    Price (0 - 2*deposit) (difZ (pen.q i) x v) := by
  unfold Pencil.q; rw [(Q_at i x).difZ_apply]
  exact dif_Q i x h _

theorem slide_q (i) {x y} (a : y ∈ disc R x) :
    High cost (pen.q i y - pen.q i x) :=
  ((q_hol i x).high_sub_of_difZ (fun y _ _ h => dif_q i y h) a mem_disc_self a).mono
    (by rarith [allowance])

end

variable [Aria]

/-- Pitch-normalized label offset. -/
def lag (i : Bool) (j : K) (x : KV 4) :=
  (pen.q i x - ticks.center j) / ticks.pitch

/-- This leg occurs on chord j modulo period. -/
def Chord [Loom] [Dress] (l : Label K) (j : K) : Prop :=
  ∃ m, IntK m ∧ j = l.slot.chord + m * Dress.D

def Here (l : Label K) (i : Bool) :=
  InWindow ticks pen l.slot.chord i

variable [Aurora] [Aria.Sound]

theorem lag_mul (i j x) :
    ticks.pitch * lag i j x = pen.q i x - ticks.center j := by
  unfold lag; field_simp [good.pitch_pos.ne']

variable [Loom] [Dress] [Beacon] [Lens] [Aria.OK]

theorem here_iff {l i b x} :
    Here l i b x ↔ ∃ j, Chord l j ∧ |lag i j x| ≤ b := by
  have step (m) :
      |lag i (l.slot.chord + m * Dress.D) x| ≤ b ↔
        |pen.q i x - ticks.center l.slot.chord - m * ticks.period| ≤ b * ticks.pitch := by
    rw [lag, ← Aria.OK.beats, center_plus, sub_add_eq_sub_sub, abs_div,
      abs_of_pos good.pitch_pos, div_le_iff₀ good.pitch_pos]
  constructor
  · rintro ⟨m, h, a⟩
    exact ⟨_, ⟨m, h, rfl⟩, (step m).mpr a⟩
  · rintro ⟨_, ⟨m, h, rfl⟩, a⟩
    exact ⟨m, h, (step m).mp a⟩

omit [Beacon] [Lens] [Aria.OK] in
theorem slide [Wire] [Tor.Actual] [Nest.OK] [ArcTheory]
    (i j) {x y} (a : y ∈ disc R x) :
    High 0 (lag i j y - lag i j x) := by
  rw [lag, lag, ← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv]
  exact ((slide_q i a).mul_price (show Price (-cost) _ from Aria.Sound.frugal.pitch)).mono
    (by rarith)

omit [Nest] [Aria] [Aurora] [Aria.Sound] [Aria.OK] in
theorem Lot.chord_int [Wire] [Capsule] [Shade] (d : Lot)
    {l j} (hl : l ∈ d.grid.set) (h : Chord l j) : IntK j := by
  obtain ⟨_, b, rfl⟩ := h
  exact (mem_gridBoxZ_set_k.mp (d.kit.label hl).slotFacts.chord).1.add
    (b.mul d.kit.beats_int)

end

/-!
## Following labels through a chord

Compatibility at station of local and global pencils.
-/

section

/-- Integer by which the leg chart is shifted: ingoing leg
needs the next shift. -/
def shift (i : Bool) (j : K) : K := j + (bif i then 0 else 1)

theorem shift_int (i) {j} (a : IntK j) : IntK (shift i j) := by
  apply a.add
  cases i
  · exact .one
  · exact .zero

def post (j : K) := K.pi/2 + j*K.pi

theorem post_leg (i j) :
    KSph.sign i * (K.pi/2) + shift i j * K.pi = post j := by
  cases i <;> simp [shift, KSph.sign, post]; ring

def slideBack (i : Bool) (j : K) (x : KV 4) :=
  shiftT (-(shift i j * K.pi)) x

theorem forth_eq (i j x y) :
    x = y + (shift i j * K.pi) • dt ↔ slideBack i j x = y := by
  rw [show slideBack i j x = x - (shift i j * K.pi) • dt by
    funext k; fin_cases k <;> simp [slideBack, shiftT, dt, sub_eq_add_neg] <;> rfl,
    sub_eq_iff_eq_add]

variable [Loom] [Dress]

abbrev hue (i j) := Wire.onTurn (shift i j)

variable [Beacon] [Lens] [Wire]

def link (i : Bool) (j : K) (x : KV 4) :=
  (Wire.pen.q i x - post j) / Pulse.pitch

omit [Dress] [Beacon] [Lens] in
theorem link_spec (i j x t) :
    link i j x = t ↔ Wire.pen.Q i x 0 = post j + Pulse.pitch * t := by
  rw [link, Pulse.pitch, div_eq_iff (mon_pos _).ne', sub_eq_iff_eq_add', mul_comm]
  rfl

/-- Shared disk shell. -/
def bay := Passage.shell ∩ apron

variable {x : KV 4} {i : Bool} {j : K}

omit [Loom] [Dress] [Lens] [Wire] in
theorem bay_radius (h : x ∈ bay) {y} (e : srad y = srad x) : y ∈ bay := by
  rw [Capsule.Case.srad_eq, Capsule.Case.srad_eq] at e
  simpa [bay, Passage.shell, Lab.shell, apron, chi, show space = @ksp _ 3 by rfl, e] using h

omit [Loom] [Dress] [Lens] [Wire] in
theorem with_time (h : x ∈ bay) (t) : ktx t (ksp x) ∈ bay :=
  bay_radius h (by simp [srad])

omit [Loom] [Dress] [Lens] [Wire] in
theorem bay_move (h : x ∈ bay) (T : Rigid) : T.φ x ∈ bay :=
  bay_radius h (T.srad_φ _)

abbrev zoomP (i j) := Wire.change i false Dress.z₀ (hue i j)
abbrev zoomQ (i j) := Wire.change i true Dress.z₀ (hue i j)
abbrev send (j : K) (a : KV 4) := ktx (post j + Pulse.pitch * a 0) (ksp a)

variable [Shade] [WireOK] [WireCore]

omit [Shade] [WireOK] in
theorem q_bay (h : x ∈ bay) (i) : Wire.pen.Q i x ∈ bay :=
  bay_radius h (WireCore.passage.q_rad _ _ h.1)

theorem q_link_iff (h : x ∈ bay) (n : IntK j)
    {a} (b : a ∈ bay) (s : |a 0| ≤ 6) :
    Wire.pen.Q i x = send j a ↔ slideBack i j x = zoomP i j a := by
  have e := WireOK.agrees i _ (shift_int i n) (a 0) (ksp a) s (with_time b _).1
  rw [post_leg, show ktx (a 0) (ksp a) = a by simp] at e
  rw [← forth_eq]
  change Wire.pen.P i (send j a) = zoomP i j a + _ at e
  rw [← e]
  constructor
  · intro q
    rw [← q, WireCore.passage.pq i x h.1]
  · intro q
    rw [q, WireCore.passage.qp i _ (with_time b _).1]

variable [DressBasic]

theorem reach_link (h : x ∈ bay) (n : IntK j)
    (e : |link i j x| ≤ 2) :
    (hue i j, slideBack i j x) ∈ rect i true Dress.z₀ ∧
    zoomQ i j (slideBack i j x) 0 = link i j x := by
  let a := ktx (link i j x) (ksp (Wire.pen.Q i x))
  have b := with_time (q_bay h i) (link i j x)
  have u : Wire.pen.Q i x = send j a := by
    simp [send, a, ← (link_spec i j x _).mp rfl]
  rw [(q_link_iff h n b (e.trans (by norm_num))).mp u]
  have g : (hue i j, a) ∈ rect i false Dress.z₀ :=
    ⟨b.2, scalar_two.of_abs_le (e.trans (le_abs_self _))⟩
  let w := WireOK.leg i _ (hue i j) DressBasic.vol
  exact ⟨w.maps g, congrFun (w.inverse g) 0⟩

theorem read_link (h : x ∈ bay) (n : IntK j)
    (r : (hue i j, slideBack i j x) ∈ rect i true Dress.z₀)
    (e : |zoomQ i j (slideBack i j x) 0| ≤ 6) :
    link i j x = zoomQ i j (slideBack i j x) 0 := by
  let w := WireOK.leg i _ (hue i j) DressBasic.vol
  have a : zoomQ i j (slideBack i j x) ∈ bay :=
    bay_radius (with_time h _) (w.rad r)
  exact (link_spec i j x _).mpr (congrFun ((q_link_iff h n a e).mpr (w.inverse r).symm) 0)

end

/-!
## A rigid turn

Core alignment and visits.
-/

section

/-- Antipode copy. -/
def mirror (l : Label K) : Rigid :=
  bif Slices.reverse l then Rigid.parity else 1

theorem mirror_time (l) : (mirror l).shift = 0 := by
  cases h : Slices.reverse l <;> simp [mirror, h]

theorem jac (l) : Slices.jac l = (mirror l).mat4 := by
  cases h : Slices.reverse l <;>
    simp [mirror, Slices.jac, h, Rigid.mat4_parity, parity_matrix]

theorem jac_symm (l) : (mirror l).mat4ᵀ = (mirror l).mat4 := by
  cases h : Slices.reverse l <;>
    simp [mirror, h, Rigid.mat4_parity, parityM]

/-- Core map to leg coordinates. -/
def gate (l : Label K) (i : Bool) (j : K) : Rigid :=
  Rigid.delay (-(shift i j * K.pi)) * mirror l

theorem gate_eq (l i j x) :
    (gate l i j).φ x = slideBack i j ((mirror l).φ x) := by
  rw [gate, Rigid.φ_mul, Rigid.φ_delay]
  rfl

theorem gate_mat (l i j) : (gate l i j).mat4 = (mirror l).mat4 := by
  simp [gate]

theorem back (l i j m) : Slices.back l m = (gate l i j).cloth m := by
  rw [Slices.back, jac, Rigid.cloth_apply, gate_mat, jac_symm]

theorem gate_visit (l i j x) :
    Slices.jac l *ᵥ ktx (x 0 - shift i j*K.pi) (ksp x) = (gate l i j).φ x := by
  rw [gate_eq]
  simp [slideBack, shiftT, jac, Rigid.mat4_mulVec, mirror_time, sub_eq_add_neg]

variable [Loom] [Dress] [Beacon] [Lens] [Wire]

section
variable [Aria]

def portal (l : Label K) (i : Bool) (j : K) (x : KV 4) :=
  (gate l i j).φ (pull x)

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] {x : KV 4}

omit [Wire] in
theorem bay_pull (a : x ∈ Floor) : pull x ∈ bay :=
  have b := Aria.OK.maps (realm a)
  ⟨⟨(pull_shore a).1, b.2.trans (add_le_add le_rfl (mon_strictAnti.antitone (by price [])))⟩,
    Lot.apron_pull a⟩

variable [WireCore] [Nest] [Tor.Actual] [Nest.OK]

omit [AxK.Theory] [Wire] [WireCore] [Nest] [Tor.Actual] [Nest.OK] in
theorem station_tick :
    ticks.pitch = ticks.lam * Pulse.pitch ∧
    ∀ j, ticks.center j = ticks.lam * post j := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Aria.OK.lam]; exact Aria.OK.pitch
  rw [Ticks.center, step, post, Aria.OK.start, Aria.OK.lam]; ring

theorem focus (a : x ∈ Floor) (l i j) :
    link i j ((mirror l).φ (pull x)) = lag i j x := by
  have q : Wire.pen.q i ((mirror l).φ (pull x)) = Wire.pen.q i (pull x) := by
    unfold mirror
    cases Slices.reverse l
    · simp
    · exact (congrArg _ (Rigid.φ_parity _)).trans (WireCore.passage.invt i _ (bay_pull a).1)
  rw [link, q, lag, pen, Nest.OK.q i x (realm a), ticks_eq, station_tick.2 j,
    station_tick.1, ← mul_sub, mul_div_mul_left _ _ lam_pos.ne']

end

variable [IntegrationTheory] [Shade] [Spoke]
variable {x : KV 4} {ξ : Dial}

omit [Wire] in
theorem delay (v : Vol ξ) (h : x ∈ bay) (i) {j} (n : IntK j) :
    stone ξ (hue i j) (slideBack i j x) = central ξ x := by
  let y s := ktx (x 0 + -(s * K.pi)) (ksp x)
  have m (s) : y s ∈ moat := .inl (with_time h _).2
  let θ (s : K) := x 0 • Dress.speed.ν + s • Phase.deck
  let f s := Dress.g ξ (θ s) (y s)
  let g := Spoke.tablet v
  have lifts {U} : LiftsOn f U := by
    have a : LiftsOn y U :=
      (Pulse.lifts_ktx 3).comp (((LiftsOn.const _).add (LiftsOn.id.mul (.const _)).neg).pair
        (.const _)) (fun _ _ => trivial)
    have b : LiftsOn θ U := (LiftsOn.const _).add (LiftsOn.id.smul (.const _))
    exact g.regular.liftsOn.comp (b.pair a) fun _ _ => ⟨trivial, m _⟩
  have q (s) : f (s+1) = f s := by
    have t := g.deck (θ (s+1)) _ _ (m (s+1))
    have e := (g.per.phase _ (m s)).deck_twice (θ s)
    rw [show x 0 + -((s+1)*K.pi) + K.pi = x 0 + -(s*K.pi) by ring,
      show θ (s+1) = θ s + Phase.deck by simp [θ, add_smul, add_assoc]] at t
    dsimp [f, y]
    rw [show θ (s+1) = θ s + Phase.deck by simp [θ, add_smul, add_assoc], ← t]
    exact e
  have step {a b} (u : IntK a) (w : IntK b) (r : a ≤ b) : f b = f a :=
    sub_eq_zero.mp ((gridBoxZ_telescope u w r lifts).symm.trans
      (by simp_rw [q, sub_self]; exact integralZ_zero _))
  have e : f (shift i j) = f 0 := (le_total 0 _).elim (step .zero (shift_int i n))
    (fun h => (step (shift_int i n) .zero h).symm)
  rw [stone, central, Lab.stamp_apply, Lab.stamp_apply,
    show hue i j + slideBack i j x 0 • Dress.speed.ν = θ (shift i j) by
      simp only [hue, slideBack, shiftT, ktx_zero, θ, Wire.onTurn, add_smul, neg_smul]; abel]
  exact e.trans (by simp [f, θ, y])

omit [Wire] in
theorem gate_stamp (v : Vol ξ) (h : x ∈ bay) (l i) {j} (n : IntK j) :
    (gate l i j).cloth (stone ξ (hue i j) ((gate l i j).φ x)) = central ξ x := by
  rw [gate_eq, delay v (bay_move h _) i n, Rigid.cloth_apply, gate_mat]
  unfold mirror
  cases Slices.reverse l
  · simp
  · change Rigid.parity.mat4ᵀ * _ * Rigid.parity.mat4 = _
    let y := Rigid.parity.φ x
    have a := (Spoke.tablet v).invt (0 + x 0 • Dress.speed.ν) _ _
      (show ktx (y 0) (ksp y) ∈ moat from .inl (with_time (bay_move h _) _).2)
    have b : ktx (y 0) (- ksp y) = x := by simp [y, Matrix.neg_mulVec]
    rw [b, show ktx (y 0) (ksp y) = y by simp] at a
    simpa only [Bool.cond_true, central, Lab.stamp_apply, y, Rigid.φ_zeroCoord, Rigid.shift_parity, add_zero,
      Rigid.mat4_parity, show parityMᵀ = parityM by simp [parityM], ← parity_matrix] using a.symm

end

/-!
## Price along the dial

Traversing between the paid and nominal metrics.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

section
omit [Aria]
variable [ArcTheory] [DressBasic]

theorem travel {p : ℝ} (f : Dial → K) (a : ∀ z, Vol z → Price p (f z))
    (b : ∀ z, FullLine z → Arc (fun t => f (z t))) :
    Price (p+d.e/2) (f d.ξ - f Dress.z₀) := by
  let v := (mon (-(d.e/2))) • (d.ξ - Dress.z₀)
  let z (t : K) := Dress.z₀ + t • v
  have w : FullLine z := by
    refine ⟨fun _ => (Arc.const _).add (Arc.id.smul (.const _)), fun t h => ⟨?_, ?_⟩⟩
    · exact DressBasic.vol.lifts.add ((LiftsOn.const t).smul
        ((LiftsOn.const (mon (-(d.e/2)))).smul (d.vol.lifts.sub DressBasic.vol.lifts)))
    · dsimp [z]; rw [add_sub_cancel_left]
      exact (h.price.smul ((Price.mon _).smul d.data.pay.near_z)).mono
        (by rarith [d.cost₂, d.cash, show (s 831:ℝ) < R by unfold R; price []])
  have endpt : z (mon (d.e/2)) = d.ξ := by simp [z, v, smul_smul, ← mon_add]
  have step := Price.mon (d.e/2)
  rw [← endpt]
  nth_rw 1 [← show z 0 = Dress.z₀ by simp [z]]
  exact (b z w).price_sub (fun t h => a _ (w.vol t h)) (step.high (by rarith [d.cash]))
    High.zero (by rwa [sub_zero])

end

omit [Aria]

abbrev song := Slices.recipe d.c d.r

theorem boll {l} (hl : l ∈ d.grid.set) : d.song l ∈ Catalyst.Boll := by
  have a := d.balance.mem l hl
  unfold song Slices.recipe
  cases Slices.reverse l
  · exact a
  · exact Catalyst.Recipe.turn_mem a

variable [DressBasic] [StrandTheory]
variable {θ : Phase} {y : KV 4} {i : Bool}

theorem moor : (θ, y) ∈ rect i true d.ξ ↔ (θ, y) ∈ rect i true Dress.z₀ := by
  rw [StrandTheory.rect_eq_rect _ _ d.vol DressBasic.vol]

variable [ArcTheory]

theorem sound {f : Cell K} {p} (s : Strung i true f) (a : Cell.Due i true p f)
    (h : (θ, y) ∈ rect i true d.ξ) :
    Price (p+d.e/2) (f d.ξ θ y - f Dress.z₀ θ y) :=
  d.travel (fun z => f z θ y)
    (fun z v => a z v θ y (by rwa [StrandTheory.rect_eq_rect _ _ v d.vol]))
    (fun _ b => s.line b (d.moor.mp h))

theorem off_near [WireOK] (h : (θ, y) ∈ rect i true d.ξ) :
    High 0 (pitchLabel i Dress.z₀ θ y - off i true d.ξ θ y) :=
  let a := d.sound Strung.off_field (p:=0) (fun _ _ _ _ h => h.2) h
  let w := WireOK.leg i _ θ DressBasic.vol
  (show High 0 (_ - _) from (w.offset (d.moor.mp h)).high (by norm_num)).sub_trans
    (a.high (by rarith [d.cash])).sub_symm

theorem tuning {l} (hl : l ∈ d.grid.set)
    (h : (θ, y) ∈ rect i true d.ξ) :
    Price (-65*d.r/100) (d.w.phase i d.ξ (d.song l) θ y -
      mon (-d.r)*(d.song l).b*(Capsule.lam * Pulse.pitch * pitchLabel i Dress.z₀ θ y)) := by
  let b := d.boll hl
  let t := d.music.phase i
  let s := d.sound (t.strung b) (fun _ v => t.cost _ v _ b) h
  have p : -65*d.r/100 ≤ -1.02*d.r+d.e/2 := by
    rw [show (1.02:ℝ) = 102/100 by norm_num]
    rarith [d.cash]
  have q : -65*d.r/100 ≤ -0.65*d.r := by
    rw [show (0.65:ℝ) = 65/100 by norm_num]
    rarith
  exact (s.mono p).sub_trans
    ((d.music.flight DressBasic.vol b (d.moor.mp h)).phase.mono q)

end Lot

/-!
## Visits

Chord windows and visits at a launching lot.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable {l : Label K} {i : Bool} {j : K} {x : KV 4}

abbrev offset (l i j x) := off i true d.ξ (hue i j) (portal l i j x)

abbrev windowLabel (l i j x) := pitchLabel i Dress.z₀ (hue i j) (portal l i j x)

structure Sight (l : Label K) (i : Bool) (j : K) (x : KV 4) : Prop where
  chord : Chord l j
  rect : (hue i j, portal l i j x) ∈ rect i true d.ξ

variable {d}

theorem Sight.visits (a : d.Sight l i j x) :
    Slices.Visits d.ξ l i (pull x) j (hue i j) (portal l i j x) :=
  ⟨a.chord, rfl, (gate_visit ..).symm, a.rect⟩

theorem sight {θ y} (a : Slices.Visits d.ξ l i (pull x) j θ y) : d.Sight l i j x := by
  obtain ⟨n, rfl, e, b⟩ := a
  have : y = portal l i j x := e.trans (gate_visit ..)
  exact ⟨n, this ▸ b⟩

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK]
variable [DressBasic] [StrandTheory] [WireOK] [WireCore] [Nest] [Tor.Actual] [Nest.OK]

theorem reach (hl : l ∈ d.grid.set) (n : Chord l j) (a : x ∈ Floor)
    (e : |lag i j x| ≤ 2) :
    d.Sight l i j x ∧ windowLabel l i j x = lag i j x := by
  rw [← focus a l] at e ⊢
  obtain ⟨r, q⟩ := reach_link (bay_move (bay_pull a) (mirror l)) (d.chord_int hl n) e
  rw [← gate_eq] at r q
  exact ⟨⟨n, d.moor.mpr r⟩, q⟩

variable [ArcTheory]

theorem spot (hl : l ∈ d.grid.set) (n : Chord l j) (a : x ∈ Floor)
    (e : |lag i j x| ≤ 3/2) :
    d.Sight l i j x ∧ |d.offset l i j x| ≤ 2 ∧ windowLabel l i j x = lag i j x := by
  obtain ⟨r, q⟩ := reach hl n a (e.trans (by norm_num))
  rw [← q] at e
  exact ⟨r, (bump (d.off_near r.rect).sub_symm).le.trans
    ((add_le_add e le_rfl).trans (by norm_num)), q⟩

theorem Sight.near (hl : l ∈ d.grid.set) (a : x ∈ Floor)
    (r : d.Sight l i j x) (e : |d.offset l i j x| ≤ 2) :
    High 0 (lag i j x - d.offset l i j x) := by
  have b : High 0 (windowLabel l i j x - d.offset l i j x) := d.off_near r.rect
  have t := (bump b).le.trans (add_le_add e le_rfl)
  have u := d.moor.mp r.rect
  rw [← focus a l]
  unfold windowLabel at t b
  rw [portal, gate_eq] at u t b
  rw [read_link (bay_move (bay_pull a) _) (d.chord_int hl r.chord) u (t.trans (by norm_num))]
  exact b

end Lot

/-!
## Turnstile

The metric and gradient at a portal.
-/

section

section

variable {A B Z W : Type} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
  [Tint Z A] [Tint W B] [Hue A Z] [Hue B W] [AddCommGroup Z] [AddCommGroup W]
  [Module KC Z] [Module KC W] [Tint.Plus Z A] [Tint.Plus W B]
  [Tint.Turns Z A] [Tint.Turns W B]

/-- Complex-linear extension. -/
def dye (f : A →ₗ[K] B) : Z →ₗ[KC] W where
  toFun := tint f
  map_add' _ _ := by apply Tint.ext <;> simp [tint]
  map_smul' t _ := by
    apply Tint.ext <;> simp [tint, Tint.re_cmul, Tint.im_cmul]

theorem re_dye (f : A →ₗ[K] B) (z : Z) : Tint.re (dye f z) = f (Tint.re z) := Tint.re_pack ..
theorem im_dye (f : A →ₗ[K] B) (z : Z) : Tint.im (dye f z) = f (Tint.im z) := Tint.im_pack ..

end

variable [Aria]

/-- Net metric transform, from the leg chart. -/
def cover (l i j x) := (warp x).comp (gate l i j).cloth

/-- Jacobian of the turn. -/
def screen (l i j x) := (gate l i j).mat4 * J x

theorem cover_eq (l i j x m) :
    cover l i j x m = factor x • ((screen l i j x)ᵀ * m * screen l i j x) := by
  simp only [cover, screen, LinearMap.comp_apply, warp_def, Rigid.cloth_apply, Matrix.transpose_mul, mul_assoc]

namespace Lot
variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule]
variable (d : Lot)

abbrev slider := Slices.weight d.c d.r d.k 1
abbrev bill := d.c.bill d.r d.k

abbrev brass (l i j) := d.w.phase i d.ξ (d.song l) (hue i j)
abbrev swell (l i j) := d.w.geom i d.ξ (d.song l) (hue i j)
abbrev line (l j) := d.w.lift d.ξ (d.song l) (hue true j)

variable {l : Label K} {i : Bool} {j : K} {x : KV 4}
variable {d}

theorem Sight.flight (hl : l ∈ d.grid.set) (r : d.Sight l i j x) :
    d.w.Flight d.ξ (d.song l) d.r i (hue i j) (portal l i j x)
      (pitchLabel i d.ξ (hue i j) (portal l i j x)) :=
  d.music.flight d.vol (d.boll hl) r.rect

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK]

lemma sample (hl : l ∈ d.grid.set) (a : x ∈ Floor) (i) :
    d.a.Sample d.c d.w d.r d.k 1 l i (pull x) :=
  d.data.sample l hl i _ (apron_pull a)

theorem Sight.brass (hl : l ∈ d.grid.set) (a : x ∈ Floor) (r : d.Sight l i j x)
    (b : |d.offset l i j x| ≤ 2) :
    d.phase l i x = d.brass l i j (portal l i j x) :=
  (sample hl a i).phase r.visits b

theorem Sight.line (hl : l ∈ d.grid.set) (a : x ∈ Floor) (r : d.Sight l true j x) :
    d.lift l x = d.bill l • cover l true j x (d.line l j (portal l true j x)) := by
  rw [lift, weft_eq, (sample hl a true).lift r.visits, back l true j, map_smul]
  rfl

theorem Sight.swell (hl : l ∈ d.grid.set) (a : x ∈ Floor) (r : d.Sight l i j x) :
    d.geom l i x = d.slider l • dye (cover l i j x) (d.swell l i j (portal l i j x)) := by
  unfold geom
  rw [(sample hl a i).geom r.visits,
    show Slices.back l = (gate l i j).cloth by funext m; exact back ..]
  change dye (warp x) (d.slider l • dye (gate l i j).cloth (d.swell l i j (portal l i j x))) = _
  rw [map_smul]
  congr 1
  apply Tint.ext
  · rw [re_dye, re_dye, re_dye]; rfl
  · rw [im_dye, im_dye, im_dye]; rfl

theorem find_geom (hl : l ∈ d.grid.set) (a : x ∈ Floor)
    (b : d.geom l i x ≠ 0) : ∃ j, d.Sight l i j x ∧ |d.offset l i j x| ≤ 0.45 := by
  obtain ⟨j, _, _, v⟩ := (sample hl a i).off_geom (fun e => b (by
    change dye (warp x) (d.a.geom _ _ _) = _
    rw [e, map_zero]))
  let r := sight v
  refine ⟨_, r, le_of_not_gt fun h => b ?_⟩
  rw [r.swell hl a]
  have g : d.swell l i j (portal l i j x) = 0 := (r.flight hl).off h
  rw [g, map_zero, smul_zero]

theorem find_lift (hl : l ∈ d.grid.set) (a : x ∈ Floor)
    (b : d.lift l x ≠ 0) : ∃ j, d.Sight l true j x ∧ |d.offset l true j x| ≤ 0.45 := by
  obtain ⟨j, _, _, v⟩ := (sample hl a true).off_lift
    (fun e => b (by rw [lift, weft_eq, e, map_zero]))
  let r := sight v
  have g : d.line l j (portal l true j x) ≠ 0 :=
    fun h => b (by rw [r.line hl a, h, map_zero, smul_zero])
  exact ⟨_, r, ((d.music.hem d.vol (d.boll hl) r.rect).support g).1⟩

variable [DressBasic] [StrandTheory] [WireOK] [WireCore] [Nest] [Tor.Actual] [Nest.OK]
variable [ArcTheory]

theorem sits (hl : l ∈ d.grid.set) (a : x ∈ Floor)
    (r : ∃ j, d.Sight l i j x ∧ |d.offset l i j x| ≤ 0.45) :
    Here l i 0.5 x := by
  obtain ⟨j, t, v⟩ := r
  have e := bump (t.near hl a (v.trans (by norm_num)))
  exact here_iff.mpr ⟨_, t.chord, e.le.trans ((add_le_add v le_rfl).trans (by norm_num))⟩

theorem support (hl : l ∈ d.grid.set) (a : x ∈ Floor) (b : ¬ Here l i 0.5 x) :
    d.geom l i x = 0 :=
  not_ne_iff.mp fun h => b (sits hl a (find_geom hl a h))

theorem support_lift (hl : l ∈ d.grid.set) (a : x ∈ Floor) (b : ¬ Here l true 0.5 x) :
    d.lift l x = 0 :=
  not_ne_iff.mp fun h => b (sits hl a (find_lift hl a h))

end Lot

end

/-!
## Gauge

The slice condition at launch.
-/

section

def push (v : KV 4) : Sq 4 K →ₗ[K] KV 4 where
  toFun m := m *ᵥ v
  map_add' _ _ := Matrix.add_mulVec ..
  map_smul' _ _ := Matrix.smul_mulVec ..

theorem dye_push (v) (m : Sq 4 KC) : m *ᵥ Tint.wash v = dye (push v) m := by
  funext i
  have a (j) : (Tint.wash v j).re = v j := congrFun (Tint.re_wash v) j
  have b (j) : (Tint.wash v j).im = 0 := congrFun (Tint.im_wash v) j
  apply KC.ext <;> simp [Matrix.mulVec, dotProduct, a, b]
  · exact (congrFun (re_dye (push v) m) i).symm
  · exact (congrFun (im_dye (push v) m) i).symm

variable [Loom] [Dress] [Beacon] [Lens] [Aria]
variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK]
variable {l : Label K} {i : Bool} {j : K} {x : KV 4}

variable [ArcTheory]

theorem time_flow (a : x ∈ Floor) :
    screen l i j x *ᵥ Aria.booth.T x = dt := by
  rw [Aria.OK.T x (realm a), Matrix.mulVec_mulVec, screen, mul_assoc,
    mul_eq_one_comm.mp (jinv a), mul_one, Rigid.mat4_mulVec]
  have h : dt = ktx 1 0 := by funext k; fin_cases k <;> rfl
  simp only [h, ktx_zero, ksp_ktx, Matrix.mulVec_zero]

theorem flow_cover (a : x ∈ Floor) {m : Sq 4 K} (b : push dt m = 0) :
    push (Aria.booth.T x) (cover l i j x m) = 0 := by
  change m *ᵥ dt = _ at b
  change cover l i j x m *ᵥ _ = _
  rw [cover_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, time_flow a,
    ← Matrix.mulVec_mulVec, b, Matrix.mulVec_zero, smul_zero]

theorem flow_dye (a : x ∈ Floor) {m : Sq 4 KC} (b : m *ᵥ Tint.wash dt = 0) :
    dye (push (Aria.booth.T x)) (dye (cover l i j x) m) = 0 := by
  rw [dye_push] at b
  apply Tint.ext
  · rw [re_dye, re_dye, Tint.re_zero]
    exact flow_cover a (by rw [← re_dye, b, Tint.re_zero])
  · rw [im_dye, im_dye, Tint.im_zero]
    exact flow_cover a (by rw [← im_dye, b, Tint.im_zero])

namespace Lot
variable [Shade] [Wire] [Capsule]
variable (d : Lot)

theorem gauge (hl : l ∈ d.grid.set) (a : x ∈ Floor) (b : 0.01 ≤ z x) :
    d.dg l i x *ᵥ Tint.wash (Aria.booth.T x) = 0 := by
  rw [dye_push, dg, map_smul]
  by_cases h : d.geom l i x = 0
  · rw [h, map_zero, smul_zero]
  obtain ⟨j, r, _⟩ := find_geom hl a h
  have e : 0.001 ≤ kZ (portal l i j x) := by
    rw [portal, kZ_rigid]
    exact (Aria.OK.away _ (realm a) b).1
  rw [r.swell hl a, map_smul]
  have m : d.swell l i j (portal l i j x) *ᵥ Tint.wash dt = 0 :=
    (r.flight hl).slice e
  rw [flow_dye a m, smul_zero, smul_zero]

end Lot

end

/-!
## Cotangent transport

Gradient rules and null-form charge.
-/

section

variable {x : KV 4}

def grad (f : KV 4 → K) (x : KV 4) : KV 4 :=
  fun i => difZ f x (Pi.single i 1)

def norm2 (g : Sq 4 K) (k : KV 4) :=
  k ⬝ᵥ (g⁻¹ *ᵥ k)

theorem unit (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j; rw [Pi.single_apply]; split
  · exact .one
  · exact .zero

section
variable [ArcTheory]

theorem grad_dot {f : KV 4 → K} (a : HolAt f x) (v) :
    grad f x ⬝ᵥ v = difZ f x v := by
  have e : ∑ i, v i • (Pi.single i 1 : KV 4) = v := by
    funext; simp [Pi.single_apply]
  have h := congrArg a.difZLinear e
  rw [map_sum] at h
  simp_rw [map_smul, smul_eq_mul, mul_comm (v _)] at h
  exact h

theorem grad_comp {f : KV 4 → K} {g : KV 4 → KV 4}
    (a : HolAt f (g x)) (b : HolAt g x) :
    grad (fun y => f (g y)) x = (Cal.Jac g x)ᵀ *ᵥ grad f (g x) := by
  funext i
  rw [grad, a.difZ_comp b (Pi.single i 1),
    ← grad_dot a, ← Metro.jac_act b, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose, dotProduct_single, mul_one]

end

theorem norm2_cover {A B D E : Sq 4 K} {f : K}
    (a : A.det ≠ 0) (c : A = f • (Dᵀ * B * D)) (t : D * E = 1) (k) :
    f * norm2 A (Dᵀ *ᵥ k) = norm2 B k := by
  have m : Eᵀ * A = f • (B * D) := by
    rw [c, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, t,
      Matrix.transpose_one, one_mul]
  have h : B⁻¹ = f • (D * A⁻¹ * Dᵀ) := by
    apply Matrix.inv_eq_right_inv
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← m,
      mul_assoc Eᵀ, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a),
      mul_one, ← Matrix.transpose_mul, t, Matrix.transpose_one]
  rw [norm2, norm2, h, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec k D, Matrix.mulVec_transpose, smul_eq_mul]

open Metro

theorem inv_change {p r : ℝ} {g h : Cloth}
    (a : Pass r g x) (b : Pass r h x) (d : Price p (h x - g x)) (hp : 0 ≤ p) :
    Price p ((h x)⁻¹ - (g x)⁻¹) := by
  simpa using (slip_inv d a.ne b.ne a.price_inv b.price_inv).delta hp

theorem norm2_diff {g h : Sq 4 K} {k} {p q : ℝ}
    (a : Price p (h⁻¹ - g⁻¹)) (b : Price q k) :
    Price (q+(p+q)) (norm2 h k - norm2 g k) := by
  rw [norm2, norm2, ← dotProduct_sub, ← Matrix.sub_mulVec]
  exact b.dotZ (a.mulVec b)

theorem grad_quote [ArcTheory] {p r : ℝ} {f : KV 4 → K} (h : Token r p f x) :
    Price (p+0-r) (grad f x) :=
  fun i => (h.dif (unit i)).price

open Filter in
theorem grad_congr {f g : KV 4 → K} (e : f =ᶠ[nhdsZ x] g) :
    grad f x = grad g x :=
  funext fun _ => difZ_congr e _

end

/-!
## Gradient at a visit

Null error across coordinate and lot changes.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Metro Filter

variable {l : Label K} {i : Bool} {j : K} {x : KV 4}

abbrev vector (l i) := grad (d.phase l i)

abbrev target := Check.phaseGain true d.r - d.r

omit [Aria] in
theorem margin : d.target ≤ -65*d.r/100 + 0 - R := by
  unfold target Check.phaseGain
  have c := d.cash
  simp only [Bool.cond_true]
  rarith [c]

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK]
variable [ArcTheory]

theorem price_vector (hl : l ∈ d.grid.set) (a : x ∈ Floor) :
    Price (-102*d.r/100+0-R) (d.vector l i x) :=
  grad_quote (((d.phase_pack i).each hl).token a)

variable {d}

omit [Wire] [Capsule] [Shade] in
theorem hol_portal (a : x ∈ Floor) : HolAt (portal l i j) x :=
  (gate l i j).holAt_φ.comp ⟨_, pull_hol a⟩

omit [Wire] [Capsule] [Shade] in
theorem jac_portal (a : x ∈ Floor) :
    Cal.Jac (portal l i j) x = screen l i j x :=
  (Metro.jac_comp (gate l i j).holAt_φ ⟨_, pull_hol a⟩).trans (by rw [jac_rigid]; rfl)

variable [StrandTheory]

omit [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [ArcTheory] in
theorem Sight.hol (hl : l ∈ d.grid.set) (r : d.Sight l i j x) :
    HolAt (d.brass l i j) (portal l i j x) :=
  ⟨_, (((d.music.phase i).strung (d.boll hl)).hol d.vol r.rect).comp
    ((Hol.const (hue i j)).pair Hol.id)
    (fun _ b => High.pair (by rw [sub_self];exact .zero) b)⟩

variable [DressBasic] [WireOK] [WireCore] [Nest] [Tor.Actual] [Nest.OK]

theorem vector_eq (hl : l ∈ d.grid.set) (n : Chord l j) (a : x ∈ Floor)
    (b : |lag i j x| ≤ 1) :
    d.vector l i x = (screen l i j x)ᵀ *ᵥ grad (d.brass l i j) (portal l i j x) := by
  have eq : d.phase l i =ᶠ[nhdsZ x] fun y => d.brass l i j (portal l i j y) := by
    refine mem_nhdsZ.mpr ⟨R, fun y e => ?_⟩
    have u := Floor.disc_subset a e
    have v := (bump (slide i j e)).le.trans (add_le_add b le_rfl)
    obtain ⟨r, w, _⟩ := spot hl n u (v.trans (by norm_num))
    exact r.brass hl u w
  let r := (spot hl n a (b.trans (by norm_num))).1
  rw [← jac_portal a, vector, grad_congr eq]
  exact grad_comp (r.hol hl) (hol_portal a)

omit [Wire] [Capsule] [Shade] [DressBasic] [WireOK] [WireCore] [Nest] [Tor.Actual] [Nest.OK]
  [StrandTheory] in
theorem screen_back (a : x ∈ Floor) :
    screen l i j x * (Jback x * (gate l i j).mat4ᵀ) = 1 := by
  rw [screen, mul_assoc, ← mul_assoc (J _), mul_eq_one_comm.mp (jinv a),
    one_mul, Rigid.mat4_mul_transpose]

variable [IntegrationTheory] [Spoke]

omit [ArcTheory] [StrandTheory] [DressBasic] [WireOK] [WireCore] [Nest] [Tor.Actual] [Nest.OK] in
theorem cloth_cover (d : Lot) (hl : l ∈ d.grid.set) (n : Chord l j) (a : x ∈ Floor) (i) :
    d.cloth x = cover l i j x (stone d.ξ (hue i j) (portal l i j x)) :=
  congrArg (warp x) (gate_stamp d.vol (bay_pull a) l i (d.chord_int hl n)).symm

theorem null_cloth (hl : l ∈ d.grid.set) (n : Chord l j) (a : x ∈ Floor)
    (b : |lag i j x| ≤ 1) : Price d.target (norm2 (d.cloth x) (d.vector l i x)) := by
  let r := (spot hl n a (b.trans (by norm_num))).1
  have m := (low_ground d.vol a).ne_zero
  let c := (d.cloth_cover hl n a i).trans (cover_eq ..)
  let u := fee_factor a
  rw [← one_mul (norm2 (d.cloth x) _), ← inv_mul_cancel₀ u.2.ne_zero]
  rw [mul_assoc, vector_eq hl n a b, norm2_cover m c (screen_back a)]
  exact (u.inv.1.mul (r.flight hl).null_error).mono (by
    rw [show (0.65:ℝ)=65/100 by norm_num]
    rarith [d.margin, pos])

variable [TransferTheory] [FilterTheory] [GenericTheory]

theorem null (hl : l ∈ d.grid.set) (a : x ∈ Floor)
    (b : Here l i 1 x) : Price d.target (norm2 (d.crate x) (d.vector l i x)) := by
  obtain ⟨j, n, w⟩ := here_iff.mp b
  have m := inv_change (d.cloth_pass a) (d.crate_pass a) (d.change_piece.price a) (by rarith [d.cash])
  have p := (norm2_diff m (d.price_vector (i:=i) hl a)).mono (show d.target ≤ _ by rarith [d.margin, d.cash])
  simpa only [sub_add_cancel] using p.add (null_cloth hl n a w)

end Lot

/-!
## Phase derivatives

Returning to nominal labels.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Metro
variable [Nest]
variable {l : Label K} {i : Bool} {j : K} {x : KV 4}

/-- Reference phase on a window. -/
def ref (l i j x) := d.c.labelHz d.r l * (pen.q i x - ticks.center j)

omit [Aria] [Nest] in
theorem tooth (hl : l ∈ d.grid.set) :
    Price (-(d.r*(12/100))) (mon (-d.r)*(d.song l).b - d.c.labelHz d.r l) := by
  unfold song Slices.recipe
  cases Slices.reverse l <;> exact d.balance.hz _ hl

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK]
variable [DressBasic] [StrandTheory] [WireOK] [WireCore] [Tor.Actual] [Nest.OK]
variable [ArcTheory] [Capsule.Fitted]

omit [Shade] [Wire] [Nest] [AxK.Theory] [DressBasic] [StrandTheory] [WireOK] [WireCore]
  [Tor.Actual] [Nest.OK] [ArcTheory] in
theorem exact_pitch : ticks.pitch = Capsule.lam * Pulse.pitch := by
  rw [Capsule.Fitted.lam]
  exact station_tick.1

theorem curve (hl : l ∈ d.grid.set) (n : Chord l j) (a : x ∈ Floor)
    (b : |lag i j x| ≤ 3/2) :
    Price (-65*d.r/100) (d.phase l i x - d.ref l i j x) := by
  obtain ⟨r, h, q⟩ := spot hl n a b
  have t := tuning d hl r.rect
  unfold windowLabel at q
  rw [q, ← exact_pitch, lag_mul] at t
  rw [r.brass hl a h]
  apply t.sub_trans
  rw [ref, ← sub_mul, ← lag_mul]
  exact ((d.tooth hl).mul (pitch_price.mul
    (scalar_two.of_abs_le (b.trans (by norm_num))))).mono (by rarith [d.cash])

/-- Comparing to the nominal gradient after payment. -/
theorem phase_error (hl : l ∈ d.grid.set) (a : x ∈ Floor) (b : Here l i 1 x) :
    Price d.target (d.vector l i x - d.c.labelHz d.r l • pen.dq i x) := by
  obtain ⟨j, n, u⟩ := here_iff.mp b
  have h := ((d.phase_pack i).each hl).hol a
  set z := d.c.labelHz d.r l
  let f (y) := pen.q i y - ticks.center j
  have g : Hol f (disc R x) := (q_hol _ _).sub (.const _)
  have m := (Hol.const z).mul g
  have t : Token R (-65*d.r/100) (fun y => d.phase l i y - z*f y) x :=
    ⟨h.sub m, fun y e => d.curve hl n (Floor.disc_subset a e)
      ((bump (slide i j e)).le.trans ((add_le_add u le_rfl).trans (by norm_num)))⟩
  let w := (grad_quote t).mono d.margin
  intro p
  have q := w p
  rw [grad, (h.at_disc mem_disc_self).difZ_sub (m.at_disc mem_disc_self),
    (HolAt.const z).difZ_mul (g.at_disc mem_disc_self), difZ_const, zero_mul, zero_add] at q
  unfold f at q
  rw [((q_hol i x).at_disc mem_disc_self).difZ_sub (.const _), difZ_const, sub_zero] at q
  exact q

end Lot

/-! ## Pencil score: stability under the move from nest to launch -/

variable [Nest] [Loom] [Dress] [Aria] [Wire] [Tor.Actual] [Nest.OK]

open Metro

variable {x : KV 4}

abbrev booth (f : K × K → K) := { Aria.booth with freq := f }

/-- Perfect score, independently of frequency. -/
theorem score (f) : ScoreP (booth f) Nest.seed.g pen (-1) (· = 0) (· = 0) := by
  have s := Nest.OK.score
  rw [Nest.OK.booth] at s
  exact ⟨s.p_rad, s.q_rad, s.pq, s.qp, s.wall, s.null⟩

/-- At the wall we read the wall label in either leg. -/
theorem wall_lag (i) (h : z x = 0) : pen.q i x = Aria.booth.qWall x :=
  congrFun (sub_eq_zero.mp ((score 0).wall i x (sub_eq_zero.mp h).symm)) 0

variable [AxK.Theory] [Aurora] [Aria.Sound]

theorem radius_Q (a : x ∈ Floor) (i) : srad (pen.Q i x) = srad x :=
  sub_eq_zero.mp ((score 0).q_rad i x (realm a))

omit [Nest] [Loom] [Dress] [Wire] [Tor.Actual] [Nest.OK] [AxK.Theory] in
theorem close_dom {u} (a : ticks.Close (-1/4) u) : ticks.Close (-1) u :=
  let ⟨j, n, b⟩ := a
  ⟨j, n, b.trans (mul_le_mul_of_nonneg_right (by norm_num) good.pitch_pos.le)⟩

variable [ArcTheory]

omit [Aurora] [Aria.Sound] in
theorem defect_diff {g h : Cloth} {p}
    (a : Price p ((g x)⁻¹ - (h x)⁻¹)) (i) :
    Price (p-4*deposit) (pen.defect g i x - pen.defect h i x) := by
  have b : Price (p+(0-2*deposit)) (pen.ray g i x - pen.ray h i x) := by
    rw [Pencil.ray, Pencil.ray, ← Matrix.sub_mulVec]
    exact a.mulVec (fun j => dif_q i x (unit j))
  rw [Pencil.defect, Pencil.defect, sub_sub_sub_comm, ← sub_smul,
    Pencil.speed, Pencil.speed, ← dotProduct_sub]
  change Price _ (((Q_at i x).difZLinear _ - (Q_at i x).difZLinear _) - _)
  rw [← map_sub]
  exact ((dif_Q i x b).mono (by rarith)).sub
    ((((price_dr x).dotZ b).smul (price_dr _)).mono (by rarith [allowance]))

namespace Lot

variable [Beacon] [Lens] [Shade] [Capsule] (d : Lot)

abbrev penRate := Check.penPrice true d.r d.k

omit [Nest] [Aria] [Tor.Actual] [Nest.OK] [AxK.Theory] [Aurora] [Aria.Sound] [ArcTheory] in
theorem pen_budget : d.penRate ≤ 96*d.e/100 - 4*deposit := by
  simp only [penRate, Check.penPrice, Bool.cond_true]
  rarith [d.cash, allowance, base]

omit [ArcTheory] in
theorem pen_radius (a : x ∈ Floor) (i) :
    mon d.r ≤ srad (pen.Q i x) := by
  rw [radius_Q a, ← abs_of_nonneg (srad_nonneg x)]
  exact ((Price.mon d.r).high (show cost < _ by rarith [d.cash, gap])).abs_lt (low_radius a)
    |>.le |>.trans' (le_abs_self _)

variable [Aria.OK] [Spoke] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
  [DressBasic]

theorem pen_score (f) {g : Cloth} (h : Heart.EqOn g d.crate) :
    ScoreP (booth f) g pen (-1/4) (Price d.penRate) (Price d.penRate) := by
  have b := score f
  have input : (booth f).Dom (-1/4) ⊆ (booth f).Dom (-1) :=
    (dom (by norm_num)).trans (heart.trans realm)
  refine ⟨fun i y a => ?_, fun i y a => ?_, fun i y a => ?_, fun i y a => ?_,
    fun i y a => ?_, fun i y a c => ?_⟩
  · rw [b.p_rad _ _ (input a)]; exact .zero
  · rw [b.q_rad _ _ (input a)]; exact .zero
  · rw [b.pq _ _ (input a)]; exact .zero
  · rw [b.qp _ _ (input a)]; exact .zero
  · rw [b.wall _ _ a]; exact .zero
  · have u := dom (by norm_num) a
    let t := heart u
    have s : Pass R Aria.g y :=
      ⟨(piece_ground DressBasic.vol).token t, low_ground DressBasic.vol t⟩
    have m : Price (96*d.e/100) ((g y)⁻¹ - (Nest.seed.g y)⁻¹) := by
      rw [h u, Nest.OK.metric y (realm t)]
      exact inv_change s (d.crate_pass t) (d.crate_station.price t) (by rarith [d.cash])
    simpa only [b.null _ _ (input a) (close_dom c), sub_zero] using
      (defect_diff m i).mono d.pen_budget

end Lot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store
