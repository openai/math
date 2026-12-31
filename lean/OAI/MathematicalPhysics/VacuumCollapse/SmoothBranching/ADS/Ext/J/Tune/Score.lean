module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysTuneSpectral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysIgnition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.SysDoubles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.DC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysTuneTheory

/-!
# Tuning the junction

ADS jbelt. Geometry of the reduced junction equations and the
discrete-continuous tuning iteration.

* `Deck`: equations, insertions, predicted measurements at the
  various prices (`Fits`). Translation to the coordinates of the
  linear solve.
* `Deck.Film.play`: the walk in terms of an abstract track
  obeying those predictions.
* `Show`: implementing the controls for a drive, modulation
  and activation costs.
* `Show.Venue.execute`: constructing the film and using the
  final quarter turns; what it yields for a drive.
* `Post`: actual calibration and freezing. The DC transaction
  gives all measurements at a reference price.
* `tuneTheory`: discharges `TuneTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped Stamp StampCalc

open Pod ZoomCalc Soft Det
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

section
variable [Zoom] [Request] [Design] [Forecast]

/-! ## Readings and prediction

We strip the junction down to the data (`Deck`) needed for the
walk. The input variables, costs and reduced equations are in
`Sys.Halves`; the leading map isn't just trying to cancel the
equations: it includes a response on low tests. See `Sys.Echo`.
We need predicted readings *both* for cancelling equations and
for correcting the low jump. See `Sys.Ignition` for calibration
of probe activations and `Sys.Mint` for rounding.
-/

structure Deck where
  s : Stage
  S : Seats
  G : Rest
  k : S.Net
  A : S.Wave → K

namespace Deck

variable (d : Deck)

abbrev b := d.S.toBook
abbrev mass := d.S.swapRate d.s d.G
abbrev watts (i : d.b.Wave) := (d.A i : KC)^2

def reply (x : Slice d.b) : Meter d.b → KC
  | .even i => d.watts i * (d.mass i • x (.E (d.b.bond i)) + x (.W i))
  | .ward l => ∫ᶻ i, l i • x (.E i) ∂tabZ d.b.Wave
  | .lock h => x (.L h)
  | .high a => x (.Z a)
  | .low v => D d.S d.s d.G d.A x v

theorem reply_add (x y) (t) :
    d.reply (x+y) t = d.reply x t + d.reply y t := by
  cases t <;> simp only [reply, D, Pi.add_apply, smul_add, add_mul, mul_add, integralZ_add]
  all_goals exact add_add_add_comm ..

theorem reply_zero (t) : d.reply 0 t = 0 :=
  by simpa using d.reply_add 0 0 t |>.symm

theorem reply_smul (x) (z : K) (t) : d.reply (z • x) t = z • d.reply x t := by
  cases t <;> simp only [reply, D, Pi.smul_apply]
  · rw [smul_comm _ z, ← smul_add, mul_smul_comm]
  · simp only [smul_comm _ z, integralZ_smul]
  · simp only [smul_mul_assoc, integralZ_smul, smul_add]

abbrev readings (P : Bill d.b) : Halves d.b := rows d.s d.k d.A P

theorem readings_sub (P Q : Bill d.b) :
    d.readings (P-Q) = d.readings P - d.readings Q := by
  funext i c
  cases c <;> simp only [readings, rows, row, Pi.sub_apply]
  · rw [sub_add_sub_comm, sub_div]
  · split
    · exact (sub_self _).symm
    simp only [cut, smul_sub, integralZ_sub]
  · simp only [sub_div, smul_sub, integralZ_sub]
    exact sub_sub_sub_comm ..
  · split
    · exact (sub_self _).symm
    · rfl

abbrev capture (P : Bill d.b) (i) (t) := Meter.read d.s d.G d.k i (P i) t

theorem capture_add (P Q) (i) (t) :
    d.capture (P+Q) i t = d.capture P i t + d.capture Q i t :=
  Meter.read_add ..

theorem capture_sub (P Q) (i) (t) :
    d.capture (P-Q) i t = d.capture P i t - d.capture Q i t :=
  Meter.read_sub ..

variable [Temper]

/-- Linear measurements fit our prediction in terms of `x` to price `p`. -/
def Fits (p : ℝ) (P : Bill d.b) (x : Halves d.b) : Prop :=
  ∀ i t, t.On d.s d.G i → t.keep i →
    Price (p + t.fee d.s) (d.capture P i t - d.reply (x i) t)

end Deck

theorem prints {b : Book} {s : Stage} {P : Bill b} (h : Bill.Smooth s P) : Prints P :=
  ⟨h.lifts_jump, h.lifts_pay⟩

namespace Deck

variable (d : Deck)

def Tagged (P : Bill d.b) :=
  ∀ i, Lifts (fun j => P.ww i (d.k.N j))

variable [Temper]

/-- The calibration needed throughout the walk. -/
structure Taut : Prop where
  booth : Booth d.s d.G d.k
  algebra : d.k.Algebra d.s
  polar : Polar d.S.toAlbum d.s d.A
  low (a) : Low (Cabin.payout d.s (d.b.weight a) + d.s.volume) (d.watts a)
  high (a) : Price (Cabin.payout d.s (d.b.weight a) - d.s.volume) (d.watts a)
  echo : Echo d.S d.s d.G d.k
  decode : d.S.Decode d.s d.G d.k

variable {d} {P Q : Bill d.b} {x y : Halves d.b} {p : ℝ}

omit [Temper] in
theorem Tagged.sub (h : d.Tagged P) (h' : d.Tagged Q) :
    d.Tagged (P-Q) :=
  fun i => (h i).sub (h' i)

theorem Taut.tagged (B : d.Taut) (hp : Bill.Smooth d.s P) : d.Tagged P :=
  fun _ => (hp.lifts_wws _ B.algebra.lifts_N (rot_N B.algebra)).runAt (.pair (.const _) .id)

theorem Fits.mono (h : d.Fits p P x) {q} (le : q ≤ p) : d.Fits q P x :=
  fun i t ht keep => (h i t ht keep).mono (add_le_add le le_rfl)

theorem Fits.add (h : d.Fits p P x) (h' : d.Fits p Q y) : d.Fits p (P+Q) (x+y) := by
  intro i t ht keep
  rw [capture_add, Pi.add_apply, reply_add, add_sub_add_comm]
  exact (h i t ht keep).add (h' i t ht keep)

theorem Fits.add_left (h : d.Fits p P 0) (h' : d.Fits p Q x) :
    d.Fits p (P+Q) x :=
  zero_add x ▸ h.add h'

theorem fits_zero
    (h : ∀ i t, t.On d.s d.G i → t.keep i → Price (p + t.fee d.s) (d.capture P i t)) :
    d.Fits p P 0 := by
  intro i t ht keep
  rw [Pi.zero_apply, reply_zero, sub_zero]
  exact h i t ht keep

theorem Taut.fits_of_margin [GenericTheory] [TemperLaw] [Fourier] (B : d.Taut)
    (hp : Prints P) {q} (h : Margin d.s q P) (le : p + cushion d.s ≤ q) :
    d.Fits p P 0 :=
  fits_zero fun _ _ ht _ => B.booth.margin ht hp h le

theorem Fits.low {i v} (h : d.Fits p P x) (hv : Panel d.s d.G i v) :
    Price p (d.capture P i (.low v) - D d.S d.s d.G d.A (x i) v) := by
  simpa only [Meter.fee, add_zero, reply] using h i (.low v) (Meter.ofPanel hv) trivial

omit [Temper] in
private theorem waist (s : Stage) (e : ℤˣ) :
    p + (-s.reward e + s.pole .tanNode) ≤
      -s.volume + (-s.ny (s.v 230.301) + (p + -s.fy (s.v 219))) := by
  rw [Params.reward, Params.pole, ite_eq_left rfl]
  split <;> stamp_price s.weight_pos

private theorem Fits.ward [GenericTheory] (h : d.Fits p P x) (B : d.Taut)
    (tag : d.Tagged P) (sm : Smooth x) (i a) :
    Price (p + yCost d.s (.W a)) ((d.readings P - Lop d.mass d.k x) i (.W a)) := by
  simp only [Pi.sub_apply, readings, rows, row, Lop, lop]
  split
  · rw [sub_self]
    exact Price.zero
  rename_i hi
  let f := x.power i
  have lf : Lifts f := sm.E.runAt (.pair (.const _) .id)
  have lc : Lifts (cut d.k f) := .integralZ_finite
    (.smul (B.algebra.lifts_N.runAt .id) (lf.runAt (.snd .id)))
  rw [← cut_cut B.algebra lf]
  change Price _ (cut d.k (fun j => P.ww i (d.k.N j)) a - _)
  unfold cut
  rw [← integralZ_sub]
  conv => rhs; rhs; ext; rw [← smul_sub]
  apply Price.mono _ (waist d.s _)
  exact price_tabInt B.booth.rules.book.wave_card
    ((B.algebra.lifts_N.runAt (.pair (.const _) .id)).smul ((tag i).sub lc))
    (fun j => (B.algebra.price_N a j).smul
      (h i (.ward _) (rot_N B.algebra j) hi))

omit [Temper] in
theorem even_read (d : Deck) (P : Bill d.b) (i : Beat) (a : d.b.Wave) :
    d.readings P i (.E a) = d.capture P i (.even a) / d.watts a :=
  (div_div _ _ _).symm

/-- Fit implies the corresponding error bound in Y. Even entries:
there's a small loss for using actual power. Ward entries:
after projecting we can afford the target price easily because
the Ward meter fee was already much higher than the y-cost. -/
theorem Fits.ball [GenericTheory] (h : d.Fits p P x) (B : d.Taut)
    (tag : d.Tagged P) {w} (hx : ValidX d.s w x) :
    BallY d.s (p - 2 * d.s.volume) (d.readings P - Lop d.mass d.k x) := by
  intro i t
  have le : p - 2 * d.s.volume + yCost d.s t ≤ p + yCost d.s t :=
    add_le_add (by stamp_price d.s.weight_pos) le_rfl
  cases t with
  | E a =>
    rw [Pi.sub_apply, Pi.sub_apply, even_read]
    have g := (h i (.even a) trivial trivial).div (B.low a)
    rw [reply, sub_div, mul_div_cancel_left₀ _ (B.low a).ne_zero, Meter.fee] at g
    refine g.mono ?_
    rw [evenFee, yCost, Book.side]
    stamp_price d.s.weight_pos
  | W a => exact (h.ward B tag hx.toSmooth i a).mono le
  | L a => exact (h i (.lock a) trivial trivial).mono le
  | Z a =>
    simp only [Pi.sub_apply, readings, rows, row, Lop, lop]
    split
    · change Price _ (0 - x.script i a)
      rw [(hx.high i).3 a ‹_›, sub_self]
      exact Price.zero
    exact (h i (.high a) ‹_› trivial).mono le

end Deck

/-! ## Layer invariant

* `floorPitch`: price invariant in Y cost
* `floorFee`: price invariant in low measurements
* `stride`: budget for a step in X
* `reach`: price to which we can predict measurements after
  one step

See especially `Fits.ball`, allowing `reach` to cover even the
next layer's `floorPitch`.
-/

abbrev floorPitch (s : Stage) (j : ℕ) := s.digit j + s.ny (s.v 230.482)
abbrev floorFee (s : Stage) (j : ℕ) := s.digit j - 0.89 * repFee s
abbrev stride (s : Stage) (j : ℕ) := s.digit j - s.ny (s.v 230.4801)
abbrev reach (s : Stage) (j : ℕ) := s.digit j + s.ny (s.v 230.488)

section

variable {s : Stage} {b : Book} {p q : ℝ} {x y : Halves b}

theorem BallX.mono (h : BallX s p x) (le : q ≤ p) : BallX s q x :=
  fun _ _ => (h ..).mono (add_le_add le le_rfl)

theorem BallX.add (h : BallX s p x) (k : BallX s p y) : BallX s p (x+y) :=
  fun _ _ => (h ..).add (k ..)

theorem BallY.mono (h : BallY s p x) (le : q ≤ p) : BallY s q x :=
  fun _ _ => (h ..).mono (add_le_add le le_rfl)

theorem BallY.add (h : BallY s p x) (k : BallY s p y) : BallY s p (x+y) :=
  fun _ _ => (h ..).add (k ..)

theorem BallX.zero : BallX s p (0 : Halves b) :=
  fun _ _ => Price.zero

theorem BallX.smul (h : BallX s p x) {z : K} (hz : Price q z) : BallX s (q+p) (z • x) :=
  fun _ _ => (hz.smul (h ..)).mono (add_assoc ..).le

/-! Closing the two invariants. Harness cancellation indicated by
Echo and discrepancy in the presence of the forecast error.
The forecast is used after choosing both the digit and linear correction;
it has to be good enough in every measurement simultaneously. -/

private theorem splice_ball {j : ℕ} {new old flash reply : Halves b}
    (fit : BallY s (reach s j - 2 * s.volume) (new - old - flash - reply))
    (echo : BallY s (s.digit j + s.ny (s.v 230.483)) (old + reply + flash)) :
    BallY s (floorPitch s (j+1)) new := by
  rw [floorPitch, s.toParams.digit_succ,
    show new = new - old - flash - reply + (old + reply + flash) by abel]
  exact (fit.mono (by stamp_price s.weight_pos)).add (echo.mono (by stamp_price s.weight_pos))

private theorem fee_succ (s : Stage) (j : ℕ) :
    floorFee s (j+1) ≤ s.digit j - 0.6 * repFee s ∧
      s.digit j - 0.6 * repFee s ≤ s.digit j := by
  rw [floorFee, s.toParams.digit_succ]
  constructor <;> stamp_price s.weight_pos

private theorem splice_goal {j : ℕ} {digit goal old : KC}
    (decode : Price (s.digit j - 0.6 * repFee s) (digit + goal))
    (bump : Price (s.digit j) (old - goal)) :
    Price (floorFee s (j+1)) (digit + old) := by
  rw [show digit + old = (digit + goal) + (old - goal) by abel]
  exact (decode.add (bump.mono (fee_succ s j).2)).mono (fee_succ s j).1

private theorem splice_low {j : ℕ} {new old flash reply digit : KC}
    (fit : Price (reach s j) (new - old - flash - reply))
    (echo : Price (s.digit j + s.ny (s.v 230.481)) (reply + flash - digit))
    (aim : Price (floorFee s (j+1)) (digit + old)) :
    Price (floorFee s (j+1)) new := by
  rw [show new = (new - old - flash - reply) + ((reply + flash - digit) + (digit + old)) by abel]
  have le := (fee_succ s j).1.trans (fee_succ s j).2
  exact (fit.mono (le.trans (by stamp_price s.weight_pos))).add
    ((echo.mono (le.trans (by stamp_price s.weight_pos))).add aim)

end

namespace Deck

variable (d : Deck)

/-- Bills during play are regular with a momentarily frozen band. -/
structure Regular (j : ℕ) (P : Bill d.b) : Prop where
  smooth : Bill.Smooth d.s P
  real : Bill.Real d.s P
  band : Bill.Band d.s (d.s.width j) P

variable [Temper]

/-- The simultaneous invariant at entry to layer j. -/
structure Pitch (j : ℕ) (P : Bill d.b) : Prop where
  ball : BallY d.s (floorPitch d.s j) (d.readings P)
  low (i v) : i.Up → Panel d.s d.G i v →
    Price (floorFee d.s j) (d.capture P i (.low v))

variable {d} {P Q : Bill d.b} {j : ℕ}

theorem Taut.even (B : d.Taut) (h : d.Pitch j P) (i a) :
    Price (d.s.digit j + d.s.ny (d.s.v 230.481)) (P.pay i (1, a) + P.pay i (-1, a)) := by
  have g := ((h.ball i (.E a)).mul (B.high a)).mul exact_two.price
  rw [even_read, div_mul_cancel₀ _ (B.low a).ne_zero, capture, Meter.read,
    div_mul_cancel₀ _ exact_two.low.ne_zero] at g
  refine g.mono ?_
  rw [yCost, Book.side]
  have le : d.s.reward (d.b.weight a).side - 2 * d.s.boost ≤ Cabin.payout d.s (d.b.weight a) :=
    Cabin.payout_ge ..
  show _ ≤ _
  stamp_calc d.s.weight_pos [le]

section
variable [GenericTheory] [TemperLaw] [Fourier]

private theorem Taut.bump (B : d.Taut) (h : d.Pitch j P) (hp : d.Regular j P)
    {i v} (hv : Panel d.s d.G i v) :
    Price (d.s.digit j) (d.capture P i (.low v) - omega (P.jump i) v) :=
  (B.booth.correction (Meter.ofPanel hv) (prints hp.smooth)
    (hp.smooth.jump i).padded (B.even h i)).mono (by stamp_price d.s.weight_pos)

theorem Taut.ping (B : d.Taut) (h : d.Pitch j P) (hp : d.Regular j P)
    {i v} (hi : i.Up) (hv : Panel d.s d.G i v) :
    Price (floorFee d.s j) (omega (P.jump i) v) := by
  simpa only [sub_sub_cancel] using (h.low _ _ hi hv).sub
    ((B.bump h hp hv).mono (by stamp_price d.s.weight_pos))

/-- Pitch allows us to aim the probe digits using a bounded jump.
The pitch is in terms of our readings, which include a correction;
here we subtract the correction *before* invoking discrepancy and
then add it back. The even component of pitch kept this correction
small enough even for the next-layer low bound.

There's no circular band enlargement: we aim on the intermediate
band (`Need`), slightly larger than the current band on Up. The
probe payoffs are supported on the intermediate band, which fits
in the next band. -/
theorem Taut.dials [RoundKit] (B : d.Taut) (hj : j ≤ d.s.finale)
    (h : d.Pitch j P) (hp : d.Regular j P) :
    ∃ c, Lifts c ∧ ∀ i v, i.Up → Panel d.s d.G i v →
      Price (floorFee d.s (j+1)) (d.S.payoff d.s d.G d.k j c i v + d.capture P i (.low v)) := by
  have neg {i v} (hv : Panel d.s d.G i v) :
      omega (-P.jump i) v = -omega (P.jump i) v :=
    omega_neg_left (hp.smooth.jump i).padded (Meter.ofPanel hv).test.pad.padded
  obtain ⟨c, lc, r⟩ := B.decode (l := j) (y := fun i => -P.jump i)
    (by rw [Rows, Set.univ_prod_univ]; exact hp.smooth.lifts_jump.neg)
    (fun i _ => (hp.smooth.jump i).padded.neg)
    (by rw [conjR_neg, ← hp.real.jump, neg_zero])
    (fun i v n hv => neg hv ▸ (B.ping h hp n.2.1 hv).neg)
  refine ⟨c, lc, fun i v hi hv => ?_⟩
  by_cases n : d.s.Need j i
  · have g := r i v n hv
    rw [neg hv, sub_neg_eq_add] at g
    exact splice_goal g (B.bump h hp hv)
  have off : d.capture P i (.low v) = 0 :=
    Meter.silence (Meter.ofPanel hv) (fun x ok => by
      by_contra ne; exact n ((hp.band i x ok ne).need hj hi))
  have gone p : ¬(d.S.layer p = j ∧ d.S.tone p = i) := by
    rintro ⟨rfl, rfl⟩
    exact n (B.booth.rules.book.need p)
  simp [off, Album.payoff, gone, integralZ_zero, Price.zero]

end

omit [Temper] in
private theorem carry (s : Stage) (w : Weight) :
    -s.reward w.side + s.pole .tanNode ≥ -bench s := by
  rw [Params.reward, Params.pole, ite_eq_left rfl]
  change -bench s ≤ _
  split <;> stamp_price s.weight_pos

/-- End of a successful play. -/
theorem Taut.gear [GenericTheory] [TemperLaw] [Fourier] [Casting] [MintTheory]
    (B : d.Taut) (hj : j = d.s.finale + 1)
    (h : d.Pitch j P) (hp : d.Regular j P)
    {p : ℝ} (le : p ≤ 250 * d.s.goal) :
    Gear d.k P p := by
  have hi : 500 * d.s.goal ≤ d.s.digit j := le_of_not_gt fun bad =>
    (Nat.not_succ_le_self _ (hj ▸ d.s.le_finale_iff.mpr bad.le))
  constructor
  · have up (i : Beat) (u : i.Up) : Price p (P.jump i) := by
      intro a
      by_cases low : a ∈ LowMark d.s
      · by_cases nz : P.jump i a = 0
        · rw [nz]; exact Price.zero
        have tick : Tick d.s i :=
          (hp.band i (.jump a) trivial nz).mono
            ((d.s.width_le (hj ▸ Nat.le_succ _)).trans (by stamp_price d.s.weight_pos))
        apply Price.mono (MintTheory.panel_price B.booth.rules.stage B.booth.calm tick
          (hp.smooth.jump i).padded (hp.smooth.free i) (fun _ => B.ping h hp u) a low)
        stamp_calc d.s.weight_pos [le, hi]
      · have r := h.ball i (.Z a)
        rw [readings, rows, row, ite_eq_right low, yCost] at r
        refine r.mono ?_
        stamp_calc d.s.weight_pos [le, hi]
    intro i
    rcases i.up_or_neg with e|e
    · exact up i e
    rw [← neg_neg i, hp.real.jump]
    exact fun a => (up (-i) e a).conj
  · exact fun i a => (B.even h i a).mono (by stamp_calc d.s.weight_pos [le, hi])
  · intro i l
    have g := (h.ball i (.L l)).mul exact_two.price
    rw [readings, rows, row, ← integralZ_mul_const_c, yCost] at g
    simp only [smul_mul_assoc, div_mul_cancel₀ _ exact_two.low.ne_zero] at g
    refine g.mono ?_
    stamp_calc d.s.weight_pos [le, hi]
  · intro i a _ ne
    have r := h.ball i (.W a)
    rw [readings, rows, row, ite_eq_right ne, yCost] at r
    refine r.mono ((add_le_add le_rfl (carry d.s (d.b.weight a))).trans' ?_)
    stamp_calc d.s.weight_pos [le, hi]

end Deck

/-! ## Walk

Call a prospective run of the tuning algorithm a `Film`. We
simultaneously
* bring equations Y towards zero, via changes in X (Echo),
* steer the jump pairing towards zero, via quarter-turn digits.

This works if a few conditions are forever met, chiefly a prediction
(`Fits`) for how one step affects the reduced readings.
-/

theorem run_stride (s : Stage) (j : ℕ) : run s ≤ stride s j := by
  stamp_calc s.weight_pos [s.downbeat_le_digit j]

theorem reach_ok (s : Stage) (j : ℕ) : reach s j ≤ stride s j + tolerance s := by
  stamp_price s.weight_pos

namespace Deck

variable (d : Deck)

abbrev Track := Halves d.b → ℕ → Choices d.b → Bill d.b

structure Frame (x : Halves d.b) (j : ℕ) (c : Choices d.b) : Prop where
  limit : j ≤ d.s.finale + 1
  valid : ValidX d.s (d.s.width j) x
  ball : BallX d.s (run d.s) x
  lifts : Lifts c

variable [Temper]

/-- Interface between walk and actual measurements. On a step, we
request activation `g`. We're permitted to get back arbitrary
settings `e` so long as we also get a Pulse `P` for `g` and a
prediction in terms of P for every continuous correction y at
stride price (to be chosen by linear response). -/
structure Film (F : d.Track) : Prop where
  regular {x j c} : d.Frame x j c → d.Regular j (F x j c)
  first : d.Fits (reach d.s 0) (F 0 0 0) 0
  step {x j c g} : d.Frame x j c → j ≤ d.s.finale → Lifts g →
    ∃ e P, Lifts e ∧ Pulse d.S d.s d.G d.A j g P ∧ Bill.Real d.s P ∧ Bill.Smooth d.s P ∧
      ∀ y, ValidX d.s (d.s.width (j+1)) y → BallX d.s (stride d.s j) y →
        d.Fits (reach d.s j) (F (x+y) (j+1) e - F x j c - P) y

variable {d} {F : d.Track}

omit [Temper] in
theorem Frame.first : d.Frame 0 0 0 :=
  ⟨Nat.zero_le _, .zero, .zero, .const _⟩

omit [Temper] in
theorem Frame.next {x j c} (h : d.Frame x j c) (hj : j ≤ d.s.finale)
    {e} (le : Lifts e) {y} (v : ValidX d.s (d.s.width (j+1)) y)
    (p : BallX d.s (stride d.s j) y) :
    d.Frame (x+y) (j+1) e :=
  ⟨Nat.succ_le_succ hj,
    (h.valid.mono (d.s.width_strictMono.monotone (Nat.le_succ _))).add v,
    h.ball.add (p.mono (run_stride ..)), le⟩

omit [Temper] in
private theorem zero_eqn : Lop d.mass d.k 0 = 0 := by
  funext i c
  cases c <;> simp [Lop, lop, cut, integralZ_zero]

theorem Taut.nz (B : d.Taut) (i) : d.A i ≠ 0 :=
  fun n => (B.low i).ne_zero (by simp [watts, n])

namespace Film
variable [GenericTheory]

private theorem start (f : d.Film F) (B : d.Taut) : d.Pitch 0 (F 0 0 0) := by
  constructor
  · have g := f.first.ball B (B.tagged (f.regular .first).smooth) Frame.first.valid
    rw [zero_eqn, sub_zero] at g
    exact g.mono (by stamp_price d.s.weight_pos)
  · intro i v _ hv
    have r := f.first i (.low v) (Meter.ofPanel hv) trivial
    rw [Pi.zero_apply, reply_zero, sub_zero, Meter.fee] at r
    exact r.mono (by stamp_price d.s.weight_pos)

variable [Fourier] [RoundKit] [TemperLaw]

private theorem walk (f : d.Film F) (B : d.Taut) (j) (hj : j ≤ d.s.finale + 1) :
    ∃ x c, d.Frame x j c ∧ d.Pitch j (F x j c) := by
  induction j with
  | zero => exact ⟨0, 0, .first, f.start B⟩
  | succ j ih =>
    have cap := Nat.le_of_succ_le_succ hj
    obtain ⟨x, c, frame, h⟩ := ih (Nat.le_of_succ_le hj)
    have old := f.regular frame
    -- Digits desired now to offset the current jump pairing.
    obtain ⟨g, lg, read⟩ := B.dials cap h old
    -- Prospective next activation.
    obtain ⟨e, P, le, pulse, real, sm, step⟩ := f.step frame cap lg
    -- Linear response and echoed signal of that digit.
    have residual := rows_valid B.algebra B.booth.frame B.polar.lifts B.nz
      old.smooth old.real (w := d.s.width (j+1))
      (fun i a ok nz => (old.band i a ok nz).mono
        (d.s.width_strictMono.monotone (Nat.le_succ _)))
    obtain ⟨y, v, p, ball, pay⟩ := B.echo B.polar cap lg pulse real residual h.ball
    have next := frame.next cap le v p
    have forecast := step y v p
    refine ⟨_, _, next, ?_, ?_⟩
    · have z := forecast.ball B
        (((B.tagged (f.regular next).smooth).sub (B.tagged old.smooth)).sub (B.tagged sm)) v
      rw [readings_sub, readings_sub] at z
      exact splice_ball z ball
    · intro i r up hr
      specialize pay i r up hr
      rw [← (Meter.ofPanel hr).tested d.k (sm.jump i).padded] at pay
      have z := forecast.low hr
      rw [capture_sub, capture_sub] at z
      exact splice_low z pay (read i r up hr)

theorem play [Casting] [MintTheory] (f : d.Film F) (B : d.Taut)
    {p} (le : p ≤ 250 * d.s.goal) :
    ∃ x c, d.Frame x (d.s.finale+1) c ∧ Gear d.k (F x (d.s.finale+1) c) p := by
  obtain ⟨x, c, h, floorPitch⟩ := f.walk B _ le_rfl
  exact ⟨x, c, h, B.gear rfl floorPitch (f.regular h) le⟩

end Film
end Deck

/-! ## The available controls

We now assemble a viable film for an actual junction. We realize the
continuous variable as a perturbation of the drive row. See also
the DC transaction where a stationary variant of this control is
used; there, the cheapest interactions are computed to sufficient
accuracy to show that the controls have the predicted linear effect.
-/

/-- Calibrations of a junction and its incoming drive. -/
structure Show extends Deck where
  c : Chamber
  base : Pod.Row toDeck.b
  q : toDeck.b.Lock → KC

namespace Show

variable (d : Show)

abbrev scene := d.S.scene d.s d.G
abbrev pilot : Drive d.s d.b := ⟨d.scene, d.base⟩

/-- Change on each lock is prescribed; realize with duals. -/
def twist (x : Slice d.b) (i : d.b.Wave) :=
  ∫ᶻ h, d.k.dual (.inl h) i • (x (.L h) / d.q h) ∂tabZ d.b.Lock

def shift (x : Slice d.b) (a : Atom d.b) :=
  (d.A a.2 : KC) * (x (.E a.2) / (2 * d.watts a.2) + (a.1 : ℤ) • d.twist x a.2)

def delta (x : Halves d.b) : Pod.Row d.b where
  strike a i := d.shift (x i) a
  pace a i := x.vel i a
  reset := 0
  thru := 0
  needle := x.script

def row (x : Halves d.b) : Pod.Row d.b :=
  d.base + d.delta x

abbrev drive (x) := update d.pilot (d.row x)

def track : d.Track := fun x j g => full (d.drive x) d.c (veil j g)
def bare : d.Track := fun x j g => dry (d.drive x) d.c (veil j g)

section
variable [Temper] [Casting]

abbrev dust (s : Stage) := s.fy (s.v 230.19)

/-- Standing calibrations needed for the modulated tuning step. -/
structure Venue : Prop where
  taut : d.Taut
  fire : Ignition d.S d.s d.G
  quarters : d.b.Quarters
  lifts : Lifts d.q
  low (h) : Low (dust d.s) (d.q h)
  conj_q (h) : conj (d.q h) = d.q h
  warm : d.pilot.Warm d.c d.s.lastBand
  valid {w} : Width d.s w → d.base.Valid d.s w
  real : d.base.Real
  earns : Earns d.s d.base
  strike (a i) : d.base.strike a i = if i = 0 then (d.A a.2 : KC) else 0

/-- Around the unperturbed state at a bench radius, the row effect
matches the prediction. -/
structure Focus : Prop where
  macroFit {x w j g} : Width d.s w → ValidX d.s w x → BallX d.s (bench d.s) x → Lifts g →
    d.Fits (bench d.s + tolerance d.s) (d.bare x j g) x
  start : d.Fits (reach d.s 0) (d.bare 0 0 0) 0

end

theorem strike (x a i) :
    (d.row x).strike a i = d.base.strike a i + d.shift (x i) a := rfl
theorem pace (x a i) :
    (d.row x).pace a i = d.base.pace a i + x.vel i a := rfl
theorem reset (x) : (d.row x).reset = d.base.reset := add_zero _
theorem thru (x) : (d.row x).thru = d.base.thru := add_zero _
theorem needle (x i) : (d.row x).needle i = d.base.needle i + x.script i := rfl

private theorem null {x : Slice d.b} (a) (p : x (.E a.2) = 0)
    (l : ∀ h, x (.L h) = 0) : d.shift x a = 0 := by
  simp [shift, p, twist, l, integralZ_zero]

private theorem shift_add (x y a) :
    d.shift (x+y) a = d.shift x a + d.shift y a := by
  simp only [shift, twist, Pi.add_apply, add_div, smul_add, integralZ_add, mul_add]
  exact add_add_add_comm ..

private theorem shift_smul (x a) (z : K) :
    d.shift (z • x) a = z • d.shift x a := by
  simp only [shift, twist, Pi.smul_apply, smul_div_assoc, smul_comm _ z,
    integralZ_smul, ← smul_add, mul_smul_comm]

theorem zero : d.row 0 = d.base := by
  refine Row.ext (funext fun a => funext fun i => ?_) (funext fun _ => funext fun _ => add_zero _)
    (d.reset _) (d.thru _) (funext fun _ => add_zero _)
  rw [strike, d.null _ rfl (fun _ => rfl), add_zero]

theorem slide (x y : Halves d.b) (z : K) :
    d.row (x + z • y) = d.row x + z • d.delta y := by
  refine Row.ext (funext fun a => funext fun i => ?_)
    (funext fun _ => funext fun _ => (add_assoc ..).symm) ?_ ?_
    (funext fun _ => (add_assoc ..).symm)
  · rw [strike, Pi.add_apply, shift_add, Pi.smul_apply, shift_smul, ← add_assoc]; rfl
  · exact ((congrArg (_ + ·) (smul_zero z)).trans (add_zero _)).symm
  · exact ((congrArg (_ + ·) (smul_zero z)).trans (add_zero _)).symm

namespace Venue

variable [Temper] [Casting]
variable {d} (m : d.Venue)
include m
variable {x : Halves d.b} {w : ℝ}

theorem funds : Funds d.s d.c := m.warm.funds

theorem deep : Deep d.s d.c :=
  ⟨m.funds.hot, fun i => (m.funds.stamp i).trans' (by stamp_price d.s.weight_pos)⟩

theorem scene : d.scene.Valid := m.warm.valid.toValid

theorem handbook [ColdTheory] : Cold.Handbook d.s d.b :=
  ColdTheory.handbook m.scene.stage m.scene.book

theorem twist_term (sm : Smooth x) :
    Lifts (fun p : (Beat × d.b.Wave) × d.b.Lock =>
      d.k.dual (.inl p.2) p.1.2 • (x.phase p.1.1 p.2 / d.q p.2)) :=
  (m.taut.booth.frame.lifts_dual.runAt (.pair (.inl (.snd .id)) (.snd (.fst .id)))).smul
    ((sm.L.runAt (.pair (.fst (.fst .id)) (.snd .id))).div
      (m.lifts.runAt (.snd .id)) (fun _ _ => (m.low _).ne_zero))

private theorem lt_shift [GenericTheory] (sm : Smooth x) :
    Lifts (fun p : Atom d.b × Beat => d.shift (x p.2) p.1) := by
  have t : Lifts (fun p : Beat × d.b.Wave => d.twist (x p.1) p.2) :=
    .integralZ_finite ((m.twist_term sm).runAt .id)
  have a : Lifts (fun p : Atom d.b × Beat => (d.A p.1.2 : KC)) :=
    (m.taut.polar.lifts.runAt (.snd (.fst .id))).ofK
  simp only [shift, zsmul_eq_mul]
  exact a.mul (.add
    ((sm.E.runAt (.pair (.snd .id) (.snd (.fst .id)))).div
      (.mul (.const _) (a.pow 2)) (fun _ _ => mul_ne_zero exact_two.low.ne_zero
        (m.taut.low _).ne_zero))
    ((LiftsOn.id.fst.fst.standard (fun u : ℤˣ => ((u : ℤ) : KC))).mul
      (t.runAt (g := fun p : Atom d.b × Beat => (p.2, p.1.2))
        (.pair (.snd .id) (.snd (.fst .id))))))

theorem delta [GenericTheory] [ColdTheory] (hw : Width d.s w)
    (v : ValidX d.s w x) : (d.delta x).Valid d.s w := by
  refine { m.handbook.zero hw with
    lifts_strike := m.lt_shift v.toSmooth
    lifts_pace := v.toSmooth.W.runAt (.pair (.snd .id) (.fst .id))
    lifts_needle := v.toSmooth.Z
    high := v.high
    strike := fun a i n => ⟨?_, ?_⟩
    pace := fun a i n => ⟨v.band i (.W a) n, not_ne_iff.mp (fun h => n (v.fast_W i a h))⟩
    needle := fun i n => ?_
  }
  · by_contra out
    have z c : x i c = 0 := not_ne_iff.mp fun h => out (v.band i c h)
    exact n (d.null a (z _) (fun _ => z _))
  · by_contra fast
    exact n (d.null a (v.fast_E i _ fast) (fun _ => v.fast_L i _ fast))
  · by_contra out
    exact n (funext fun a => not_ne_iff.mp fun h => out (v.band i (.Z a) h))

theorem row_valid [GenericTheory] [ColdTheory] (hw : Width d.s w) (v : ValidX d.s w x) :
    (d.row x).Valid d.s w :=
  m.handbook.add (m.valid hw) (m.delta hw v)

theorem row_real (v : ValidX d.s w x) : (d.row x).Real := by
  have φ i a : conj (d.twist (x (-i)) a) = - d.twist (x i) a := by
    have neg h : conj (x (-i) (.L h)) = -x i (.L h) := by
      simpa using congrArg conj (v.bar_L i h)
    simp [twist, conj_integralZ, KC.smul_def, neg, m.conj_q, neg_div, integralZ_neg]
  apply Row.ext
  · funext a i
    let b : Atom d.b := (-a.1, a.2)
    change conj ((d.row x).strike b (-i)) = _
    rw [d.strike, d.strike, map_add]
    refine congrArg₂ _ (congrFun (congrFun (congrArg Row.strike m.real) a) i) ?_
    have e : conj (x (-i) (.E a.2)) = x i (.E a.2) := by simpa using congrArg conj (v.bar_E i a.2)
    simp [shift, b, e, Deck.watts, map_ofNat, φ]
  · funext a i
    change conj ((d.row x).pace a (-i)) = _
    rw [pace, pace, map_add, v.bar_W, starRingEnd_self_apply]
    exact congrArg₂ _ (congrFun (congrFun (congrArg Row.pace m.real) a) i) rfl
  · simp only [Row.conjugate, reset]
    exact congrArg Row.reset m.real
  · simp only [Row.conjugate, thru]
    exact congrArg Row.thru m.real
  · funext i a
    change conj ((d.row x).needle (-i) a) = _
    rw [needle, needle, Pi.add_apply, map_add, v.bar_Z, starRingEnd_self_apply]
    exact congrArg₂ _ (congrFun (congrFun (congrArg Row.needle m.real) i) a) rfl

theorem amplitude (a) : Price 0 (d.A a : KC) := by
  have g := m.earns.strike (1, a) 0
  rw [m.strike, ite_eq_left rfl, add_zero] at g
  exact g.mono ((Earns.strike_bounds ..).1.trans' (by stamp_price d.s.weight_pos))

variable {p : ℝ}

omit m [Temper] [Casting] in
private theorem denominator (s : Stage) (w : Weight) :
    p - 0.1 * bench s ≤ p + (-s.reward w.side + s.pole .tanPort) -
      (0 + (Cabin.payout s w + s.volume)) := by
  rw [Params.pole, ite_eq_right (by decide)]
  cases w
  all_goals
    rw [Cabin.payout, Params.amplitude, Params.reward]
    split <;> stamp_price s.weight_pos

private theorem factor [GenericTheory] (sm : Smooth x) (hp : BallX d.s p x)
    (i) (a : Atom d.b) :
    ∃ z, d.shift (x i) a = (d.A a.2 : KC) * z ∧ Price (p - 0.1 * bench d.s) z := by
  refine ⟨_, rfl, Price.add (((hp i _).div (exact_two.low.mul (m.taut.low a.2))).mono
    (denominator d.s (d.b.weight a.2))) ?_⟩
  have g : Price (p - 0.1 * bench d.s) (d.twist (x i) a.2) := by
    refine (price_tabInt m.taut.booth.rules.book.lock_card
      ((m.twist_term sm).runAt (.pair (.const (i, a.2)) .id)) (fun h =>
      (m.taut.booth.frame.price_dual (.inl h) a.2).smul
        ((show Price (p+0) _ from hp i (.L h)).div (m.low h)))).mono ?_
    stamp_price d.s.weight_pos
  rcases Int.units_eq_one_or a.1 with e|e <;> simpa [e] using g

theorem nudge_add [GenericTheory] (y) (v : ValidX d.s w x) (hp : BallX d.s p x) :
    Nudge d.s p (d.row (y+x)) (d.row y) where
  reset := by rw [reset, reset]
  thru := by rw [thru, thru]
  mean a := by
    rw [pace, pace]
    change _ + (y.vel 0 a + x.vel 0 a) = _
    rw [v.dc, add_zero]
  strike a i := by
    obtain ⟨_, eq, z⟩ := m.factor v.toSmooth hp i a
    rw [Pi.sub_apply, Pi.sub_apply, d.strike, d.strike, Pi.add_apply, shift_add, ← add_assoc,
      add_sub_cancel_left, eq]
    exact ((m.amplitude _).mul z).mono (zero_add _).ge
  pace a i := by
    rw [Pi.sub_apply, Pi.sub_apply, d.pace, d.pace]
    rw [show (y+x).vel i a = y.vel i a + x.vel i a from rfl, ← add_assoc, add_sub_cancel_left]
    refine (hp i (.W a)).mono ?_
    rw [xCost, Params.pole, Params.pole, ite_eq_right (by decide), ite_eq_left rfl, Params.reward]
    split <;> stamp_price d.s.weight_pos
  needle i a := by
    rw [Pi.sub_apply, Pi.sub_apply, needle, needle, Pi.add_apply, Pi.add_apply]
    rw [show (y+x).script i a = y.script i a + x.script i a from rfl, ← add_assoc, add_sub_cancel_left]
    refine (hp i (.Z a)).mono ?_
    rw [xCost]
    stamp_price d.s.weight_pos

variable [GenericTheory]

theorem nudge (v : ValidX d.s w x) (hp : BallX d.s p x) :
    Nudge d.s p (d.row x) d.base := by
  simpa only [zero_add, d.zero] using m.nudge_add 0 v hp

theorem earn (v : ValidX d.s w x) (hp : BallX d.s (bench d.s) x) :
    Earns d.s (d.row x) :=
  (m.nudge v hp).earns le_rfl m.earns

theorem fuel (v : ValidX d.s w x) (hp : BallX d.s (bench d.s) x) :
    Fuel d.S.toAlbum d.s (d.row x) := by
  have r := m.earn v hp
  have unit (a) : Price 0 ((d.A a : KC) / d.S.amp a) := by
    rw [← KC.ofK_div]; exact (m.taut.polar.price _).price.ofK
  have change (a i) :
      Price (100 * d.s.fy d.s.b') (d.shift (x i) a / d.S.amp a.2) := by
    obtain ⟨_, eq, z⟩ := m.factor v.toSmooth hp i a
    rw [eq, mul_div_right_comm]
    exact ((unit _).mul z).mono (by stamp_price d.s.weight_pos)
  refine ⟨?_, ?_, r.pocket_pace, r.pocket_reset, r.pocket_thru, r.pocket_needle⟩
  · intro a i
    rw [d.strike, add_div, m.strike]
    apply Price.add _ ((change a i).mono (by stamp_price d.s.weight_pos))
    split
    · exact unit _
    rw [zero_div]; exact Price.zero
  · intro a i ne
    rw [d.strike, m.strike, ite_eq_right ne, zero_add]
    exact change a i

theorem boost [ColdTheory] (hw : Width d.s w) (v : ValidX d.s w x)
    (hp : BallX d.s (run d.s) x) : (d.drive x).Warm d.c w := by
  refine (m.nudge v hp).warm m.warm (m.row_valid hw v) (m.row_real v) (fun i => ?_)
  simp only [d.pace, add_sub_cancel_left]
  exact v.ann i

end Venue
end Show

private theorem width_le_last {s : Stage} {w} (h : Width s w) : w ≤ s.lastBand :=
  h.2.trans (by stamp_price s.weight_pos)

private theorem isWidth {s : Stage} {j : ℕ} (h : j ≤ s.finale + 1) :
    Width s (s.width j) := by
  constructor
  · apply (s.width_strictMono.monotone (Nat.zero_le j)).trans'
    rw [Params.width_zero]; stamp_price s.weight_pos
  · exact (s.width_le (Nat.le_succ_of_le h)).trans (by stamp_price s.weight_pos)

namespace Show.Venue

variable [Temper] [Casting] {d : Show} (m : d.Venue)
include m
variable {x : Halves d.b} {w : ℝ} {j : ℕ} {g : Choices d.b}

private theorem works : (Pod.Warm.mir (b := d.b) d.c).Works := by
  obtain ⟨_, _, t⟩ := m.warm.ticket
  exact t.blank.flipStamp_twice

variable [BookTheory]

private theorem cells {σ : Type} [Finite σ] (hg : Lifts g) (j : ℕ) :
    Cellwise (σ := σ) d.b (cap d.c) (fun _ => veil j g) :=
  veil_cellwise m.scene.book m.quarters hg m.funds.cap_hi j

theorem laws : d.b.Laws d.s :=
  m.scene.book.laws m.scene.stage

variable [GenericTheory] [ColdTheory]

theorem bare_smooth (hw : Width d.s w) (v : ValidX d.s w x)
    (hg : Lifts g) (j : ℕ) : Bill.Smooth d.s (d.bare x j g) :=
  (m.scene.ticket (m.row_valid hw v) m.funds.cap_hi).smooth (m.cells hg _)

section
variable [PodTheory]

omit [BookTheory] [GenericTheory] [ColdTheory] in
private theorem ticket (h : (d.drive x).Warm d.c w) :
    Tree.Ticket d.s (d.row x) w ((d.drive x).tree d.c) (cap d.c) :=
  ⟨m.scene.stage, m.scene.book, fun _ => h.warrant.harvest⟩

omit [ColdTheory] in
private theorem smooth (h : (d.drive x).Warm d.c w) (hg : Lifts g) (j : ℕ) :
    Bill.Smooth d.s (d.track x j g) :=
  (m.ticket h).smooth (m.cells hg _)

theorem regular (h : d.Frame x j g) : d.Regular j (d.track x j g) := by
  have warm := m.boost (isWidth h.limit) h.valid h.ball
  refine ⟨m.smooth warm h.lifts j, (m.ticket warm).real (m.cells h.lifts j)
    _ m.works.involutive m.works.size ?_ ?_, (m.ticket warm).band ?_⟩
  · exact fun _ _ _ cap => Veil.flip m.laws.toDecoding (cap.trans
      (m.funds.cap_hi.trans (shelves_store _)))
  · exact fun _ hd _ _ => warm.warrant.mirror (m.row_real h.valid) _ _ _ hd
  · exact fun _ _ _ on _ f => f.allows.add (Veil.width m.scene.book.toStructural on)

end

/-! At fixed activation status, reducing a prediction at a tiny
step size to the bench-sized prediction. For cold costs we use
polynomial interpolation; for the remainder (positive stamp
degree), the warm wallet. -/

omit m [BookTheory] [Temper] [Casting] [GenericTheory] [ColdTheory] in
private theorem gain {f : Halves d.b → KC} {y} {n : ℕ} {p k : ℝ}
    (vx : ValidX d.s w x) (bx : BallX d.s (bench d.s) x)
    (vy : ValidX d.s w y) (hy : BallX d.s p y) (hp : bench d.s ≤ p)
    (poly : LowDegree n (fun z : K => f (x + z • y)))
    (h : ∀ z, ValidX d.s w z → BallX d.s (bench d.s) z → Price k (f z)) :
    Price (p - bench d.s + k) (f (x+y) - f x) := by
  simpa only [one_smul, zero_smul, add_zero] using step poly (sub_nonneg.mpr hp)
    (fun z hz => h _ (vx.add (vy.smul z)) (bx.add ((hy.smul hz).mono
      (by stamp_price d.s.weight_pos))))

omit [BookTheory] in
private theorem poly (hw : Width d.s w) (vx : ValidX d.s w x) {y}
    (vy : ValidX d.s w y) (mask) (i) (a) (ok : a.Allowed d.s) :
    LowDegree (cap d.c) (fun z : K => dry (d.drive (x+z • y)) d.c mask i a) :=
  (lowDegree_cold m.scene (m.row_valid hw vx) (m.delta hw vy) m.funds.cap_hi
    (fun _ => mask) i ok).congr (fun z => by rw [← d.slide])

omit [BookTheory] in
/-- Use the bench fit and interpolation to pay for cold changes
of any higher price: the gain `tolerance` relative to the control
step price persists on the residual (measurement minus reply). -/
private theorem fine (h : d.Focus) (j) (hw : Width d.s w) (hg : Lifts g)
    (vx : ValidX d.s w x) (bx : BallX d.s (bench d.s) x) {p y}
    (vy : ValidX d.s w y) (hy : BallX d.s p y) (hp : bench d.s ≤ p) :
    d.Fits (p + tolerance d.s) (d.bare (x+y) j g - d.bare x j g) y := by
  intro i t ht keep
  let f (z) := d.capture (d.bare z j g) i t - d.reply (z i) t
  have lp : LowDegree (cap d.c + 1) (fun k : K => f (x+k • y)) := by
    apply LowDegree.sub
    · exact (Meter.lowDegree_read d.k ht (m.poly hw vx vy (veil j g) i)).mono (Nat.le_succ _)
    · simp only [Pi.add_apply, Pi.smul_apply, Deck.reply_add, Deck.reply_smul]
      exact .add (.const _) ((LowDegree.X.smul_const _).mono (Nat.succ_pos _))
  have r := gain vx bx vy hy hp lp (fun z v b => h.macroFit (j := j) hw v b hg _ t ht keep)
  dsimp only [f] at r
  rw [sub_sub_sub_comm, Pi.add_apply, Deck.reply_add, add_sub_cancel_left] at r
  rw [Deck.capture_sub]
  exact r.mono (by stamp_price d.s.weight_pos)

section
variable [PodTheory] [TemperLaw] [Fourier]

private theorem motion (h : d.Focus) (j) (hw : Width d.s w) (hg : Lifts g)
    (vx : ValidX d.s w x) (bx : BallX d.s (run d.s) x) {p y}
    (vy : ValidX d.s w y) (hy : BallX d.s p y) (hp : run d.s ≤ p) :
    d.Fits (p + tolerance d.s) (d.track (x+y) j g - d.track x j g) y := by
  have bench := bench_run d.s
  have f := m.fine h j hw hg vx (bx.mono bench) vy hy (bench.trans hp)
  rw [← sub_add_cancel (d.track _ _ _ - _) (d.bare (x+y) j g - d.bare x j g)]
  apply Deck.Fits.add_left _ f
  have v := vx.add vy
  have b := bx.add (hy.mono hp)
  have a := m.boost hw vx bx
  have a' := m.boost hw v b
  have margin := m.deep.lip (m.cells hg j) (fun _ => Veil.price) a' a
    (m.earn v (b.mono bench)) (m.earn vx (bx.mono bench)) rfl (m.nudge_add x vy hy)
  rw [sub_sub_sub_comm] at margin
  exact m.taut.fits_of_margin
    (.sub (.sub (prints (m.smooth a' hg j)) (prints (m.smooth a hg j)))
      (.sub (prints (m.bare_smooth hw v hg j)) (prints (m.bare_smooth hw vx hg j))))
    margin (by stamp_price d.s.weight_pos)

private theorem first (h : d.Focus) : d.Fits (reach d.s 0) (d.track 0 0 0) 0 := by
  rw [← sub_add_cancel (d.track 0 0 0) (d.bare 0 0 0)]
  apply Deck.Fits.add_left _ h.start
  have hw := m.warm.row.width
  have a := m.boost hw .zero .zero
  have lg : Lifts (0 : Choices d.b) := .const _
  have margin := m.deep.static (m.cells lg 0) (fun _ => Veil.price) a
    (m.earn (w := d.s.lastBand) .zero .zero)
  exact m.taut.fits_of_margin
    (.sub (prints (m.smooth a lg 0)) (prints (m.bare_smooth hw .zero lg 0)))
    margin (by rw [reach, Params.digit_zero]; stamp_price d.s.weight_pos)

end

end Show.Venue

/-! ## Activation at fixed controls

Costs newly activated at a given layer consist of

* a pulse as in `Echo` (pure part taken at zero perturbation),
* high-degree charges,
* costs of varying the controls in the cold part,
* wet costs.

For the third group: apply `Ignition` **throughout the bench-sized
range**, then interpolation gives ample gain (even though the
present perturbation needn't be as tiny as the current layer).
-/

omit [Request] [Design] [Forecast] in
private theorem Flash.weaken {σ : Type} [Finite σ] {b : Book} {cap j} {f g}
    (h : Flash b cap j f) (c : Cellwise (σ := σ) b cap g)
    (eq : ∀ d m, g d m = 0 ∨ g d m = f d m) : Flash b cap j g := by
  refine ⟨c, ?_, ?_⟩
  · intro d m hd hm
    rcases eq d m with e|e
    · rw [e]; exact Price.zero
    · rw [e]; exact h.price d m hd hm
  · intro d m hd hm ne
    exact h.layer d m hd hm ((eq d m).resolve_left ne ▸ ne)

namespace Show.Venue

variable [Temper] [Casting] {d : Show} (m : d.Venue)
include m
variable [BookTheory]

private theorem flash {σ : Type} [Finite σ] {j} {g e : Choices d.b}
    (hg : Lifts g) (he : Lifts e) (agree : ∀ p, d.b.layer p < j → e p = g p) :
    Flash (σ := σ) d.b (cap d.c) j (fun _ => veil (j+1) e - veil j g) :=
  ⟨fun _ h => (m.cells he _ _ h).sub (m.cells hg _ _ h),
   fun _ _ _ _ => Veil.price.sub Veil.price,
   fun _ _ _ _ ne => Veil.change agree (sub_ne_zero.mp ne)⟩

omit m [Temper] [Casting] [BookTheory] in
private theorem no_surcharge {s : Stage} {b : Book} {p : ℝ} {P : Bill b}
    (h : Bill.At s p P) (free : ∀ i a, b.side a.2 ≠ 1 → P.pay i a = 0) :
    Margin s p P := by
  intro i t ok
  cases t with
  | pay a =>
    by_cases hi : b.weight a.2 = .resHi
    · change Price _ (P.pay i a)
      rw [free i a (by rw [Book.side, hi]; decide)]
      exact Price.zero
    rw [bonus, ite_eq_right hi, add_zero]
    exact h _ _ ok
  | _ =>
    change Price (p + 0) _
    rw [add_zero]
    exact h _ _ ok

variable [GenericTheory] [ColdTheory]

/-- On activation, get the Pulse at zero control variation.
It's exactly a degree-size slice: `q` below. Ignition prices
all other cold charges. -/
private theorem pulse {j} (hj : j ≤ d.s.finale) {g e : Choices d.b} (c : Choices d.b)
    (hg : Lifts g) (he : Lifts e) (agree : ∀ p, d.b.layer p < j → e p = g p)
    (here : ∀ p, d.b.layer p = j → e p = c p) :
    ∃ P, Pulse d.S d.s d.G d.A j c P ∧ Bill.Real d.s P ∧ Bill.Smooth d.s P ∧
      Margin d.s (d.s.digit j + 0.3 * d.s.rCost)
        (dry (d.drive 0) d.c (veil (j+1) e - veil j g) - P) := by
  let f : Layer d.b := fun _ => veil (j+1) e - veil j g
  have h : Flash d.b (cap d.c) j f := m.flash hg he agree
  let q : Layer d.b := fun a => if a.size = d.s.probeLen j then f a else 0
  have cw : Cellwise d.b (cap d.c) q := by
    intro a ha
    unfold q; split
    · exact h.cellwise a ha
    exact .const _
  have fq := h.weaken cw (fun _ _ => by unfold q; split <;> simp)
  have fuel := m.fuel (w := d.s.lastBand) .zero .zero
  rw [d.zero] at fuel
  have w := m.funds
  have v : d.base.Valid d.s d.s.lastBand := m.warm.row
  have t := m.scene.ticket v w.cap_hi
  refine ⟨_, ⟨_, _, v, fuel, m.strike, _, w.cap_lo, w.cap_hi, q, rfl, fq, ?_, ?_⟩,
    ?_, t.smooth cw, ?_⟩
  · intro a _ _ _ n
    by_contra ne
    exact n (by simp [q, ne])
  · intro p u hp
    have len : (d.b.path p u).card = d.s.probeLen j := by
      rw [← hp, ← m.scene.book.probe_len]
      rcases Int.units_eq_one_or u with rfl|rfl <;> simp [Book.path] <;> rfl
    simp only [q, f, waves_size, len, ite_true, Pi.sub_apply,
      Veil.path m.laws.toDecoding hp, here p hp]
    rcases Int.units_eq_one_or u with rfl|rfl <;> simp [rot_neg, -map_pow] <;> rfl
  · refine t.real cw id (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · intro a _ b le
      have hc := le.trans (w.cap_hi.trans (shelves_store d.s))
      simp only [id, q]
      split
      · simp only [f, Pi.sub_apply, Veil.flip m.laws.toDecoding hc, map_sub]
      · simp
    · intro a le b i
      have r := ((m.scene.sound v).natural a b i (le.trans w.cap_hi)).conjugate
      rwa [show d.base.conjugate = d.base from m.real] at r
  · let extra : Layer d.b := fun a l => f a l - q a l
    have e := m.fire.cold v fuel w.cap_hi hj (h.weaken (g := extra)
      (fun a le => (h.cellwise a le).sub (cw a le))
      (fun a l => by unfold extra q; split <;> simp))
    change Margin _ _ (((d.S.scene d.s d.G).brew (d.row 0)).tally (cap d.c) f - _)
    rw [d.zero, ← Tree.tally_sub]
    exact no_surcharge (e.extra (fun a b _ _ eq _ => by simp [extra, q, eq])) e.pay

variable [PodTheory]

omit [BookTheory] in
/-- Preserve activation forecast up to affordable margin when
at actual controls, including loaded costs, using both halves
of ignition. -/
private theorem ignition {j} (hj : j ≤ d.s.finale) {w x}
    (hw : Width d.s w) (vx : ValidX d.s w x) (bx : BallX d.s (run d.s) x)
    {mask : Ink d.b.Wave → KC}
    (on : ∀ {σ : Type} [Finite σ], Flash (σ := σ) d.b (cap d.c) j (fun _ => mask)) :
    Margin d.s (d.s.digit j + 0.3 * d.s.rCost)
      (full (d.drive x) d.c mask - dry (d.drive 0) d.c mask) := by
  intro i t ok
  let e := d.s.digit j - d.s.fy (d.s.v 218)
  let f (z) := dry (d.drive z) d.c mask i t
  have warm := m.boost hw vx bx
  have le := bench_run d.s
  have change := gain (f := f) (k := e) .zero .zero vx bx le
    (m.poly hw .zero vx mask i t ok)
    (fun _ v b => (m.fire.cold (m.row_valid hw v) (m.fuel v b) m.funds.cap_hi hj on).price _ _ ok)
  dsimp only [e] at change
  rw [zero_add] at change
  have spray : Flash d.b (cap d.c) j (spray mask (σ := Stamp d.c)) :=
    on.weaken (cellwise_spray on.cellwise) (fun _ _ => by unfold spray; split <;> simp)
  have loaded := m.fire.warm warm (m.fuel vx (bx.mono le)) hj spray
    (fun _ _ _ _ hd => ite_eq_left hd) i t ok
  rw [Pi.sub_apply, Pi.sub_apply, ← sub_add_sub_cancel _ (f x)]
  dsimp only [f]
  rw [full_sub_dry warm mask i ok]
  exact (loaded.mono (by stamp_calc d.s.weight_pos [(bonus_range d.s t).2])).add
    (change.mono (by stamp_calc d.s.weight_pos [(bonus_range d.s t).2]))

omit m [Temper] [Casting] [BookTheory] [GenericTheory] [ColdTheory] [PodTheory] in
private theorem combine {p} {P Q R : Bill d.b} (h : Margin d.s p (P-Q))
    (k : Margin d.s p (Q-R)) : Margin d.s p (P-R) := by
  rw [← sub_add_sub_cancel P Q R]
  exact fun i t ok => (h i t ok).add (k i t ok)

variable [TemperLaw] [Fourier]

private theorem activation {x j g} (h : d.Frame x j g) (hj : j ≤ d.s.finale)
    {c : Choices d.b} (lc : Lifts c) :
    ∃ e P, Lifts e ∧ Pulse d.S d.s d.G d.A j c P ∧ Bill.Real d.s P ∧ Bill.Smooth d.s P ∧
      d.Fits (reach d.s j) (d.track x (j+1) e - d.track x j g - P) 0 := by
  let e p := if d.b.layer p = j then c p else g p
  have le : Lifts e := (m.scene.book.lifts_layer.eq (.const j)).if_then_else lc h.lifts
  have agree : ∀ p, d.b.layer p < j → e p = g p := fun _ hp => ite_eq_right hp.ne
  obtain ⟨P, pulse, real, smooth, margin⟩ := m.pulse hj c h.lifts le agree (fun _ hp => ite_eq_left hp)
  refine ⟨e, P, le, pulse, real, smooth, ?_⟩
  have hw := isWidth h.limit
  have heavy := m.ignition hj hw h.valid h.ball (m.flash h.lifts le agree)
  have warm := m.boost hw h.valid h.ball
  have gain := combine (d := d) heavy margin
  rw [← full_sub] at gain
  exact m.taut.fits_of_margin
    (.sub (.sub (prints (m.smooth warm le _)) (prints (m.smooth warm h.lifts _))) (prints smooth))
    gain (by stamp_price d.s.weight_pos)

theorem film (f : d.Focus) : d.Film d.track where
  regular := m.regular
  first := m.first f
  step h hj lc := by
    rename_i x j g _
    obtain ⟨e, P, le, pulse, real, smooth, fit⟩ := m.activation h hj lc
    refine ⟨e, P, le, pulse, real, smooth, fun y vy by' => ?_⟩
    have vx := h.valid.mono (d.s.width_strictMono.monotone (Nat.le_succ _))
    have move := m.motion f (j+1) (isWidth (Nat.succ_le_succ hj)) le vx h.ball vy by' (run_stride ..)
    have z := fit.add_left (move.mono (reach_ok ..))
    rw [add_comm, ← add_sub_assoc, ← add_sub_assoc, sub_add_cancel] at z
    exact z

/-- Execute the play, including the final quarter turns. -/
theorem execute [RoundKit] [MintTheory] (f : d.Focus)
    {z r} (start : d.pilot.Running d.c z r) (report : Recovery.Report d.s d.base) :
    ∃ R : Drive d.s d.b, R.toPrism = d.scene ∧ R.Running d.c z r ∧
      Recovery.Report d.s R.row ∧ Gear d.k (full R d.c (fun _ => 1)) (100*d.c.p) := by
  have le : 100 * d.c.p ≤ 250 * d.s.goal :=
    (mul_le_mul_of_nonneg_left m.funds.upper (by norm_num)).trans (by stamp_price d.s.weight_pos)
  obtain ⟨x, g, h, gear⟩ := (m.film f).play m.taut le
  have hw := m.warm.row.width
  have v := h.valid.mono (width_le_last (isWidth h.limit))
  have end_run : (d.drive x).Running d.c z r :=
    inherit_run start (d.thru _) (d.reset _) (m.row_real v) (m.boost hw v h.ball)
  exact finish end_run ((m.nudge v h.ball).report m.earns report) m.quarters
    (rot_N m.taut.algebra) h.lifts gear

end Show.Venue

end

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Coordinates and sampling for the controls -/

section
variable {s : Stage} {b : Book}

def inkOnly (x : Halves b) : Halves b :=
  fun i => fun
    | .Z a => x.script i a
    | _ => 0

def quiet (x : Halves b) : Halves b :=
  fun i => fun
    | .Z _ => 0
    | c => x i c

omit [Request] [Design] [Forecast] in
theorem compose (x : Halves b) : inkOnly x + quiet x = x := by
  funext i c
  cases c
  all_goals first | exact zero_add .. | exact add_zero ..

omit [Request] [Design] [Forecast] in
theorem quiet_zero : quiet (0 : Halves b) = 0 := by
  funext i c; cases c <;> rfl

def impulse (x : Halves b) : Bill b :=
  fun i => Script.impulse (x.script i)

private theorem echoImpulse [Temper] {d : Deck} {w} {x : Halves d.b}
    (v : ValidX d.s w x) (p) :
    d.Fits p (impulse x) (inkOnly x) := by
  intro i t _ _
  suffices d.capture (impulse x) i t = d.reply (inkOnly x i) t by
    rw [this, sub_self]; exact Price.zero
  rw [Deck.capture, impulse, Meter.read_impulse _ (v.high i).3]
  cases t <;> simp [Deck.reply, inkOnly, D, integralZ_zero]

/-- The quiet controls sampled at each slow phase. -/
def still (s : Stage) (x : Halves b) (z : K) : Slice b :=
  fun
    | .Z _ => 0
    | c => sample s (fun i => x i c) z

variable {w : ℝ} {x : Halves b}

namespace ValidX
variable (v : ValidX s w x)
include v

theorem lifts_c (c : Channel b) : Lifts (fun i => x i c) := by
  cases c with
  | E _ => exact v.E.runAt (.pair .id (.const _))
  | W _ => exact v.W.runAt (.pair .id (.const _))
  | L _ => exact v.L.runAt (.pair .id (.const _))
  | Z _ => exact v.Z.runAt (.pair .id (.const _))

theorem quiet_fast {i} (hi : i.1 ≠ 0) : quiet x i = 0 := by
  funext c
  cases c with
  | E _ => exact v.fast_E i _ hi
  | W _ => exact v.fast_W i _ hi
  | L _ => exact v.fast_L i _ hi
  | Z _ => rfl

theorem ice (hw : Width s w) (c) :
    Ice s (fun i => quiet x i c) (fun z => still s x z c) := by
  have help (c) (eq : ∀ i, quiet x i c = x i c) :
      Ice s (fun i => x i c) (sample s (fun i => x i c)) :=
    ice_sample hw (v.lifts_c _) fun i ne =>
      ⟨v.band i c ne, by_contra fun fast => ne ((eq i).symm.trans (congrFun (v.quiet_fast fast) c))⟩
  cases c with
  | Z _ => exact .zero
  | _ => exact help _ fun _ => rfl

end ValidX
end

abbrev benchCut (s : Stage) := bench s - s.ny (s.v 230.47)

theorem small [GenericTheory] (h : Hall) {x : Halves h.S.toBook} {w}
    (v : ValidX h.s w x) (b : BallX h.s (bench h.s) x) (z) :
    h.Small (still h.s x z) where
  lifts_E := lifts_sample v.E z
  lifts_W := lifts_sample v.W z
  lifts_L := lifts_sample v.L z
  real_E a := real_sample (v.lifts_c (.E a)) (fun i => by
    simpa using congrArg conj (v.bar_E i a)) z
  price c := by
    have r : Price (benchCut h.s + xCost h.s c) (sample h.s (fun i => x i c) z) :=
      (price_sample (v.lifts_c c) (fun i => b i c) z).mono (by stamp_price h.s.weight_pos)
    cases c with
    | Z => exact Price.zero
    | _ => exact r

section
variable [Temper]

/-- Liftability needed for echo on the low meters. -/
structure Deck.Audible (d : Deck) : Prop where
  power (v) : Eligible d.s 0 v → Lifts (tonePower d.S d.s d.G d.A v)
  lock (v) : Eligible d.s 0 v → Lifts (toneLock d.S d.s d.G v)

variable [GenericTheory]

theorem Deck.ice_reply {d : Deck} (a : d.Audible) {x w} (v : ValidX d.s w x)
    (hw : Width d.s w) {t : Meter d.b} (ht : t.On d.s d.G 0) :
    Ice d.s (fun i => d.reply (quiet x i) t) (fun z => d.reply (still d.s x z) t) := by
  cases t with
  | even =>
    exact (((v.ice hw (.E _)).const_smul _).add (v.ice hw (.W _))).const_mul _
  | lock => exact v.ice hw (.L _)
  | high => exact .zero
  | ward l =>
    have h : Rot d.s d.b l := ht
    exact Ice.tab (.smul (h.lifts.runAt (.snd .id)) v.E)
      fun _ => (v.ice hw (.E _)).const_smul _
  | low r =>
    have h : Meter.UnitLow d.s d.G 0 r := by simpa only [Meter.On, ear_zero] using ht
    exact .add
      (.tab (v.E.mul ((a.power r h.eligible).runAt (.snd .id))) fun _ =>
        (v.ice hw (.E _)).mul_const _)
      (.tab (v.L.mul ((a.lock r h.eligible).runAt (.snd .id))) fun _ =>
        (v.ice hw (.L _)).mul_const _)

theorem Show.Venue.ice_shift [Casting] {d : Show} (m : d.Venue) {x w}
    (v : ValidX d.s w x) (hw : Width d.s w) (a) :
    Ice d.s (fun i => d.shift (x i) a) (fun z => d.shift (still d.s x z) a) := by
  have twist : Ice d.s (fun i => d.twist (x i) a.2)
      (fun z => d.twist (still d.s x z) a.2) :=
    .tab ((m.twist_term v.toSmooth).runAt (.pair (.pair (.fst .id) (.const _)) (.snd .id)))
      fun _ => ((v.ice hw (.L _)).div_const _).const_smul _
  simp only [Show.shift, zsmul_eq_mul]
  exact (((v.ice hw (.E _)).div_const _).add (twist.const_mul _)).const_mul _

end

section
variable [Temper] [GenericTheory]

/-- Thawing a fit from DC tests. Note that we really do test
Ward at DC here; so the test will compare two bills. -/
theorem thaw {d : Deck} (a : d.Audible) (b : Booth d.s d.G d.k)
    {x w} (v : ValidX d.s w x) (hw : Width d.s w)
    {P : Bill d.b} {Q : K → Bill d.b} (lp : Prints P)
    (ice : ∀ y, y.Allowed d.s → Ice d.s (fun i => P i y) (fun z => Q z 0 y))
    {p : ℝ} (fit : ∀ z t, t.On d.s d.G 0 →
      Price (p + t.fee d.s) (d.capture (Q z) 0 t - d.reply (still d.s x z) t)) :
    d.Fits p P (quiet x) := by
  intro i t ht _
  by_cases hi : i.1 = 0
  · rw [Deck.capture, Meter.read_dc hi]
    have on := Meter.dc ht hi
    exact ((b.ice on lp ice).sub (Deck.ice_reply a v hw on)).thaw (fun _ => fit _ _ on) i
  rw [v.quiet_fast hi, Deck.reply_zero, Deck.capture,
    Meter.silence ht (fun _ h => (ice _ h).off i (fun e => hi e.1)), sub_zero]
  exact Price.zero

end

/-! ## Input configuration

Here we keep both a drive and its idle, neutral version.
-/

/-- Post-training setup. The `Hall` computation at such a post
is available even with controls sampled without preserving
e.g. the mean velocity. -/
structure Post where
  s : Stage
  S : Seats
  G : Rest
  k : S.Net
  r : S.Dock
  c : Chamber
  z : ℝ
  g : Metric
  thru : ℤˣ → Beat → MF

namespace Post

variable (t : Post)

abbrev b := t.S.toBook

def hall : Hall := ⟨t.s, t.S, t.k, t.G, t.r, cap t.c⟩

variable [ResetKit]

abbrev idle := t.r.row t.s t.G

abbrev m : Show where
  s := t.s
  S := t.S
  G := t.G
  k := t.k
  A := t.r.amp
  c := t.c
  base := { t.idle with thru := t.thru }
  q := t.hall.q

abbrev bill (r : Pod.Row t.b) : Bill t.b :=
  (t.m.scene.brew r).tally (cap t.c) t.b.neutralMask

/-- Muted run: no change of script or through-inputs from idle. -/
def muted (x : Halves t.b) : Row t.b :=
  { t.idle with strike := (t.m.row x).strike, pace := (t.m.row x).pace }

theorem muted_zero : t.muted 0 = t.idle := by
  simp only [muted, t.m.zero]

theorem strike (a i) :
    t.idle.strike a i = if i = 0 then (t.r.amp a.2 : KC) else 0 := rfl

theorem pace (a i) :
    t.idle.pace a i = if i = 0 then (t.r.vel a : KC) else 0 := rfl

theorem dc : t.idle.DC where
  strike _ _ ne := by_contra fun h => ne (ite_eq_right h)
  pace _ _ ne := by_contra fun h => ne (ite_eq_right h)
  thru _ _ ne := (ne rfl).elim
  needle _ ne := by_contra fun h => ne (ite_eq_right h)

theorem free (x) : Cold.Freezable (t.muted x) := ⟨rfl,t.dc.needle⟩

variable [Casting]

/-- Input context. The neutral row `idle` (given by training)
has no through terms. The running drive is the same except
for these terms. -/
structure Open : Prop where
  pilot : Trainer.Eligible t.s t.G t.z
  ready : t.S.Ready t.s t.G .tanner
  station : t.S.Station t.s t.G t.z .tanner t.g t.r
  chair : t.S.Chair t.s t.k
  net : t.k.Valid t.s
  start : t.m.pilot.Running t.c t.z t.g

namespace Open

variable {t} (h : t.Open)
include h

theorem scene : t.m.scene.Valid := h.start.warm.valid.toValid

theorem stage : t.s.Valid := h.scene.stage
theorem calm : Calm t.s t.G := h.scene.pilot
theorem book : t.b.Valid t.s := h.scene.book
theorem funds : Funds t.s t.c := h.start.warm.funds
theorem depth : cap t.c ≤ t.s.shelves := h.funds.cap_hi

theorem deep : t.s.m.v 233 ≤ cap t.c := by
  apply h.funds.cap_lo.trans'
  exact_mod_cast (show (t.s.m.v 233 : ℝ) ≤ t.s.m.v 241 by stamp_price t.s.weight_pos)

theorem hall : t.hall.Ready :=
  ⟨h.ready, h.chair, h.net, ⟨_, _, h.pilot, h.station⟩, h.deep, h.depth⟩

theorem last : Width t.s t.s.lastBand := h.start.warm.row.width

theorem valid {w} (hw : Width t.s w) : t.m.base.Valid t.s w :=
  { h.start.warm.row with
    width := hw
    strike := fun _ _ ne => t.dc.strike _ _ ne ▸ ⟨t.s.allows_zero,rfl⟩
    pace := fun _ _ ne => t.dc.pace _ _ ne ▸ ⟨t.s.allows_zero,rfl⟩
    needle := fun _ ne => t.dc.needle _ ne ▸ t.s.allows_zero
    thru := fun _ _ ne => ((h.start.thru.spray _).allowed _ ne).mono
      (hw.1.trans' (by stamp_price t.s.weight_pos)) }

theorem throughput {z : ℝ} (lo : z ≤ 2 * t.s.downbeat) :
    Price ((Duty.wage t.s t.b).thru + z) t.thru :=
  h.start.thru.price.mono (by
    change t.s.fy (t.s.v 231.65) + overhead t.s + z ≤ _
    stamp_calc t.s.weight_pos [lo])

theorem polar : Polar t.S.toAlbum t.s t.r.amp where
  lifts := h.station.aboard.lifts_amp
  price i := h.station.aboard.exact_fraction i (by simp)
  tanner i hi := (h.station.aboard.fraction i (by simp) (by simp [hi])).mono (by
    rw [hi, Cabin.margin, Params.pole, ite_eq_right (by decide)]
    stamp_price t.s.weight_pos)

theorem stock [BrokerTheory] : t.S.Stock t.s t.G .tanner :=
  h.ready.stock h.stage h.calm

variable [Temper]

theorem earns [DCTheory] : Earns t.s t.m.base :=
  { h.hall.ticket.earns with thru := h.throughput (by stamp_price t.s.weight_pos) }

theorem benefit [MintTheory] : t.S.Benefits t.s t.G .tanner :=
  h.ready.benefit h.stage h.calm

theorem ignition [IgnitionTheory] : Ignition t.S t.s t.G :=
  h.ready.ignition h.stage h.calm

variable [BrokerTheory]

theorem report [DCTheory] : Recovery.Report t.s t.m.base where
  low a := by
    change Low _ (t.idle.strike _ _)
    rw [strike, ite_eq_left rfl]
    apply (h.station.aboard.low_amp h.stock.valid.toPriced a.2 (by simp)).ofK.mono
    cases t.S.weight a.2 <;> rw [Params.amplitude] <;> stamp_price t.s.weight_pos
  strike a i ne := by
    change Price _ (t.idle.strike _ _)
    rw [strike, ite_eq_right ne]; exact Price.zero
  pace a i ne := by
    change Price _ (t.idle.pace _ _)
    rw [pace, ite_eq_right ne]; exact Price.zero
  needle i ne := by
    rw [show t.m.base.needle i = 0 from ite_eq_right ne]; exact Price.zero
  basic := h.earns.basic

variable [MintTheory]

theorem audible : t.m.Audible where
  power v e := (h.stock.lifts_response v e).add
    ((h.stock.mass.lifts.mul ((h.polar.lifts.runAt h.book.lifts_bond).pow 2)).smul
      (h.benefit.lifts_reaction v e))
  lock v e := by
    have e' : Eligible t.s 0 (revR v) :=
      ⟨e.tick, rfl, e.pad.revR, by rw [keep_revR, e.free]⟩
    exact ((h.benefit.renders.lifts_t v e).sub (h.benefit.renders.lifts_t _ e')).div
      h.benefit.renders.lifts_j fun _ _ => ((h.benefit.fees rfl).charge _).2.ne_zero

variable [IgnitionTheory] [BookTheory] [ModeTheory] [Test]

theorem taut : t.m.Taut where
  booth := ⟨Book.rules h.stage h.book, h.calm, h.net.toFrameOK⟩
  algebra := (h.book.laws h.stage).net h.net.toFrameOK
  polar := h.polar
  low a := by
    rw [Deck.watts, ← KC.ofK_pow]
    exact (h.station.aboard.low_payout h.stock.valid.toPriced a (by simp)).ofK
  high a := by
    rw [Deck.watts, ← KC.ofK_pow]
    exact (h.station.aboard.power_payout h.stock.valid.toPriced a).ofK
  echo := h.ignition.echo h.chair h.net
  decode := h.benefit.decode rfl h.chair h.net

theorem venue [DCTheory] : t.m.Venue where
  taut := h.taut
  fire := h.ignition
  quarters := h.stock.quarters rfl
  lifts := h.hall.ticket.lifts_q
  low := h.hall.ticket.low_q
  conj_q := h.hall.ticket.real_q
  warm := h.start.warm
  valid := h.valid
  real := h.start.real
  earns := h.earns
  strike := t.strike

end Open

variable [Temper]

/-- We now assume these calibrations given in the macro argument. -/
structure Bearing : Prop extends t.Open where
  venue : t.m.Venue
  audible : t.m.Audible

namespace Bearing

variable {t} (h : t.Bearing)
include h

theorem cleared : Book.Cleared t.s (t.bill t.idle) :=
  h.station.cleared _ h.deep h.depth

theorem filtered [BookTheory] : Filtered t.s (cap t.c) t.b.neutralMask := by
  classical
  refine ⟨h.deep.trans' ?_, h.depth, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ t.s.m.v 233 by stamp_price t.s.weight_pos)
  · intro _ _
    exact ((LiftsOn.const _).and (h.venue.laws.lifts_pure.mono
      (fun _ hm => (le_trans hm h.depth).trans (shelves_store _)))).if_then_else
        (.const _) (.const _)
  · intro d m
    refine ⟨?_, fun hs _ => by simp only [Book.neutralMask, hs, true_and]⟩
    rw [Book.neutralMask]
    split
    · exact Price.one
    · exact Price.zero
  · exact fun _ _ ne => by_contra fun nh => ne (ite_eq_right nh)

variable [GenericTheory] [ColdTheory] {x : Halves t.b} {w : ℝ}

theorem muted_valid (hw : Width t.s w) (v : ValidX t.s w x) :
    (t.muted x).Valid t.s w := by
  have full := h.venue.row_valid hw v
  have zero := h.venue.handbook.zero hw
  exact { h.valid hw with
    lifts_strike := full.lifts_strike, strike := full.strike
    lifts_pace := full.lifts_pace, pace := full.pace
    lifts_thru := zero.lifts_thru, thru := zero.thru, tine := zero.tine }

theorem idle_valid : t.idle.Valid t.s t.s.lastBand :=
  t.muted_zero ▸ h.muted_valid h.last .zero

variable [BookTheory]

theorem smooth {r} (v : r.Valid t.s w) : Bill.Smooth t.s (t.bill r) :=
  (h.scene.ticket v h.depth).smooth h.filtered.cellwise

/-! ## Idle bill and DC receipt -/

private theorem standby {i l} (ne : i ≠ 0) (rl : Rot t.s t.b l) :
    (t.bill t.idle).ww i l = 0 := by
  by_contra nz
  obtain ⟨d, _, m, mask, _, f⟩ := (h.scene.ticket h.idle_valid h.depth).nonzero
    (p := .ww l) rl nz
  have e := f.dc (Degree.dry_empty d) t.dc
  rw [h.venue.laws.cue_pure (h.filtered.pure _ _ mask).2, sub_zero] at e
  exact ne e

/-- The anchor reading fit is strong if we do not test DC Ward. -/
theorem anchor [TemperLaw] [Fourier] :
    t.m.Fits (2 * t.s.downbeat) (t.bill t.idle) 0 := by
  apply Deck.fits_zero
  intro i k ht keep
  refine h.venue.taut.booth.read ht (prints (h.smooth h.idle_valid)) ?_ ?_ ?_
  · exact fun a => (h.cleared.jump i a).mono (by stamp_price t.s.weight_pos)
  · intro a
    exact (h.cleared.pay i a).mono (by
      stamp_calc t.s.weight_pos [(bonus_range t.s (.pay a)).2])
  · rintro _ rfl rl
    rw [h.standby keep rl]; exact Price.zero

omit h [ResetKit] [Casting] [Temper] [GenericTheory] [ColdTheory] [BookTheory] in
private theorem sample_add {s : Stage} (f g : Beat → KC) (z : K) :
    sample s (fun i => f i + g i) z = sample s f z + sample s g z := by
  simp only [sample, mul_add, integralZ_add]

omit [BookTheory] in
theorem trial (hw : Width t.s w) (v : ValidX t.s w x) (z) :
    t.hall.Trial (still t.s x z) ((t.muted x).freeze t.s z) where
  valid := ⟨_, h.venue.handbook.freeze (h.muted_valid hw v) (t.free x) z⟩
  dc := freeze_dc (h.muted_valid hw v) (t.free x) z
  strike a := by
    change hold _ _ (fun i => t.idle.strike a i + t.m.shift (x i) a) 0 = _
    erw [sample_hold, sample_add, sample_dc (t.dc.strike a), t.strike, ite_eq_left rfl,
      (h.venue.ice_shift v hw a).sample_eq z]
    rfl
  pace a := by
    change hold _ _ (fun i => t.idle.pace a i + x.vel i a) 0 = _
    erw [sample_hold, sample_add, sample_dc (t.dc.pace a), t.pace, ite_eq_left rfl]
    rfl
  reset := rfl
  thru := rfl
  needle := freeze_needle (t.free x) z

theorem idle_ice {y : Path t.b} (hy : y.Allowed t.s) :
    Ice t.s (fun i => t.bill t.idle i y) (fun _ => t.bill t.idle 0 y) :=
  (ice_tally h.filtered h.scene h.idle_valid ⟨rfl,t.dc.needle⟩ hy).congr
    (fun _ => rfl) (fun _ => by rw [freeze_id t.dc rfl])

section
variable [DCTheory] [Fourier]

/-- DC pricing with all controls except script, measured modulo
the idle bill. -/
theorem steady (hw : Width t.s w) (v : ValidX t.s w x)
    (b : BallX t.s (bench t.s) x)
    (z) (k : Meter t.b) (on : k.On t.s t.G 0) :
    Price (bench t.s + tolerance t.s + k.fee t.s)
      (t.m.capture (t.bill ((t.muted x).freeze t.s z) - t.bill t.idle) 0 k
        - t.m.reply (still t.s x z) k) := by
  have trial := h.trial hw v z
  have r := h.hall.response (small t.hall v b z) trial
  cases k with
  | even a => rw [Deck.reply, KC.smul_def]; exact r.even a
  | ward l => exact r.ward l on
  | lock z => rw [Meter.fee, add_zero]; exact r.lock z
  | high a =>
    rw [Deck.reply, still, sub_zero]
    exact r.high a on
  | low u =>
    have u0 : Meter.UnitLow t.s t.G 0 u := by simpa only [Meter.On, ear_zero] using on
    obtain ⟨_, vr⟩ := trial.valid
    rw [Meter.fee, add_zero, Deck.capture,
      Meter.UnitLow.tested _ on
        (((h.smooth vr).jump 0).padded.sub ((h.smooth h.idle_valid).jump 0).padded)]
    exact r.low _ u0.eligible u0.sized

/-- Forecast at bench radius for muted controls. The relative DC
computation, measuring even Ward (relative to idle, since DC Ward
needn't vanish), thaws to give the prediction including at all
non-DC Ward channels. On adding back the idle bill the DC Ward
prediction falls away; the remaining predictions suffice. -/
theorem muted_fit [TemperLaw] (hw : Width t.s w) (v : ValidX t.s w x)
    (b : BallX t.s (bench t.s) x) :
    t.m.Fits (bench t.s + tolerance t.s) (t.bill (t.muted x)) (quiet x) := by
  rw [← add_sub_cancel (t.bill t.idle) (t.bill (t.muted x))]
  refine (h.anchor.mono (by stamp_price t.s.weight_pos)).add_left ?_
  have vr := h.muted_valid hw v
  exact thaw h.audible h.venue.taut.booth v hw
    ((prints (h.smooth vr)).sub (prints (h.smooth h.idle_valid)))
    (fun _ hy => (ice_tally h.filtered h.scene vr (t.free x) hy).sub (h.idle_ice hy))
    (h.steady hw v b)
end

/-! ## Restoring the script -/

variable {p : ℝ} {j : ℕ}

omit h [Casting] [Temper] [GenericTheory] [ColdTheory] [BookTheory] in
private theorem script (i) :
    (t.m.row x).needle i - (t.muted x).needle i = x.script i :=
  add_sub_cancel_left ..

omit [GenericTheory] [ColdTheory] [BookTheory] in
private theorem lip (b : BallX t.s p x) (hp : p ≤ 2 * t.s.downbeat) :
    (Duty.wage t.s t.b).Pays (t.m.row x - t.muted x) Set.univ (Script.gain t.s p) where
  strike _ := by
    change Price _ (_ - (t.m.row x).strike _)
    rw [sub_self]; exact Price.zero
  pace _ := by
    change Price _ (_ - (t.m.row x).pace _)
    rw [sub_self]; exact Price.zero
  reset X _ := by
    change Price _ ((t.m.row x).reset _ - t.m.base.reset _)
    rw [t.m.reset, sub_self]; exact Price.zero
  thru := by
    change Price _ ((t.m.row x).thru - 0)
    rw [t.m.thru, sub_zero]
    exact h.throughput (by stamp_calc t.s.weight_pos [hp])
  needle i := by
    change Price _ (_ - (t.muted x).needle _)
    rw [script]
    intro a
    refine (b i (.Z a)).mono ?_
    rw [xCost]
    stamp_calc t.s.weight_pos [Duty.wage_needle t.s (b := t.b)]

omit [BookTheory] in
private theorem pair (hw : Width t.s w) (v : ValidX t.s w x) (b : BallX t.s p x)
    (lo : bench t.s ≤ p) (hi : p ≤ 2 * t.s.downbeat) (step : j = 0 ∨ p ≤ bench t.s) :
    Script.Pair t.s j p w (t.m.row x) (t.muted x) :=
  let money := h.venue.earn v (b.mono lo)
  ⟨hi, step, h.venue.row_valid hw v, h.muted_valid hw v,
    money,
    { h.venue.earns with strike := money.strike, pace := money.pace, thru := Price.zero },
    h.lip b hi, rfl, rfl, t.m.reset _⟩

variable [Fourier] [TemperLaw]

/-- From this fit recover all readings for the actual bare (cold)
drive at x, up to price p plus tolerance. Use at bench radius with
any activation. Use also at downbeat with zero controls, no probes. -/
private theorem restore (hw : Width t.s w) (v : ValidX t.s w x) (b : BallX t.s p x)
    (lo : bench t.s ≤ p) (hi : p ≤ 2 * t.s.downbeat) (step : j = 0 ∨ p ≤ bench t.s)
    (fit : t.m.Fits (p + tolerance t.s) (t.bill (t.muted x)) (quiet x))
    {g} (lg : Lifts g) :
    t.m.Fits (p + tolerance t.s) (t.m.bare x j g) x := by
  have pi := h.pair hw v b lo hi step
  have margin := pi.tally h.scene h.venue.quarters lg h.filtered
  simp only [script] at margin
  have ink : t.m.Fits _ _ x := compose x ▸ (echoImpulse v _ (d := t.m.toDeck)).add fit
  rw [← sub_add_cancel (t.m.bare x j g) (impulse x + t.bill (t.muted x))]
  apply Deck.Fits.add_left _ ink
  rw [add_comm (impulse x), ← sub_sub]
  exact h.venue.taut.fits_of_margin
    (.sub (.sub (prints (h.venue.bare_smooth hw v lg j)) (prints (h.smooth pi.valid')))
      (Prints.impulse v.Z))
    margin (by stamp_price t.s.weight_pos)

theorem focus [DCTheory] : t.m.Focus where
  macroFit hw v b lg :=
    h.restore hw v b le_rfl (by stamp_price t.s.weight_pos) (.inr le_rfl)
      (h.muted_fit hw v b) lg
  start := by
    have fit : t.m.Fits (t.s.downbeat + tolerance t.s) (t.bill (t.muted 0)) (quiet 0) := by
      rw [t.muted_zero, quiet_zero]
      exact h.anchor.mono (by stamp_price t.s.weight_pos)
    exact (h.restore h.last .zero .zero (by stamp_price t.s.weight_pos)
      (by stamp_price t.s.weight_pos) (.inl rfl) fit (.const _)).mono
        (by rw [reach, Params.digit_zero]; stamp_price t.s.weight_pos)

end Bearing
end Post

variable [ResetKit] [Casting] [Temper] [DCTheory]
variable [ModeTheory] [Test] [BrokerTheory] [MintTheory] [IgnitionTheory]
variable [BookTheory] [ColdTheory] [PodTheory]
variable [GenericTheory] [Fourier] [RoundKit] [TemperLaw]

/-- Tuning the full junction system. -/
theorem tuned {t : Post} (h : t.Open) :
    ∃ R : Drive t.s t.b, R.toPrism = t.m.scene ∧ R.Running t.c t.z t.g ∧
      Recovery.Report t.s R.row ∧ Gear t.k (full R t.c (fun _ => 1)) (100 * t.c.p) :=
  let w : t.Bearing := ⟨h,h.venue,h.audible⟩
  h.venue.execute w.focus h.start h.report

omit [Zoom] in
public theorem tuneTheory : TuneTheory where
  tune pilot ready station chair net prism row start := by
    rename_i _ s S G c z g r k R
    let t : Post := ⟨s, S, G, k, r, c, z, g, R.row.thru⟩
    have p : R = t.m.pilot := by
      cases R
      exact congrArg₂ Drive.mk prism row
    rw [p]
    exact tuned (t := t) ⟨pilot, ready, station, chair, net, p ▸ start⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Tune.tuneTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune
