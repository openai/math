module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Precise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideGarter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Sharp motion

For the glider lenses (`Glide.Garter`), the sharp motions can be
tested within strips here, independently of the wider lens estimates.
We are in stationary water; no rate is lost to variation in the
spectating parameter. See `Hem.bound`. The other (arc-based) part of
the estimate will be the bare geodesic protocol `Wired`.

* The path is through ink. For the strongest measurements we know
  the haze only at one point and must propagate (`Hem.fire`).
* We stay in one strip (`Belt`); we track also the variation of the
  frequency, on a width finer even than the strip's (`Belt.freq_move`).
* `Clip.chase`: from `Dialed.sharp` we get absolute motions with
  normalization fixed through that strip.
* `Chase` estimates: relative motions (divide out the normalization),
  screen stable through prefixes.
* `Clip.precise`: combine with the bare protocol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stave

variable [Zoom]

namespace Lens.Shot

/-- Dropping the bandwidth entirely in motion tests is harmless
for shot quality. -/
theorem lowCap {h : ℝ} {r : Gear} {f : Shot K} (a : Solo h r f) :
    Solo h { r with cap := 0 } f :=
  { a with
    valid := { a.valid with
      cap_nonneg := le_rfl
      cap_le := a.valid.cap_nonneg.trans a.valid.cap_le }
    meets := fun v =>
      { a.meets v with
        deck := fun w => { (a.meets v).deck w with }
        mesh := fun w => { (a.meets v).mesh w with }
        center := fun w => { (a.meets v).center w with } }
    rates := fun w => { a.rates w with } }

end Lens.Shot

namespace Fly.Garter
open scoped KArith RealArith
open DSL Stage Silo T.Glide Lens

/-! ## Numerics

Here `d` absorbs the bare optical error budget; `m` is the precision
we will keep. Use absolute error estimates with surplus precision
`m+d` on quantities that never get too small.
-/

structure Tiny (B : K) (d : ℝ) : Prop where
  pos : 0 < B
  price : Price (-d) B

section
variable {B x : K} {d m : ℝ}

theorem Tiny.low (h : Tiny B d) (hx : 1/B ≤ |x|) : Low d x := by
  have g := h.price.inv h.pos.ne'
  rw [neg_neg] at g
  apply g.of_abs_le
  rwa [abs_of_pos (inv_pos.mpr h.pos), ← one_div]

structure Tight (d m : ℝ) (f : K → K) : Prop where
  ok : 0 ≤ m
  low : Low d (f 0)
  moves : Spark.Moves (m+d) f

variable {f : K → K}

theorem Tight.certain {w} (h : Tight d m f) (hw : w ≤ m) :
    Spark.Certain w f := by
  obtain ⟨p, hp⟩ := exists_exact h.low.ne_zero
  have c := hp.price.le h.low
  refine ⟨p, fun u hu => ?_, fun _ u hu => (h.moves u hu).mono (by rarith [c, hw])⟩
  have l := hp.add ((h.moves u hu).mono (by rarith [c, h.ok]))
  rwa [add_sub_cancel] at l

theorem Tight.exact (h : Tight d m f) :
    ∃ p, ∀ u ∈ delta, ExactPrice p (f u) :=
  let ⟨p, l, _⟩ := h.certain le_rfl
  ⟨p, l⟩

theorem Tight.steady (h : Tight d m f) : Lens.Steady f := by
  intro u hu
  rw [← div_self h.low.ne_zero, ← sub_div]
  exact ((h.moves u hu).div h.low).mono (by rarith [h.ok])

theorem peel {α : K} (a : α ≠ 0) {w} (h : Spark.Certain w (fun u => f u * α)) :
    Spark.Certain w f := by
  obtain ⟨p, hf, hm⟩ := h
  obtain ⟨q, hq⟩ := exists_exact a
  refine ⟨p-q, fun u hu => ?_, fun hw u hu => ?_⟩
  · simpa only [mul_div_cancel_right₀ _ a] using (hf u hu).div hq
  · have g := (hm hw u hu).div hq.low
    rw [← sub_mul, mul_div_cancel_right₀ _ a] at g
    exact g.mono (by rarith)

end

/-! ## Sharp readings -/

/-- Measurements along one path through quiet metric samples, e.g.
one prefix along the ruling. `σ` normalizes the two opening measurements
and is fixed throughout. -/
structure Chase (d m : ℝ) (B σ : K) (f : K → Shot K) (z : Spark.Label) : Prop where
  tiny : Tiny B d
  nn : 0 ≤ d
  plenty : 1000*d ≤ m
  scale : σ ≠ 0
  clock (u) : u ∈ delta → Resolution (f u) (z u) σ B
  sharp (u) : u ∈ delta → ∃ R, High (m+d) R ∧ Tracks (f u) (z u) (f 0) (z 0) σ R

open ZoomCalc.Cart (size size_nonneg price_size high_size)
section
variable [GenericTheory] {d m : ℝ} {B σ : K}

namespace Chase

variable {f : K → Shot K} {z : Spark.Label}
variable (r : Chase d m B σ f z)

/-- Convert any of the size measurements to a sharp motion. -/
private theorem motion {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (r : Chase d m B σ f z) (g : Shot K → Coord K → A)
    (h : ∀ {u R}, Tracks (f u) (z u) (f 0) (z 0) σ R →
      size (g (f u) (z u) - g (f 0) (z 0)) ≤ R) :
    Spark.Moves (m+d) (fun u => g (f u) (z u)) := by
  intro u hu
  obtain ⟨_, hR, ht⟩ := r.sharp u hu
  apply high_size.mp
  apply hR.of_abs_le
  rw [abs_of_nonneg (size_nonneg _)]
  exact (h ht).trans (le_abs_self _)

include r

omit [GenericTheory] in
theorem good : 0 ≤ m := by rarith [r.nn, r.plenty]

theorem calibration_moves : Spark.Moves (m+d) (fun u => calibration (f u) (z u)) :=
  r.motion calibration (fun t => t.calibration)

theorem imprint_moves : Spark.Moves (m+d) (fun u => imprint (f u) (z u)) :=
  r.motion imprint (fun t => t.imprint)

theorem pointers_moves : Spark.Moves (m+d) (fun u => pointers (f u) (z u)) :=
  r.motion pointers (fun t => t.pointers)

theorem gram_moves : Spark.Moves (m+d) (fun u => gram (f u) (z u)) :=
  r.motion gram (fun t => t.gram)

theorem openings_moves : Spark.Moves (m+d) (fun u => openings (f u) (z u) σ) :=
  r.motion (fun f z => openings f z σ) (fun t => t.openings)

omit [GenericTheory] in
private theorem lock {g : K → K} (h : Between B |g 0|) (moves : Spark.Moves (m+d) g) :
    Tight d m g := ⟨r.good, r.tiny.low h.1, moves⟩

omit [GenericTheory] in
private theorem tie {g : K → K} (h : Between B (g 0)) (moves : Spark.Moves (m+d) g) :
    Tight d m g := ⟨r.good, r.tiny.low (h.1.trans (le_abs_self _)), moves⟩

theorem rate : Tight d m (fun u => (f u).rate (z u)) :=
  r.tie (r.clock 0 zero_mem_delta).rate fun u hu =>
    (r.calibration_moves u hu).snd.snd.fst

theorem charge : Tight d m (fun u => (f u).charge (z u)) :=
  r.tie (r.clock 0 zero_mem_delta).charge fun u hu =>
    (r.calibration_moves u hu).snd.snd.snd

theorem opt : Tight d m (fun u => (f u).opt 0 (z u) 0) :=
  r.lock (r.clock 0 zero_mem_delta).opt fun u hu =>
    (r.imprint_moves u hu).fst

theorem ratio : Tight d m (fun u => (f u).ratio (z u)) :=
  r.tie (r.clock 0 zero_mem_delta).ratio fun u hu =>
    (r.imprint_moves u hu).snd.fst

theorem core : Tight d m (fun u => ((f u).core (z u)).det) :=
  r.lock (r.clock 0 zero_mem_delta).core fun u hu =>
    (r.imprint_moves u hu).snd.snd

theorem time : Tight d m (fun u => (f u).time (z u)) :=
  r.lock (r.clock 0 zero_mem_delta).time fun u hu =>
    (r.pointers_moves u hu).snd.snd.apply 0

theorem separation : Tight d m (fun u => (f u).separation (z u) * σ ^ 2) :=
  r.tie (r.clock 0 zero_mem_delta).separation fun u hu =>
    (r.openings_moves u hu).fst

theorem norm : Tight d m (fun u => (f u).norm (z u) / σ ^ 2) :=
  r.tie (r.clock 0 zero_mem_delta).norm fun u hu =>
    (r.openings_moves u hu).snd

theorem price_gram (u : K) (hu : u ∈ delta) :
    Price (-d) (gram (f u) (z u)) :=
  price_size.mp (r.tiny.price.of_le (size_nonneg _) (r.clock u hu).gram)

/-- Strong prefix stability helps avoid analyzing the polarization
angle directly. -/
theorem stable {v : K → K} (hv : ∀ u ∈ delta, Price 0 (v u)) (dv : Spark.Moves m v) :
    Shot.Stable (2*d) f z v := by
  have le : -(2*d) ≤ -d := by rarith [r.nn]
  have ample : 100*(2*d) ≤ m := by rarith [r.plenty, r.nn]
  have le' : 100*(2*d) ≤ m+d := by rarith [ample, r.nn]
  refine {
    weight := fun u hu => (hv u hu).mono (by rarith [r.nn])
    screen := fun u hu => (r.price_gram u hu).fst.mono le
    rate := fun u hu => (r.price_gram u hu).snd.mono le
    diff_weight := fun u hu => (dv u hu).price.mono ample
    diff_screen := fun u hu => (r.gram_moves u hu).fst.price.mono le'
    diff_rate := fun u hu => (r.gram_moves u hu).snd.price.mono le'
    inv := ?_
  }
  intro u hu
  have low : Low d ((f u).screen 0 (z u)).det :=
    r.tiny.low ((r.clock u hu).screen.1.trans (le_abs_self _))
  exact ((r.price_gram u hu).fst.matrix_invZ low).mono
    (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith)

end Chase

/-- For the finely pinned motion we also freeze more readings:
openings, orientations, and so on. -/
theorem Chase.firm [Request] [Design] {f : K → Half K} {z : Spark.Label}
    (r : Chase d m B σ (fun u => (f u).shot) z)
    {t : Toll} (wide : t.wide ≤ m) (cap : 3*t.cap ≤ m) :
    Firm t f z := by
  have ne := pow_ne_zero 2 r.scale
  have w : t.wide ≤ m+d := by rarith [wide, r.nn]
  refine {
    norm := peel (inv_ne_zero ne) ?_
    time := r.time.certain wide
    rate := r.rate.certain wide
    tilt := fun u hu => (r.calibration_moves u hu).snd.fst.mono w
    gain := fun u hu => (r.calibration_moves u hu).fst.mono w
    sep := peel ne (r.separation.certain wide)
    pointers := fun u hu => (r.pointers_moves u hu).mono (by rarith [cap, r.nn])
  }
  simpa only [div_eq_mul_inv] using r.norm.certain r.good

end

/-! ## Painted shots

The optical readings don't know about paints.
-/

section

theorem dye {f : Half K} {x : Coord K} {σ B : K} (h : Resolution f.bare.shot x σ B) :
    Resolution f.shot x σ B :=
  { h with }

theorem enamel {f g : Half K} {x y : Coord K} {σ R : K}
    (h : Tracks f.bare.shot x g.bare.shot y σ R) :
    Tracks f.shot x g.shot y σ R :=
  { h with }

theorem swatch {r : Gear} {f : K → Half K} {z}
    (p : Geod.Protocol r (fun u => (f u).bare.shot) z) :
    Geod.Protocol r (fun u => (f u).shot) z :=
  { p with }

end

def shots (f : K → Half K) : K → Shot K := fun u => (f u).shot

section

variable [Request] [Design] [Forecast] [Block] [Spindle]

/-- The inputs to the sharp rate estimates, once in a strip. -/
structure Clip (d m : ℝ) (a : Take) (c : K) (v : K → K) (z : Spark.Label) : Prop where
  tiny : Tiny (allowance a.b.hall) d
  nn : 0 ≤ d
  plenty : 1000*d ≤ m
  scale : slack a.b c ≠ 0
  engaged (u) : u ∈ delta → Engaged a (z u) c
  still (u) : u ∈ delta → Still a.b.hall (a.b.nom (v u)) (z u).1
  move : Spark.Moves (m + 2*d) z
  freq : Spark.Moves (m + 2*d) (fun u => frequency a (z u))

variable {d m : ℝ} {a : Take} {c : K} {v : K → K} {z : Spark.Label}

theorem shorter {x} {j : K} (h : Engaged a x c) (hj : j ∈ Set.Icc 0 1) :
    Engaged a (x.1, x.2*j) c := by
  refine ⟨h.post, ?_⟩
  dsimp only
  rw [← mul_assoc, abs_mul, abs_of_nonneg hj.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hj.2).trans h.lap

namespace Clip

theorem shorten (h : Clip d m a c v z) {j : K} (hj : j ∈ Set.Icc 0 1) :
    Clip d m a c v (fun u => ((z u).1, (z u).2 * j)) := by
  refine { h with engaged := fun u hu => shorter (h.engaged u hu) hj, move := ?_ }
  intro u hu
  refine (h.move u hu).fst.pair ?_
  rw [← sub_mul]
  have d := (h.move u hu).snd.mul_price (Price.one.of_le hj.1 hj.2)
  rwa [add_zero] at d

variable {f : K → Half K} {e : Bool}
variable [GenericTheory] [T.Ridge] [Loop] [Cap] [FlightTheory]

theorem chase (h : Clip d m a c v z) (dia : Dialed a)
    (bare : ∀ u, (f u).bare = spindleBare a e (v u)) :
    Chase d m (allowance a.b.hall) (slack a.b c) (shots f) z := by
  refine ⟨h.tiny, h.nn, h.plenty, h.scale, fun u hu => dye ?_, fun u hu => ?_⟩
  · rw [bare]
    exact dia.clock e _ (h.engaged u hu)
  · have hs := dia.sharp e (h.engaged u hu) (h.engaged _ zero_mem_delta)
      (h.still u hu) (h.still _ zero_mem_delta)
    rw [← bare, ← bare] at hs
    refine ⟨_, ?_, enamel hs⟩
    exact (h.tiny.price.mul_high
      ((high_size.mpr (h.move u hu)).add (h.freq u hu).abs)).mono (by rarith)

/-- The actuator is precise provided the geodesic arc hypotheses
check out on the bare shots. -/
theorem precise (h : Clip d m a c v z) (cut : Cut a) (dia : Dialed a)
    (clock : ∀ u ∈ delta, Price 0 (z u).2)
    (bare : ∀ u, (f u).bare = spindleBare a e (v u))
    (ink : ∀ u ∈ delta, 9/10 ≤ (f u).ink (z u))
    {r : Gear} (cap : r.cap ≤ m)
    (protocol : Geod.Protocol r (fun u => (spindleBare a e (v u)).shot) z) :
    Shot.Precise r (shots f) z := by
  have chase := h.chase dia bare
  have p : Geod.Protocol r (shots f) z := swatch (by simpa only [bare] using protocol)
  refine {
    tau := ?_, port := ?_
    ink := fun hu => ink _ hu
    route := ⟨_, _, p.route, 2*d, by rarith [h.nn], fun j hj => ?_⟩
    tile := p.tile
    u := p.u
    q := ?_, p := ?_
    opt := chase.opt.exact
    core := chase.core.exact
    charge := chase.charge.exact
    rate := chase.rate.exact
    ratio := .inr ⟨chase.ratio.steady, fun u hu =>
      (chase.ratio.moves u hu).mono (by rarith [cap, h.nn])⟩
  }
  · intro u _
    change (f u).bare.tau = (f 0).bare.tau
    rw [bare, bare, cut.tau, cut.tau]
  · intro u _
    change (f u).bare.port = (f 0).bare.port
    rw [bare, bare, cut.port, cut.port]
  · refine ⟨⟨p.hit j hj, p.g j hj⟩, ((h.shorten hj).chase dia bare).stable clock ?_⟩
    exact fun u hu => (h.move u hu).snd.mono (by rarith [h.nn])
  · change Arc (fun u => (f u).bare.q (z u).1)
    simp only [bare, cut.q]
    exact Arc.const _
  · change Arc (fun u => (f u).bare.p (z u).1)
    simp only [bare, cut.p]
    exact Arc.const _

end Clip

end

/-! ## Tracking the strip

We only probe frequencies through a strip of relative width
`dial.Δ^6`. A slim path stays even within the narrower frequency
width. We will price the center of the strip and the actual
depth equally.
-/

open Strip
section
variable [Request] [Design] [Forecast]

/-- Unit for costs on the width of strips. -/
def D (a : Take) := a.b.slip.dialPrices.Δ

variable {p X : ℝ} {a : Take} {v : K → K} {z : Spark.Label}

structure Ribbon (a : Take) (X p : ℝ) (v : K → K) (z : Spark.Label) : Prop
    extends Slim a p v z where
  base : ExactPrice X (height a (z 0))
  nn : 0 ≤ D a
  thin : 40 * D a ≤ p

namespace Ribbon
variable (r : Ribbon a X p v z)
include r

theorem shift : Spark.Moves (X+p) (fun u => height a (z u)) := by
  intro u hu
  have h := (r.ratio.2 u hu).mul_price r.base.price
  rw [← sub_div, div_mul_cancel₀ _ r.pos.ne', add_comm] at h
  exact h

theorem exact (u) (hu : u ∈ delta) : ExactPrice X (height a (z u)) := by
  have h := r.base.add ((r.shift u hu).mono (by rarith [r.thin, r.nn]))
  rwa [add_sub_cancel] at h

theorem height_pos (u) (hu : u ∈ delta) : 0 < height a (z u) := by
  have lt := ((r.shift u hu).mono (by rarith [r.nn, r.thin])).abs_lt r.base.low
  rw [abs_of_pos r.pos] at lt
  karith [(abs_lt.mp lt).1]

theorem arc : Arc (fun u => height a (z u)) :=
  (r.ratio.1.mul (.const (height a (z 0)))).congr fun _ _ => div_mul_cancel₀ _ r.pos.ne'

theorem still (u) (hu : u ∈ delta) : Still a.b.hall (a.b.nom (v u)) (z u).1 := by
  refine ⟨_, ?_, r.quiet u hu⟩
  change |height a (z u)| < _
  rw [abs_of_pos (r.height_pos u hu)]
  karith [r.height_pos u hu]

end Ribbon

variable [Block] [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory]

/-- Basic timing and station bounds. -/
structure Budgets (a : Take) (t : Toll) : Prop where
  cut : Cut a
  dialed : Dialed a
  nn : 0 ≤ D a
  scale : ExactPrice (D a) a.b.slip.dial.Δ
  lap : range a.b.hall (model a.color) ≤ 2
  tiny : Tiny (allowance a.b.hall) (D a / 1000)
  cap : 100 * D a ≤ t.cap
  wide : t.wide ≤ t.cap

variable {t : Toll} {x c : K}

namespace Budgets
variable (s : Budgets a t)
include s

theorem ribbon (thin : 40 * D a ≤ p) (g : Slim a p v z) :
    ∃ X, Ribbon a X p v z :=
  let ⟨X, h⟩ := exists_exact g.pos.ne'
  ⟨X, g, h, s.nn, thin⟩

theorem good : (tape a.b a.crop).Good := s.cut.shelves.good _

theorem width : Low (6 * D a) (tape a.b a.crop).width := by
  change Low _ ((wheel a.b).tape _).width
  rw [s.cut.shelves.width]
  simpa only [Nat.cast_ofNat] using (s.scale.pow 6).low

theorem fine (pos : 0 < x) (low : Low X x) {y}
    (move : High (X + 6 * D a) (y-x)) : (tape a.b a.crop).Fine x y := by
  rw [add_comm] at move
  apply s.good.fine move
  refine s.width.mul (low.of_abs_le ?_)
  rw [abs_of_pos pos]
  exact (le_max_left ..).trans (le_abs_self _)

theorem low (pos : 0 < x) (low : Low X x) (g : spindleGuard a 45 x c) : Low X c := by
  intro h
  have k : spindleGuard a 49 x c := Tape.Guard.mono g s.good (by karith)
  have le := ((Tape.Guard.here k).size s.good.toGood).1
  have bad := ((Price.ofNat 2).mul_high h)
  rw [zero_add] at bad
  have lt := bad.abs_lt low
  rw [abs_of_pos pos] at lt
  exact lt.not_ge (le.trans (le_abs_self _))

theorem clock {w} (e : Engaged a w c) : |w.2| ≤ 4 := by
  have g := (s.cut.range (height a w)).1
  have h : |spindleGain a (height a w) * w.2| ≤ 2 := e.lap.trans s.lap
  rw [abs_mul, abs_of_pos (by karith [g])] at h
  karith [h, g*abs_nonneg w.2]

theorem speed (x) : Price 0 (spindleGain a x) :=
  (show Price 0 (2 : K) from Price.ofNat 2).of_le
    (by karith [(s.cut.range x).1]) (by karith [(s.cut.range x).2])

end Budgets

/-- A slim path through one strip. This central hypothesis will
also be used in the geodesic arc test. -/
structure Belt (a : Take) (t : Toll) (X p : ℝ) (v : K → K) (z : Spark.Label)
    (c : K) : Prop extends Ribbon a X p v z, Budgets a t where
  engaged (u) : u ∈ delta → Engaged a (z u) c

namespace Belt

variable (r : Belt a t X p v z c)
include r

theorem guard : spindleGuard a 45 (height a (z 0)) c :=
  (r.engaged 0 zero_mem_delta).post

theorem center : Low X c :=
  r.low r.pos r.base.low r.guard

theorem speedHol :
    Hol (spindleGain a) (disc (X + 16 * D a) (height a (z 0))) :=
  r.cut.speed r.guard r.center

theorem disc_speed (u) (hu : u ∈ delta) :
    height a (z u) ∈ disc (X + 16 * D a) (height a (z 0)) :=
  (r.shift u hu).mono (by rarith [r.nn, r.thin])

theorem freq_move [ArcTheory] : Spark.Moves (p - 16 * D a) (fun u => frequency a (z u)) := by
  intro u hu
  exact (r.speedHol.high_sub_disc (fun x _ => r.speed x)
    (r.disc_speed u hu) mem_disc_self (r.shift u hu)).mono (by rarith)

theorem weight (u) (hu : u ∈ delta) : Price 0 (z u).2 :=
  (Price.ofNat 4).of_abs_le ((r.clock (r.engaged u hu)).trans (le_abs_self _))

theorem clip [ArcTheory] :
    Clip (D a / 1000) (p - 17 * D a) a c v z where
  tiny := r.tiny
  nn := by rarith [r.nn]
  plenty := by rarith [r.nn, r.thin]
  scale := mul_ne_zero r.center.ne_zero (pow_ne_zero _ r.scale.ne_zero)
  engaged := r.engaged
  still := r.still
  move u hu := (r.labels.2 u hu).mono (by rarith [r.nn])
  freq u hu := (r.freq_move u hu).mono (by rarith [r.nn])

end Belt

end

/-! ## The aperture paints -/

private theorem bright {x y : K} (h : Bright x) (s : High 0 (y - x)) : Bright y := by
  obtain ⟨b, hb, l⟩ := h
  have pos : 0 < b/2 := by rarith [hb]
  have abs := s.abs_lt (ExactPrice.real pos.ne').low
  have hp := K.real_strictMono pos
  rw [map_zero] at hp
  rw [abs_of_pos hp, map_div₀, map_ofNat] at abs
  exact ⟨b/2, pos, by rw [map_div₀, map_ofNat]; karith [l, (abs_lt.mp abs).1]⟩

private theorem diff {E : Type} [AddCommGroup E] [Prices E] [PriceGroup E]
    {p} {f : K → E} (h : Spark.Moves p f) {u s} (hu : u ∈ delta) (hs : s ∈ delta) :
    High p (f u - f s) := by
  simpa only [sub_sub_sub_cancel_right] using (h u hu).sub (h s hs)

variable [Request] [Design] [Forecast] [Block] [Spindle]
  [T.Ridge] [Loop] [Cap] [FlightTheory]

/-- The other input for precision: protocol on the bare shots. -/
def Wired (a : Take) (t : Toll) : Prop :=
  ∀ {X p v z c}, Belt a t X p v z c → ∀ e,
    Geod.Protocol (spindleGear a t) (fun u => (spindleBare a e (v u)).shot) z

variable [Cinema] [PiecerAll] [Show]

/-- All inputs (for sharp estimates and markers). -/
structure Hem (a : Take) (t : Toll) (P : Paint) (h : ℝ) : Prop
    extends Budgets a t, Illuminated a P where
  wired : Wired a t
  solo (e v) : Shot.Solo h (a.gear t) (a.half e v).shot
  marker (e v w) : Bright ((a.half e v).haze a.short w) → (a.half e v).ink w = 1

namespace Hem
variable {a : Take} {t : Toll} {P : Paint} {h X p : ℝ}
variable (s : Hem a t P h)
variable {e : Bool} {v : K → K} {z : Spark.Label}

include s

theorem fine_zero (e v) (l d : Launch K) :
    difZ (a.half e v).shot.fine l d = 0 := by
  change difZ (a.half e v).bare.fine l d = 0
  rw [s.bare, s.cut.fine]
  exact (HasDifZ.const (0 : K)).difZ

theorem mesh (e v) (l : Launch K) :
    (a.half e v).shot.mesh l = (spindleKnobs a).stitch := by
  ext i j
  let m := (spindleKnobs a).stitch
  change difZ (a.half e v).bare.knit l (Pi.single j 1) i = _
  have k : (a.half e v).bare.knit = fun x => m.mulVecLin x := by
    rw [s.bare]
    exact funext (s.cut.knit e v)
  rw [k, (HasDifZ.id.linear m.mulVecLin).difZ]
  simp [m]

theorem framed {u : K} {w : Coord K}
    (l : 9/10 ≤ (a.half e u).ink w) : Framed a e w :=
  s.ink e u (by karith [l])

theorem belt (r : Ribbon a X p v z)
    (ink : ∀ u ∈ delta, 9/10 ≤ (a.half e (v u)).ink (z u)) :
    ∃ c, Belt a t X p v z c := by
  obtain ⟨c, _, g⟩ := (s.framed (ink 0 zero_mem_delta)).2
  refine ⟨c, { r, s with engaged := fun u hu => ?_ }⟩
  obtain ⟨_, eng, _⟩ := (s.framed (ink u hu)).2
  exact ⟨Tape.Guard.shift g s.good (by karith) (by karith)
    (s.toBudgets.fine r.pos r.base.low ((r.shift u hu).mono (by rarith [s.nn, r.thin]))),
    eng.lap⟩

theorem from_marker (e v w) (g : Bright ((a.half e v).haze a.short w)) :
    9/10 ≤ (a.half e v).ink w := by
  rw [s.marker e v w g]
  karith

variable [ArcTheory]

/-- Under the stronger pinning, haze survives, and in fact
all the paints along the path are arcs. -/
theorem fire (r : Ribbon a X (5 * t.cap) v z)
    (seed : ∃ u ∈ delta, Bright ((a.half e (v u)).haze a.short (z u))) :
    (∀ u ∈ delta, Bright ((a.half e (v u)).haze a.short (z u))) ∧
    ∀ i, Arc (fun u => P i (pair a (z u))) := by
  obtain ⟨b, hb, start⟩ := seed
  obtain ⟨c, eng, _⟩ := (s.framed (s.from_marker _ _ _ start)).2
  have low := s.low (r.height_pos b hb) (r.exact b hb).low eng.post
  have sturdy := s.oiled.sturdy eng.post low (z b).2 (s.clock eng)
  have arcs (i) : Arc (fun u => P i (pair a (z u))) := by
    apply (sturdy i).arc (r.arc.pair r.labels.1.snd)
    intro u hu
    have cost : 64 * D a ≤ 5 * t.cap := by rarith [s.cap, s.nn]
    exact ⟨(diff r.shift hu hb).mono (add_le_add le_rfl cost),
      (diff r.labels.2 hu hb).snd.mono cost⟩
  refine ⟨fun u hu => bright start ?_, arcs⟩
  rw [(s.dyed e (v u)).haze, (s.dyed e (v b)).haze]
  exact (arcs (.haze _)).high_sub (fun k _ =>
    Price.one.of_le (s.oiled.range _ _).1 (s.oiled.range _ _).2) hu hb

variable [GenericTheory] [PreciseTheory]

theorem pin (g : Pinned a t e v z) :
    let f := a.half e ∘ v
    Hazy (a.gear t) f a.short z ∧ Firm t f z := by
  intro f
  obtain ⟨X, r⟩ := s.ribbon (by rarith [s.cap, s.nn]) g.toSlim
  obtain ⟨fires, arcs⟩ := s.fire r g.seed
  have ink u hu := s.from_marker _ _ _ (fires u hu)
  obtain ⟨c, b⟩ := s.belt r ink
  have bare (u) : (f u).bare = spindleBare a e (v u) := s.bare e _
  have cap : (a.gear t).cap ≤ 5*t.cap - 17 * D a := by
    change t.cap ≤ _
    rarith [s.cap, s.nn]
  have precise := b.clip.precise s.cut s.dialed b.weight bare ink cap
    (by rw [s.gear]; exact s.wired b e)
  have along := precise.along (fun u _ => s.solo e _)
  refine ⟨?_, (b.clip.chase s.dialed bare).firm
    (by rarith [s.cap, s.nn, s.wide]) (by rarith [s.cap, s.nn])⟩
  have d u : Dyed a P (f u) := s.dyed _ _
  refine {
    toAlong := along
    fires := fires
    haze := (arcs (.haze _)).congr fun u _ => (congrFun ((d u).haze _) _).symm
    mark := (arcs (.mark _)).congr fun u _ => (congrFun ((d u).mark _) _).symm
    shine := (arcs .shine).congr fun u _ => ((d u).shine _).symm
    light := (arcs .light).congr fun u _ => (congrFun (d u).light _).symm
    plus := (arcs .plus).congr fun u _ => (congrFun (d u).plus _).symm
    minus := (arcs .minus).congr fun u _ => (congrFun (d u).minus _).symm
    canvas := (arcs .canvas).congr fun u _ => (congrFun (d u).canvas _).symm
    hinge := (arcs .hinge).congr fun u _ => (congrFun (d u).hinge _).symm
    mesh := fun _ => (.const _ : Arc (fun _ => (spindleKnobs a).stitch)).congr
      fun _ _ => (s.mesh _ _ _).symm
    fine := fun _ _ => (Arc.const (0 : K)).congr fun _ _ => (s.fine_zero _ _ _ _).symm
    meshDet := ?_
  }
  intro light u _
  have nz := (((s.solo e (v 0)).meets 0).mesh light).det_low.ne_zero
  have eq : (f u).shot.mesh (z u).1 = (f 0).shot.mesh (z 0).1 :=
    (s.mesh _ _ _).trans (s.mesh _ _ _).symm
  dsimp only
  rw [eq, div_self (by exact nz), sub_self]
  exact High.zero

/-- Once the marker toggles, shot quality, and bare geodesic arc
criterion are in place, this gives the Garter contract. -/
theorem bound : Bound a t := by
  refine ⟨fun g => s.pin g, ?_⟩
  intro e v z slim f ink
  obtain ⟨X, r⟩ := s.ribbon le_rfl slim
  obtain ⟨c, b⟩ := s.belt r (e := e) ink
  have bare (u) : (f u).bare = spindleBare a e (v u) := s.bare e _
  have precise : Shot.Precise {a.gear t with cap := 0} (shots f) z := by
    refine b.clip.precise s.cut s.dialed b.weight bare ink ?_ ?_
    · change 0 ≤ 40 * D a - 17 * D a
      rarith [s.nn]
    · rw [s.gear]
      exact { s.wired b e with }
  exact precise.along (fun u _ => Shot.lowCap (s.solo e _))

end Hem
end Fly.Garter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
