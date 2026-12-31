module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRHarborLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Rig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Transplanting the normalizer

The formulas for passing from donor canonical coordinates back to the
compact chamber. Also input on late stages.

* `Wind`: transport angles by a scalar frequency primitive (integral and
  inclination derivative).
* `Helm` ingredients and `Helm.lens`: given a generator to translate
  from the old physical coordinates to the old toric, one can make a
  canonical map in the new chamber. Use the flown toric point at
  a variable time and match the cast of a mixed point to this,
  implicit in the physical position.
* `Kit`: common data for the calculation (in particular for actual and
  stationary solutions).
* The late ingredients: `Future.stowed`, `Future.Stowed.kit`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open Set Filter MeasureTheory

namespace Wind

section
variable [Zoom] [RenderIntegrationTheory]
  {A R : Type} [Prices A] [AddCommGroup A] [PriceGroup A] [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R]
  {a : A} {f : A × K → K} {g : Hy (R × ℝ → ℝ)}

/-- Average over a unit interval. -/
def avg (f : A × K → K) (x : A) := ∫ᶻ t, f (x, t) ∂unitZ

def avgR {X : Type} (g : X × ℝ → ℝ) (x : X) := ∫ t in Icc (0:ℝ) 1, g (x, t)

theorem draw_avg (h : ∀ᶠ x in nhdsZ a, ∀ t ∈ Icc 0 1, DrawsAt f g (x, t)) :
    DrawsAt (avg f) (avgR g) a := by
  apply drawsAt_iff.mpr
  filter_upwards [h] with x hx y ry
  have ht (t : Hy ℝ) (e : Ev (t ∈ Icc 0 1)) : AllJetAt ZoomCalc.wide 1 g (y, t) :=
    let r := ((Moderate.const 1).of_bound (.of_le e.left e.right)).reads
    (hx (K.of t) ⟨Reads.zero.le r e.left, r.le .one e.right⟩).jet (ry.pair r)
  constructor
  · have eq : MeasureRails (boxZ (0:K) 1) (volume.restrict (Icc (0:ℝ) 1)) 1 := by
      simpa only [uIcc_of_le zero_le_one, Render.orientation_of_le zero_le_one] using
        (measureRails_boxZ_k Reads.zero Reads.one)
    apply eq.modelsMeasure
    · intro t e t' r
      rw [boxZ_set_k, uIcc_of_le zero_le_one] at e
      exact (hx t e).reads (ry.pair r)
    · suffices Ev (∀ t ∈ Icc 0 1, ContinuousAt g (y, t)) from this.mono fun h =>
        ContinuousOn.integrableOn_Icc (fun t e =>
          ((h t e).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
      exact ev_forall.mpr fun t => ev_imp.mpr fun e => ((ht t e) 0).1.mono
        fun h => h.continuousAt
  · simpa using! AllJetAt.setIntegral_compact (μ := volume)
      (f := fun z t => g (z, t)) (.of_forall (fun [_] => isCompact_Icc)) ht

end

def sample {R : Type} [Field R] (q : (R × R × R) × R) :=
  (q.1.1 + (q.1.2.1 - q.1.1) * q.2, q.1.2.2)

def spanR (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :=
  (q.2.1 - q.1) * avgR (g ∘ sample) q

variable [Zoom]

/-- Frequency integral from the first time to the second. -/
def span (f : K × K → K) (q : K × K × K) :=
  (q.2.1 - q.1) * avg (f ∘ sample) q

variable {f : K × K → K} {q : K × K × K}

theorem draw [RenderIntegrationTheory] {g : Hy (ℝ × ℝ → ℝ)}
    (h : ∀ᶠ c in nhdsZ q.2.2, ∀ t, DrawsAt f g (t, c)) :
    DrawsAt (span f) (spanR g) q := by
  obtain ⟨r, hr⟩ := mem_nhdsZ.mp h
  refine (DrawsAt.id.snd.fst.sub DrawsAt.id.fst).mul
    (draw_avg (f := f ∘ sample) (g := g ∘ sample) ?_)
  refine mem_nhdsZ.mpr ⟨r, fun x hx t _ => ?_⟩
  have i := DrawsAt.id (a := (x, t))
  have s : DrawsAt sample sample (x, t) :=
    (i.fst.fst.add ((i.fst.snd.fst.sub i.fst.fst).mul i.snd)).pair i.fst.snd.snd
  have k := DrawsAt.comp (f:=sample) (a:=(x, t)) (hr (mem_disc.mp hx).snd.snd _) s
  exact k

def turn (f : K × K → K) : K × K → K := fun q => -difZ f q (0, 1)

theorem span_zero (f : K × K → K) (t c : K) : span f (t, t, c) = 0 :=
  (congrArg (· * _) (sub_self _)).trans (zero_mul _)

def Track (f : K × K → K) (c : K) : Prop := Lifts (fun x => f (x, c))

theorem sample_lifts (h : Track f q.2.2) :
    Lifts (fun x => f (sample (q, x))) :=
  LiftsOn.comp (p := fun x => f (x, q.2.2)) h ((LiftsOn.const q.1).add ((LiftsOn.const (q.2.1 - q.1)).mul .id))
    (mapsTo_univ ..)

theorem span_congr {g : K × K → K}
    (h : ∀ t, f (t, q.2.2) = g (t, q.2.2)) :
    span f q = span g q := by
  have e : (fun x => f (sample (q, x))) = (fun x => g (sample (q, x))) :=
    funext fun _ => h _
  exact congrArg (_ * ·) (congrArg (integralZ unitZ) e)

theorem span_shift {c d} (h : ∀ t, f (t+d, c) = f (t, c)) (a b : K) :
    span f (a+d, b+d, c) = span f (a, b, c) := by
  unfold span avg Function.comp sample
  dsimp only
  rw [add_sub_add_right_eq_sub]
  have e : (fun x => f (a+d+(b-a)*x, c)) = (fun x => f (a+(b-a)*x, c)) :=
    funext fun x => by rw [add_right_comm, h]
  rw [e]

structure Route (r : ℝ) (f : K × K → K) (c : K) : Prop where
  lift : LiftsOn f (univ ×ˢ disc r c)
  hol (t : K) : Hol f (disc r (t, c))

variable {r : ℝ} {c : K}

theorem Route.track (h : Route r f c) {x} (hx : x ∈ disc r c) : Track f x :=
  h.lift.comp (LiftsOn.id.pair (.const x)) (fun _ _ => ⟨trivial, hx⟩)

variable [IntegrationTheory]

theorem arc_span {q : K → K × K × K} (hq : Arc q)
    (hl : ∀ t ∈ delta, Track f (q t).2.2)
    (ha : ∀ x ∈ Icc 0 1, Arc (fun t => f (sample (q t, x)))) :
    Arc (fun t => span f (q t)) :=
  (hq.snd.fst.sub hq.fst).mul (arc_integralZ_finite
    (by rwa [unitZ_set_k])
    (fun t ht => (sample_lifts (q := q t) (hl t ht)).restrict _))

theorem span_eq (h : Track f c) (a b : K) :
    span f (a, b, c) = ∫ᶻ t in a..b, f (t, c) := by
  rw [boxZ_eq_unitZ (LiftsOn.restrict h _), Cart.content_k]
  rfl

namespace Route

variable {a b : K}

theorem spanHol (h : Route r f c) : Hol (span f) (disc r (a, b, c)) := by
  intro q hq m
  refine arc_span hq (fun t ht => h.track (mem_disc.mp (m ht)).snd.snd) ?_
  intro x hx
  refine h.hol (a+(b-a)*x) ((hq.fst.add ((hq.snd.fst.sub hq.fst).mul (.const x))).pair
    hq.snd.snd) ?_
  intro t ht
  have d := mem_disc.mp (m ht)
  have v := (d.snd.fst.sub d.fst).mul_price (Price.one.of_le hx.1 hx.2)
  simp only [add_zero, Prod.fst_sub, Prod.snd_sub] at v
  change High r ((q t).1 + ((q t).2.1 - _) * x - (a+(b-a)*x), (q t).2.2 - c)
  rw [add_sub_add_comm, ← sub_mul, sub_sub_sub_comm]
  exact (d.fst.add v).pair d.snd.snd

variable [ArcTheory]

/-- Gradient of the primitive. -/
theorem dif_span (h : Route r f c) (k : Route r (turn f) c)
    (da db dc : K) :
    difZ (span f) (a, b, c) (da, db, dc) =
      da * -f (a, c) + db * f (b, c) + dc * -span (turn f) (a, b, c) := by
  have u : Lifts (fun t => f (t, c)) := h.track mem_disc_self
  have i : HolAt (span f) (a, b, c) := ⟨_, h.spanHol⟩
  have F (s t : K) :
      HasDifZ (fun y => ∫ᶻ x in s..y, f (x, c)) t 1 (f (t, c)) :=
    hasDifZ_primitive u (subset_univ _) ⟨0, subset_univ _⟩
  have A : difZ (span f) (a, b, c) (1, 0, 0) = -f (a, c) :=
    let v : HasDifZ (fun x => (x, b, c)) a 1 (1, 0, 0) :=
      HasDifZ.id.pair (.const _)
    (HolAt.hasDifZ_comp (f := fun x => (x, b, c)) i v).uniq
      ((F b a).neg.congr (.of_forall fun x =>
        ((span_eq u x b).trans (boxZ_symm_k (u.restrict _))).symm))
  have B : difZ (span f) (a, b, c) (0, 1, 0) = f (b, c) :=
    let v : HasDifZ (fun x => (a, x, c)) b 1 (0, 1, 0) :=
      (HasDifZ.const _).pair (.pair .id (.const _))
    (HolAt.hasDifZ_comp (f := fun x => (a, x, c)) i v).uniq
      ((F a b).congr (.of_forall fun x => (span_eq u a x).symm))
  have C : difZ (span f) (a, b, c) (0, 0, 1) = -span (turn f) (a, b, c) := by
    have v : HasDifZ (fun x => (a, b, x)) c 1 (0, 0, 1) :=
      (HasDifZ.const _).pair (.pair (.const _) .id)
    apply (HolAt.hasDifZ_comp (f := fun x => (a, b, x)) i v).uniq
    refine HasDifZ.congr (f := fun x => ∫ᶻ t in a..b, f (t, x)) ?_
      (mem_nhdsZ.mpr ⟨r, fun x hx => (span_eq (h.track hx) a b).symm⟩)
    rw [span_eq (k.track mem_disc_self), ← integralZ_neg]
    refine hasDifZ_integralZ (g := fun x t => -turn f (t, x)) (s:=disc r c) ⟨_, subset_rfl⟩ ?_ ?_ ?_
    · exact h.lift.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ g => ⟨trivial, g.1⟩)
    · exact (k.lift.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ g => ⟨trivial, g.1⟩)).neg
    · intro x hx t _
      rw [turn, neg_neg]
      have atx : HolAt f (t, x) := (h.hol t).at_disc
        ((mem_disc.mp mem_disc_self).pair hx)
      exact HolAt.hasDifZ_comp (f:=fun y => (t, y)) atx ((HasDifZ.const _).pair .id)
  rw [show (da, db, dc) = da • ((1, 0, 0):K × K × K) + db • ((0, 1, 0):K × K × K) +
      dc • ((0, 0, 1):K × K × K) by ext <;> simp]
  simp only [i.difZ_dir_add, i.difZ_dir_smul, A, B, C, smul_eq_mul]

end Route

variable [GenericTheory] {p : ℝ} {a b : K}

theorem span_price (h : Track f c) (g : Price p (b-a)) (m : ∀ t, Price 0 (f (t, c))) :
    Price p (span f (a, b, c)) := by
  rw [span_eq h]
  simpa only [add_zero] using price_integralZ_finite (μ:=boxZ a b)
    (by rwa [boxZ_mass_k]) (p:=p) (LiftsOn.restrict h _) (fun t _ => m t)

theorem span_sub {g : K × K → K} (h : Track f c) (h' : Track g c)
    (d : Price p (b-a)) (m : ∀ t, Price r (f (t, c) - g (t, c))) :
    Price (p+r) (span f (a, b, c) - span g (a, b, c)) := by
  rw [span_eq h, span_eq h', ← integralZ_sub]
  exact price_integralZ_finite (by rwa [boxZ_mass_k])
    ((LiftsOn.sub h h').restrict _) (fun t _ => m t)

end Wind

/-! ## Transplanting the normalizer -/
open G
open scoped Matrix

set_option genSizeOf false
set_option genInjectivity false

/-- Inputs to the transplant. The frequency and mixed generator are
those of the donor. The compact old polar coordinates are
`pass(u, x)`. The lock, to go from new toric variables to old mixed
variables, takes place in three dimensions with a small solution ball.
The formulas come in two versions: the real version here specifies
actual persistent data, but we work mostly with models. -/
structure Helm (R : Type) where
  f₀ : R × R → R
  A₀ : TS R → R
  Q : TS R → R
  a : R
  b : R
  scale : R
  gap : R
  η : R → R
  shift : R × R → R × R

namespace Helm

abbrev Seat (R : Type) := TS R × (Fin 3 → R)

section
variable {R : Type} [Field R]

def C (z : TS R) : R := -z.2.2 0
def quiet (z : TS R) : TS R :=
  (0, vec3 0 (z.2.1 1) (z.2.1 2), z.2.2)
def ry (x : Fin 4 → R) := (x 2, x 3)

def pass (h : Helm R) (x : Fin 4 → R) :=
  let s := h.shift (ry x)
  vec4 (x 0 / h.a + s.1) (x 1 - h.b * x 0 + s.2) (x 2 - h.η (x 3)) (x 3)

end

section
variable [Zoom]
open AxK

/-- Freeze low inclinations for both scalar generators.
The direction c used to freeze A is evaluated in the mixed variables. -/
def mask (c : K) := K.smoothTransition (7 - 50*c)

variable (h : Helm K)

def f (q : K × K) :=
  h.f₀ q + mask q.2 * (h.f₀ (0, q.2) - h.f₀ q)

def A (z : TS K) :=
  h.A₀ z + mask z.c * (h.A₀ (quiet z) - h.A₀ z)

def yaw := Wind.turn h.f

/-- Toric frequency in the chamber. -/
def freq (q : K × K) := h.f (q.1 / h.a, q.2) / h.a - h.b * q.2

def clocks (z : TS K) (t : K) := (z.1 / h.a, t, z.c)

def gamma (z : TS K) (t : K) := Wind.span h.yaw (h.clocks z t)

def beta (z : TS K) (t : K) :=
  Wind.span h.f (h.clocks z t) + z.c * h.gamma z t

/-- Toric flow from `z` in chamber to donor coordinates at time t
(in particular subtracting b*u in longitude). -/
def sail (z : TS K) (t : K) : TS K :=
  (t, (z.west.rotor (h.beta z t) (h.gamma z t - h.b * z.1)).2)

def offset (z : TS K) := vec3 0 (h.scale * z.c) 0

/-- Candidate physical coordinate in the chamber. -/
def x (q : Seat K) := q.1.2.1 + h.offset q.1 + q.2

def entry (q : Seat K) := ktx q.1.1 (h.x q)

def dest (q : Seat K) := h.pass (h.entry q)
def time (q : Seat K) := h.dest q 0

/-- Resulting donor target and mixed points.
The mixed-to-target equation is imposed via the lock. -/
def out (q : Seat K) := h.sail q.1 (h.time q)
def mixed (q : Seat K) : TS K := (h.time q, ksp (h.dest q), (h.out q).2.2)
def g (q : Seat K) := gradTS h.A (h.mixed q)

def kick (q : Seat K) :=
  (h.out q).2.1 - (h.mixed q).2.1 - (h.g q).2.2 + q.2

/-- Covector in the donor coordinates, then its pullback. -/
def cov (q : Seat K) :=
  ktx ((h.g q).1 - (h.out q).I * h.f (h.time q, (h.out q).c))
    ((h.mixed q).2.2 + (h.g q).2.1)

def J (q : Seat K) := Cal.Jac h.pass (h.entry q)
def pull (q : Seat K) := (h.J q)ᵀ *ᵥ h.cov q
def mom (q : Seat K) := C q.1 • ksp (h.pull q)
def sigma (q : Seat K) := -(C q.1 * h.pull q 0) - q.1.I * h.freq (q.1.1, q.1.c)

def cast (q : Seat K) : TS K := (h.sigma q, h.x q, h.mom q)

def fix (z : TS K) := lockZ h.kick h.gap z
def sit (z : TS K) : Seat K := (z, h.fix z)

/-- New normalizer. -/
def lens : Lens K where
  base z := h.cast (h.sit z)
  freq := h.freq

end

section Real

def twistR (c u v : ℝ) := Real.arctan (u * v / (1+c-u^2))

def dialR (t L u v pφ r pr : ℝ) : TS ℝ :=
  let c := Real.sqrt (1-u^2-v^2)
  let cy := Real.sqrt (1-u^2)
  TS.of t (L + twistR c u v) r (Real.arctan (u/cy)) pφ pr (-pφ * v / (c * cy))

def rotorR (z : TS ℝ) (j k : ℝ) : TS ℝ :=
  let u := Real.sin (z.2.1 2)
  let v := Real.cos (z.2.1 2) * z.2.2 2 / z.IR
  let L := z.2.1 0 - twistR z.cR u v
  dialR z.1 (L-j+k)
    (u * Real.cos j + v * Real.sin j) (v * Real.cos j - u * Real.sin j)
    (z.2.2 0) (z.2.1 1) (z.2.2 1)

/- Real representatives, mirroring the K definitions above. -/

def maskR (cR : ℝ) := Real.smoothTransition (7 - 50*cR)
variable (h : Helm ℝ)
def fR (q : ℝ × ℝ) :=
  h.f₀ q + maskR q.2 * (h.f₀ (0, q.2) - h.f₀ q)
def AR (z : TS ℝ) :=
  h.A₀ z + maskR z.cR * (h.A₀ (quiet z) - h.A₀ z)
def yawR := fun q => -fderiv ℝ h.fR q (0, 1)
def freqR (q : ℝ × ℝ) := h.fR (q.1 / h.a, q.2) / h.a - h.b * q.2
def clocksR (z : TS ℝ) (t : ℝ) := (z.1 / h.a, t, z.cR)
def gammaR (z : TS ℝ) (t : ℝ) := Wind.spanR h.yawR (h.clocksR z t)
def betaR (z : TS ℝ) (t : ℝ) :=
  Wind.spanR h.fR (h.clocksR z t) + z.cR * h.gammaR z t
def sailR (z : TS ℝ) (t : ℝ) : TS ℝ :=
  (t, (rotorR z.west (h.betaR z t) (h.gammaR z t - h.b * z.1)).2)
def offsetR (z : TS ℝ) := vec3 0 (h.scale * z.cR) 0
def xR (q : Seat ℝ) := q.1.2.1 + h.offsetR q.1 + q.2
def entryR (q : Seat ℝ) := tx q.1.1 (h.xR q)
def destR (q : Seat ℝ) := h.pass (h.entryR q)
def timeR (q : Seat ℝ) := h.destR q 0
def outR (q : Seat ℝ) := h.sailR q.1 (h.timeR q)
def mixedR (q : Seat ℝ) : TS ℝ := (h.timeR q, sp (h.destR q), (h.outR q).2.2)
def gR (q : Seat ℝ) := gradTSR h.AR (h.mixedR q)
def kickR (q : Seat ℝ) :=
  (h.outR q).2.1 - (h.mixedR q).2.1 - (h.gR q).2.2 + q.2
def covR (q : Seat ℝ) :=
  tx ((h.gR q).1 - (h.outR q).IR * h.fR (h.timeR q, (h.outR q).cR))
    ((h.mixedR q).2.2 + (h.gR q).2.1)
def JR (q : Seat ℝ) := jacmat h.pass (h.entryR q)
def pullR (q : Seat ℝ) := (h.JR q)ᵀ *ᵥ h.covR q
def momR (q : Seat ℝ) := C q.1 • sp (h.pullR q)
def sigmaR (q : Seat ℝ) := -(C q.1 * h.pullR q 0) - q.1.IR * h.freqR (q.1.1, q.1.cR)
def castR (q : Seat ℝ) : TS ℝ := (h.sigmaR q, h.xR q, h.momR q)
def fixR (z : TS ℝ) := lockRaw h.kickR h.gap z
def sitR (z : TS ℝ) : Seat ℝ := (z, h.fixR z)
def lensR : Lens ℝ where
  base z := h.castR (h.sitR z)
  freq := h.freqR

end Real

end Helm

/-! ## Data for the transplant -/

variable [Request] [Design] [Block]

section
variable [Zoom]

/-- Time price for small moves in the chamber. -/
def Port.wait (p : Port) : ℝ := p.delay - p.dw * ADS.s 800

/-- Allowed variations in phase-space, ignoring that frequency as a
two-scalar function may require double width near the cap. -/
def Port.swell (p : Port) (z : TS K) : Set (TS K) :=
  {y | Tor.Narrow p.wait p.azimuth p.w (y-z)}

/-- Slightly inside the shift band. -/
def Port.shallow (p : Port) : Set (K × K) :=
  {q | |q.2| ≤ 1.54 ∧ (q.1 - 3) / p.s ∈ Icc 0.05 1.05}

namespace Helm

/-- Region of required donor regularity and periodicity. -/
structure Chest (z : TS K) : Prop where
  west : -z.2.2 0 ∈ Icc 0.5 2
  py : |z.2.2 2| ≤ 100
  pr : |z.2.2 1| ≤ 1
  lat : |z.2.1 2| ≤ 1.55
  rad : |z.2.1 1| ≤ 5

/-- Donor periods corresponding to the chamber periods. -/
def move (k : Helm K) (t φ : K) := TS.slide (t/k.a) (φ - k.b*t)

/-- Periodicity condition for a shift in time and longitude. -/
structure Fixed (k : Helm K) (d : TS K) : Prop where
  freq (q : K × K) : |q.2| ≤ 2 → k.f₀ (q.1+d.1, q.2) = k.f₀ q
  mixed (z : TS K) : Chest z → k.A₀ (z+d) = k.A₀ z

variable [Bell] [AlmanacTables] [Morn]

/-- Common conditions on the donor ingredients. Used for the
calculation of the transplanted lens, including exact contact
and analytic dependence.

We will have these ingredients not only in block zoom (actual
solution, also stationary) but persistently with the actual solution. -/
structure Kit (p : Port) (k : Helm K) (r : Hy (Helm ℝ)) : Prop
    extends p.Sound where
  scale : k.scale = p.s
  gap : k.gap = p.gap
  bump : k.η = p.boost
  rawBump [UIdx] : r.η = p.atWorld Tack.boost

  ra : Reads k.a r.a
  rb : Reads k.b r.b
  rs : Reads k.scale r.scale
  rg : Reads k.gap r.gap
  feeA : ExactPrice 0 k.a
  feeB : Price (p.dw * s 800) k.b

  drawShift (q) : q ∈ p.shallow → DrawsAt k.shift r.shift q
  drawA (z) : Chest z → DrawsAt k.A₀ r.A₀ z
  drawQ (z) : Chest z → DrawsAt k.Q r.Q z
  drawF (q : K × K) : |q.2| ≤ 2 → DrawsAt k.f₀ r.f₀ q

  holShift (q) : q ∈ p.shallow → Hol k.shift (disc p.w q)
  holA (z) : Chest z → Hol k.A₀ (p.swell z)
  holQ (z) : Chest z → Hol k.Q (disc p.w z)
  holF (t c) : c ∈ Icc 0.07 2 →
    Hol k.f₀ (disc p.wait t ×ˢ disc (p.fee c) c)
  cap (z : TS K) : p.dw = 1 → z.Box → z.foot = z → z.2.2 0 = -1 → 0.2 ≤ z.c →
    Hol (fun y => k.f₀ (y.1, y.c)) (p.swell z) ∧
    Hol (fun y => Wind.turn k.f₀ (y.1, y.c)) (p.swell z)

  home (z) : Chest z → ∀ᶠ b in nhdsZ 1, k.A₀ (z.rise b) = b * k.A₀ z
  jet (z) : Chest z → z.foot = z → k.Q z = 0 ∧ ∀ v, difZ k.Q z v = 0
  fixed (t i) : p.Time t → IntK i → k.Fixed (k.move t (2*K.pi*i))

  costShift (q) : q ∈ p.shallow → Price p.w (k.shift q)

/-- Ready for computing transport angles. -/
structure Stock (p : Port) (k : Helm K) (r : Hy (Helm ℝ)) : Prop
    extends Kit p k r where
  costF (t c) : c ∈ Icc 0.07 1 → Price 0 (k.f (t, c))
  costYaw (t c) : c ∈ Icc 0.07 1 → Price 0 (k.yaw (t, c))

end Helm
end

namespace Voyage

section
variable [Bell] [Morn] [Tack]

/-- A stationary kit or actual block kit, specified by a model donor
and clock constants. -/
def make (b : Testament K) (a c : K) : Helm K where
  f₀ := b.freq
  A₀ := b.A
  Q := b.Q
  a := a
  b := c
  scale := standard.s
  gap := standard.gap
  η := standard.boost
  shift := standard.wr

def classic [Orb.Chart] : Helm K := make Orb.Chart.pact 1 0

open DriftTime in
def first [Keel] [Tor.Actual] : Helm K := make Tor.Actual.pact ratio yaw

variable [Outer] [Donor]

/-- Real ingredients, actual. -/
def raw [UIdx] : Helm ℝ where
  f₀ := Donor.raw.freq
  A₀ := Donor.raw.AR
  Q := Donor.raw.QR
  a := watch.a
  b := watch.b
  scale := photonWidth
  gap := d ^ width
  η := Tack.boost
  shift := Tack.wr

/-- Late model ingredients. -/
def next [Zoom] (p : Port) : Helm K where
  f₀ := shadowZ _ _ (p.atWorld raw.f₀)
  A₀ := shadowZ _ _ (p.atWorld raw.A₀)
  Q := shadowZ _ _ (p.atWorld raw.Q)
  a := K.of (p.atWorld raw.a)
  b := K.of (p.atWorld raw.b)
  scale := p.s
  gap := p.gap
  η := p.boost
  shift := p.wr

end

variable [Bell] [Morn] [Tack] [Keel] [Tor.Actual] [Outer] [Donor]

/-- A law that follows the actual model through restaging. -/
structure Across (P : [Zoom] → Port → Helm K → Prop) : Prop where
  first : P standard first
  next : Later (fun p => P p (next p))

variable {P Q : [Zoom] → Port → Helm K → Prop}

theorem Across.mono (h : Across P) (g : ∀ [Zoom] p k, P p k → Q p k) : Across Q :=
  ⟨g _ _ h.first, h.next.mono (fun _ => g _ _)⟩

theorem Across.and (h : Across P) (g : Across Q) : Across (fun p k => P p k ∧ Q p k) :=
  ⟨⟨h.first, g.first⟩, h.next.and g.next⟩

theorem across {P : [Zoom] → Port → Prop} (h : Persists P) : Across (fun p _ => P p) :=
  ⟨h.early, h.later⟩

theorem Across.persists {P : [Zoom] → Port → Prop} (h : Across (fun p _ => P p)) : Persists P :=
  ⟨h.first, h.next⟩

theorem sustain (a : P standard first) (s : Signal Unit)
    (t : Across (fun p k => Flashes p (P p k) () s)) : Across P := by
  obtain ⟨n, h⟩ := t.first.1 rfl a
  exact ⟨a, (t.next.and (Later.ev (t:=fun [u : UIdx] => s u () n) h)).mono
    (fun _ ⟨g, e⟩ => g.2 ⟨n, e⟩)⟩

end Voyage

/-! ## Future kit

Reading the donor across late stages. Compactness with periods
lets us still work tamely (through arbitrarily many derivatives). -/

namespace Future
open scoped ZoomCalc.KGrow KArith
open Helm
open scoped ContDiff Topology

section
omit [Request] [Design] [Block]
variable {t : Ticks ℝ} {F : TS ℝ → ℝ} {z : TS ℝ}

private theorem fixed (h : Donor.Clean t F) (hz : z ∈ Donor.cone) (i j : ℤ) :
    F (z + TS.of (i*(t.period/t.m)) (j*(2*Real.pi)) 0 0 0 0 0) = F z := by
  have p : Function.Periodic (fun a => F (a, z.2)) (t.period/t.m) :=
    fun a => h.time (a, z.2) hz
  have q (u) : Function.Periodic (fun x => F (u, x, z.2.2)) (vec3 (2*Real.pi) 0 0) :=
    fun x => h.angle (u, x, z.2.2) hz
  let u := z.1 + i*(t.period/t.m)
  trans F (u, z.2)
  · change F (u, z.2.1 + vec3 (j*(2*Real.pi)) 0 0, z.2.2 + vec3 0 0 0) = _
    rw [show (vec3 0 0 0 : V 3) = 0 by ext i; fin_cases i <;> rfl, add_zero,
      show vec3 (j*(2*Real.pi)) 0 0 = j • vec3 (2*Real.pi) 0 0 by
        ext i
        rw [Pi.smul_apply, zsmul_eq_mul]
        fin_cases i
        · rfl
        · exact (mul_zero _).symm
        · exact (mul_zero _).symm]
    exact (q u).zsmul j z.2.1
  · simpa only [zsmul_eq_mul] using p.zsmul i z.1

def safe (t : Ticks ℝ) := t.period/t.m + 300
def chestR (t : Ticks ℝ) := {z : TS ℝ | z.2.2 0 ≤ -0.25 ∧ ‖z‖ ≤ safe t}
def stripR (t : Ticks ℝ) := {q : ℝ × ℝ | ‖q‖ ≤ safe t}

private theorem fit {p : ℝ} (hp : 0 < p) (x : ℝ) : ∃ i : ℤ, |x + i*p| ≤ p := by
  obtain ⟨i, h, _⟩ := existsUnique_add_zsmul_mem_Ico hp x 0
  rw [zero_add, zsmul_eq_mul] at h
  exact ⟨_, by rw [abs_of_nonneg h.1]; exact h.2.le⟩

private theorem access (hp : 0 < t.period/t.m)
    (hw : z.2.2 0 ≤ -0.25) (hy : |z.2.1 2| ≤ 200) (hr : |z.2.1 1| ≤ 200)
    (hm : ‖z.2.2‖ ≤ 200) (h : Donor.Clean t F) :
    Access F (chestR t) z := by
  obtain ⟨i, ht⟩ := fit hp z.1
  obtain ⟨j, hz⟩ := fit (by positivity : 0 < 2*Real.pi) (z.2.1 0)
  have he : ∀ᶠ y in 𝓝 z, y.2.2 0 < 0 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp only [mem_ofPred]; karith [hw])
  refine ⟨_, ?_, he.mono (fun _ e => (fixed h e i j).symm)⟩
  change (_, _, z.2.2+vec3 0 0 0) ∈ chestR t
  rw [show (vec3 0 0 0 : V 3) = 0 by ext i; fin_cases i <;> rfl, add_zero]
  have g : 200 ≤ safe t := by unfold safe; karith [hp]
  refine ⟨hw, max_le (ht.trans (by unfold safe; karith)) (max_le (le_trans ?_ g) (hm.trans g))⟩
  refine (pi_norm_le_iff_of_nonneg (by karith)).mpr (TS.three ?_ ?_ ?_)
  · exact hz.trans (by karith [Real.pi_le_four])
  · change |z.2.1 1 + 0| ≤ _
    rwa [add_zero]
  change |z.2.1 2 + 0| ≤ _
  rwa [add_zero]

private theorem access_strip (hp : 0 < t.period/t.m) {q : ℝ × ℝ} (hw : |q.2| ≤ 100)
    {f : ℝ × ℝ → ℝ} (g : ∀ q, f (q.1+t.period/t.m, q.2) = f q) :
    Access f (stripR t) q := by
  obtain ⟨i, ht⟩ := fit hp q.1
  have p (c) : Function.Periodic (fun x => f (x, c)) (t.period/t.m) :=
    fun x => g (x, c)
  refine ⟨(i*(t.period/t.m), 0), ?_, .of_forall fun (x, c) => ?_⟩
  · change max |_| |q.2+0| ≤ _
    rw [add_zero]
    unfold safe
    exact max_le (ht.trans (by karith)) (hw.trans (by karith [hp]))
  · simpa only [Prod.mk_add_mk, add_zero, zsmul_eq_mul] using ((p c).zsmul i x).symm
end

section Startup
variable [Outer] [Tor.Actual] [Keel] [Donor] [Donor.OK]
open G.Donor

private theorem safe_bound : Moderate (safe raw.toTicks) := by
  have r : Reads Tor.Actual.pact.period raw.period := OK.ticks 2
  exact (r.div ((T.mon_reads (s 800)).congr (OK.good.mono fun h => h.size.symm))
    (mon_pos _).ne').moderate.add (.const _)

private theorem cargo {f : Hy (TS ℝ → ℝ)} (e : Ev (Clean raw.toTicks f))
    (g : TameZ f (cone : Set (TS K))) : Cargo f (chestR raw.toTicks) where
  compact := .of_forall fun [_] => by
    simp only [chestR, ofPred_and]
    apply IsCompact.inter_left
    · simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : TS ℝ) (safe raw.toTicks)
    · exact isClosed_le (by fun_prop) continuous_const
  smooth := e.mono fun h z hz => h.smooth z (hz.1.trans_lt (by karith))
  start z e n := by
    obtain ⟨w, r⟩ := ((safe_bound.of_bound (.of_le (.of_forall (norm_nonneg _)) e.right)).exists_norm_value
      (A := TS K))
    have h := (r.snd.snd 0).le (readsScientific ..).neg e.left
    exact (g (h.trans_lt (by karith)) r n).2

private theorem cargo_freq : Cargo raw.freq (stripR raw.toTicks) where
  compact := .of_forall fun [_] => by
    simpa only [stripR, Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℝ × ℝ) (safe raw.toTicks)
  smooth := OK.good.mono fun h _ _ => h.freq.contDiffAt
  start z e n :=
    let ⟨_, r⟩ := (safe_bound.of_bound (.of_le (.of_forall (norm_nonneg _)) e)).exists_norm_value
    (OK.freq.tame trivial r n).2

end Startup

private theorem band_compact [UIdx] : IsCompact Tack.band := by
  have e : Tack.band =
      Icc (0.048 * photonWidth + 3) (1.06 * photonWidth + 3) ×ˢ Icc (-1.545) 1.545 := by
    ext
    simp only [Tack.band, mem_ofPred, mem_Icc, abs_le, mem_prod, le_div_iff₀ photonWidth_pos,
      div_le_iff₀ photonWidth_pos, le_sub_iff_add_le, sub_le_iff_le_add]
    exact and_comm
  rw [e]
  exact isCompact_Icc.prod isCompact_Icc

private theorem cargo_shift [Bell] [Morn] [Shed] [Tack] [Aurora] [Outer] [Tack.Tied] :
    Cargo Tack.wr Tack.band where
  compact := .of_forall fun [_] => band_compact
  smooth := Tack.Tied.raw.mono fun h => h.smooth
  start q h n := by
    obtain ⟨y, ry⟩ := ((Moderate.const 1.545).of_bound (.of_abs_le (h.left.mono fun g =>
      g.trans (le_abs_self _)))).exists_value
    let x : Hy ℝ := (q.1-3)/photonWidth
    have mx : Moderate x := (Moderate.const 1.06).of_bound (.of_le
      (h.right.left.mono fun f => le_trans (by karith) f) h.right.right)
    obtain ⟨t, r⟩ := mx.exists_value
    let rs := standard_scale.reads_s
    have rv : Reads (t*standard.s+3) q.1 := ((r.mul rs).add (.ofNat 3)).congr
      (.of_forall (fun [_] => (congrArg (· + 3) (div_mul_cancel₀ _ photonWidth_pos.ne')).trans
        (sub_add_cancel ..)))
    refine (Tack.Tied.tame ?_ (rv.pair ry) n).2
    refine ⟨ry.abs.le (readsScientific ..) h.left, ?_⟩
    dsimp only
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ standard_scale.s_pos.ne']
    exact ⟨(readsScientific ..).le r h.right.left, r.le (readsScientific ..) h.right.right⟩

/-- The drift laws for a late watch and donor. -/
structure Radio [UIdx] [Bell] [AlmanacTables] [Outer] [Donor] : Prop extends Donor.Good Donor.raw where
  a : watch.a ∈ Icc 0.99 1.01
  b : |watch.b| ≤ 1
  clock : watch.a * (Donor.raw.period / Donor.raw.m) = Harbor.period
  closes : ∃ z : ℤ, watch.b * Harbor.period = z * (2*Real.pi)

open Screen (Beacon)

theorem radio [Bell] [AlmanacTables] [Outer] [Donor] [Tor.Actual] [Keel]
    [Donor.OK] [Wave.Seat] [Tuned] [Aurora] [Beacon] [OuterBeforeAPI] [Rigged] :
    Ev Radio := by
  filter_upwards [Donor.OK.good, DriftTime.watch_bounds, DriftTime.wrap] with i g h t
  exact ⟨g, h.1, h.2, by rw [g.period, g.size, ← mul_div_assoc, t.1], t.2⟩

section
variable [UIdx] [Bell] [AlmanacTables] [Outer] [Donor]

namespace Radio

theorem per_pos (h : Radio) : 0 < Donor.raw.period / Donor.raw.m :=
  div_pos (by
    rw [h.ticks.period_eq]
    exact mul_pos (lt_of_lt_of_le (by karith) h.ticks.lam_mem.1)
      (mul_pos (lt_of_lt_of_le (by karith) h.ticks.beats_ge) Real.pi_pos)) h.ticks.m_pos

def t (i : ℤ) := (i * period)/watch.a
def longitude (i j : ℤ) := 2 * Real.pi * j - watch.b * (i * period)
def move (i j : ℤ) := TS.of (t i) (longitude i j) 0 0 0 0 0

theorem t_eq (h : Radio) (i) : t i = i * (Donor.raw.period / Donor.raw.m) := by
  rw [t, ← h.clock, mul_div_assoc, mul_div_cancel_left₀ _ (by karith [h.a.1])]

theorem moves_A (h : Radio) {z : TS ℝ} (hz : z ∈ Donor.cone) (i j : ℤ) :
    Donor.raw.AR (z+move i j) = Donor.raw.AR z := by
  obtain ⟨m, e⟩ := h.closes
  rw [move, h.t_eq, show longitude i j = ((j-i*m : ℤ):ℝ)*(2*Real.pi) by
    rw [longitude, mul_left_comm watch.b, e, Int.cast_sub, Int.cast_mul]
    karith]
  exact fixed h.clean_A hz i _

theorem moves_f (h : Radio) (q : ℝ × ℝ) (i) :
    Donor.raw.freq (q.1+t i, q.2) = Donor.raw.freq q := by
  have p : Function.Periodic (fun x => Donor.raw.freq (x, q.2)) (Donor.raw.period/Donor.raw.m) :=
    fun x => h.repeat_freq (x, q.2)
  rw [h.t_eq]
  simpa only [zsmul_eq_mul] using p.zsmul i q.1

end Radio
end

open Voyage

section
variable [Morn] [Tack] [Outer] [Donor] [Bell] [AlmanacTables]

structure Stowed [Zoom] (p : Port) : Prop extends p.Sound where
  late : p.dw = 0
  radio : Ev (p.atWorld Radio)
  generator : Cargo.Light (p.atWorld raw.A₀) (p.atWorld (chestR Donor.raw.toTicks))
  quad : Cargo.Light (p.atWorld raw.Q) (p.atWorld (chestR Donor.raw.toTicks))
  scalar : Cargo.Light (p.atWorld raw.f₀) (p.atWorld (stripR Donor.raw.toTicks))
  correction : Cargo.Light (p.atWorld raw.shift) (p.atWorld Tack.band)

theorem stowed [Shed] [Tor.Actual] [Keel] [Donor.OK]
    [Wave.Seat] [Tuned] [Aurora] [Beacon] [OuterBeforeAPI] [Rigged] [Tack.Tied]
    [Morn.Ready] [TransferTheory] : Later (fun p => Stowed p) :=
  let a := (cargo (Donor.OK.good.mono fun h => h.clean_A) Donor.OK.tame_A).later_light
  let b := (cargo (Donor.OK.good.mono fun h => h.clean_Q) Donor.OK.tame_Q).later_light
  (((persists_sound.later.and Later.future).and (Later.ev radio)).and
    ((a.and b).and (cargo_freq.later_light.and cargo_shift.later_light))).mono
    fun _ ⟨⟨⟨s, f⟩, r⟩, ⟨a, b⟩, c, d⟩ => ⟨s, f.dw, r, a, b, c, d⟩

end

section
variable [Zoom]
omit [Request] [Design] [Block]

theorem nudge {x y : K} (h : High 0 (y-x)) :
    y ∈ Icc (x - 0.00001) (x + 0.00001) :=
  have g : |y-x| ≤ 0.00001 := by kgrow [h]
  ⟨by karith [(abs_le.mp g).1], by karith [(abs_le.mp g).2]⟩

theorem nudge_abs {x y m : K} (h : High 0 (y-x)) (g : |x| ≤ m) :
    |y| ≤ m + 0.00001 :=
  abs_le.mpr ⟨by karith [(nudge h).1, (abs_le.mp g).1],
    by karith [(nudge h).2, (abs_le.mp g).2]⟩

theorem chest_near {z y} (h : Chest z) (g : y ∈ disc 0 z)
    {v : Hy (TS ℝ)} (r : Reads y v) :
    Ev (v.2.2 0 ≤ -0.25 ∧ |v.2.1 2| ≤ 200 ∧ |v.2.1 1| ≤ 200 ∧ ‖v.2.2‖ ≤ 200) := by
  have aux {x y m : K} {u : Hy ℝ} (hx : High 0 (y-x)) (hm : |x| ≤ m)
      (mb : m+0.00001 < 200) (r : Reads y u) : Ev (|u| ≤ 200) :=
    (r.abs.ev_lt (.ofNat _) ((nudge_abs hx hm).trans_lt mb)).mono le_of_lt
  have k := (mem_disc.mp g).snd
  have w : |z.2.2 0| ≤ 2 := abs_le.mpr ⟨by karith [h.west.2], by karith [h.west.1]⟩
  have hyw : y.2.2 0 < -0.25 := by
    karith [(nudge (k.snd.apply 0)).2, h.west.1]
  filter_upwards [(r.snd.snd 0).ev_lt (readsScientific ..).neg hyw,
    aux (k.fst.apply 2) h.lat (by karith) (r.snd.fst 2),
    aux (k.fst.apply 1) h.rad (by karith) (r.snd.fst 1),
    aux (k.snd.apply 0) w (by karith) (r.snd.snd 0),
    aux (k.snd.apply 1) h.pr (by karith) (r.snd.snd 1),
    aux (k.snd.apply 2) h.py (by karith) (r.snd.snd 2)] with i a b c m n o
  exact ⟨a.le, b, c, (pi_norm_le_iff_of_nonneg (by karith)).mpr (TS.three m n o)⟩

end

section
variable [Zoom] {p : Port}

theorem band_near (hp : p.Scale) {q} (hq : q ∈ p.shallow)
    {y} (g : y ∈ disc p.w q)
    {v : Hy (ℝ × ℝ)} (r : Reads y v) : Ev (v ∈ p.atWorld Tack.band) := by
  have h := mem_disc.mp g
  have pos := hp.dw
  have w : 0 ≤ p.w := by
    unfold Port.w
    exact mul_nonneg (pos.elim (fun e => by simp [e]) (fun e => by simp [e])) (by unfold width; eprice [])
  have k : High 0 ((y.1-3)/p.s - (q.1-3)/p.s) := by
    rw [← sub_div, sub_sub_sub_cancel_right]
    apply (h.fst.div hp.s_cost.low).mono
    unfold Port.w
    unfold width
    rcases pos with e|e
    · rw [e]; eprice []
    · rw [e]; karith
  have l := (r.fst.sub (.ofNat 3)).div hp.reads_s hp.s_pos.ne'
  have a := r.snd.abs.ev_lt (readsScientific 1545 true 3)
    ((nudge_abs (h.snd.mono w) hq.1).trans_lt (by change _ < (1.545:K); karith))
  have b : 0.048 < (y.1-3)/p.s := by karith [hq.2.1, (nudge k).1]
  have c : (y.1-3)/p.s < 1.06 := by karith [hq.2.2, (nudge k).2]
  filter_upwards [a, (readsScientific ..).ev_lt l b, l.ev_lt (readsScientific ..) c] with i a b c
  exact ⟨a.le, b.le, c.le⟩

end

section
variable [Morn] [Tack] [Outer] [Donor] [Bell] [AlmanacTables]
  [Zoom] {p : Port} {z : TS K} {q : K × K}

namespace Stowed
variable (h : Stowed p)
include h

theorem rates (hz : Chest z) :
    RateZ (p.atWorld raw.A₀) (disc 0 z) 0 0 ∧ RateZ (p.atWorld raw.Q) (disc 0 z) 0 0 :=
  ⟨h.generator.rateZ fun _ hy _ r =>
    (h.radio.and (chest_near hz hy r)).mono fun ⟨g, a, b, c, d⟩ =>
      letI : UIdx := p.world
      access g.per_pos a b c d g.clean_A,
   h.quad.rateZ fun _ hy _ r =>
    (h.radio.and (chest_near hz hy r)).mono fun ⟨g, a, b, c, d⟩ =>
      letI : UIdx := p.world
      access g.per_pos a b c d g.clean_Q⟩

theorem rateF (hq : |q.2| ≤ 2) : RateZ (p.atWorld raw.f₀) (disc 0 q) 0 0 :=
  h.scalar.rateZ fun _ hy _ r =>
    let a := r.snd.abs.ev_lt (.ofNat 100)
      ((nudge_abs (mem_disc.mp hy).snd hq).trans_lt (by change _ < (100:K); karith))
    (h.radio.and a).mono fun ⟨g, m⟩ => letI : UIdx := p.world; access_strip g.per_pos m.le g.repeat_freq

theorem w : p.w = 0 := by rw [Port.w, h.late, zero_mul]

theorem rateShift (hq : q ∈ p.shallow) : RateZ (p.atWorld raw.shift) (disc 0 q) 0 0 :=
  h.correction.rateZ fun _ hy _ r =>
    (band_near h.toScale hq (by rwa [h.w]) r).mono fun a => Access.of_mem a

theorem a :
    Reads (Voyage.next p).a (p.atWorld raw.a) ∧ ExactPrice 0 (Voyage.next p).a := by
  have g : Ev (p.atWorld raw.a ∈ Icc 0.99 1.01) :=
    h.radio.mono fun g => letI : UIdx := p.world; g.a
  have r : Reads (Voyage.next p).a (p.atWorld raw.a) :=
    ((Moderate.const 1.01).of_bound (.of_le (g.left.mono fun l =>
      le_trans (by karith) l) g.right)).reads
  have l : 0.99 ≤ (Voyage.next p).a := (readsScientific ..).le r g.left
  have u : (Voyage.next p).a ≤ 1.01 := r.le (readsScientific ..) g.right
  exact ⟨r, by kgrow [l, u]⟩

theorem b :
    Reads (Voyage.next p).b (p.atWorld raw.b) ∧ Price (p.dw * s 800) (Voyage.next p).b := by
  have g : Ev (|p.atWorld raw.b| ≤ 1) :=
    h.radio.mono fun g => letI : UIdx := p.world; g.b
  have r : Reads (Voyage.next p).b (p.atWorld raw.b) :=
    ((Moderate.const 1).of_bound (.of_abs_le (g.mono fun l => l.trans (le_abs_self _)))).reads
  rw [h.late, zero_mul]
  exact ⟨r, Price.one.of_abs_le ((r.abs.le .one g).trans (le_abs_self _))⟩

variable [TransferTheory]

theorem drawA (hz : Chest z) :
    DrawsAt (Voyage.next p).A₀ (p.atWorld raw.A₀) z :=
  let t := (h.rates hz).1.tame
  ⟨_, ⟨_, subset_rfl⟩, t.models_shadowZ, t⟩

theorem drawQ (hz : Chest z) :
    DrawsAt (Voyage.next p).Q (p.atWorld raw.Q) z :=
  let t := (h.rates hz).2.tame
  ⟨_, ⟨_, subset_rfl⟩, t.models_shadowZ, t⟩

theorem drawF (hq : |q.2| ≤ 2) :
    DrawsAt (Voyage.next p).f₀ (p.atWorld raw.f₀) q :=
  let t := (h.rateF hq).tame
  ⟨_, ⟨_, subset_rfl⟩, t.models_shadowZ, t⟩

theorem home (hz : Chest z) :
    ∀ᶠ b in nhdsZ 1, (Voyage.next p).A₀ (z.rise b) = b * (Voyage.next p).A₀ z := by
  have s : Tendsto z.rise (nhdsZ 1) (nhdsZ z) := by
    have f : Lifts z.rise :=
      (LiftsOn.const z.1).pair ((LiftsOn.const _).pair (LiftsOn.id.smul (.const _)))
    have g := f.tendsto (a := 1) .univ
    rwa [show z.rise 1 = z by simp [TS.rise]] at g
  have e : ∀ᶠ b : K in nhdsZ 1, 0 < b :=
    mem_nhdsZ.mpr ⟨0, fun _ hy => lt_of_lt_of_le (by karith) (nudge hy).1⟩
  have d := h.drawA hz
  filter_upwards [s.eventually d.eventually, e] with b db bp
  have r := Reads.rep z
  have t := Reads.rep b
  apply (db.reads (r.fst.pair (r.snd.fst.pair (t.smul r.snd.snd)))).eq (t.mul (d.reads r))
  filter_upwards [h.radio, (r.snd.snd 0).ev_lt .zero (by karith [hz.west.1]), t.ev_pos bp]
    with i g hz bp
  let x := rep z
  let : UIdx := p.world
  exact g.clean_A.hom x hz _ bp

theorem jet (hz : Chest z) (e : z.foot = z) :
    (Voyage.next p).Q z = 0 ∧ ∀ v, difZ (Voyage.next p).Q z v = 0 := by
  have r : Reads z (TS.foot (rep z)) := by
    conv_lhs => rw [← e]
    have r := Reads.rep z
    exact r.fst.pair (Reads.pair (TS.three (r.snd.fst 0) (.ofNat 3) (r.snd.fst 2))
      (TS.three (r.snd.snd 0) .zero (r.snd.snd 2)))
  have g : Ev (p.atWorld raw.Q (TS.foot (rep z)) = 0 ∧ fderiv ℝ (p.atWorld raw.Q) (TS.foot (rep z)) = 0) := by
    filter_upwards [h.radio, (r.snd.snd 0).ev_lt .zero (by karith [hz.west.1])] with i g hz
    let : UIdx := p.world
    exact g.normal _ hz rfl
  have d := h.drawQ hz
  exact ⟨(d.reads r).eq .zero g.left, fun v =>
    (d.reads_difZ r (.rep v)).eq .zero (g.right.mono fun h => by rw [h]; rfl)⟩

theorem fixed {t i} (ht : p.Time t) (hi : IntK i) :
    (Voyage.next p).Fixed ((Voyage.next p).move t (2*K.pi*i)) := by
  obtain ⟨n, ⟨x, rx⟩, e⟩ := ht
  have r : Reads t (x * p.atWorld period) := by
    rcases e with e|e
    · rw [e]
      exact rx.mul h.reads_period
    · exact False.elim ((by karith : (0:ℝ) ≠ 1) (h.late.symm.trans e.1))
  obtain ⟨y, ry⟩ := hi
  let d := (Voyage.next p).move t (2*K.pi*i)
  have g : d.Drift := TS.slide_drift ..
  have m : Reads d (p.atWorld Radio.move x y) := by
    refine (r.div h.a.1 h.a.2.ne_zero).pair (Reads.pair ?_ ?_)
    · exact TS.three ((readsTau.mul ry).sub (h.b.1.mul r)) .zero .zero
    exact TS.three .zero .zero .zero
  constructor
  · intro q hq
    have r := Reads.rep q
    apply ((h.drawF (q := (q.1+d.1, q.2)) hq).reads
      ((r.fst.add m.fst).pair r.snd)).eq ((h.drawF hq).reads r)
    exact h.radio.mono fun c => letI : UIdx := p.world; c.moves_f _ _
  intro z hz
  have r := Reads.rep z
  have nw : Chest (z+d) := ⟨by rw [g.add_p]; exact hz.west, by rw [g.add_p]; exact hz.py,
    by rw [g.add_p]; exact hz.pr, by rw [g.add_y]; exact hz.lat, by rw [g.add_r]; exact hz.rad⟩
  apply ((h.drawA nw).reads (r.add m)).eq ((h.drawA hz).reads r)
  exact (h.radio.and ((r.snd.snd 0).ev_lt .zero (by karith [hz.west.1]))).mono
    fun ⟨c, a⟩ => letI : UIdx := p.world; c.moves_A a _ _

omit [TransferTheory] in
theorem wait : p.wait = 0 := by rw [Port.wait, Port.delay, h.late, zero_mul, zero_mul, sub_self]

omit [TransferTheory] in
theorem swell : p.swell z ⊆ disc 0 z := by
  intro v hv
  have g : Tor.Narrow 0 0 0 (v-z) := by
    unfold Port.swell Port.azimuth at hv
    rwa [h.w, h.wait, h.late, zero_mul] at hv
  exact g.t.pair ((high_pi_iff.mpr (TS.three g.lon g.r g.lat)).pair g.p)

theorem kit : Kit p (Voyage.next p) (p.atWorld raw) where
  toSound := h.toSound
  scale := rfl
  gap := rfl
  bump := rfl
  rawBump := rfl
  ra := h.a.1
  rb := h.b.1
  rs := h.reads_s
  rg := h.reads_gap
  feeA := h.a.2
  feeB := h.b.2
  drawShift _ hq :=
    let t := (h.rateShift hq).tame
    ⟨_, ⟨_, subset_rfl⟩, t.models_shadowZ, t⟩
  drawA _ := h.drawA
  drawQ _ := h.drawQ
  drawF _ := h.drawF
  holShift _ hq := by rw [h.w]; exact (h.rateShift hq).hol_shadowZ
  holA _ hz := (h.rates hz).1.hol_shadowZ.mono h.swell
  holQ _ hz := by rw [h.w]; exact (h.rates hz).2.hol_shadowZ
  holF t c hc := by
    have b : p.fee c = 0 := by rw [Port.fee, h.w, mul_zero, ite_self]
    rw [b, h.wait]
    exact ((h.rateF (q := (t, c)) (by change |c| ≤ _; rw [abs_le]; exact ⟨by karith [hc.1], hc.2⟩)).hol_shadowZ).mono
      (fun _ e => (mem_disc.mp e.1).pair e.2)
  cap _ e := False.elim ((by karith : (0:ℝ) ≠ 1) (h.late.symm.trans e))
  home _ := h.home
  jet _ := h.jet
  fixed _ _ := h.fixed
  costShift _ hq := by rw [h.w]; exact (h.rateShift hq).price_shadowZ mem_disc_self

end Stowed

end
end Future

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
