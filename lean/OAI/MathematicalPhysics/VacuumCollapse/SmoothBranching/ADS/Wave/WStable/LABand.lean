module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWStableLAPins
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow

/-!
# Tracking through signed bands

Interface to the hyperfinite stability spectral analysis.
This section of the proof corresponds to parts of hstable of the AdS reference. Instead of degenerating spectral
projections over ℂ we use an exact invariant graph in the field K of scales.

Main statements in `TrackTheory`:

* `chart`: convenient sufficient tests for forming the approximate chart.
* `graph`: exact invariant graph exists, finite center matrix.
* `stable`: if the center spectrum stays in the safe strip, we get a metric
  controlling the dynamics (equal to the input ℓ² metric on the tails).
* `exception`: splitting-off of expanding rows for a reality-compatible band,
  with quantitative scale control irrespective of eigenvalue collisions.
* `simultaneous`: metric selection for the nonexceptional bands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open Pins
open scoped ComplexConjugate Matrix

section Data
variable [Zoom]

/-- One signed Hessian band. The generator is `i u Jg`. -/
structure TrackBand (p : Pins) where
  sig : p.V
  s : p.Pin → K
  tail : p.V
  g : p.V → p.V
  u : K

/-- Approximate center coordinates and orthogonal projector onto
a complement ("excited" space). -/
structure TrackChart (p : Pins) (ι : Type) where
  c : ι → p.V
  x : p.V → p.V

/-- Corrected center coordinates and reduced matrix, before multiplying by `i u`. -/
structure TrackGraph (p : Pins) (ι : Type) where
  z : ι → p.V
  d : Matrix ι ι KC

/-- Data extracted from a spectral split: metric G, plus real expanding rows
y with primal seeds seed and evolution matrix A. Changing row coordinates
via P results in rows that pair in an orthonormal basis of graph coefficients.
The corresponding block of the generator is C. -/
structure TrackDial (p : Pins) where
  m : ℕ
  γlo : ℝ
  γhi : ℝ
  y : Fin m → p.V
  seed : Fin m → p.V
  A : Matrix (Fin m) (Fin m) K
  P : Matrix (Fin m) (Fin m) K
  C : Matrix (Fin m) (Fin m) K
  G : p.V → p.V

variable {p : Pins} {ι : Type} [Fintype ι] [DecidableEq ι]

def TrackChart.Excited (c : TrackChart p ι) (v : p.V) : Prop := c.x v = v

structure TrackChart.Real (c : TrackChart p ι) (sharp : p.V → p.V) : Prop where
  c_real (i) : sharp (c.c i) = c.c i
  x_real (v) : sharp (c.x v) = c.x (sharp v)

def TrackDial.row (d : TrackDial p) := p.row d.y

def Supported (P : p.Pin → Prop) (v : p.V) : Prop := ∀ i, v i ≠ 0 → P i

namespace TrackBand
variable (b : TrackBand p)

def J := p.diag b.sig

def rhs (v : p.V) : p.V := (KC.I * b.u) • b.J (b.g v)

def Narrow := Supported fun i => Price 0 (b.s i)

def AtTail := Supported fun i => b.tail i = 1

/-- Reality involution: an anti-unitary flipping the signs. -/
structure Respects (sharp : p.V → p.V) : Prop where
  invol (v) : sharp (sharp v) = v
  ip (v w) : (sharp v).ip (sharp w) = w.ip v
  J (v) : sharp (b.J v) = -b.J (sharp v)
  g (v) : sharp (b.g v) = b.g (sharp v)

/-- Supported outside the radius. -/
def Far (a : ℝ) := Supported fun i => mon (-a) ≤ b.s i

/-- Zero outside the radius. -/
def OffFar (a : ℝ) (v : p.V) : Prop :=
  ∀ i, mon (-a) ≤ b.s i → v i = 0

/-- Gainful commutator with a radial cutoff. -/
structure Cutoff (h : p.V → p.V) (β d c : ℝ) (χ : p.V) : Prop where
  low : b.Far d χ
  high (i) : mon (-c) ≤ b.s i → χ i = 1
  bound : OpBound β (fun v => p.diag χ (h v) - h (p.diag χ v))
  kills (v) : b.OffFar d v → p.diag χ (h v) = h (p.diag χ v)

def Negative (h : p.V → p.V) (v : p.V) : Prop :=
  (v.ip (h v)).re < 0 ∧ Low 0 (v.ip (h v)).re

/-- A modification of `g` that's complex-linear in the tails. -/
structure Modified (h : p.V → p.V) : Prop where
  herm : Herm h
  bound : OpBound 0 h
  gap (a : ℝ) (ha : 0 < a) (v) : b.Far a v → ExactPrice 0 v → Negative h v
  cutoff (a : ℝ) (ha : 0 < a) :
    ∃ β, 0 < β ∧ ∀ d c : ℝ, a < d → d < c → ∃ χ, b.Cutoff h β d c χ
  commutes :
    ∃ a d : ℝ, 0 < a ∧ a < d ∧
      (∀ v, b.OffFar a (b.J (h v) - h (b.J v))) ∧ b.Far d b.tail
  small :
    ∃ β, 0 < β ∧ OpBound β (fun v => b.g v - h v) ∧
      OpBound β (fun v => b.u • (b.g v - h v))
  change_far : ∃ a : ℝ, 0 < a ∧ ∀ v, b.Far a (b.g v - h v)

structure Good : Prop where
  sig (i) : b.sig i = 1 ∨ b.sig i = -1
  tail (i) : b.tail i = 0 ∨ b.tail i = 1
  s_nonneg (i) : 0 ≤ b.s i
  herm : Herm b.g
  bound : OpBound 0 b.g
  price_u : Price (-4) b.u
  modification : ∃ h, b.Modified h

/-! ## Charts -/

def pairing (op : p.V → p.V) (c : ι → p.V) : Matrix ι ι KC :=
  .of fun i j => (c i).ip (op (c j))

def gram (c : ι → p.V) := pairing b.J c

structure Center (c : ι → p.V) : Prop where
  narrow (i) : b.Narrow (c i)
  price (i) : Price (-10) (c i)
  det : (b.gram c).det ≠ 0
  gram_price : Price 0 (b.gram c)
  inverse : Price 0 (b.gram c)⁻¹
  high : High 0 (pairing b.g c)

structure Fits (c : TrackChart p ι) : Prop where
  center : b.Center c.c
  herm : Herm c.x
  idem (v) : c.x (c.x v) = c.x v
  narrow (v) : b.Narrow (v - c.x v)
  span (v : p.V) : ∃ t y, c.Excited y ∧ p.frame c.c t + y = v
  mixed_J (i) : Price 0 (c.x (b.J (c.c i)))
  mixed (i) : High 0 (c.x (b.g (c.c i)))
  gap (v) : c.Excited v → b.Narrow v → ExactPrice 0 v → Negative b.g v

/-- Input criterion using constraints instead of a projector.
No frame or normalization assumptions on the constraint columns. -/
structure Tests (c u : ι → p.V) : Prop where
  center : b.Center c
  narrow (i) : b.Narrow (u i)
  test (v) : p.row u v = 0 → b.Narrow v → ExactPrice 0 v →
    Negative b.g v ∧ (∀ i, Price 0 (v.ip (b.J (c i)))) ∧
      (∀ i, High 0 (v.ip (b.g (c i))))

structure Graph (c : TrackChart p ι) (f : TrackGraph p ι) : Prop where
  center : b.Center f.z
  small (i) : High 0 (f.z i - c.c i)
  excited (i) : c.Excited (f.z i - c.c i)
  high : High 0 f.d
  invariant (i) : b.g (f.z i) = b.J (p.frame f.z (f.d.col i))

def gen (f : TrackGraph p ι) : Matrix ι ι KC := (KC.I * b.u) • f.d

def Safe (f : TrackGraph p ι) : Prop :=
  ∀ (l : KC) (y : ι → KC), y ≠ 0 → b.gen f *ᵥ y = l • y → |l.re| ≤ 0.898

/-! ## Stability conclusions -/

def Stable (r : ℝ) : Prop :=
  ∃ G, Herm G ∧ (∀ x, b.AtTail x → G x = x) ∧
    ∀ x : p.V, x ≠ 0 →
      mon r * x.size ^ 2 < (x.ip (G x)).re ∧
      (x.ip (G x)).re < mon (-r) * x.size ^ 2 ∧
      ((G x).ip (b.rhs x)).re < 0.899 * (x.ip (G x)).re

structure StableWeak (r : ℝ) (G : p.V → p.V) : Prop where
  herm : Herm G
  tail (x) : b.AtTail x → G x = x
  lower (x : p.V) : mon r * x.size ^ 2 ≤ (x.ip (G x)).re
  upper (x : p.V) : (x.ip (G x)).re ≤ mon (-r) * x.size ^ 2
  growth (x) : ((G x).ip (b.rhs x)).re ≤ 0.899 * (x.ip (G x)).re

structure Exception (r : ℝ) (sharp : p.V → p.V) (d : TrackDial p) : Prop where
  lo : 0.901 < d.γlo
  gap : d.γlo < d.γhi
  hi : d.γhi < 0.939
  herm : Herm d.G
  tail (x) : b.AtTail x → d.G x = x
  nonneg (x : p.V) : 0 ≤ (x.ip (d.G x)).re
  lower (x : p.V) :
    mon r * x.size ^ 2 ≤ (x.ip (d.G x)).re + ∑ i, (d.row x i).abs ^ 2
  upper (x : p.V) : (x.ip (d.G x)).re ≤ mon (-r) * x.size ^ 2
  growth (x) : ((d.G x).ip (b.rhs x)).re ≤ algebraMap ℝ K d.γlo * (x.ip (d.G x)).re
  y_real (i) : sharp (d.y i) = d.y i
  y_narrow (i) : b.Narrow (d.y i)
  y_price (i) : Price (-r) (d.y i)
  seed_real (i) : sharp (d.seed i) = d.seed i
  seed_narrow (i) : b.Narrow (d.seed i)
  seed_price (i) : Price (-r) (d.seed i)
  dual (i j) : d.row (d.seed j) i = if i = j then 1 else 0
  evolve (x) : d.row (b.rhs x) = (d.A.map KC.ofK) *ᵥ d.row x
  expanding (x) : algebraMap ℝ K d.γhi * (x ⬝ᵥ x) ≤ x ⬝ᵥ (d.A *ᵥ x)
  price_A : Price (-r) d.A
  price_P : Price (-r) d.P
  price_C : Price (-r) d.C
  price_inv : Price (-r) d.P⁻¹
  det : d.P.det ≠ 0
  diag (i j) : i ≠ j → d.P i j = 0
  change_basis : d.P * d.C = -d.Aᵀ * d.P

structure Scored (f : TrackGraph p ι) (d : TrackDial p)
    (W : Matrix ι (Fin d.m) K) : Prop where
  iso : Wᵀ * W = 1
  intertwine : b.gen f * (W.map KC.ofK) = (W * d.C).map KC.ofK
  link (j) :
    (-KC.I) • b.J (p.frame d.y ((d.P.map KC.ofK).col j)) =
      p.frame f.z ((W.map KC.ofK).col j)

end TrackBand
end Data

/-! ## Proof interfaces -/

/-- Spectral theorem; also the Pins locality commutator estimate. -/
class Pins.ExpansionTheory : Prop where
  spectral [Zoom] {p : Pins} {A : p.V → p.V} (h : Herm A) :
    ∃ U V d, CoOp U V ∧ (∀ x, V (U x) = x) ∧ (∀ x, U (V x) = x) ∧
      (∀ i, conj ((d : p.V) i) = d i) ∧ ∀ x, A (U x) = U (p.diag d x)
  comm [Zoom] {p : Pins} {A B : p.V → p.V} (h : CoOp A B) (ha : OpBound 0 A)
      {m : p.V} (hm : ∀ i, conj (m i) = m i) {b : ℝ}
      (hnear : ∀ i j, A (p.e j) i ≠ 0 → Price b (m i - m j)) :
    OpBound b (fun v => p.diag m (A v) - A (p.diag m v))

open TrackBand

/-- Tracking theorem through finite-center signed Hessian bands.
The compact metric-selection argument in `simultaneous` only needs strict
stability on each fibre, liftability, and masks. -/
class TrackTheory : Prop where
  narrow [Zoom] {p : Pins} {b : TrackBand p} {v : p.V}
      (hb : b.Good) (hv : b.Narrow v) : b.Narrow (b.g v)
  tail_comm [Zoom] {p : Pins} {b : TrackBand p} (hb : b.Good) :
    ∃ β, 0 < β ∧ ∀ v, b.AtTail v → Price 0 v →
      Price β (b.u • (b.g (b.J v) - b.J (b.g v)))
  chart [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c u : ι → p.V} (hb : b.Good) (ht : b.Tests c u) :
    ∃ x, b.Fits ⟨c, x⟩ ∧ ∀ v, x v = v ↔ p.row u v = 0
  mixed [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : TrackChart p ι}
      (hb : b.Good) (hc : b.Fits c) (i : ι) {a : ℝ}
      (test : ∀ v, c.Excited v → b.Narrow v → ExactPrice 0 v →
        Price a (v.ip (b.g (c.c i)))) :
    Price a (c.x (b.g (c.c i)))
  gap [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : TrackChart p ι}
      (hb : b.Good) (hc : b.Fits c) {v} (hv : c.Excited v) (hp : ExactPrice 0 v) :
    Negative b.g v
  sharp_x [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : TrackChart p ι}
      {sharp} (hc : b.Fits c) (hr : b.Respects sharp)
      (h : ∀ v, c.Excited v → c.Excited (sharp v)) (v) :
    sharp (c.x v) = c.x (sharp v)
  graph [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : TrackChart p ι}
      (hb : b.Good) (hc : b.Fits c) : ∃! f, b.Graph c f
  refine_price [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : TrackChart p ι} {f : TrackGraph p ι}
      (hb : b.Good) (hc : b.Fits c) (hf : b.Graph c f)
      {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
      (center : Price a (pairing b.g c.c)) (mixed : ∀ i, Price t (c.x (b.g (c.c i)))) :
    (∀ i, Price (min a t) (f.z i - c.c i)) ∧ Price (min a (2 * t)) f.d
  real [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : TrackChart p ι} {f : TrackGraph p ι}
      (hb : b.Good) (hc : b.Fits c) (hf : b.Graph c f)
      {sharp} (hr : b.Respects sharp) (hcr : c.Real sharp) :
    (∀ i, sharp (f.z i) = f.z i) ∧ (∀ i j, conj (b.gen f i j) = b.gen f i j)
  stable [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : TrackChart p ι} {f : TrackGraph p ι}
      (hb : b.Good) (hc : b.Fits c) (hf : b.Graph c f)
      (hs : b.Safe f) {r : ℝ} (hr : 500 * (Fintype.card ι + 1 : ℝ) ≤ r) :
    b.Stable r
  exception [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : TrackChart p ι} {f : TrackGraph p ι}
      (hb : b.Good) (hc : b.Fits c) (hf : b.Graph c f)
      {sharp} (hr : b.Respects sharp) (hcr : c.Real sharp)
      {r : ℝ} (hradius : 500 * (Fintype.card ι + 1 : ℝ) ≤ r) :
    ∃ d W, b.Exception r sharp d ∧ b.Scored f d W ∧ d.m ≤ Fintype.card ι
  inverse [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : TrackChart p ι}
      (hb : b.Good) (hc : b.Fits c) :
    ∃ Y : p.V → p.V, Herm Y ∧ OpBound 0 Y ∧
      (∀ v, b.Narrow v → b.Narrow (Y v)) ∧ (∀ v, c.Excited (Y v)) ∧
      (∀ v, c.x (b.g (Y v)) = c.x v) ∧ (∀ v, Y (b.g (c.x v)) = c.x v)
  /-- Transfer the expanding-row block with its orthonormal basis to standard parts.
  Nonvanishing in the hypothesis is for those generator eigenvalues with
  real part below -0.9. It is tested after the time rescaling `belt`. -/
  scored_limit [Zoom] {p : Pins} {b : TrackBand p} {ι : Type} [Fintype ι]
      {f : TrackGraph p ι} {r sharp d W}
      (he : b.Exception r sharp d) (hw : b.Scored f d W)
      {belt : K} {B₀} (hB : Shadows (belt • b.gen f) B₀)
      (hn : ∀ (l : KC) (y : ι → KC), y ≠ 0 → b.gen f *ᵥ y = l • y →
        l.re < -0.9 → ¬ Shadows (belt • l) 0) :
    ∃ W₀ C₀, Shadows W W₀ ∧ Shadows (belt • d.C) C₀ ∧ W₀ᵀ * W₀ = 1 ∧
      B₀ * (W₀.map Complex.ofReal) = (W₀ * C₀).map Complex.ofReal ∧ C₀.det ≠ 0
  simultaneous [Zoom] {p q : Pins} (b : q.Pin → TrackBand p)
      (mask : q.V) (hm : ∀ i, mask i = 0 ∨ mask i = 1)
      (ht : LiftsOn (fun i => (b i).tail) {i | mask i = 1})
      (hr : LiftsOn (fun ix : q.Pin × p.V => (b ix.1).rhs ix.2) {ix | mask ix.1 = 1})
      (hb : ∀ i, mask i = 1 → (b i).Good)
      {r : ℝ} (hs : ∀ i, mask i = 1 → (b i).Stable r) :
    ∃ G : q.Pin → p.V → p.V, Lifts (fun ix : q.Pin × p.V => G ix.1 ix.2) ∧
      ∀ i, mask i = 1 → (b i).StableWeak r (G i)

/-! ## Support calculations -/
variable [Zoom] {p : Pins} {b : TrackBand p} {ι : Type}
  {v w : p.V} {a d : ℝ}

namespace Supported
variable {P : p.Pin → Prop}

theorem vanish (h : Supported P v) {i} (hi : ¬ P i) : v i = 0 :=
  of_not_not fun hz => hi (h i hz)

theorem of_vanish (h : ∀ i, ¬ P i → v i = 0) : Supported P v :=
  fun i hv => of_not_not fun hi => hv (h i hi)

theorem zero : Supported P 0 := of_vanish fun _ _ => V.zero_apply _

theorem add (h : Supported P v) (g : Supported P w) : Supported P (v + w) :=
  of_vanish fun _ hi => by rw [V.add_apply, h.vanish hi, g.vanish hi, zero_add]

theorem neg (h : Supported P v) : Supported P (-v) :=
  of_vanish fun _ hi => by rw [V.neg_apply, h.vanish hi, neg_zero]

theorem sub (h : Supported P v) (g : Supported P w) : Supported P (v - w) :=
  sub_eq_add_neg v w ▸ h.add g.neg

theorem smul (h : Supported P v) (z : KC) : Supported P (z • v) :=
  of_vanish fun _ hi => by rw [V.smul_apply, h.vanish hi, mul_zero]

theorem ksmul (h : Supported P v) (a : K) : Supported P (a • v) :=
  v.ksmul a ▸ h.smul _

theorem diag (h : Supported P v) (w) : Supported P (p.diag w v) :=
  of_vanish fun _ hi => by rw [diag_apply, h.vanish hi, mul_zero]

theorem mask (h : Supported P v) (w) : Supported P (p.diag v w) :=
  of_vanish fun _ hi => by rw [diag_apply, h.vanish hi, zero_mul]

theorem sum {s : Finset ι} {u : ι → p.V} (h : ∀ i ∈ s, Supported P (u i)) :
    Supported P (∑ i ∈ s, u i) := by
  apply of_vanish
  intro i hi
  rw [V.sum_apply]
  exact Finset.sum_eq_zero fun j hj => (h j hj).vanish hi

theorem frame [Fintype ι] {u : ι → p.V} (h : ∀ i, Supported P (u i)) (c) :
    Supported P (p.frame u c) := by
  rw [frame_def]
  exact .sum fun i _ => (h i).smul _

theorem J (h : Supported P v) (b : TrackBand p) : Supported P (b.J v) := h.diag _

end Supported

namespace TrackBand

theorem Narrow.offFar (h : b.Narrow v) (ha : 0 < a) : b.OffFar a v := by
  intro i hi
  by_contra hv
  exact not_lt_of_ge (hi.trans (le_abs_self _))
    (price_mon_all_iff.mp (h i hv) _ (neg_neg_of_pos ha))

theorem Good.narrow_iff (h : b.Good) : b.Narrow v ↔ ∀ a, 0 < a → b.OffFar a v := by
  refine ⟨fun hv _ => hv.offFar, fun hoff i hv => price_mon_all_iff.mpr fun q hq => ?_⟩
  rw [abs_of_nonneg (h.s_nonneg i)]
  exact lt_of_not_ge fun hn => hv (hoff (-q) (neg_pos.mpr hq) i (by rwa [neg_neg]))

theorem Far.ip (h : b.Far a v) (g : b.OffFar a w) : v.ip w = 0 :=
  V.ip_disjoint fun i hv => g i (h i hv)

theorem OffFar.ip (h : b.OffFar a v) (g : b.Far a w) : v.ip w = 0 := by
  rw [← V.conj_ip, g.ip h, map_zero]

theorem Narrow.ip (h : b.Narrow v) (ha : 0 < a) (g : b.Far a w) : v.ip w = 0 :=
  (h.offFar ha).ip g

theorem Far.mono (h : b.Far d v) (hle : a ≤ d) : b.Far a v :=
  fun i hi => (mon_strictAnti.antitone (neg_le_neg hle)).trans (h i hi)

theorem OffFar.mono (h : b.OffFar a v) (hle : a ≤ d) : b.OffFar d v :=
  fun i hi => h i ((mon_strictAnti.antitone (neg_le_neg hle)).trans hi)

theorem OffFar.sub (h : b.OffFar a v) (g : b.OffFar a w) : b.OffFar a (v - w) :=
  fun i hi => by rw [V.sub_apply, h i hi, g i hi, sub_zero]

theorem OffFar.add (h : b.OffFar a v) (g : b.OffFar a w) : b.OffFar a (v + w) :=
  fun i hi => by rw [V.add_apply, h i hi, g i hi, add_zero]

theorem OffFar.diag (h : b.OffFar a v) (w) : b.OffFar a (p.diag w v) :=
  fun i hi => by rw [diag_apply, h i hi, mul_zero]

theorem AtTail.diag_eq (h : b.AtTail v) : p.diag b.tail v = v :=
  V.ext fun i => by
    rw [diag_apply]
    by_cases hi : v i = 0
    · rw [hi, mul_zero]
    · rw [h i hi, one_mul]

theorem Good.atTail (h : b.Good) (v) : b.AtTail (p.diag b.tail v) :=
  fun i hv => (h.tail i).resolve_left fun he => hv (by rw [diag_apply, he, zero_mul])

theorem Good.far (h : b.Good) : ∃ a : ℝ, 0 < a ∧ b.Far a b.tail := by
  obtain ⟨_, hh⟩ := h.modification
  obtain ⟨_, _, ha, had, _, hf⟩ := hh.commutes
  exact ⟨_, ha.trans had, hf⟩

theorem AtTail.far (h : b.AtTail v) (g : b.Far a b.tail) : b.Far a v :=
  h.diag_eq ▸ g.mask v

theorem Good.ip_tail (h : b.Good) (hv : b.Narrow v) (hw : b.AtTail w) : v.ip w = 0 := by
  obtain ⟨_, ha, hf⟩ := h.far
  exact hv.ip ha (hw.far hf)

/-! ## Sign algebra -/

@[simp] theorem J_apply (b : TrackBand p) (v i) : b.J v i = b.sig i * v i :=
  diag_apply ..

theorem Good.J (h : b.Good) : Herm b.J := by
  refine .diag_herm fun i => ?_
  rcases h.sig i with hi | hi <;> simp only [hi, map_neg, map_one]

theorem Good.JJ (h : b.Good) (v) : b.J (b.J v) = v := by
  ext i : 1
  rw [J_apply, J_apply]
  rcases h.sig i with hi | hi <;> simp only [hi, neg_mul, one_mul, neg_neg]

theorem Good.J_ip (h : b.Good) (v w) : (b.J v).ip (b.J w) = v.ip w := by
  rw [h.J.ip, h.JJ]

theorem Good.J_size (h : b.Good) (v) : (b.J v).size = v.size := by
  rw [V.size_def, h.J_ip, V.size_def]

theorem Good.J_price (h : b.Good) (hv : Price a v) : Price a (b.J v) :=
  V.price_size_iff.mp ((h.J_size v).symm ▸ hv.size)

theorem Good.J_bound (h : b.Good) : OpBound 0 b.J := fun _ => h.J_price

theorem Good.rhs (h : b.Good) :
    CoOp b.rhs (fun v => conj (KC.I * b.u) • b.g (b.J v)) :=
  (h.J.comp h.herm).smul _

theorem Good.tail_herm (h : b.Good) : Herm (p.diag b.tail) := by
  refine .diag_herm fun i => ?_
  rcases h.tail i with hi | hi <;> simp only [hi, map_zero, map_one]

namespace Respects
variable {sharp : p.V → p.V}

theorem size (h : b.Respects sharp) (v) : (sharp v).size = v.size := by
  rw [V.size_def, h.ip, V.size_def]

theorem val (h : b.Respects sharp) (v) : valZ (sharp v) = valZ v := by
  rw [← V.valZ_size, h.size, V.valZ_size]

theorem transpose (h : b.Respects sharp) (v w) : (sharp v).ip w = (sharp w).ip v := by
  simpa only [h.invol] using h.ip v (sharp w)

variable [GenericTheory]

theorem map_add (h : b.Respects sharp) (v w) : sharp (v + w) = sharp v + sharp w :=
  V.ext_ip' fun u => by
    rw [h.transpose, V.ip_add, V.add_ip, h.transpose v u, h.transpose w u]

theorem map_smul (h : b.Respects sharp) (z : KC) (v) : sharp (z • v) = conj z • sharp v :=
  V.ext_ip' fun _ => by
    rw [h.transpose, V.ip_smul, V.smul_ip, h.transpose v, starRingEnd_self_apply]

theorem map_ksmul (h : b.Respects sharp) (a : K) (v) : sharp (a • v) = a • sharp v := by
  rw [V.ksmul, h.map_smul, KC.conj_ofK, V.ksmul]

def lin (h : b.Respects sharp) : p.V →ₗ[K] p.V := ⟨⟨_, h.map_add⟩, h.map_ksmul⟩

theorem map_neg (h : b.Respects sharp) (v) : sharp (-v) = -sharp v := h.lin.map_neg _
theorem map_sub (h : b.Respects sharp) (v w) : sharp (v - w) = sharp v - sharp w :=
  h.lin.map_sub ..

theorem map_sum (h : b.Respects sharp) (s : Finset ι) (f : ι → p.V) :
    sharp (∑ i ∈ s, f i) = ∑ i ∈ s, sharp (f i) :=
  _root_.map_sum h.lin ..

theorem frame [Fintype ι] (h : b.Respects sharp) (f : ι → p.V) (c) :
    sharp (p.frame f c) = p.frame (fun i => sharp (f i)) (star c) := by
  rw [frame_def, h.map_sum, frame_def]
  exact Finset.sum_congr rfl fun _ _ => h.map_smul ..

theorem real_frame [Fintype ι] (h : b.Respects sharp) {f : ι → p.V}
    (hf : ∀ i, sharp (f i) = f i) (c : ι → K) :
    sharp (p.frame f (fun i => c i)) = p.frame f (fun i => c i) := by
  rw [h.frame, funext hf]
  exact congrArg _ (funext fun _ => KC.conj_ofK _)

theorem rhs (h : b.Respects sharp) (v) : sharp (b.rhs v) = b.rhs (sharp v) := by
  rw [TrackBand.rhs, h.map_smul, h.J, h.g, TrackBand.rhs]
  rw [map_mul, KC.conj_I, KC.conj_ofK, neg_mul, neg_smul, smul_neg, neg_neg]

end Respects

theorem Stable.mono (h : b.Stable a) (hle : a ≤ d) : b.Stable d := by
  obtain ⟨G, hg, ht, hx⟩ := h
  refine ⟨_, hg, ht, fun x hn => ?_⟩
  obtain ⟨lo, up, g⟩ := hx x hn
  exact ⟨(mul_le_mul_of_nonneg_right (mon_strictAnti.antitone hle) (sq_nonneg _)).trans_lt lo,
    up.trans_le (mul_le_mul_of_nonneg_right (mon_strictAnti.antitone (neg_le_neg hle))
      (sq_nonneg _)), g⟩

end TrackBand

/-! ## Columns -/

namespace CoOp
variable [GenericTheory] {q : Pins} {A : p.V → q.V} {B : q.V → p.V}

theorem isLinearMap (h : CoOp A B) : IsLinearMap KC A := ⟨h.map_add, h.map_smul⟩

omit [GenericTheory] in
theorem map_row (h : CoOp A B) (w : ι → q.V) (x) :
    q.row w (A x) = p.row (fun i => B (w i)) x :=
  funext fun _ => (h.symm.ip ..).symm

theorem row_map_frame [Fintype ι] {κ : Type} (h : CoOp A B) (z : κ → q.V) (w : ι → p.V) (t) :
    q.row z (A (p.frame w t)) = q.gram z (fun i => A (w i)) *ᵥ t := by
  rw [h.map_frame, row_frame]

variable {A B : p.V → p.V}

theorem pairing_mulVec [Fintype ι] (h : CoOp A B) (z : ι → p.V) (t) :
    pairing A z *ᵥ t = p.row z (A (p.frame z t)) :=
  (h.row_map_frame ..).symm

omit [GenericTheory] in
theorem pairing (h : Herm A) (z : ι → p.V) : (pairing A z)ᴴ = pairing A z :=
  Matrix.ext fun _ _ => (V.conj_ip ..).trans (h.ip ..)

theorem idem_size (h : Herm A) (hi : ∀ x, A (A x) = A x) (x) : (A x).size ≤ x.size := by
  have ho : (A x).ip (x - A x) = 0 := by rw [h.ip, h.map_sub, hi, sub_self, V.ip_zero]
  rw [← sq_le_sq₀ (V.size_nonneg _) x.size_nonneg]
  have hpy := V.pythagoras ho
  rw [add_sub_cancel] at hpy
  exact hpy.symm ▸ le_add_of_nonneg_right (sq_nonneg _)

theorem idem_bound (h : Herm A) (hi : ∀ x, A (A x) = A x) : OpBound 0 A :=
  fun _ hx => V.price_size_iff.mp (hx.size.of_le (V.size_nonneg _) (h.idem_size hi _))

end CoOp

namespace TrackBand
variable {c : TrackChart p ι} {f : TrackGraph p ι}

theorem Good.gram (hb : b.Good) (z : ι → p.V) : (b.gram z)ᴴ = b.gram z :=
  hb.J.pairing _

variable [Fintype ι] [DecidableEq ι]

theorem Fits.x_narrow (h : b.Fits c) (hv : b.Narrow v) : b.Narrow (c.x v) :=
  sub_sub_cancel v (c.x v) ▸ hv.sub (h.narrow v)

theorem Fits.excited (h : b.Fits c) (v) : c.Excited (c.x v) := h.idem v

theorem Fits.ip (h : b.Fits c) (hv : c.Excited v) (y) : v.ip (c.x y) = v.ip y := by
  rw [← h.herm.ip, hv]

theorem Fits.ip' (h : b.Fits c) (hv : c.Excited v) (y) : (c.x y).ip v = y.ip v := by
  rw [h.herm.ip, hv]
variable [GenericTheory]

theorem Fits.bound (h : b.Fits c) : OpBound 0 c.x := h.herm.idem_bound h.idem

theorem Fits.zero (h : b.Fits c) : c.Excited 0 := h.herm.map_zero

theorem Fits.add (h : b.Fits c) (hv : c.Excited v) (hw : c.Excited w) :
    c.Excited (v + w) := by rw [TrackChart.Excited, h.herm.map_add, hv, hw]

theorem Fits.sub (h : b.Fits c) (hv : c.Excited v) (hw : c.Excited w) :
    c.Excited (v - w) := by rw [TrackChart.Excited, h.herm.map_sub, hv, hw]

theorem Fits.smul (h : b.Fits c) (hv : c.Excited v) (z : KC) :
    c.Excited (z • v) := by rw [TrackChart.Excited, h.herm.map_smul, hv]

theorem Fits.ksmul (h : b.Fits c) (hv : c.Excited v) (a : K) :
    c.Excited (a • v) := by rw [TrackChart.Excited, h.herm.map_ksmul, hv]

theorem Fits.frame {κ : Type} [Fintype κ] (h : b.Fits c)
    {z : κ → p.V} (hz : ∀ i, c.Excited (z i)) (t) :
    c.Excited (p.frame z t) := by
  rw [TrackChart.Excited, h.herm.map_frame, (funext hz)]

omit [DecidableEq ι] in
theorem Good.gram_mulVec (hb : b.Good) (z : ι → p.V) (t) :
    b.gram z *ᵥ t = p.row z (b.J (p.frame z t)) :=
  hb.J.pairing_mulVec ..

theorem Center.coords {z : ι → p.V} (hz : b.Center z) (hb : b.Good) (t) :
    (b.gram z)⁻¹ *ᵥ p.row z (b.J (p.frame z t)) = t := by
  rw [← hb.gram_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hz.det.isUnit,
    Matrix.one_mulVec]

theorem Center.injective {z : ι → p.V} (hz : b.Center z) (hb : b.Good) :
    Function.Injective (p.frame z) :=
  fun s t he => (hz.coords hb s).symm.trans (by rw [he, hz.coords hb])

theorem Graph.row_repr (hf : b.Graph c f) (hb : b.Good) (i) :
    p.row f.z (b.g (f.z i)) = b.gram f.z *ᵥ f.d.col i := by
  rw [hb.gram_mulVec, hf.invariant]

theorem Graph.pairing (hf : b.Graph c f) (hb : b.Good) :
    pairing b.g f.z = b.gram f.z * f.d :=
  Matrix.ext fun i j => congrFun (hf.row_repr hb j) i

theorem Graph.self (hf : b.Graph c f) (hb : b.Good) :
    f.dᴴ * b.gram f.z = b.gram f.z * f.d := by
  have h := hb.herm.pairing f.z
  rwa [hf.pairing hb, Matrix.conjTranspose_mul, hb.gram] at h

theorem Graph.eqn (hf : b.Graph c f) (hb : b.Good) (t) :
    b.g (p.frame f.z t) = b.J (p.frame f.z (f.d *ᵥ t)) := by
  rw [hb.herm.map_frame, ← frame_mix, hb.J.map_frame]
  exact congrArg (fun z => p.frame z t) (funext hf.invariant)

theorem Graph.rhs (hf : b.Graph c f) (hb : b.Good) (t) :
    b.rhs (p.frame f.z t) = p.frame f.z (b.gen f *ᵥ t) := by
  rw [TrackBand.rhs, hf.eqn hb, hb.JJ, gen, Matrix.smul_mulVec, frame_smul]

omit [GenericTheory] in
theorem Graph.price_gen (hf : b.Graph c f) (hb : b.Good) :
    Price (-4) (b.gen f) := by
  unfold gen
  zprice [hb.price_u, hf.high]

theorem Graph.row (hf : b.Graph c f) (hb : b.Good) (x) :
    p.row f.z (b.J (b.rhs x)) = (-(b.gen f)ᴴ) *ᵥ p.row f.z (b.J x) := by
  rw [TrackBand.rhs, hb.J.map_smul, hb.JJ, row_smul, hb.herm.map_row,
    gen, Matrix.conjTranspose_smul, KC.star_def, map_mul, KC.conj_I, KC.conj_ofK,
    neg_mul, neg_smul, neg_neg, Matrix.smul_mulVec]
  rw [← row_mix, hb.J.map_row]
  congr 2
  exact funext hf.invariant

end TrackBand

namespace TrackBand
variable [GenericTheory]

theorem Good.flux (hb : b.Good) (v w) :
    (b.rhs v).ip (b.J w) = -v.ip (b.J (b.rhs w)) := by
  rw [TrackBand.rhs, TrackBand.rhs, V.smul_ip, hb.J_ip, hb.J.map_smul, hb.JJ, V.ip_smul, hb.herm.ip]
  rw [map_mul, KC.conj_I, KC.conj_ofK, neg_mul, neg_mul]

omit [GenericTheory] in
theorem Good.energy (hb : b.Good) (v w) :
    (b.rhs v).ip (b.g w) = -v.ip (b.g (b.rhs w)) := by
  rw [← hb.herm.ip v, TrackBand.rhs, TrackBand.rhs, V.smul_ip, hb.J.ip, V.ip_smul,
    map_mul, KC.conj_I, KC.conj_ofK, neg_mul, neg_mul]

/-- Off the imaginary axis both quadratic forms are null. -/
theorem Good.null (hb : b.Good) {l : KC} (hl : l.re ≠ 0) (h : b.rhs v = l • v) :
    v.ip (b.J v) = 0 ∧ v.ip (b.g v) = 0 := by
  have key {a : KC} (ha : conj l * a = -(l * a)) : a = 0 := by
    have sum : conj l + l ≠ 0 := by
      intro he
      have e := congrArg KC.re he
      rw [KC.add_re, KC.conj_re, KC.zero_re, ← two_mul] at e
      exact mul_ne_zero two_ne_zero hl e
    exact (mul_eq_zero.mp (show (conj l + l) * a = 0 by rw [add_mul, ha, neg_add_cancel]))
      |>.resolve_left sum
  have hu := hb.flux v v
  have hw := hb.energy v v
  rw [h, V.smul_ip] at hu hw
  rw [hb.J.map_smul, V.ip_smul] at hu
  rw [hb.herm.map_smul, V.ip_smul] at hw
  exact ⟨key hu, key hw⟩

theorem Graph.eigen [Fintype ι] [DecidableEq ι]
    {c : TrackChart p ι} {f : TrackGraph p ι}
    (hf : b.Graph c f) (hb : b.Good) {l : KC} {y} (he : b.gen f *ᵥ y = l • y) :
    b.rhs (p.frame f.z y) = l • p.frame f.z y := by
  rw [hf.rhs hb, he, frame_smul]

end TrackBand

/-! ## Quadratic form estimates -/

def quad (G : p.V → p.V) (x : p.V) := (x.ip (G x)).re

variable {G : p.V → p.V}

@[simp] theorem quad_zero : quad G 0 = 0 := by rw [quad, V.zero_ip, KC.zero_re]

namespace CoOp

theorem conj_ip (h : Herm G) (x y : p.V) : conj (x.ip (G y)) = y.ip (G x) := by
  rw [V.conj_ip, h.ip]

theorem cross (h : Herm G) (x y : p.V) : (x.ip (G y)).re = (y.ip (G x)).re := by
  rw [← h.conj_ip, KC.conj_re]

theorem real (h : Herm G) (x : p.V) : x.ip (G x) = quad G x := by
  refine KC.ext (KC.ofK_re _).symm ?_
  have e := congrArg KC.im (h.conj_ip x x)
  rw [KC.conj_im] at e
  rw [KC.ofK_im]
  exact neg_eq_self.mp e

variable [GenericTheory]

theorem quad_add (h : Herm G) (x y) :
    quad G (x + y) = quad G x + 2 * (x.ip (G y)).re + quad G y := by
  simp only [quad, h.map_add, V.add_ip, V.ip_add, KC.add_re]
  rw [h.cross y x, two_mul, ← add_assoc, ← add_assoc]

theorem quad_neg (h : Herm G) (x) : quad G (-x) = quad G x := by
  rw [quad, h.map_neg, V.neg_ip, V.ip_neg, neg_neg, quad]

theorem quad_sub (h : Herm G) (x y) :
    quad G (x - y) = quad G x - 2 * (x.ip (G y)).re + quad G y := by
  rw [sub_eq_add_neg, h.quad_add, h.quad_neg, h.map_neg, V.ip_neg, KC.neg_re,
    mul_neg, ← sub_eq_add_neg]

theorem quad_ksmul (h : Herm G) (z : K) (x) :
    quad G (z • x) = z ^ 2 * quad G x := by
  rw [quad, h.map_ksmul, V.ksmul_ip, V.ip_ksmul, ← mul_assoc, ← KC.ofK_mul, ← KC.smul_def,
    KC.smul_re, pow_two, quad]

theorem cs (h : Herm G) (hg : ∀ x, 0 ≤ quad G x) (x y : p.V) :
    (x.ip (G y)).re ^ 2 ≤ quad G x * quad G y := by
  have hd : discrim (quad G x) (2 * (x.ip (G y)).re) (quad G y) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have e := hg (t • x + y)
    rw [h.quad_add, h.quad_ksmul, V.ksmul_ip, ← KC.smul_def, KC.smul_re,
      mul_comm (t ^ 2), mul_comm t, ← mul_assoc, pow_two] at e
    exact e
  unfold discrim at hd
  linear_combination hd / 4

theorem psd_le (h : Herm G) (hg : ∀ x, 0 ≤ quad G x) {k : K} (hk : 0 ≤ k)
    (hu : ∀ x, quad G x ≤ k * x.size ^ 2) (x) :
    (G x).size ≤ k * x.size := by
  by_cases he : G x = 0
  · rw [he, V.size_zero]
    exact mul_nonneg hk x.size_nonneg
  have hle := (h.cs hg (G x) x).trans
    (mul_le_mul (hu _) (hu _) (hg _) (mul_nonneg hk (sq_nonneg _)))
  rw [← V.sq_size, mul_comm k ((G x).size ^ 2), mul_assoc, ← mul_assoc k,
    ← pow_two k, ← mul_pow, pow_two ((G x).size ^ 2)] at hle
  exact le_of_sq_le_sq (le_of_mul_le_mul_left hle
    (pow_pos ((G x).size_pos.mpr he) _)) (mul_nonneg hk x.size_nonneg)

theorem psd_bound (h : Herm G) (hg : ∀ x, 0 ≤ quad G x)
    (hu : ∀ x, quad G x ≤ mon a * x.size ^ 2) :
    OpBound a G := by
  intro x hx
  have hp := ((Price.mon a).mul hx.size).of_le (V.size_nonneg _)
    (h.psd_le hg (mon_pos a).le hu x)
  rw [add_zero] at hp
  exact V.price_size_iff.mp hp

end CoOp

namespace TrackBand

theorem StableWeak.nonneg (h : b.StableWeak a G) (x) : 0 ≤ quad G x :=
  (mul_nonneg (mon_pos _).le (sq_nonneg _)).trans (h.lower x)

variable [GenericTheory]

theorem StableWeak.bound (h : b.StableWeak a G) : OpBound (-a) G :=
  h.herm.psd_bound h.nonneg h.upper

variable {sharp : p.V → p.V} {r : TrackDial p}

theorem Exception.bound (h : b.Exception a sharp r) : OpBound (-a) r.G :=
  h.herm.psd_bound h.nonneg h.upper

/-- The metric dominates the physical tails, even in the case of expanding rows. -/
theorem Good.dominate (hb : b.Good) (h : Herm G) (hg : ∀ x, 0 ≤ quad G x)
    (ht : ∀ x, b.AtTail x → G x = x) (x) :
    (p.diag b.tail x).size ^ 2 ≤ quad G x := by
  let y := p.diag b.tail x
  have hy := hb.atTail x
  have hip : y.ip y = x.ip y := (hb.tail_herm.ip x y).trans
    (congrArg (x.ip ·) hy.diag_eq)
  have hle := hg (x - y)
  rw [h.quad_sub, quad, quad, ht y hy, ← hip, two_mul, ← sub_sub, sub_add_cancel] at hle
  exact y.sq_size ▸ sub_nonneg.mp hle

theorem StableWeak.dominate (h : b.StableWeak a G) (hb : b.Good) (x) :
    (p.diag b.tail x).size ^ 2 ≤ quad G x :=
  hb.dominate h.herm h.nonneg h.tail x

theorem Exception.dominate (h : b.Exception a sharp r) (hb : b.Good) (x) :
    (p.diag b.tail x).size ^ 2 ≤ quad r.G x :=
  hb.dominate h.herm h.nonneg h.tail x

end TrackBand

theorem CoOp.comm [Pins.ExpansionTheory] {A B : p.V → p.V}
    (h : CoOp A B) (ha : OpBound 0 A)
    {m : p.V} (hm : ∀ i, conj (m i) = m i)
    (hnear : ∀ i j, A (p.e j) i ≠ 0 → Price a (m i - m j)) :
    OpBound a (fun v => p.diag m (A v) - A (p.diag m v)) :=
  Pins.ExpansionTheory.comm h ha hm hnear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
