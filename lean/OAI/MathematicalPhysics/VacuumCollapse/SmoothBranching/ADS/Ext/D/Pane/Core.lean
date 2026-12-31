module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Oven
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.AxisWindow

/-!
# Plane windows

A common calibration for carrier waves used in annular inversion. See ADS `dann`
and F chapter D. Given a `Glass` patch and a phase in its coordinates, we produce
a `Window` for the linearized field equations, with estimates drawn from the fact
that in patch units one is close to plane geometry. In particular:
* small and Lifts change of TT basis (definite rational-square-root recipe);
* fits even if the metric has been changed slightly, at a potentially different
  width;
* for virtual labels with transverse gauge, the principal term has an intrinsic
  expression, independent of boost.

API: `Factory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide E.Place Axis Raw
open E.Elastic.Taylor.Oven (Bench)
open scoped Matrix

section
variable [Zoom]

def cv (v : KV 4) : SW.Vec KC := fun i => v i
def cm (m : KMat 4 4) : KM := Matrix.of fun i j => m i j

/-! ## Pointwise coframe -/

/-- Hypotheses on nominal metric and momentum. -/
structure Straight (b : Bench) : Prop where
  symm : b.g.IsSymm
  flat : High 0 (b.g - Glass.plane)
  ne : b.p 0 ≠ 0
  q : Price 0 b.q
  sq : High 0 (SW.sq b.g⁻¹ b.q)

/-- Pure coframe, for comparison. -/
def pureCo (q : KV 4) : Fin 2 → KV 4 :=
  ![![0,1,0,q 1], ![0,0,1,q 2]]

def purePol (q : KV 4) : Fin 2 → KM :=
  SW.pols fun i => cv (pureCo q i)

/-- Calibration and estimates for the coframe. In particular under the
approximate characteristic condition at any positive price, the coframe
is defined with no extra costs. -/
structure BenchLaw (b : Bench) : Prop where
  setup : b.Setup
  u : Price 0 b.u
  m : Price 0 b.u⁻¹
  k : Low 0 (b.k 3)
  co : Price 0 b.co
  h : Price 0 b.h
  near {t : ℝ} : Price t (SW.sq b.g⁻¹ b.q) →
    Price t (b.u - b.g⁻¹) ∧ Price t (b.u⁻¹ - b.g)
  polar {t : ℝ} : 0 ≤ t → Price t (SW.sq b.g⁻¹ b.q) → Price t (b.g - Glass.plane) →
    ∀ {q₀}, Price t (b.q - q₀) →
      Price t (b.co - pureCo q₀) ∧ Price t (b.h - purePol q₀)

/-! ## Patch geometry -/

structure Plate where
  a : Ann K
  l : Lamp
  g : Glass
  d : ℝ
  w : ℝ

namespace Plate
variable (P : Plate)

structure Ink : Prop where
  regular : P.a.Regular P.w
  lamp : P.l.Clear P.a P.w P.d
  lit : P.g.Lit P.a P.w P.d P.l
  lifts : LiftsOn P.g.port Glass.patch

def chart : KV 4 → KV 4 := P.a.pocketChart ∘ P.g.port

def jac := T.Glide.jac P.chart

def unit := P.g.unit P.a P.l
def M := P.g.metric P.a P.l
def cart : MF := fun x => cm (P.a.gCart x)

/-- Signed volume. -/
def vol (z : KV 4) : K :=
  (P.unit ^ 4)⁻¹ * (P.jac z).det * K.sqrt (-(P.a.gCart (P.chart z)).det)

def sign : K := if 0 < (P.jac 0).det then 1 else -1

def time (u z : K) : K :=
  P.g.stepT P.l u z * P.a.pocketUnit * P.a.red

def angle (u z : K) : K :=
  P.g.stepZ P.l u z * P.a.pocketUnit / 3

/-- Estimates on the changes of variables used for boosts. -/
structure Law : Prop where
  into : Set.MapsTo P.chart Glass.patch P.a.tube
  unit_pos : 0 < P.unit
  unit : Price (1.9*P.d) P.unit
  unit_low : Low (2.1*P.d) P.unit
  chart : Adapted 0 Glass.patch P.chart
  lip {z z' : KV 4} {r : ℝ} : z ∈ Glass.patch → z' ∈ disc 0 z →
    Price r (z' - z) → Price (r + 0.9*P.d) (P.chart z' - P.chart z)
  slide {z} : z ∈ Glass.patch → ∀ u v,
    P.chart (T.Glide.slide u v z) = AxK.shiftT (P.time u v) (AxK.rot (P.angle u v) (P.chart z))
  jac : Adapted 0 Glass.patch P.jac
  jac_slide {z} : z ∈ Glass.patch → ∀ u v,
    P.jac (T.Glide.slide u v z) = AxK.rotM (P.angle u v) * P.jac z
  inv_jac : Adapted 0 Glass.patch (fun z => (P.jac z)⁻¹)
  price_jac : PriceOn Glass.patch (0.9*P.d) P.jac
  price_inv_jac : PriceOn Glass.patch (-(100*P.d)) (fun z => (P.jac z)⁻¹)
  det {z} : z ∈ Glass.patch → (P.jac z).det ≠ 0

  lifts_M : LiftsOn P.M Glass.patch
  symm {z} : z ∈ Glass.patch → (P.M z).IsSymm
  det_M {z} : z ∈ Glass.patch → (P.M z).det < 0
  metric {z} : z ∈ Glass.patch → P.M z = (P.unit ^ 2)⁻¹ • T.Glide.pull P.a.gCart P.chart z
  lifts_vol : LiftsOn P.vol Glass.patch
  hol_vol : Hol P.vol Glass.patch
  price_vol {z} : z ∈ Glass.patch → ExactPrice 0 (P.vol z)
  vol {z} : z ∈ Glass.patch → P.vol z = P.sign * K.sqrt (-(P.M z).det)

end Plate

/-! ## Phase window -/

structure Scene where
  sec : Bool
  φ : KV 4 → K
  n : K
  k : KV 4 → KV 4
  gauge : KV 4 → KV 4
  fee : ℝ
  rate : ℝ
  speed : ℝ
  S : Set (KV 4)
  rail : KV 4 → Option Rail
  socket : KV 4 → KC
  taper : KV 4 → KC

namespace Plate

variable (P : Plate) (s : Scene)

def bench (z : KV 4) : Bench where
  g := P.M z
  p := s.k z

def window : Window where
  secular := s.sec
  fee := s.fee
  rate := s.rate
  speed := s.speed
  S := s.S
  chart := P.chart
  scale := ((P.unit ^ 2)⁻¹ : K)
  e z := KC.phase (s.φ z)
  n := s.n
  k z := cv (s.k z)
  m z := cm (if s.sec then (P.bench s z).u⁻¹ else P.M z)
  u z := cm (if s.sec then (P.bench s z).u else (P.M z)⁻¹)
  p z := cv (s.k z)
  v z := if s.sec then Pi.single 0 1 else cv (s.gauge z)
  vol z := P.vol z
  h z := if s.sec then (P.bench s z).h else 0
  amp _ := 1
  b _ := -1
  rail := s.rail
  socket := s.socket
  taper := s.taper
  fine _ := 1
  fineTT _ := 1

def sq (z : KV 4) : K := SW.sq (P.M z)⁻¹ (s.k z)

/-- Requirements on phase and operator. -/
structure Ready : Prop where
  fee : 0 < s.fee
  rate : 0 ≤ s.rate
  speed : (if s.sec then 2*s.rate else s.rate) + (P.window s).slack ≤ s.speed
  sub : s.S ⊆ Glass.patch
  wide : (P.window s).Wide s.S
  taper : PriceOn s.S (-s.fee) s.taper
  rail : s.sec = true → ∀ z ∈ s.S, ∀ r, s.rail z = some r → r.Good s.fee s.S z
  socket : s.sec = true → ∀ z ∈ s.S, s.rail z = none →
    s.socket z ≠ 0 ∧ Price (-s.fee) (s.socket z)
  n : ExactPrice (-s.speed) s.n
  φ : Adapted 0 Glass.patch s.φ
  k : Adapted 0 Glass.patch s.k
  grad : ∀ z ∈ Glass.patch, ∀ i, difZ s.φ z (Pi.single i 1) = s.n * s.k z i
  virtual : s.sec = false → ∀ z ∈ s.S,
    Price (-s.fee) (s.k z) ∧ Price (-s.fee) (s.gauge z) ∧
    s.k z ⬝ᵥ s.gauge z = 1 ∧ Low s.fee (P.sq s z)
  secular : s.sec = true → ∀ z ∈ Glass.patch,
    Price 0 (s.k z) ∧ s.k z 0 = 1 ∧ Price (P.window s).target (P.sq s z)

variable {P s}

/-- Virtual principal term computed in the original chart.
The gauge choice is the one defined using the local metric and momentum
alone. We can pass a momentum at the point only.
-/
def Intrinsic (P : Plate) (s : Scene) (z : KV 4) : Prop :=
  let w := P.window s
  let x := P.chart z
  let g := P.cart x
  s.gauge z = (P.sq s z)⁻¹ • ((P.M z)⁻¹ *ᵥ s.k z) →
  ∀ (r : SW.Vec KC), w.n • w.p z = (w.jac z)ᵀ *ᵥ r →
    let q := SW.sq g⁻¹ r
    let v := q⁻¹ • (g⁻¹ *ᵥ r)
    q ≠ 0 ∧ q = w.scale * w.n ^ 2 * w.q z ∧
    (∀ y, w.slice y z = w.Y (fun X => SW.cut r v (y X)) z) ∧
    (∀ f, w.principal f z = w.Y
      (fun X => (Raw.vol P.cart x)⁻¹ • SW.virtual g r v q⁻¹ (f X)) z)

/-- Plane accuracy of transport coefficients. -/
def Aligned (P : Plate) (s : Scene) : Prop :=
  let w := P.window s
  ∀ (e : ℝ), 0 < e → e ≤ 0.79*P.d → e ≤ w.target →
  ∀ {q₀}, (∀ z ∈ Glass.patch, Price e (s.k z - q₀)) →
  ∀ z ∈ Glass.patch,
    Price e (w.h z - purePol q₀) ∧
    Price e (w.conn z) ∧
    Price e (w.u z *ᵥ w.p z - cv (Glass.plane *ᵥ q₀))

variable (P s)

structure Ticket : Prop where
  jac (z) : (P.window s).jac z = cm (P.jac z)
  metric : ∀ z ∈ Glass.patch, (P.window s).metric P.cart z = cm (P.M z)
  volume : ∀ z ∈ Glass.patch, (P.window s).volume P.cart z = ↑(P.vol z)
  good : (P.window s).Good
  bounds {c} : s.speed ≤ c → 100*P.d ≤ c → (P.window s).Bounds c
  fits_exact {Λ g} :
    Price (-2*s.rate - s.fee) (Λ / (P.window s).scale) →
    (∀ z ∈ s.S, g (P.chart z) = P.cart (P.chart z)) →
    (P.window s).Fits Λ g
  fits {Λ g} :
    Price (-2*s.rate - s.fee) (Λ / (P.window s).scale) →
    ∀ {r}, 0 ≤ r → (∀ z ∈ s.S, Hol g (disc r (P.chart z))) →
    (∀ z ∈ s.S, Price ((P.window s).target + 2*r + 100*P.d)
      (g (P.chart z) - P.cart (P.chart z))) →
    (P.window s).Fits Λ g
  aligned : s.sec = true → P.Aligned s
  intrinsic : s.sec = false → ∀ z ∈ s.S, P.Intrinsic s z

end Plate

end

/-! ## API -/

class Factory : Prop where
  bench : ∀ [Zoom] {b}, Straight b → BenchLaw b
  arc_bench : ∀ [Zoom] {b : K → Bench}, (∀ t ∈ delta, Straight (b t)) →
    Arc (fun t => (b t).g) → Arc (fun t => (b t).q) →
    Arc (fun t => (b t).u) ∧ Arc (fun t => (b t).u⁻¹) ∧
    Arc (fun t => (b t).co) ∧ Arc (fun t => (b t).h)
  lifts_bench : ∀ [Zoom] {A R : Type} [Reps A R] {b : A → Bench} {D : Set A},
    (∀ t ∈ D, Straight (b t)) →
    LiftsOn (fun t => (b t).g) D → LiftsOn (fun t => (b t).q) D →
    LiftsOn (fun t => (b t).u) D ∧ LiftsOn (fun t => (b t).u⁻¹) D ∧
    LiftsOn (fun t => (b t).co) D ∧ LiftsOn (fun t => (b t).h) D

  plate : ∀ [Zoom] {P : Plate}, P.Ink → P.Law
  ticket : ∀ [Zoom] {P : Plate}, P.Ink → ∀ {s}, P.Ready s → P.Ticket s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane
