module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core

/-!
# Tape widths and hard sectors, final splitting

Part of ADS demit. At the splitting station we work with parameters
supporting actual spectral calculations in the effective equations.

* `Braid` fields in Cartesian coordinates. On the tape we use the
  two clock parameters **passive**, in addition to the sky.
  On the annulus we can read them **actively**, on chosen sheets.
  In addition, Fourier project in the *axial* sky component. `Trail`
  is a scalar tape test in these terms, restricting allowed letters
  and gauging regularity after stripping a phase for the letter; in
  particular, it handles the case of no axial oscillation.
* `ClockHard`, `AxHard` sectors of increments. These are on
  a more specific band, and have tensor covariance.
* The second of these sectors (nonzero axial oscillation) has a
  simpler description for solving. Per clause we have specific
  sheets and a specific Penrose chart. In these coordinates and
  after boost and removing primary oscillation, simply use the
  amplitude function of six variables: `OnAir`, `Amp`.
  In particular, there is no fiber Z parameter.
* `CodecTheory`: sector rules, and Fourier/geometric dictionary
  between that axial sector and these simpler amplitudes.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

namespace SetUp

variable (p : SetUp)

/-! ## Linear equations -/

/-- Fixed venue: on work this is independent of sky. -/
abbrev house : MF := p.s.venue 0

def L (f : Braid) : Braid := fun k => Raw.L p.s.Λ p.house (f k)

/-- Cost for encoding/decoding. -/
abbrev freight : ℝ := p.t.f * Design.c 40

def ROI (q : ℝ) (f : Braid) : Prop :=
  ∀ k X, X ∈ p.b.roi → Price q (f k X)

def Div (q : ℝ) (f : Braid) : Prop :=
  ∀ k X, X ∈ p.b.roi → Price q (Raw.div p.house (f k) X)

/-- Fixed-frequency projection in axial rotation. -/
def orbit (f : Braid) (τ v : K) (r : KV 2) (j : K) : MF :=
  fun X => Matrix.of fun i l =>
    fourierCoeffZ (fun u : K => f (Pict.key r ![τ,2*K.pi*u,v]) X i l) j

/-! ## Nodes and probes -/

/-- Coordinates of an observation: clock values (ξ,η), (τ,v) and
point q (T,Z,x,Y). These are to be used in the pocket band. -/
abbrev Spot := KV 2 × KV 2 × K4

namespace Spot

variable (n : Spot)
abbrev ξ := n.1 0
abbrev η := n.1 1
abbrev τ := n.2.1 0
abbrev v := n.2.1 1
abbrev q := n.2.2

end Spot

def starPt (n : Spot) := starPoint p.t.b n.q n.τ

def clock (q : K4) : KV 2 := ![p.t.l.χ q, p.S.ν q]

def shift (n : Spot) : KV 2 := n.1 - p.clock (p.starPt n)

def keyAt (n : Spot) (u : K) : Key Feed :=
  Pict.key (p.shift n) ![n.τ, 2*K.pi*u, n.v]

def pocket (f : Braid) (n : Spot) : KM :=
  f (p.keyAt n 0) (p.t.b.pocketChart n.q)

/-- Observation width. `r` is radial depth cost *before*
adding the envelope fee. -/
def boxAt (r : ℝ) (n : Spot) : Set Spot :=
  let w := width p.t.y
  box ![w, width₂ p.t.y] n.1 ×ˢ
    (box ![2*time p.t.y, time p.t.y] n.2.1 ×ˢ
      box ![time p.t.y, time p.t.y, r + w, p.t.db + w] n.q)

/-- Main band for the tape, including a negative-depth window.
The tapered fan floor applies here. -/
def Shelf (q : K4) : Prop :=
  p.scene.wake (q 2) (q 3) ∧ Frame.within (2*p.t.L) (q 2)

def bandFee (q : K4) : ℝ := p.t.floorPrice p.t.L (q 2) (q 3)

abbrev cone (n : Spot) : Set Spot := p.boxAt (p.bandFee n.q) n

/-- Where the clock parameters may be in use. -/
def Porch (q : K4) : Prop := p.t.d.Ap p.t.b 539 (q 3)

/-- Inner band for hard work. -/
def Core (q : K4) : Prop :=
  p.scene.workX (q 2) ∧ p.scene.wake (q 2) (q 3) ∧ p.Porch q

/-- Width on the porch (full fan floor). -/
abbrev zone : Spot → Set Spot := p.boxAt (2*p.t.db)

/-! ## Scalar tape condition -/

abbrev Thread := Key Feed × K4 → KC

def entry (f : Braid) (i j : Fin 4) : Thread :=
  fun z => f z.1 z.2 i j

def color (f : Thread) (j : K) (n : Spot) : KC :=
  fourierCoeffZ (fun u => f (p.keyAt n u, p.t.b.pocketChart n.q)) j

def here (n : Spot) (a : p.S.Letter) : Prop :=
  a.Here p.t.y n.ξ n.η (p.starPt n)

def sound (a : p.S.Letter) (n : Spot) : K :=
  a.theme p.t.y n.ξ n.η (p.starPt n)

def strip (f : Thread) (a : p.S.Letter) (n : Spot) : KC :=
  KC.wave (-p.sound a n) * p.color f a.ax n

/-- Sheet adjustment in clock variables and in Y. At fixed sky
and Cartesian point this preserves reading periodic tape fields.
(This doesn't deal with *axial* deck ambiguity, which we will
handle separately in coding.) -/
def deck (n : Spot) (i : KV 2) (v : K) : Spot :=
  (n.1+i, n.2.1, n.q + Pi.single 3 (p.t.b.a * v))

/-- The frequency is allowed at this spot, using some sheet. -/
def Allowed (A : p.Badge) (n : Spot) (j : K) : Prop :=
  ∃ a ∈ A, a.ax = j ∧
    ∃ i v, CartInt i ∧ Turn v ∧ p.here (p.deck n i v) a

/-- Test at a prescribed badge of letters.

The pointwise spectral test, and the strip test near any point of
incidence (the test is on a whole box); both include the zero axial
frequency. -/
structure Trail (A : p.Badge) (f : Thread) : Prop where
  lifts : Lifts f
  period {q} : p.Shelf q → ∀ a r, ∀ {u}, CartInt u →
    f (Pict.key (r+u) a,p.t.b.pocketChart q) = f (Pict.key r a,p.t.b.pocketChart q)
  beat {q} : p.Shelf q → ∀ {b}, p.scene.beat b → ∀ r a,
    f (Pict.key r (b+a),p.t.b.pocketChart q) = f (Pict.key r a,p.t.b.pocketChart q)
  outer {q} : p.Shelf q → ¬ p.Porch q → ∀ a r r',
    f (Pict.key r a,p.t.b.pocketChart q) = f (Pict.key r' a,p.t.b.pocketChart q)
  allowed {n : Spot} {j} :
    p.Shelf n.q → IntK j → p.color f j n ≠ 0 → p.Allowed A n j
  hol {n : Spot} {a} :
    p.Shelf n.q → p.here n a → Hol (p.strip f a) (p.cone n)

def Uses (A : p.Badge) (f : Braid) : Prop :=
  ∀ i j, p.Trail A (entry f i j)

/-! ## Hard sectors -/

/-- Entry for the hard sectors of density or metric increments. -/
structure Tone (f : Braid) : Prop where
  lifts : Lifts (Function.uncurry f)
  bounded : ∃ q, Price q f
  symm : Symm f
  sync : Pict.Sync p.scene f
  support (k X) : f k X ≠ 0 → X ∈ p.t.b.pocketChart '' {q|p.Core q}
  period (a r) {u} : CartInt u → f (Pict.key (r+u) a) = f (Pict.key r a)

/-- Pure clock sector (zero axial, zero passive mean). -/
structure ClockHard (f : Braid) : Prop extends p.Tone f where
  still (τ v ζ ζ' r) : f (Pict.key r ![τ,ζ,v]) = f (Pict.key r ![τ,ζ',v])
  mean (a X i j) : fourierCoeffZ (fun r : KV 2 => f (Pict.key r a) X i j) 0 = 0
  hol {n : Spot} : p.Core n.q → Hol (p.pocket f) (p.zone n)

/-- Pure nonzero-axial sector. -/
structure AxHard (f : Braid) : Prop extends p.Tone f where
  mean (τ v r) : orbit f τ v r 0 = 0
  uses : p.Uses Set.univ f

/-! ## Boosted amplitudes -/

/-- Six amplitude coordinates: pocket T, spectator v, clocks ξ,η,
chart X,s. -/
abbrev Air := KV 6
abbrev Amp := p.S.Clause → Air → KM

def plate (y : K) : Pane.Plate :=
  ⟨p.t.b,p.t.l,p.C.glass y,p.t.db,p.t.w⟩

abbrev stagePlate (c : p.S.Clause) := p.plate (p.C.eye (p.S.ray c))
abbrev pane (c : p.S.Clause) := p.C.pane (p.S.ray c)

def stub (w : Air) : K4 := ![0,0,w 4,w 5]

def air (c : p.S.Clause) (v ξ η : K) (z : K4) : Air :=
  ![((p.pane c).port z) 0,v,ξ,η,z 2,z 3]

/-- A site for sampling the hard axial amplitude. -/
def Site (c : p.S.Clause) (ξ η : K) (z : K4) : Prop :=
  z ∈ Glass.patch ∧ p.scene.workX (((p.pane c).port z) 2) ∧ p.S.Live p.t.y c ξ η z

def OnAir (c : p.S.Clause) (w : Air) : Prop :=
  p.Site c (w 2) (w 3) (stub w)

/-- Joint deck in pocket T and the spectator. -/
def refrain (t v : K) : Prop :=
  Round p.t.y.time.inherited p.t.y.time.slow v (t*p.t.b.pocketUnit*p.t.b.red)

def humid : Fin 6 → ℝ :=
  ![time p.t.y,time p.t.y,width p.t.y,width₂ p.t.y,width p.t.y,width p.t.y]

/-- Strip the amplitude of its *secondary* phase as well. -/
def vent (A : p.Amp) (c : p.S.Clause) (w : Air) : KM :=
  KC.wave (-p.S.secondary p.t.y c (w 3) (stub w)) • A c w

structure Packed (A : p.Amp) : Prop where
  lifts : Lifts (Function.uncurry A)
  bounded : ∃ q, Price q A
  symm (c w) : (A c w).IsSymm
  support (c w) : A c w ≠ 0 → p.OnAir c w
  refrain {t v} : p.refrain t v → ∀ c w, A c (w + ![t,v,0,0,0,0]) = A c w
  period {c} : p.S.atTx c = none → ∀ w, ∀ {i}, IntK i →
    A c (w + Pi.single 3 i) = A c w
  hol (c w) : Hol (p.vent A c) (box p.humid w)

def Pair (A B : p.Amp) : Prop :=
  ∀ c w i j, conj (A c w i j) = B (p.S.flip c) w i j

def AirROI (q : ℝ) (A : p.Amp) : Prop :=
  ∀ c w, (p.stagePlate c).chart (stub w) ∈ p.b.roi → Price q (A c w)

/-- When using a badge. -/
def Targets (D : p.Badge) (A : p.Amp) : Prop :=
  ∀ c, A c ≠ 0 → Stage.Letter.ink c ∈ D

def localKey (c : p.S.Clause) (ξ η : K) (z : K4) : KV 2 :=
  ![ξ,η] - p.clock ((p.pane c).port z)

def primary (c : p.S.Clause) (r : KV 2) (z : K4) : K :=
  (p.S.phase c).base z + (p.S.phase c).k * r 0

inductive Role
  | metric | source

def boost (i : Role) (P : Pane.Plate) (z : K4) (m : KM) : KM :=
  let J := Pane.cm (P.jac z)
  match i with
  | .metric => (↑((P.unit ^ 2)⁻¹) : KC) • (Jᵀ * m * J)
  | .source => J.det • (J⁻¹ * m * (J⁻¹)ᵀ)

/-- Read at a site, demodulating the primary phase. -/
def read (i : Role) (f : Braid) (c : p.S.Clause) (v ξ η : K) (z : K4) : KM :=
  let P := p.stagePlate c
  let r := p.localKey c ξ η z
  (KC.wave (p.primary c r z))⁻¹ • boost i P z
    (orbit f 0 v r (p.S.ax c) (P.chart z))

/-- Canonical representative site at pocket fiber Z=0. -/
def site (c : p.S.Clause) (w : Air) : K4 :=
  let g := p.pane c
  g.back (Theater.slice g (w 0) 0 (w 4) (w 5))

/-- Code: boosted amplitude table obtained from the field. -/
def code (i : Role) (f : Braid) : p.Amp :=
  fun c w => if p.OnAir c w then p.read i f c (w 1) (w 2) (w 3) (p.site c w) else 0

abbrev codeY := p.code .metric
abbrev codeF := p.code .source

/-! ## Interface -/

structure Sector (P : Braid → Prop) : Prop where
  width {f} : P f → Width p.t.F75 f
  fresh {f} : P f → Fresh p.scene f
  zero : P 0
  add {f g} : P f → P g → P (f+g)
  sub {f g} : P f → P g → P (f-g)
  closed {f} : (∀ q, ∃ g, P g ∧ Price q (f-g)) → P f
  lin {f} : P f → P (p.L f)

structure CodeLaw (i : Role) : Prop where
  packed {f} : p.AxHard f → p.Packed (p.code i f)
  zero : p.code i 0 = 0
  add {f g} : p.code i (f+g) = p.code i f + p.code i g
  sub {f g} : p.code i (f-g) = p.code i f - p.code i g
  site {f c ξ η z} : p.AxHard f → p.Site c ξ η z → ∀ v,
    p.code i f c (p.air c v ξ η z) = p.read i f c v ξ η z
  priced {f} : p.AxHard f → ∀ {q}, Price q f → Price (q-p.freight) (p.code i f)
  cost {f} : p.AxHard f → ∀ {q}, Price q (p.code i f) → Price (q-p.freight) f
  priced_roi {f} : p.AxHard f → ∀ {q}, p.ROI q f → p.AirROI (q-p.freight) (p.code i f)
  cost_roi {f} : p.AxHard f → ∀ {q}, p.AirROI q (p.code i f) → p.ROI (q-p.freight) f
  pair {f g} : p.AxHard f → p.AxHard g →
    (p.Pair (p.code i f) (p.code i g) ↔ Pict.Pair f g)
  targets {f D} : p.AxHard f → (p.Targets D (p.code i f) ↔ p.Uses D f)

/-- A common reading site, with possible deck move η → η'.
Nearby Cartesian modes are accounted for on this one sheet. -/
def BillSite (c : p.S.Clause) (ξ η η' : K) (z : K4) : Prop :=
  ∀ {f D}, p.AxHard f → p.Uses D f →
    ∀ {v r j}, r ∈ disc p.t.F75 (p.localKey c ξ η z) → IntK j →
    ∀ {X}, X ∈ disc p.t.F75 ((p.stagePlate c).chart z) →
    orbit f 0 v r j X ≠ 0 →
    ∃ c', Stage.Letter.ink c' ∈ D ∧ p.S.ax c' = j ∧ p.S.ray c' = p.S.ray c ∧
      p.Site c' ξ η' z

structure Library : Prop where
  clock : p.Sector p.ClockHard
  ax : p.Sector p.AxHard
  law (i) : p.CodeLaw i
  encode {A} : p.Packed A → ∃ f, p.AxHard f ∧ p.codeY f = A
  bill {c ξ η z} : p.Site c ξ η z →
    ∃ η', IntK (η'-η) ∧ p.Site c ξ η' z ∧ p.BillSite c ξ η η' z
  bill_slot {c ξ η z t} : p.Site c ξ η z → p.S.ray c = p.S.onRay t →
    |η - p.S.slot t| ≤ 2*p.t.ticket → p.BillSite c ξ η η z
  bill_new {c ξ η z t} : p.Site c ξ η z → p.S.atTx c = some t →
    p.BillSite c ξ η η z

end SetUp

class CodecTheory [Request] [Design] [Forecast] [Block] : Prop where
  book [Zoom] {p : SetUp} : p.OK → p.Library

/-- Resolution of the final splitting given the prepared layout. -/
class BoothTheory [Request] [Design] [Forecast] [Block] : Prop where
  rise [Zoom] {p : SetUp} : p.OK → ∃ a, Risen p.b p.w p.C a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
