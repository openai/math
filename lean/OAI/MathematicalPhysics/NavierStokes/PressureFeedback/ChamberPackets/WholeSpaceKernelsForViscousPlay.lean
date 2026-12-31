module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Data


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace PressureFeedback.ChamberPackets

open scoped FastNormed FastVector FastPacket

variable {p : CostBounds}

/-! ## Vent: projection in the active zone -/

namespace Camera

/-- Leray projector in the configuration `Y`, with a large output window.
Input and output in flat labels, with velocity units of physical space. -/
def vent (c : Camera p) (Y m : R3 → R3) (x : R3) : R3 :=
  c.C.cut 800 x • project Y (c.push m) (c.e x)

end Camera

section Angular

variable (c : Camera p) (Y : ℝ → World → R3)

/-- An actual packet mimicking all angle-section velocities.
The last clause is a locality property at positive probe modes.
It lets us compare to data rescaled by the cost of a high mode,
_without_ such rescaling of a whole packet source or velocity. -/
structure Mimic (k : ℕ) (w : Weight) (N : ℕ) (l : ℝ)
    (m v : ℝ → World → R3) (B Q : ℝ) : Prop where
  lives (t) : Lives (v t) (c.C 810)
  zoned (t) : Zoned (v t) (c.A (l + 1))
  packet : Packet c k w N v (p.a 882 * B + Q / p.x 50) (p.a 882 * Q)
  error (t b) :
    Sharp p k (slice (v t) b - c.vent (slice (Y t) b) (slice (m t) b)) (Q / p.x 50)
  near {n} (hn : 0 < n) (t : ℝ) {g : World → R3} {R}
    (cyclic : Cyclic g) (ultra : Ultra c k g R)
    (lives : Lives g (c.C 500)) (zoned : Zoned g (c.A 150))
    (pure : mode n g = g)
    {z : ℝ} (a : ℝ)
    (he : ∀ y : R3, |y 2 - z| ≤ (p.a 814)⁻¹ →
      ∀ b, g (y, b) = a • mode n (m t) (y, b))
    (b) :
    EOn p k (c.vent (slice (Y t) b) (slice g b) - a • slice (mode n (v t)) b)
      (strip p z) ((R + |a| * Q) / p.x 50)

/-- Packet mapping property of the angular vent. -/
structure VentBound : Prop where
  mimic {k N l w m B Q}
    (hk : k ≤ 390) (hN : N ≤ 1000 * p.M) (hl : l ∈ Icc (50 : ℝ) 150)
    (hw : w = 1 ∨ ∃ i, w = c.w i)
    (hm : Packet c k w N m B Q)
    (lives : ∀ t, Lives (m t) (c.C 500))
    (zoned : ∀ t, Zoned (m t) (c.A l)) :
    ∃ v, Mimic c Y k w N l m v B Q

end Angular

/-! ## Physical responses to a displacement -/

/-- Configuration `X` differs from the nominal by a small displacement,
of size at most `d` in the soft ball, as does its gradient. -/
structure Displacement (c : Camera p) (k : ℕ) (s : Slot)
    (Y X : ℝ → R3 → R3) (d : ℝ) : Prop where
  here : c.wall.Here (X - Y)
  small : d ≤ (p.a 884)⁻¹
  bound : PlusBall c k s (X - Y) d

/-- Ambient field with enough high-order spatial control for the rough play.
`Good` for qualitative control (smooth in space with local bounds of
all orders uniform in time, right continuous at fixed points);
the paid estimate is global in space but only through finite order. -/
structure Ambient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : CostBounds) (H : ℝ → R3 → E) (B : ℝ) : Prop where
  good : Good H
  jet (t) : JetBoundOn (2 * p.T) 2 (p.a 700.5)⁻¹ (H t) univ B

/-- First variation of sampled Biot–Savart when a fixed closed 2-form
is pushed to slightly displaced positions. Two terms: query shift +
physical perturbation via Cartan's formula. -/
def vortexVariation (Y η Z : R3 → R3) (x : R3) : R3 :=
  (fderiv ℝ (vortex Y η) x) ((fderiv ℝ Y x).inverse (Z x)) +
    project Y (fun y => cross (Z y) (carry Y η (Y y))) x

/-- Response estimates from slot `s` to slot `s'`. All operators on the
whole of Euclidean space; use localized inputs and observe outputs through
the wall lens. No new cost per height-order for spatial derivatives:
in fact, gain one order for the vortex response. This includes
difference estimates around displaced states, and the quadratic-order
remainder estimate for its first variation. -/
structure ResponseBound (c : Camera p) (Y : ℝ → R3 → R3) (k : ℕ) (s s' : Slot) : Prop where
  moves {X d} (hX : Displacement c k s Y X d) : Moves X
  inv_lip {X X' d e} (hX : Displacement c k s Y X d) (hX' : Displacement c k s Y X' d)
      (he : PlusBall c k s (X - X') e) :
    Ball c k s (c.wall.shade • (fun t x =>
      (fderiv ℝ (X t) x).inverse - (fderiv ℝ (X' t) x).inverse)) (p.a 885 * e)

  projected {X d m B} (hX : Displacement c k s Y X d)
      (hm : Ball c k s m B) (hs : c.wall.Here m) :
    Ball c k s' (c.wall.lens • (fun t => project (X t) (m t))) (p.a 885 * B)
  projected_lip {X X' d e m B} (hX : Displacement c k s Y X d)
      (hX' : Displacement c k s Y X' d)
      (he : PlusBall c k s (X - X') e)
      (hm : Ball c k s m B) (hs : c.wall.Here m) :
    Ball c k s' (c.wall.lens •
      (fun t => project (X t) (m t) - project (X' t) (m t))) (p.a 885 * B * e)

  velocity {X d η B} (hX : Displacement c k s Y X d)
      (hη : Ball c k s η B) (hs : c.wall.Here η) :
    PlusBall c k s' (c.wall.lens • (fun t => vortex (X t) (η t))) (p.a 885 * B)
  velocity_lip {X X' d e η B} (hX : Displacement c k s Y X d)
      (hX' : Displacement c k s Y X' d)
      (he : PlusBall c k s (X - X') e)
      (hη : Ball c k s η B) (hs : c.wall.Here η) :
    PlusBall c k s' (c.wall.lens •
      (fun t => vortex (X t) (η t) - vortex (X' t) (η t))) (p.a 885 * B * e)
  velocity_taylor {X X' d e η B} (hX : Displacement c k s Y X d)
      (hX' : Displacement c k s Y X' d)
      (he : PlusBall c k s (X - X') e)
      (hη : Ball c k s η B) (hs : c.wall.Here η)
      (hd : ∀ t, coordDivergence (η t) = 0) :
    PlusBall c k s' (c.wall.lens •
      (fun t => vortex (X t) (η t) - vortex (X' t) (η t) -
        vortexVariation (Y t) (η t) (X t - X' t))) (p.a 885 * B * d * e)

  ambient {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {X d} (hX : Displacement c k s Y X d)
      {H : ℝ → R3 → E} {B} (hH : Ambient p H B) :
    PlusBall c k s' (c.wall.lens • (fun t x => H t (X t x))) (p.a 885 * B)
  ambient_lip {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {X X' d e} (hX : Displacement c k s Y X d) (hX' : Displacement c k s Y X' d)
      (he : PlusBall c k s (X - X') e)
      {H : ℝ → R3 → E} {B} (hH : Ambient p H B) :
    PlusBall c k s' (c.wall.lens • (fun t x => H t (X t x) - H t (X' t x))) (p.a 885 * B * e)
  ambient_taylor {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {X X' d e} (hX : Displacement c k s Y X d) (hX' : Displacement c k s Y X' d)
      (he : PlusBall c k s (X - X') e)
      {H : ℝ → R3 → E} {B} (hH : Ambient p H B) :
    PlusBall c k s' (c.wall.lens • (fun t x => H t (X t x) - H t (X' t x) -
      fderiv ℝ (H t) (Y t x) (X t x - X' t x))) (p.a 885 * B * d * e)

/-! ## Geometry needed -/

/-- Wall geometry requirements, individual instant and angle. -/
structure Airspace (c : Camera p) (y : R3 → R3) : Prop where
  jet : JetBoundOn 500 1 1 y (Metric.closedBall 0 (1.80 * c.radius)) (p.a 880)
  inv {x} (hx : ‖x‖ ≤ 1.80 * c.radius) : ‖(fderiv ℝ y x).inverse‖ ≤ p.a 880

namespace Staff

/-- Geometry entering both the vent and full response estimates. -/
structure Look (f : Staff) (c : Camera p) : Prop where
  good : Good f.o.Y
  outer : ∃ r : ℝ, ∀ t x b, r < ‖x‖ → f.o.Y t (x, b) = x
  pos : ∃ ε : ℝ, 0 < ε ∧ ∀ t x, ε ≤ (jac (f.o.Y t) x).det
  space (t b) : Airspace c (slice (f.o.Y t) b)
  cyclic (t) : Cyclic (f.o.Y t)
  zoned (t) : Zoned (f.o.Y t) (c.e '' c.A 0)
  quiet (t s z) : f.o.Y t (probeShift s z) = f.o.Y t z
  flat (t) {x} (hx : x ∈ c.C 960) (b) : f.o.Y t (c.e x, b) = f.o.y t (x, b)
  horizontal (t x) : f.u t x 2 = 0
  lives (t) : Lives (f.u t) (c.A 0)
  flat_zoned (t) : Zoned (f.o.y t) (c.A 0)
  qc_y (t) : Super c 400 (f.o.y t) (p.a 878.3)
  qc_F (t) : Super c 400 (f.o.F t) (p.a 878.3)
  qc_u (t) : Super c 400 (f.u t) (p.a 878.3)
  qc_jac (t) : Super c 400 (jac (f.u t)) (p.a 878.3)
  depth (t) : 0 < f.R t
  static (t) {x} (hx : x.1 ∈ c.C 950) : Static f c t x

/-- Additional credentials for the full response. Slot zero suffices.
Like `Look`, this is decoupled from any law of motion. -/
structure Sustains (f : Staff) (c : Camera p) : Prop extends Look f c where
  sh_f : Ball c 390 0 (c.wall.shade • f.o.F₀) (p.a 881.15)
  sh_inv :
    Ball c 390 0 (c.wall.shade • (fun t x => (f.o.F₀ t x).inverse)) (p.a 881.15)
  here : c.wall.Here (f.Y₀ - f.o.Y₀)
  difference : PlusBall c 390 0 (f.Y₀ - f.o.Y₀) (p.a 884)⁻¹

end Staff

/-! ## Kernel law -/

/-- RZ interface at bank `p`. Obtained under `Provided`, see `KernelLaw`. -/
class KernelLaw (p : CostBounds) : Prop where
  /-- Packet projector at probe-free geometry. -/
  vent {c : Camera p} (hc : c.Ok) {f} (h : Staff.Look f c) : VentBound c f.o.Y
  /-- Fixed section estimates. -/
  vent_sharp {c : Camera p} (hc : c.Ok) {Y} (hY : Moves Y)
      {t} (h : Airspace c (Y t)) {k} (hk : k ≤ 390) {m}
      (hm : ContDiff ℝ ∞ m) (hsupp : support m ⊆ c.C 500)
      {B} (hb : Sharp p k m B) :
    ContDiff ℝ ∞ (c.vent (Y t) m) ∧ Sharp p k (c.vent (Y t) m) (p.a 882 * B)
  vent_sup {c : Camera p} (hc : c.Ok) {Y} (hY : Moves Y)
      {t} (h : Airspace c (Y t)) {k} (hk : k ≤ 390) {m}
      (hm : ContDiff ℝ ∞ m) (hsupp : support m ⊆ c.C 500)
      {B} (hb : Sharp p k m B) {A} (ha : ∀ x, ‖m x‖ ≤ A) (hba : B ≤ p.V * A)
      (x) :
    ‖c.vent (Y t) m x‖ ≤ p.L ^ 2 * A
  /-- Projection identity under change of geometry. Reveals why
  one can use *polynomial* corrections off the probe-free geometry. -/
  vent_change {c : Camera p} (hc : c.Ok) {Y X}
      (hY : Moves Y) (hX : Moves X)
      {t} {B : R3 → Mat 3 3} (hB : ContDiff ℝ ∞ B)
      (hb : ∀ x, x ∉ c.C 500 → B x = 1)
      (hb' : ∀ x, c.push (B - 1) x + 1 =
        (fderiv ℝ (X t) x) * (fderiv ℝ (Y t) x).inverse)
      {m} (hm : ContDiff ℝ ∞ m) (h : support m ⊆ c.C 500) :
    ∃ z : R3 → R3, ContDiff ℝ ∞ z ∧ HasCompactSupport z ∧
      (∀ x, B x (z x) = c.vent (X t) (fun y => transp (B y).inverse (m y)) x) ∧
      ∀ x, (B x).det • z x = c.vent (Y t)
        (fun y => m y - (transp (B y) * B y - (B y).det • 1) (z y)) x
  /-- Physical velocity and projection estimates. -/
  response {c : Camera p} (hc : c.Ok) {f}
      (h : Staff.Sustains f c) {k} (hk : k ≤ 390)
      {s s' : Slot} (hs : s.Ok) (hs' : s'.Ok) (hle : s ≤ s')
      (hstep : s.loss + (p.S ^ 20)⁻¹ ≤ s'.loss) :
    ResponseBound c f.Y₀ k s s'

class KernelLawTheory : Prop where
  provided : Provided KernelLaw

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
