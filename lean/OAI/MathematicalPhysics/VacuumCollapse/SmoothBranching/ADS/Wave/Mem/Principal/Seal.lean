module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Opera

/-!
# Axial camps as principal seats

Interface applying the common chamber theory at a primary. Work at
rest without using static regularity, or invoke that regularity, to
obtain also general linearizations and responses. The criterion
`RegularStatic` uses a Green kernel only on even modes.

Reflecting proof, ADS §hcell.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]

/-! ## Static criterion -/

abbrev Soloist := Clr → K → K
abbrev Record := Clr → Clr → K → K

def Troupe.major (T : Troupe) := T.live.filter T.Major

def Troupe.FilterEven (T : Troupe) (x : Soloist) : Prop :=
  ∀ i ∈ T.major, PeriodicAngle (x i) ∧ Lifts (x i) ∧ ∀ ψ, x i (ψ+K.pi) = x i ψ

def Troupe.reprise (T : Troupe) (g : Record) (x : Soloist) : Soloist :=
  fun i => if i ∈ T.major then
    fun ψ => ∑ j ∈ T.major, ∫ᶻ t, g i j t * x j (ψ-t) ∂circleZ
  else 0

namespace Camp
variable {T : Troupe} (p : Camp T)

/-- Critical static term on a relative majority mass modulation. -/
def bass (x : Soloist) : Soloist :=
  fun i => if i ∈ T.major then
    fun ψ => (2 / p.star i) * ∑ j ∈ T.major,
      (2 * p.M j) * T.buzz (T.line i) (T.line j) (x j) ψ
  else 0

def playBack (g : Record) (x : Soloist) :=
  x - p.bass x + T.reprise g x

/-- Static regularity. A convenient way to certify it by Fourier:
invert `1+B` as `1-B+(1+B)^{-1} B^2`; only the last term
needs a Green kernel. -/
structure RegularStatic (g : Record) : Prop where
  kernel {i j} : i ∈ T.major → j ∈ T.major →
    Lifts (g i j) ∧ ∀ ψ, g i j ψ ≲ₖ[haze] 1
  left {x} : T.FilterEven x → p.playBack g (x + p.bass x) = x
  right {x} : T.FilterEven x → p.playBack g x + p.bass (p.playBack g x) = x

/-! ## Geometry of a principal seat -/

def front (s : Seat) (i : Clr) := s.bowl s.base i 0

/-- Geometric agreement (no requirements on detuning or on level). -/
structure Layout (s : Seat) : Prop where
  std : p.Standard
  play (i) : s.Active i ↔ T.Play i
  pin (i) : s.Pin i ↔ T.Pin i
  chamber {i k} : T.Play i → T.Play k →
    (|s.flag i| = |s.flag k| ↔ T.room i = T.room k)
  line {i k} : T.Play i → T.Play k →
    (s.flag i = s.flag k ↔ T.line i = T.line k)
  time {i k} : T.Play i → T.Play k → T.line i = T.line k → s.τ i = s.τ k
  beta {i} : T.Play i → s.β i = T.σ i * T.R (T.room i)
  sign {i} : T.Play i → s.sign i = (T.role i).parity
  m {i} : T.Play i → ∀ j, s.base.m i j = p.m i
  f {i} : T.Play i → ∀ j, s.base.f i j = p.f i
  u {i} : T.Play i → ∀ j, s.base.u i j = p.u i
  opp {i k} : T.Play i → T.Play k →
    ((front s i).Opp (front s k) ↔ T.line k = T.opp (T.line i))
  key {i k} : T.Play i → T.Play k →
    p.key (T.line i) (T.line k) = flatMean s.ell (front s i) (front s k) - 1/2
  phase {i k} : T.Play i → T.Play k → T.noise = true →
    ¬(front s i).Opp (front s k) →
    KC.phase (T.angle (T.line i) (T.line k)) = KC.phase ((front s i).root (front s k))

/-- Pair cost at zero. -/
def fare (i : Clr) :=
  (p.pair (T.room i)).cost T.primary (p.states (T.room i)) (T.role i) 0

/-- Static computation of the principal speed. Formula uses
longitude independence of the data. -/
def rate (s : Seat) (i : Clr) :=
  s.rimLight 0 +
    (∑ k ∈ T.live, (2 * p.m k 0) * p.key (T.line i) (T.line k)) -
      p.hop i * p.fare i - s.base.b - s.w 2 * s.β i

/-- Stationary primary seat. If we use all modes, there are conditions
of static regularity and accuracy of the model speed. -/
structure Seal (s : Seat) : Prop extends p.Layout s where
  primary : T.primary = true
  sturdy : s.Sturdy Meter.preset
  eps : p.eps = K.logSize⁻¹
  nu {i} : T.Play i → s.base.nu i = p.f i 0 * p.rate s i
  speed {i} : T.Play i → T.noise = true → p.h i 0 = p.rate s i
  static : T.noise = true → ∃ g, p.RegularStatic g

def chamberEnergy (c) :=
  ∑ i ∈ T.live with T.room i = c, 2 * p.M i

/-- Canonical primary probe reference. -/
def reed : Piper.Reed where
  freq i := p.f i 0
  u i := p.u i 0
  D i := p.D i 0
  M := Hart.Theory.size
  factor i :=
    let c := T.room i
    p.chamberEnergy c • arr4 (T.R c)⁻¹ (T.R c) 1.5 1.5

end Camp

namespace Camp
variable {T : Troupe}

/-- An arc of axial camps in which only masses and classical coefficients
need move; we allow movement on the scale `H` of the solution problem. -/
structure Glide (p : K → Camp T) : Prop where
  fixed : ∀ t ∈ delta,
    (p t).pair = (p 0).pair ∧ (p t).bonus = (p 0).bonus ∧
    (p t).star = (p 0).star ∧ (p t).rest = (p 0).rest
  share (l) : Arc fun t => (p t).share l
  key (l r) : Arc fun t => (p t).key l r
  bound : ∀ t ∈ delta, Price Meter.preset.H
    ((p t).share - (p 0).share, (p t).key - (p 0).key)

end Camp

/-- Application to primary seats. -/
class SealTheory : Prop where
  fare {T} {p : Camp T} : p.Standard → ∀ {i}, T.Play i → p.fare i ≲ₖ[haze] 1
  rate {T} {p : Camp T} {s} :
    p.Layout s → T.primary = true → s.base.geo = 0 → ∀ {i}, T.Play i →
    s.toll 0 s.base i 0 0 = p.rate s i
  head {T} {p : Camp T} {s} : p.Seal s → s.Head Meter.preset T.noise
  joint {T} {P R : Type} [Reps P R] {p : P → Camp T} {s U} :
    (∀ x ∈ U, (p x).Seal (s x)) →
    Seat.Joint s U →
    (∀ g : Test U, Camp.Joint (fun x => p (g.app x))) →
    (T.noise = true → ∀ x ∈ U, ∀ y ∈ U, p x = p y) →
    Seat.HeadJoint s (fun _ => Meter.preset) U T.noise
  arc {T} {p : K → Camp T} {s} :
    (∀ t ∈ delta, (p t).Seal (s t)) →
    (∀ t ∈ delta, (s t).marks = (s 0).marks) →
    Arc s →
    (∀ t ∈ delta, Price (Meter.preset.a * c 16) ((s t).pace (s 0))) →
    Camp.Glide p →
    Seat.HeadArc s Meter.preset T.noise
  notes {T} {p : Camp T} {s} :
    p.Seal s → T.noise = true →
    ∀ t : Tune, t.Fits s.board → t.vocal = true →
      p.reed.notes s t (s.resolvent false (s.strike t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
