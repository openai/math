module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Seal

/-!
# Seats with a chamber model

Criteria for matching the leading chamber model (`Opera`) with a seat's
principal equations `Seat.j` at and near the base. Reflecting proof
(ADS §hcell).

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

variable {T : Troupe}
namespace Camp

/-- Angular width available for some responses. -/
def beam (M : Meter) : ℝ := if M.primary then M.r else Reel.mar

/-- Input families may present arcs without joint lifting information;
index these by the frozen parameter `Dial` during arc estimates. -/
def screenTime (d : Dial) := if d.bit then d.time else 0

def screenTilt (θ : K → K) (d : Dial) := if d.bit then θ d.time else 0

def screen (θ : K → K) {e : K} (he : e ≲ₖ[thin] 1) : Spot Dial where
  b := thin
  hb := by exact haze_le_thin
  n := 0
  cost := e
  small := he
  see i t := ⟨(i,t)⟩
  tilt i t := if i then θ t else 0

/-- Scene for angle or parameter arcs, with jointly small variation
from the camp at the root (after shifting by `θ`). The cost for
the variation can be taken to be on a contraction scale. We may
also ignore this gain when not needed. -/
def Picture (p : K → Camp T) (M : Meter) (θ : K → K) : Prop :=
  ∀ {e}, mon (M.H/2) ≲ₖ[thin] e → ∀ he : e ≲ₖ[thin] 1,
    Scene (screen θ he) (fun d => p (screenTime d))

variable (p : Camp T) (s : Seat)

/-- Bare offer. -/
def income : Chorus := fun i _ ψ =>
  s.rimLight ψ + p.chorus T.live p.mm (T.line i) ψ - p.cost i ψ

def gain (i) (ψ) :=
  p.income s i 0 ψ - s.base.b - s.w 2 * s.β i

def beat (i) (ψ) :=
  p.m i ψ / p.f i ψ * (p.gain s i ψ + p.bump i ψ)

/-- Stationary camp model. Requires angular regularity but not inversion. -/
structure Accord (M : Meter) : Prop extends p.Layout s where
  sturdy : s.Sturdy M
  primary : T.primary = M.primary
  noise : T.noise = false → T.primary = true
  eps : ExactPrice M.k p.eps
  nu {i} : T.Play i → ∀ ψ, s.base.nu i = p.f i ψ * p.gain s i ψ
  beat {i} : T.Play i → ∀ ψ, p.beat s i ψ = p.beat s i 0
  speed : T.noise = true → ∀ {i}, T.Play i → ∀ ψ, p.gain s i ψ = p.h i ψ
  level : T.primary = false →
    s.base.b = p.total / 2 + audience T.live p.mm (p.income s) / p.total
  relative : T.primary = false →
    ∀ {i}, T.Play i → ∀ ψ, p.income s i 0 ψ - s.base.b = p.relative i ψ
  pace : p.Pace 1
  picture {θ : K → K} : Arc θ → (∀ t ∈ delta, High (beam M) (θ t)) →
    Picture (fun _ => p) M θ

end Camp

/-- Pure integer words in the length box on a ruling. -/
structure Troupe.String (T : Troupe) (w : Word) : Prop where
  int : IntWord w
  box (i) : |w i| ≤ Loom.L
  ne : w ≠ 0
  play {i} : w i ≠ 0 → T.Play i
  same {i k} : w i ≠ 0 → w k ≠ 0 → T.line i = T.line k

namespace Camp
variable (p : Camp T)

/-- Candidate harmonic, using a slightly enlarged criterion
for convenience in lift arguments. -/
structure Cue (w : Word) : Prop extends T.String w where
  pos : 0 < p.tone w 0
  harm : Harm w

/-- Tone frequency scale. -/
def depth (w : Word) : K := if w 0 = 0 then 1 else p.F 0

end Camp

/-! ## Nonlinear part of the seat interface -/

namespace Camp

/-- Simpler than `Use`, also covers the wider spaces used for uniqueness. -/
structure Mode (T : Troupe) (M : Meter) (q : ℝ) (lock rest : Bool) : Prop where
  width : M.Width q
  lock_le : lock ≤ !M.primary
  rest_le : rest ≤ M.primary
  quiet : T.noise = false → rest = true

/-- On opening a satellite. -/
structure Overture (p : Camp T) (s : Seat) (M : Meter) : Prop where
  dose : (s.venue M.r M.sat auxTop).Fit s.jdose ∧
    M.Clear (-M.fee auxTop) s.jdose ∧
    M.Box (-M.D - M.fee auxTop) s.jdose
  eq : s.jdose = p.opera false 1 0
  broad (i) : Reel.BandOK s.jdose i (beam M)
    (auxTop - (s.venue M.r M.sat auxTop).ec i)

/-- At a stationary camp. -/
structure Prelude (p : Camp T) (s : Seat) (M : Meter) (q : ℝ) (lock rest : Bool) : Prop where
  j {lam z} : s.Splash M q lock lam → s.Pool M q rest z → M.Ball (-M.H) z →
    s.j lock lam z = p.opera lock lam z
  jac {z} : s.Pool M q rest z → s.jac lock z = p.score lock z
  rem {lam z} : s.Splash M q lock lam → s.Pool M q rest z → M.Ball (-M.H) z →
    s.Pool M q rest (s.jac lock z) →
    s.Pool M q rest (s.rem lock lam z) ∧
    M.Box (-M.fee q) (s.rem lock lam z) ∧
    M.Clear (M.R - M.fee q) (s.rem lock lam z)
  quadratic {z} {a : K} : s.Pool M q rest z → M.Ball (-M.H) z → High 0 a → a ≠ 0 →
    Price (-10) ((a^2)⁻¹ • s.rem lock 0 (a • z))

end Camp

open Camp

/-- Chamber formula, linearization, and small-displacement control. -/
class OperaTheory : Prop where
  toll {T : Troupe} {p : Camp T} {s} :
    p.Layout s → (T.noise = false → T.primary = true) → s.base.geo = 0 →
    ∀ {i}, T.Play i → ∀ j ψ, s.toll 0 s.base i j ψ = p.gain s i ψ
  overture {T : Troupe} {p : Camp T} {s M} :
    p.Accord s M → M.primary = false → s.Active 0 → p.Overture s M
  prelude {T : Troupe} {p : Camp T} {s M q lock rest} :
    p.Accord s M → Mode T M q lock rest → p.Prelude s M q lock rest
  arc {T : Troupe} {p : K → Camp T} {s : K → Seat} {M q lock rest} {lam z} :
    Mode T M q lock rest →
    (∀ t ∈ delta, (p t).Accord (s t) M) →
    Picture p M 0 →
    Arc lam → Arc z →
    (∀ t ∈ delta, (s t).Splash M q lock (lam t) ∧ (s t).Pool M q rest (z t)
      ∧ M.Ball (-M.H) (z t)) →
    Arc fun t => (s t).j lock (lam t) (z t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
