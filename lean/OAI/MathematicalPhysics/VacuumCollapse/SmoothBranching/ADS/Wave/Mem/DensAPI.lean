module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Seat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.MemDensPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ToneDeck

/-!
# Distant membranes: density and detuning

Reflecting proof, ADS hcell. Contract for controlling the principal
profile and longitude observables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Hart Tone WGeo Angle Pack

variable [Request] [Design] [Book] [Block] [Selection] [Loom] [Limit] [Theory]
  [Through] [Prime] [Stages]

namespace Seat

/-- Principal probe reply in chart variables. -/
def hammer (s : Seat) (t : Tune) : Vars :=
  s.resolvent false (s.strike t)

/-- Its density. -/
def stave (s : Seat) (t : Tune) : K → K → K :=
  s.traceQ 0 (s.hammer t)

/-- Density response to a satellite dose, read at satellite scale. -/
def octave (s : Seat) (ts y : K) : K → K :=
  ts • s.traceQ 1 (s.resolvent false (-s.jdose)) (ts*y)

end Seat

namespace Dens

/-- Profile statistics at the sector endpoints.
These use the outer-facing Clean/Lint/etc. predicates including a margin for
power remainders, so can be exported directly from principal to true profiles.
-/
structure Readings (p : Reel) (s : Seat) (vert : K) (B S : KS2 → K) : Prop where
  color {ρ} : Pastiche p.ell (s.paint 0 0) ρ →
    Clean false p.ell vert B (p.σ⁻¹ • ρ)
  dose {ρ} : p.ts ≠ 0 → Pastiche (p.ts*p.ell) (s.octave p.ts) ρ →
    ∃ N H, Clean true (p.ts*p.ell) vert S N ∧ Wide p.ell H ∧ ρ = N + H
  clean {ρ ρ'} : Pastiche p.ell (s.paint 0 0) ρ →
    Pastiche p.ell (s.stave .sky) ρ' →
    Clean false p.ell vert B (p.σ⁻¹ • (ρ - ρ'))
  add_tap {ρ ρ' i t ρ'' a} : Pastiche p.ell (s.paint 0 0) ρ →
    Pastiche p.ell (s.stave .sky) ρ' →
    (Tune.tap i t).Fits s.board → Pastiche p.ell (s.stave (.tap i t)) ρ'' →
    a * K.sqrt K.logSize ≲ₖ[haze] 1 →
    Clean false p.ell vert B (p.σ⁻¹ • (ρ - ρ') + a • ρ'')
  probe {ρ} {t : Tune} {a : K} : t.Fits s.board → Reel.softTune t → Pastiche p.ell (s.stave t) ρ →
    High 0 a → Lint p.ell (a • ρ)
  hush {ρ} : Pastiche p.ell (s.stave .hush) ρ → Lint p.ell ρ
  shove {ρ δ} : High 0 δ → Pastiche p.ell (s.stave (.shove δ)) ρ → Lint p.ell ρ

structure PaintOK (p : Reel) (s : Seat) : Prop where
  lifts : Lifts (Function.uncurry (s.paint 0 0))
  support {y φ} : s.paint 0 0 y φ ≠ 0 → Price 0 y
  value (y φ) : Price 0 (s.paint 0 0 y φ)
  marginal (φ) : (∫ᶻ y, s.paint 0 0 y φ) =
    ∑ i ∈ Finset.univ.erase 0, ∑ j, s.base.m i j φ

/-- Principal density and probe estimates. In particular there are *common*
broad and satellite ground profiles (for fixed widths); not just approximations
that vary with the other parameters such as inclination.
-/
class Theory where
  broad : K → K → KS2 → K
  seed : K → K → KS2 → K
  broad_good {p : Reel} : p.Reach → Ground p.ell (broad p.ell p.ts)
  seed_good {p : Reel} : p.Reach → p.ts ≠ 0 → Ground (p.ts*p.ell) (seed p.ell p.ts)
  paint {p : Reel} : p.Reach → ∀ α, PaintOK p (p.front α)
  spill {p : Reel} : p.Reach → p.ts ≠ 0 → ∀ α j,
    let s := p.front α
    SpillSource (s.base.bright 0 j) ∧ SpillWidth (s.bowl s.base 0 j).width
  notes {p : Reel} : p.Reach → ∀ α,
    let s := p.front α
    ∀ t : Tune, t.Fits s.board → Reel.softTune t → p.reed.notes s t (s.hammer t)
  readings {p : Reel} {vert} : p.Reach → p.Finish vert → ∀ α,
    Readings p (p.front α) vert (broad p.ell p.ts) (seed p.ell p.ts)

end Dens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
