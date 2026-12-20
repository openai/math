module
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Concert
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Readout
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Paint

/-!
# Passing arithmetic query comparison to broadcast comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.CT

open C02 Stamp Print Enlarge
open OAI.NumberTheory.HeckeWeil AR G

namespace Band

variable {P τ : Type} {ν : P → ℝ} {R : Rhythm ν} {D : Decor τ}
    {w : ℕ → P → World Coord} (U : Band R w D) (G : Grammar w)

/-- Rational box points in restricted web. -/
abbrev paint (a : R.Beat) : Paint (U.web a) D.alpha := (U a).paint

/-- Arithmetic query comparison. -/
def OnAir (Δ : (R.Beat → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ (q : Query G D) (z : ∀ a : R.Beat, ℝ → (q.ride a.i a.v).Space (U a)),
    (∀ a : R.Beat, (q.ride a.i a.v).Along (U a) (z a)) →
    (∀ a b, displ (z a 1) 0 = displ (z b 1) 0) →
    (∀ a b : R.Beat,
      len ((q.ride a.i a.v).target (U a)) = len ((q.ride b.i b.v).target (U b))) →
    Δ (fun a => rayPair (z a) ((q.ride a.i a.v).target (U a))) ≤ c * q.fee

end Band

/-- With grammar closure and arithmetic query comparison, get all broadcast vs.
cue-and-box comparisons in the universal palette. -/
class Radio : Prop where
  compares {P τ : Type} {ν : P → ℝ} {R : Rhythm ν} {D : Decor τ}
    {w : ℕ → P → World Coord} (U : Band R w D) [∀ a, (U a).Works] [∀ a, (U a).Sane]
    (box : ∀ a, BoxLaws (U.paint a)) (common : Common U.web U.paint)
    {G : Grammar w} (closed : G.Closed)
    {Δ : (R.Beat → ℝ) →ₗ[ℝ] ℝ} {c : ℝ} (air : U.OnAir G Δ c) :
    ComparesBoxes (U.meter G) U.paint Δ c

end OAI.NumberTheory.BSD.RADCOM.CT
