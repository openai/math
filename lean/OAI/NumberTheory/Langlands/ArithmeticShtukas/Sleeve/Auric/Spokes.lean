module

public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Wiretap
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Overhear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Tuning
import OAI.NumberTheory.Langlands.LatticeModifications.Duotone

/-! Our tuner uses the canonical master mint; compare to summer eyes. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open Supply PIT DG Sweep Mountain Probe
variable [MintLaw] [RoofLaw]

namespace Auric

variable (x : Auric K S A U)

abbrev bill (w : Width) := ((x.x.years w).stage U).bill x.F x.m
abbrev studio (w : Width) := (x.bill w).studio
abbrev tuner (w : Width) := x.b.tuner (x.studio w)
abbrev drum (w : Width) := Mountain.drum (x.studio w).heart
abbrev Rods (d : ℕ) := ∀ w, (x.tuner w).Rod d

variable {x} {d : ℕ}

abbrev sonar (f : x.Rods d) (w) : Sonar d (x.dial w) :=
  (x.tuner w).sonar (x.drum w) (f w)

abbrev wave (f : x.Rods d) (w) (u : ℚ) := (x.tuner w).wave (f w) u

abbrev Inertial.waveT (X : x.Inertial) (f : x.Rods d) (u : ℚ) : Inertial.Tap x :=
  fun w => ((X.ship.sweet w).gauge .direct).atEye (wave f w u)

open Inertial
variable (X : x.Inertial) (f : x.Rods d) (w : Width)

omit [WaterLaw] [MintLaw] [RoofLaw] in
private theorem echo {B C D G : DGCat.{0}}
    {h : B ⟶ G} {j : B ⟶ C} {k : Strict C D} {l : D ⟶ G}
    (e : h = (j ≫ k.arr) ≫ l) :
    Nonempty (h.h ≅ (j.h ⋙ k.h) ⋙ l.h) := by
  subst h
  exact ⟨DMap.hComp _ _ ≪≫ Functor.isoWhiskerRight
    (DMap.hComp _ _ ≪≫ Functor.isoWhiskerLeft _ k.hArr) _⟩

variable [PricingAPI]

/-- Joint report carrying cable tautness. -/
def Inertial.Shared (s : Sonar d (x.dial w)) : Prop :=
  Conducts (X.waveT f) s ∧
  ∀ {Y} (c : Cable d Y (x.dial w)) {r home ξ},
    c.Taut (sonar f w) r home ξ → c.Taut s r home ξ

variable [CanvasLaw] [Test.OperatorLaw] [Test.PianoLaw] [ComparisonAPI]

theorem shared : ∃ s, X.Shared f w s := by
  let U₀ := x.studio w
  let B := (X.ship.sweet w).mint
  have good : B.Good 1 := ((X.ship.sweet w).ready .direct).tails.toGood
  obtain ⟨j, p⟩ := (X.ship.sweet w).production
  have v : U₀.Valid x.F.cone j := p.valid
  have price : (sonar f w).TruePrice := (Beam.reads X.pos v ⟨f w⟩).truePrice _ (f w)
  obtain ⟨N, n, g, m, G, M, e⟩ := v.both .direct U₀.heart.master good
  let D : Drum N.C := ⟨N.price, n.complete⟩
  refine ⟨(sonar f w).relay D g, ⟨price.relay G, ?_⟩, by intro _ _ _ _ _ h; exact h.relay G⟩
  intro u
  refine ⟨m.h, M, ?_⟩
  erw [Sonar.hear_relay]
  erw [Tuner.hear]
  exact echo (e (wave f w u))
