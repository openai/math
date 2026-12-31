module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Absolute
public import OAI.NumberTheory.Langlands.BlochKato.GCC.PALift
public import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltAPI
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.GlobalClosure
import OAI.ArithmeticGeometry.Langlands.PurityClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelsFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Finite
import OAI.NumberTheory.Langlands.WeightMonodromy.Components
import OAI.ArithmeticGeometry.Langlands.LocalFinal
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
import OAI.NumberTheory.Langlands.BlochKato.GCC.Arith
import OAI.NumberTheory.Langlands.BlochKato.GCC.Ink

/-!
Tilt: closure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open ArithmeticGeometry.Langlands WeightMonodromy

open scoped Period.Canonical
open TopologicalSpace

open scoped LocalWD.Canonical Geo.Canonical

variable {p : ℕ} [Fact p.Prime]

theorem arithProjective (ι : QpBar p ≃+* ℂ) : ArithProjective p := by
  have := avatarAPI
  have := goodPrimeTheorem
  have := labelledAPI
  have := geoWeightPurity
  have := weightConjugation
  exact @arithProjective_of_hyp _ _ _ _ _ _ _ _ _ ι

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [SecondCountableTopology G]

theorem manyTilt {ι : QpBar p ≃+* ℂ} {A : Label p G}
    (acc : Accurate ι A) (full : Full A) (hp : TabProjective G) :
    Set.Infinite {U : Subgroup (AbsGal ℚ) | ∃ h : IsOpen (U : Set (AbsGal ℚ)),
      U.index = 2 ∧ Tilt ((roof G).sub U h).ker} := by
  have := avatarAPI
  refine Ink.manyTilt_of_hyp acc full ?_ hp
  have := goodPrimeTheorem
  have := goodPrimeConsequences
  have := localAvatarInertia
  have := unramifiedComparison
  have := PNT.frobeniusDensity
  intro F _ _ X hX _ hz
  apply hX.isContinuous.openKer_of_finite
  apply (Polygon.ht_zero_iff_finite hX).mp
  intro
  simp [hz]

end OAI.NumberTheory.Langlands.BlochKato.GCC
