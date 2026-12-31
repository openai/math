module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Comp.Turing
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Randomness
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
public import OAI.MathematicalPhysics.NewtonianGravity.Four.ThroughFive
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Prescribed
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Extremes
public import OAI.MathematicalPhysics.NewtonianGravity.Normalization
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Comparison
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Lifetime
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Build
public import OAI.MathematicalPhysics.NewtonianGravity.Four.RemainderProof
public import OAI.MathematicalPhysics.NewtonianGravity.Four.DistributionProof
import OAI.MathematicalPhysics.NewtonianGravity.Four.Signals
import OAI.MathematicalPhysics.NewtonianGravity.Four.Streams.Construction
import OAI.MathematicalPhysics.NewtonianGravity.One

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Results

public section

/-! ## Proof assembly -/

theorem signed : SignedSignals :=
  signedSignals One.bilateral

theorem signals : Signals :=
  Four.signals One.bilateral

/-- Universality for consensus, universality for past-future pairs, and
randomness of survival. Includes lists of length one. -/
theorem laws : UniversalLaws :=
  universalLaws signed signals

theorem survivalOmega : AllSurvivalOmega :=
  laws.allSurvivalOmega

theorem tails : CommonReadings :=
  commonReadings short signals

theorem information : SharedInfo :=
  sharedInfo tails

theorem extremes : CommonExtremeEvents :=
  commonExtremeEvents survivalOmega tails

theorem detector : Detector.AllDetectorLaw :=
  Detector.allDetectorLaw One.exclusions survivalOmega

theorem lists : Comparison.Lists :=
  Comparison.lists One.exclusions One.realization

theorem feasible : Feasibility :=
  feasibility_of_blocks One.paletteBlocks

theorem prescribed : PrescribedLaws :=
  prescribedLaws feasible

theorem trajectories : OneTrajectory :=
  oneTrajectory feasible

private theorem probabilities :
    ThreeProbabilities ∧ ThresholdProbabilities ∧ HigherProbabilities ∧
      RandomProbabilities ∧ AtomsOfPowers :=
  Remainder.results One.exclusions laws (Streams.realize One.paletteBlocks)

theorem three : ThreeProbabilities :=
  probabilities.1

theorem thresholds : ThresholdProbabilities :=
  probabilities.2.1

theorem higher : HigherProbabilities :=
  probabilities.2.2.1

/-- **Random probabilities**. -/
theorem random : RandomProbabilities :=
  probabilities.2.2.2.1

/-- **Atoms of the powers**. -/
theorem atoms : AtomsOfPowers :=
  probabilities.2.2.2.2

/-! ## Corollaries -/

open MeasureTheory

variable {N d n : ℕ} {m : Mass (Fin N)} {μ : Measure (Phase (Fin N) d)} {t : ℝ}

private theorem same_machine [IsProbabilityMeasure μ]
    {o : Oracle} {a : Coordinate N d} (h : IsUniversalLaw o (outputLaw m μ t a)) :
    ∃ U : PrefixMachine o, U.Universal ∧
      U.mass = outputLaw m μ t a ∧ U.prob = μ.real ((m.vf d).source t) := by
  obtain ⟨U, hU, he⟩ := h
  refine ⟨U, hU, he, U.hasSum.unique ?_⟩
  rw [he]
  exact hasSum_outputLaw m t a

/-- **Theorem 1.1(ii)**. The survival probability equals the halting
probability of the very same universal prefix-free machine. -/
theorem universal (h : Experiment m μ) (hN : 6 ≤ N)
    (ht : Comp (massOracle m) t) (ht' : t ≠ 0) (a : Coordinate N d) :
    ∃ U : PrefixMachine (massOracle m), U.Universal ∧
      U.mass = outputLaw m μ t a ∧ U.prob = μ.real ((m.vf d).source t) := by
  have := h.prob
  exact same_machine (laws.one_reading h hN ht ht' a)

/-- **Corollary 1.2**: the survival probability is a universal halting
probability. It is ML-random in R, and it and R' compute each other over R. -/
theorem survival (h : Experiment m μ) (hN : 6 ≤ N)
    (ht : Comp (massOracle m) t) (ht' : t ≠ 0) :
    let x := μ.real ((m.vf d).source t)
    let R := massOracle m
    IsOmega R x ∧ MLRandom R volume x ∧
      Comp (jump R) (realCode x) ∧ Comp (ojoin R (realCode x)) (jump R) := by
  have hx := survivalOmega h hN ht' ht
  exact ⟨hx, hx.random, hx.comp_jump.realCode_of_real,
    hx.jump_comp Comp.ojoin_left (Comp.realCode_iff'.mp Comp.ojoin_right)⟩

section FiniteReadings

variable {l : Level d} {r : Readings N d n} (h : LevelExperiment m l μ) (hN : 6 ≤ N)
  (hn : 0 < n) (ht : r.Nonzero) (hr : r.Effective (volumeOracle m l))

include h hN hn ht hr

/-- Ω for successful unanimity itself (even requiring any c.e.
acceptance of the common word; take e.g. `P = Set.univ`). -/
theorem consensus (hs : r.SameSide ∨ Varying l)
    {P : Set ℕ} (hp : Comp (volumeOracle m l) P) (hne : P.Nonempty) :
    IsOmega (volumeOracle m l) (μ.real (⋃ w ∈ P, r.agree m w)) := by
  have := h.prob
  exact r.accept_isOmega (Readings.injective_const hn) ((laws h hN hn ht hr).1 hs) hp hne

/-- Ω for past and future unanimities with any nonempty c.e. relation
on the returned pair. -/
theorem relation (hv : Varying l) (hs : r.Straddles)
    {P : Set (ℕ × ℕ)} (hp : Comp (volumeOracle m l) P) (hne : P.Nonempty) :
    IsOmega (volumeOracle m l) (μ.real (⋃ w ∈ P, r.event m (r.split w))) := by
  have := h.prob
  rw [← Nat.surjective_unpair.iUnion_comp]
  have hi : Function.Injective Nat.unpair := Nat.pairEquiv.symm.injective
  have hu := (laws h hN hn ht hr).2.1 hv hs Comp.unpair hi
  exact r.accept_isOmega (hs.injective.comp hi) hu (hp.comp Comp.unpair)
    (hne.preimage Nat.surjective_unpair)

omit h hn hr

/-- Domination by the mass from trajectories normal at both ends,
without requiring effectiveness of the experiment. -/
theorem domination [IsProbabilityMeasure μ]
    (hq : Setup m d) (hd : PosDensity μ (m.vol l) (m.locus l)) (hv : Varying l)
    (U : PrefixMachine (volumeOracle m l)) :
    (∀ {g : ℕ → ℕ × ℕ}, Comp (volumeOracle m l) g →
      ∃ c > 0, ∀ w, c * U.mass w ≤ μ.real (normalEnds m ∩ r.event m (r.split (g w)))) ∧
    (∃ c > 0, ∀ w, c * U.mass w ≤ μ.real (normalEnds m ∩ r.agree m w)) := by
  have sg : SignalsAt m l μ r.time r.dir := signed hq hN hv hd ht r.nonzero
  exact ⟨sg.split U, sg.consensus U⟩

end FiniteReadings

/-! ## Equal masses and Gaussian launches -/

/-- Universality and survival in the Gaussian example (in particular
for six bodies, reading the first position coordinate). -/
theorem gaussian_universal (hN : 6 ≤ N) (hd : d = 2 ∨ d = 3) (a : Coordinate N d) :
    let m := equalMass N
    let μ := gaussianLaunch N d
    IsOmega 0 (μ.real ((m.vf d).source 1)) ∧
      ∃ U : PrefixMachine 0, U.Universal ∧
        U.mass = outputLaw m μ 1 a ∧ U.prob = μ.real ((m.vf d).source 1) := by
  obtain ⟨U, hu, hu₁, hu₂⟩ := same_machine
    ((laws.one_reading (equal_experiment (N := N) (by omega) hd) hN
      (by effective) one_ne_zero a).congr_oracle (equal_comp N) (Disc.comp 0).const)
  exact ⟨⟨U, hu, hu₂⟩, U, hu, hu₁, hu₂⟩

/-- With positive probability there is an explosion with lifetime
random given the launch (even one at *each* end). -/
theorem gaussian_random_lifetimes (hN : 6 ≤ N) (hd : d = 2 ∨ d = 3) :
    MeasurableSet (randomLifetimes (equalMass N) d) ∧
      0 < gaussianLaunch N d (randomLifetimes (equalMass N) d) := by
  have h := equal_experiment (N := N) (by omega) hd
  have g := trajectories h.toSetup
  exact ⟨g.lab_measurable, g.positive h hN⟩

open Probabilities

/-- Even with five bodies there are Borel tests of the single lower power
(superhyperbolic escape) with probabilities random at arbitrary finite
jumps. -/
theorem gaussian_high_jumps (hN : 5 ≤ N) (hd : d = 2 ∨ d = 3) (j : ℕ) :
    let m := equalMass N
    let E := sharp .super (j + 2)
    let A := {z : Phase (Fin N) d | m.Super .future z ∧ m.lowerPower .future z ∈ E}
    MeasurableSet E ∧ MeasurableSet A ∧
      MLRandom (iterJump 0 j) volume ((gaussianLaunch N d).real A) := by
  have h := equal_experiment (N := N) (by omega) hd
  obtain ⟨hA, -, ho⟩ := (random.five h.toVariableExperiment hN).1 (j+2)
  rw [ite_eq_right (by omega)] at ho
  exact ⟨random.borel .., hA, ho.random.mono
    ((Comp.iterJump_mono (Disc.comp 0).const j).mono (Comp.iterJump_le (by omega)))⟩

end

end OAI.MathematicalPhysics.NewtonianGravity.Four.Results
