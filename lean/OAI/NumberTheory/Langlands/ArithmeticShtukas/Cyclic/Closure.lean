module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Duality
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.MainAction
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Runner.Run
public import OAI.NumberTheory.Langlands.AG.Concrete.Closure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PairInvariantClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.MainProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RunnerBuild
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RetraceProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.LoopsProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CoordinateExists
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DeterminantStates
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CreatorReal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Sign
import OAI.NumberTheory.Langlands.AG.Concrete.StripeClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DictionaryClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesCrossClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

/-!
# Closure: cyclic action

`cyclicAction`: geometry, algebra and spherical identification.
`cyclicSatake`: application for spherical labelings.
`runner`: application with program coefficients (parameter `HaveLocale`
to be activated with `LatticeModifications.haveLocale`).
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications
open scoped AG.Concrete LatticeModifications.Concrete

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

local instance cyclicChowField (p : Nat.Primes) : ChowField (resField (Tilt p (Cp p))) :=
  chowField _ p.val

theorem cyclicAction {n : ℕ} [NeZero n] (a : Atlas F p n) : CyclicAction a := by
  exact action a

theorem runner [HaveLocale] : Runner l := by
  have := haveDictionary
  exact buildRunner l coordinateExists determinantStates (cyclicAction (atlasOfScope l))

theorem cyclicSatake {n : ℕ} [NeZero n] (a : Atlas F p n)
    (b : ℕ) (h : ¬ p.val ∣ b) : Nonempty (MainAction a b) := by
  have := J.allValid
  exact buildMain a (cyclicAction a) h

/-- Companion: calibration with reversal incidences. -/
theorem hasReversals (p : Nat.Primes) (n : ℕ) (E : Type) [Finite E] :
    HasReversals p.val (Base p) n E := by
  exact reversals n E p.val (Base p)

/-- Companion: calibration with determinant creation in the program. -/
theorem realizes_creator_even (p : Nat.Primes) {n : ℕ} [NeZero n] {E : Type} [Finite E]
    (d : Lists n E) (hn : 2 ≤ n) (h : Even d.L) :
    Realizes ((d.mosaic hn).create p.val (Base p)) (creator d ℚ) := by
  simpa only [(d.sign_even h).neg_one_pow, one_smul] using
    realizes_creator_signed ((d.mosaic hn).create_insertion p.val (Base p))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
