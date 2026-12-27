module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Songbird
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.LieFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Static
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Whiff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Berg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochGood
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Facts

/-!
# Finite full marks in the Bloch case

Use local comparisons to propagate primary-part finiteness from
a single favorable prime to all primes. No global ascent needed
here: the dimension test already propagates.
Get also full marked cohomology and the shift value at every prime.
-/

set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open Filter Common

variable (B : Basin) (A : AV ℚ)

section

variable [A.BlochSetup]

/-- The Bloch quorum. Lie frame built locally from the single
rational Lie basis. -/
@[expose]
def bloch : Quorum B A.G.primary A.MarkIdx where
  ms := A.marking
  basis := B.pool.lieFrame A.G A.basisG
  mild := B.pool.mild_lieFrame A.G A.basisG

theorem bloch_call :
    ∀ᶠ s in atTop, ∀ S : Finset Nat.Primes, Guarded S → (∀ p ∉ S, A.GoodAt (ratPlace p)) →
      (bloch B A).Call s S := by
  filter_upwards [(bloch B A).eventually_call_all] with s c S hs g
  have e : Entry S A.G.primary := fun p hp => AV.G_goodAt (g p hp)
  exact c S hs e (fun i => (A.marking i).entry e)

private lemma tuned : (bloch B A).Tuned A.selBasis := by
  intro p i
  have v := B.pool.finLie_col_basis A.G.emptyMotive p A.basisG i
  rw [OneMotive.tangentBasis, OneMotive.cofLieChart_empty] at v
  exact v.symm

end

/-- Primary-part finiteness by propagation from a single prime. -/
theorem favorable (p : Nat.Primes) : Finite (A.ShaPrimary p) := by
  let B := Basin.chosen
  obtain ⟨s, f, c⟩ := (((bloch B A).smoke A.flow (tuned B A)).and
    (bloch B A).eventually_call).exists
  obtain ⟨S, h⟩ := c.exists
  have all (q : Nat.Primes) : Finite (A.ShaPrimary q) ↔ h.defaultLoad.Luck :=
    (A.frost_iff q).symm.trans ((f S h _).frost q)
  obtain ⟨ℓ, fin⟩ := A.eventually_finite_sha_primary.exists
  exact (all p).mpr ((all ℓ).mp fin)

/-- Full marked cohomology and shift computation at every prime. -/
theorem blooms [A.BlochSetup] :
    ∀ᶠ s in atTop, ∀ S (h : (bloch B A).Call s S) (k : h.Load) p,
      (k.whistle p).Heard ∧
      ((∀ q ∉ S, A.GoodAt (ratPlace q)) →
        (k.whistle p).shift = -(A.selIndex S p : ℝ) * Real.log (p : ℝ)) := by
  filter_upwards [(bloch B A).smoke A.flow (tuned B A)] with s f S h k p
  have fin := favorable A p
  have hear : (k.whistle p).Heard :=
    ((f S h k).played p).mpr ⟨(A.frost_iff p).mpr fin, A.marking_linearIndependent p⟩
  refine ⟨hear, fun g => ?_⟩
  rw [← A.thaw_eq g p]
  exact (f S h k).wage p hear

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
