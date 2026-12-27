module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RelativeSamples
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Thrift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.InterpolationSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Coupled

/-!
# Euler quotient comparison

Here we apply the relative-sampling argument with its actual input,
obtained via cyclotomic determinants using the curve with CM by ℤ[i].
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common P4 P5 P3.Potential Real MeasureTheory
open scoped Topology ComplexOrder

open SampleSeed

lemma pair_entry {S : Finset Nat.Primes} (hs : Guarded S) :
    Entry S (P6.Star.E 1).toGS.primary ∧ Entry S (P6.Star.E 5).toGS.primary := by
  have h5 (p : Nat.Primes) (hp : p ∉ S) : 5 < p.val := by
    have hp : (5:ℝ) < p.val := by
      nlinarith [hs p hp,T₀_large,log_le_sub_one_of_pos
        (show (0:ℝ) < p.val by exact_mod_cast p.prop.pos)]
    exact_mod_cast hp
  exact ⟨(Entry.av_iff _ _).mpr fun p hp => (P6.Star.pair_good p (h5 p hp)).1,
    (Entry.av_iff _ _).mpr fun p hp => (P6.Star.pair_good p (h5 p hp)).2⟩

theorem relativeSamples (B : Basin) : RelativeSamples B := by
  classical
  intro S I hs h
  refine ⟨Star.E 1, (pair_entry hs).1, ?_⟩
  apply Prim.mint.basket B (Finset.mem_insert_self (Star.E 1) I) (S := S)
  · intro E he
    have p : Entry S E.toGS.primary ∧ E.HasPeer := by
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ⟨(pair_entry hs).1, EC.hasPeer_zero Star.coupled_five.zero⟩
      · exact h E he
    exact ⟨⟨hs,(entry_ell _ _).mp p.1⟩,p.2⟩
  · intro b A a F f n hn
    exact (b.exact_value hn ⟨A,a⟩ ⟨F,f⟩).2

/-- The comparison, given cancellation of degrees. -/
theorem comp_of_degree (E T F G : EC ℚ) (r : ℕ)
    (pE : E.HasPeer) (pT : T.HasPeer) (pF : F.HasPeer) (pG : G.HasPeer)
    (hd : ∀ B : Basin, B.degree E.toGS - B.degree T.toGS + r * (B.degree F.toGS - B.degree G.toGS) = 0)
    (hr : E.rank + r * F.rank = T.rank + r * G.rank) :
    PairComparison E T F G r :=
  (relativeSamples Basin.chosen).comp _ _ _ _ _ pE pT pF pG (hd _) hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
