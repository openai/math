module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Germ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Uniform


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct Topology

lemma pair_exists {S : Finset Nat.Primes} (hs : Guarded S) :
    ∃ X Y : AV ℚ, Entry S X.toGS.primary ∧ Entry S Y.toGS.primary ∧
      X.rank ≠ Y.rank ∧ X.toGS.GeomIsogenous Y.toGS :=
  let c := P6.Star.coupled_five
  ⟨_, _, (pair_entry hs).1, (pair_entry hs).2, by simp [c.zero,c.one], c.geom⟩

theorem calibrated_via_pair (B : Basin) : Calibrated B := by
  intro S hs
  have c := P6.Star.coupled_five
  obtain ⟨hf,hg⟩ := five_goal
  exact Aligned.of_pair hs (P6.Star.E 1) (P6.Star.E 5) (by simp [c.zero,c.one]) hf hg ((relativeSamples B).matching hs
    (by intro i; fin_cases i; exact (pair_entry hs).2; exact (pair_entry hs).1)
    (by intro i; fin_cases i; exact c.peer; exact EC.hasPeer_zero c.zero)
    (by simp [Fin.sum_univ_two]))
    (pair_entry hs).1 (pair_entry hs).2 c.geom

theorem central_germs_via_pair (B : Basin) (A : AV ℚ) {S : Finset Nat.Primes}
    (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    CentralGerm (gamma B S) 1 (-B.degree (GS.Gm ℚ)) ∧
      CentralGerm (R B A S) A.rank (log A.B + B.degree A.toGS) :=
  let h := calibrated_via_pair B
  ⟨germ_gamma h hs, germ_av h A hs ha⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
