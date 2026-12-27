module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Batch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.HarvestProof.Assembly

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed

open P2
/-- Under the local switching hypotheses (`Tests`), build a batch of
cutting forms of controlled height. Each root has a large Galois orbit;
under finiteness, there are many roots in each marked tube. -/
theorem harvest (X : Surface) (P : Projection X) (m : ℕ) :
    ∃ C : ℝ, ∀ (p q : Nat.Primes) (F : Level)
      (x : Fin m → Above p → X.Pt) d k H,
      Tests F x d k H P q →
      ∃ b : Batch X d, Harvest F x b k (C*H) P := by
  exact HarvestProof.harvest X P m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed
