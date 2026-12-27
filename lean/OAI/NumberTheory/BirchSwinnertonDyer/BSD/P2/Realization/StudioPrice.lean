module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy

/-!
# Entropy calculation on the studio
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization
open Log SharedCat

variable (R : Realization)
variable (M : ModuleCat.{0} ℤ) [Finite M]

lemma frame_priced {I : Type} [Fintype I] [LinearOrder I] [R.World] (B : AxBlock ℝ I) :
    Priced (R.frame.mat B) (LocalLen.weigh (R.sample M B.s))
      (Real.log (Nat.card M) / R.b ^ Fintype.card I) := by
  rw [← R.mass_ref]
  refine R.frame.priced_weigh B R.ref_pos _ _ (Real.log_nonneg ?_) ?_
  · exact_mod_cast Nat.card_pos (α := M)
  exact (elen_iso ((R.sampleRep M B.s).app (vunit _) ≪≫ R.evalUnit M)).trans (R.entropy_coeff M)

lemma studio_priced {I : Type} [Fintype I] [LinearOrder I] [R.World] (B : AxBlock ℝ I) :
    Priced (R.studio M B) (LocalLen.gauge _)
      (Real.log (Nat.card M) / R.b ^ Fintype.card I) :=
  .of_weigh (R.studio_frame M B) _ (R.frame_priced M B)
    (fun d _ => ⟨(R.studioTxn M B).app d⟩)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
