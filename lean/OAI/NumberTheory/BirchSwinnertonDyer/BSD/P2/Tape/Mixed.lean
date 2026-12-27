module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pack.Shared
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pack.Adds.Extra

/-!
# Prime packet savings for affine costs

Input to identification of energy via amplification.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

open H Amplification

theorem savings {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]
    {F : Level} {E : Profile → ℝ}
    (cost : ∀ {p : Profile}, p.Phase F → T.AffineSlot p (E p)) :
    Savings F {l | F.Unram l} E := by
  have h : Pack.Agreement T F E := cost
  constructor
  · exact h.mixed
  · intro ι _ J M s t hJ hM hs ht hst htt hw P hP hd
    have a : Pack.Adds F J M s t := by
      refine ⟨hJ,hM,hs,ht,?_,fun i => ?_⟩
      · refine Filter.Eventually.of_forall fun z i hi => ⟨?_, fun j ne => ?_⟩
        · by_contra hj; exact Set.disjoint_left.mp (hst i) (hs z hj) (ht i z hi)
        · by_contra hj; exact Set.disjoint_left.mp (htt ne) (ht j z hj) (ht i z hi)
      obtain ⟨x,hx⟩ := hw i
      exact ⟨x,hx.trans (Set.Icc_subset_Icc le_rfl (by linarith))⟩
    exact a.extra h (P := P) Set.Subset.rfl hP hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
