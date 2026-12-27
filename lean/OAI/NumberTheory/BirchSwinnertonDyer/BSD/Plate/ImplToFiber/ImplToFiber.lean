module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.FamDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
# Restriction isomorphism over a contractible base
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false


namespace ImplToFiber

open TopologicalSpace

variable {A : Type} [TopologicalSpace A] [MetrizableSpace A] [ContractibleSpace A]
  {X : TopFam A} {S : Dia (TopFam A)} (M : Type) [AddCommGroup M]

open Sing
lemma vertex (h : X.Threaded) (a : A) :
    (pull (X.incl a).hom.continuous M).QI := by
  obtain ⟨e, -, he⟩ := h.trivialize a

  have h' : (pull (continuous_snd.comp e.continuous) M).QI := by
    rw [pull_comp continuous_snd e.continuous]
    exact (pull_qi_homeomorph e M).comp (pull_qi_snd _ _ M)
  rw [← h'.comp_right_iff, ← pull_comp,
      pull_congr ((continuous_snd.comp e.continuous).comp (X.incl a).hom.continuous)
        continuous_id M (fun y => congrArg Prod.snd (he y)), pull_id]
  exact DG.Hom.qi_id _

lemma diagram (h : S.ThreadedT) (a : A) :
    Function.Bijective ((S.inclT a).B M) :=
  S.ev_nat_bijective (TopFam.inclNat a) (Sing M) (fun i => vertex M (h i) a)

end ImplToFiber
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
