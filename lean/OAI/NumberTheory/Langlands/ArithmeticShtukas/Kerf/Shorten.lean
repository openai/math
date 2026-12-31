module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Cross
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
## Shortening naturality at a station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications Supply PIT Emission Cuisine Filter

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

open scoped Ac

variable {P : PairYears K S} {r : ℝ} {s : P.Slides}
  (h : P.Regular U r s) {volw voln : Qty → ℝ}
  {a b : Batch (P.yr.machine m).N}

abbrev Fair (U : UFrame I) (P : PairYears K S) (m : S.Records) (a : Batch (P.yr.machine m).N) :=
  (plank U (P.wide.lamp m)).ok (glow (P.wide.lamp m) a) ∧
  (plank U (P.yr.lamp m)).ok (glow (P.yr.lamp m) a)

lemma shorten_epic (wa : Fair U P m a) : (shorten h m a).Epic := by
  rw [shorten, UFrame.Relayable.down, dite_eq_left wa]
  refine (IsoA.hom_epic _).seq (Mor.Epic.seq ?_ (IsoA.inv_epic _))
  apply ULPlan.map_epic
  filter_upwards [h.usable] with i hi
  obtain ⟨_,hi⟩ := hi
  obtain ⟨_,_,_,_,h⟩ := hi.supply ((P.yr.machine m).value a i) _ (Store.bank_top _)
  exact h.epic

lemma shorten_natural (wa : Fair U P m a) (wb : Fair U P m b)
    (f : Tape (P.yr.machine m) a b) :
    mealMap U (P.wide.lamp m) f ≫ₐ shorten h m b =
      shorten h m a ≫ₐ h.incl.map (mealMap U (P.yr.lamp m) f) := by
  refine h.relayable.down_nat _ _ _ wa.1 wa.2 _ _ _ wb.1 wb.2
    (f.map (P.wide.lamp m)) (f.map (P.yr.lamp m)) ?_
  filter_upwards [h.usable] with i hi
  obtain ⟨_,hi⟩ := hi
  exact hi.natural ((P.yr.machine m).fire i (f.val i))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
