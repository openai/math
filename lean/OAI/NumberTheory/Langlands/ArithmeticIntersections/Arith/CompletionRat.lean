module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Rat
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Met
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric

/-!
# Completion doesn't change the rational category

Used on horizontal categories to identify their code categories.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith}

theorem Map.ratAF_faithful (m : Map R S) : m.ratAF.Faithful :=
  fun _ _ _ _ e =>
    rat_faithful (m.faithfulG (congrArg S.ratClass.gen.map e))

theorem FormCompletion.Valid.rat_equiv {Q : R.FormCompletion} (h : Q.Valid) :
    Q.incl.ratAF.IsEquiv where
  faithful := Q.incl.ratAF_faithful
  full := h.cutExact.full_rat fun _ _ f => ⟨f,rfl⟩
  essSurj (A : Q.S.Bundle) := by
    obtain ⟨L, e⟩ := h.near_old A.form
    have r : A.Rat (Q.incl.bundle L.rep) (IsoA.refl _).hom :=
      (Bundle.pole_lt_top ..).mp ((A.form.pole_aid_le_edist (Q.form L)).trans_lt e)
    exact ⟨L.rep, ⟨r.iso.symm⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
