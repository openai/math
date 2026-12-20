module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Line
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DualAbelianFamily
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Mapping

/-! Sections over U are equivalent to rational points of the generic fiber. -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Family

variable {B : Base} {w : Window B} (f : Family w)

theorem mappingA : NeronMapping w.η f.A.alg.π :=
  f.N.mapping.restrict f.aU w.triangle

theorem mappingD : NeronMapping w.η f.D.alg.π :=
  f.M.mapping.restrict f.dU w.triangle

def secA : Sec f.A (𝟙 _) ≃+ f.Aη.ratPt :=
  (AddEquiv.ofBijective _ (f.mappingA.bijective_base f.aη)).trans Sec.ofRat.symm

def secD : Sec f.D (𝟙 _) ≃+ f.Dη.ratPt :=
  (AddEquiv.ofBijective _ (f.mappingD.bijective_base f.dη)).trans Sec.ofRat.symm

@[simp]
lemma ofRat_secA (x : Sec f.A (𝟙 _)) :
    Sec.ofRat (f.secA x) = Sec.base f.aη x := by
  rw [secA, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, AddEquiv.ofBijective_apply]

@[simp]
lemma ofRat_secD (x : Sec f.D (𝟙 _)) :
    Sec.ofRat (f.secD x) = Sec.base f.dη x := by
  rw [secD, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, AddEquiv.ofBijective_apply]

section
variable {p : ℕ} [Fact p.Prime] (g : Family (Line.win p))

def ratA : g.A.ratPt ≃+ g.Aη.ratPt := Sec.ofRat.trans g.secA

def ratD : g.D.ratPt ≃+ g.Dη.ratPt := Sec.ofRat.trans g.secD

@[simp]
lemma ofRat_ratA (x : g.A.ratPt) :
    Sec.ofRat (g.ratA x) = Sec.base g.aη (Sec.ofRat x) := by
  rw [ratA, AddEquiv.trans_apply, ofRat_secA]

@[simp]
lemma ofRat_ratD (x : g.D.ratPt) :
    Sec.ofRat (g.ratD x) = Sec.base g.dη (Sec.ofRat x) := by
  rw [ratD, AddEquiv.trans_apply, ofRat_secD]

end

end OAI.AlgebraicGeometry.FunctionFieldBSD.Family
