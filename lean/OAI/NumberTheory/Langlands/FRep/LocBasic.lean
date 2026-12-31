module

public import OAI.NumberTheory.Langlands.FRep.GeoLoc
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.FRep.OpenKer
import OAI.NumberTheory.Langlands.FRep.FRepExact
import OAI.NumberTheory.Langlands.TateBasic

/-!
# Localization calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


variable {k l : Type} [Field k] [Field l]
  {F : Type} [Field F] [NumberField F]

section

variable {K L : Type} [Field K] [Field L] {X Y Z : FRep k (AbsGal K)}
  (f : ClosureHom K L)

lemma SES.galRes (e : X.SES Y Z) : (X.galRes f).SES (Y.galRes f) (Z.galRes f) :=
  e.comp _

lemma IsSubquotient.galRes (e : X.IsSubquotient Y) : (X.galRes f).IsSubquotient (Y.galRes f) :=
  e.comp _

lemma OpenKer.galRes (h : X.OpenKer) : (X.galRes f).OpenKer :=
  h.comp _ f.galMap.continuous

end

variable (X Y : FRep k (AbsGal F)) (v : FinPlace F)

lemma loc_one : (1 : FRep k (AbsGal F)).loc v = 1 := rfl

lemma loc_zero : (0 : FRep k (AbsGal F)).loc v = 0 := rfl

lemma loc_prod : (X.prod Y).loc v = (X.loc v).prod (Y.loc v) := rfl

lemma loc_pi {ι : Type} [Finite ι] (V : ι → FRep k (AbsGal F)) :
    (pi V).loc v = pi (fun i => (V i).loc v) := rfl

lemma loc_tensor : (X.tensor Y).loc v = (X.loc v).tensor (Y.loc v) := rfl

lemma loc_dual : X.dual.loc v = (X.loc v).dual := galRes_dual ..

lemma loc_map (f : k →+* l) : (X.map f).loc v = (X.loc v).map f := rfl

variable {X Y} {Z : FRep k (AbsGal F)}

lemma Iso.loc (e : X.Iso Y) : (X.loc v).Iso (Y.loc v) :=
  e.galRes _

lemma SES.loc (e : X.SES Y Z) : (X.loc v).SES (Y.loc v) (Z.loc v) :=
  e.galRes _

lemma IsSubquotient.loc (e : X.IsSubquotient Y) : (X.loc v).IsSubquotient (Y.loc v) :=
  e.galRes _

lemma IsContinuous.loc [TopologicalSpace k] (h : X.IsContinuous) : (X.loc v).IsContinuous :=
  h.galRes _

lemma OpenKer.loc (h : X.OpenKer) : (X.loc v).OpenKer :=
  h.galRes _

variable {p : ℕ} [Fact p.Prime]

lemma loc_tate (X : FRep (QpBar p) (AbsGal F)) (n : ℤ) :
    (X.tate n).loc v = (X.loc v).tate n := galRes_tate ..

variable (p) in
lemma loc_tateLine (n : ℤ) :
    (tateLine F p n).loc v = tateLine v.Comp p n := galRes_tateLine ..

end OAI.NumberTheory.Langlands.FRep
