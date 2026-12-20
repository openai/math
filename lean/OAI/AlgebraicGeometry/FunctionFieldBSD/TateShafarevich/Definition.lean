module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Completion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-!
# Tate-Shafarevich group

We use étale cohomology of the represented sheaf on Spec of the global
field and on each completion, and take the kernel in degree one.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

variable (B : Base) (A : AGp (Sp B.K))

/-- Localization at a place. -/
def resH1 (v : B.V) :
    (A.et (𝟙 _)).H 1 →+ (A.et (Sp.map v.loc)).H 1 :=
  (A.etPull _ (Category.comp_id _)).H 1

/-- Everywhere locally trivial classes. -/
def shaKer : AddSubgroup ((A.et (𝟙 _)).H 1) :=
  ⨅ v : B.V, (B.resH1 A v).ker

lemma mem_shaKer (x : (A.et (𝟙 _)).H 1) :
    x ∈ B.shaKer A ↔ ∀ v, B.resH1 A v x = 0 :=
  AddSubgroup.mem_iInf

/-- Tate-Shafarevich group. -/
abbrev Sha := ↥(B.shaKer A)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
