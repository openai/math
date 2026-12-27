module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.GlobalPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw

/-!
# AQ base change of ribbons

Notation for base changing to AQ via the additive push API.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4

open Log

namespace Context
variable (C : Context)

/-- Rational realization. -/
abbrev Q : Raw C.R.A ⥤ Raw C.R.AQ :=
  Raw.baseChange C.R.W.aAQ

abbrev inBlockQ (s : Set ℝ) : Subring C.R.AQ :=
  C.R.paletteAQ.live (C.model.spread s)

theorem inBlockQ_mono {s t : Set ℝ} (h : s ⊆ t) :
    C.inBlockQ s ≤ C.inBlockQ t :=
  C.R.paletteAQ.live.mono (C.model.spread_mono h)

theorem mem_inBlockQ {s : Set ℝ} (f : C.R.A) :
    C.R.W.aAQ f ∈ C.inBlockQ s ↔ f ∈ C.inBlock s :=
  Iff.rfl

end Context

namespace Ribbon
variable (X : Ribbon) (C : Context)

lemma canQ : (X.wide C).CanPush C.Q :=
  (X.frame C).canPush C.Q

/-- AQ version of a ribbon system. -/
abbrev wideQ : Wide (Place ℚ) (Raw C.R.AQ) :=
  (X.wide C).push C.Q (X.canQ C)

abbrev frameQ : (X.wideQ C).Frame :=
  (X.frame C).push C.Q

end Ribbon

namespace Wide
variable {C : Context} {X Y : Ribbon} {U : Raw C.R.A}

abbrev Hom.toQ (m : X.wide C ⟶ Y.wide C) : X.wideQ C ⟶ Y.wideQ C :=
  m.push C.Q (X.canQ C) (Y.canQ C)

abbrev Global.toQ (x : (X.wide C).Global U) : (X.wideQ C).Global U.rational :=
  x.push C.Q (X.canQ C)

abbrev Band.Local.toQ {v} (x : ((X.wide C).band v).Local U) :
    ((X.wideQ C).band v).Local U.rational :=
  x.push C.Q ((X.canQ C).band v)

lemma Global.Bound.toQ {x : (X.wide C).Global U} {a} (h : x.Bound a) :
    x.toQ.Bound a :=
  h.push _ _

lemma Band.Local.Depth.toQ {v} {x : ((X.wide C).band v).Local U} {k} (h : x.Depth k) :
    x.toQ.Depth k :=
  h.push _ _

end Wide

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
