module

public import OAI.NumberTheory.Langlands.BUP.UltraDef

/-!
# Bounded ultraproduct theorem: statement
-/

public section

namespace OAI.NumberTheory.Langlands.BUP

open DG CategoryTheory

class Law : Prop where
  priced {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] [U.CI]
    {K : BUP U C} {s : Series U C} : K.Matches s → K.Valid
  large {I : Type} (U : UFrame I) (C : I → DGCat.{0}) [∀ i, Stable (C i)]
    (P : Prices C) : (BUP.large U C P).Valid

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {s : Series U C}

lemma Valid.exists_rep (v : K.Valid) (X : K.cat.Obj) : ∃ x, Nonempty (K.ob x ≅ X) := by
  let := v.verdier.essSurj
  exact ⟨_, ⟨K.q.h.objObjPreimageIso X⟩⟩

namespace Matches

variable [Law] [U.CI]

lemma valid (m : K.Matches s) : K.Valid := Law.priced m

lemma complete (m : K.Matches s) : (K.price s m.priced).Complete :=
  (m.valid.limit _ m).complete

lemma charge (m : K.Matches s) (x : K.pre.Obj) :
    (K.price s m.priced).Z (K.ob x) = s.Z x.1 := (m.valid.limit _ m).charge x

lemma mass (m : K.Matches s) (x : K.pre.Obj) :
    (K.price s m.priced).mass (K.ob x) = s.mass x.1 := (m.valid.limit _ m).mass x

lemma r (m : K.Matches s) (p : ℝ) (x : K.pre.Obj) :
    (K.price s m.priced).r p (K.ob x) = s.r p x.1 := (m.valid.limit _ m).r p x

end Matches

end OAI.NumberTheory.Langlands.BUP
