module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Eventual triangles in ultraproducts
-/

public section

namespace OAI.NumberTheory.Langlands.BUP

open DG CategoryTheory Limits Filter

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C}

lemma Valid.eventuallyExact (v : K.Valid)
    (h : ∀ x : K.pre.Obj, (∀ᶠ i in U.f, IsZero (x.1 i)) → K.Neg x.1) :
    K.EventuallyExact (D := K.cat.triCat) K.q.h := by
  let := v.pre_stable
  exact ⟨inferInstance, K.q.exact, fun x e => v.verdier.isZero_iff.mpr (h x e)⟩

variable [Law]

lemma eventuallyExact_large (P : Prices C) :
    (large U C P).EventuallyExact (D := (large U C P).cat.triCat) (large U C P).q.h :=
  (Law.large U C P).eventuallyExact (fun _ => (series U P).neg_isZero)

namespace Matches

variable [U.CI] {s : Series U C} (m : K.Matches s)
include m

lemma eventuallyExact : K.EventuallyExact (D := K.cat.triCat) K.q.h :=
  m.valid.eventuallyExact (fun x e => (m.neg x.2).mpr (s.neg_isZero e))

variable {X Y Z : K.pre.Obj}

lemma triangle (h : ∀ᶠ i in U.f, (C i).triCat.ext (X.1 i) (Y.1 i) (Z.1 i)) :
    K.cat.triCat.ext (K.ob X) (K.ob Y) (K.ob Z) :=
  m.eventuallyExact.obj_ext h

lemma obj_iso (h : ∀ᶠ i in U.f, Nonempty (X.1 i ≅ Y.1 i)) :
    Nonempty (K.ob X ≅ K.ob Y) :=
  m.eventuallyExact.obj_iso h

end Matches
end OAI.NumberTheory.Langlands.BUP
