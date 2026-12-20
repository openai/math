module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.BiAPI

/-!
# Rows after base change
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S T U X : Scheme.{0}} {u : T ⟶ S} {v : U ⟶ S}
  {A B : AGp S} {A' B' : AGp T} {A'' B'' : AGp U}


namespace Bi

def slice (P : Bi A B) (a : Cart u A' A) (y : Sec B u) : A'.alg.X.Pic :=
  P.eval (Sec.cart a rfl (Sec.identity A')) (Sec.pull A'.alg.π rfl y)

lemma picMap_slice (P : Bi A B) (a : Cart u A' A) (y : Sec B u) {t : X ⟶ T}
    {s : X ⟶ S} (w : t ≫ u = s) (x : Sec A' t) :
    x.hom.picMap (P.slice a y) = P.eval (Sec.cart a w x) (Sec.pull _ w y) := by
  rw [slice, picMap_eval _ _ _ _ ((Category.assoc ..).symm.trans
    ((congrArg (· ≫ u) x.over).trans w))]
  refine congrArg₂ P.eval (Sec.ext ?_) (Sec.ext ?_)
  · simp
  · rw [Sec.pull_hom, Sec.pull_hom, Sec.pull_hom, ← Category.assoc,x.over]

lemma slice_id (P : Bi A B) (y : Sec B (𝟙 S)) :
    P.slice (.id A) y = P.row y := by
  have e := picMap_slice P (.id A) y (Category.comp_id _) (Sec.identity A)
  rw [Sec.identity_hom, Scheme.Hom.id_picMap, Sec.cart_id] at e
  exact e

lemma slice_pullback (P : Bi A B) (a : Cart u A' A) (a' : Cart v A'' A)
    (y : Sec B u) (g : U ⟶ T) (w : g ≫ u = v)
    (α : Cart g A'' A') (p : α.alg.hom ≫ a.alg.hom = a'.alg.hom) :
    α.alg.hom.picMap (P.slice a y) = P.slice a' (Sec.pull g w y) := by
  let x : Sec A' (A''.alg.π ≫ g) := ⟨_, α.alg.pb.w⟩
  change x.hom.picMap _ = _
  rw [picMap_slice P a y (s := A''.alg.π ≫ v) (by rw [Category.assoc,w]), slice]
  refine congrArg₂ P.eval (Sec.ext ?_) (Sec.ext ?_)
  · rw [Sec.cart_hom, Sec.cart_hom, Sec.identity_hom, Category.id_comp]; exact p
  · simp

def SameRow (P : Bi A B) (y z : Sec B u) : Prop :=
  ∀ {X : Scheme} {s : X ⟶ S} (t : X ⟶ T) (w : t ≫ u = s) (x : Sec A s),
    P.eval x (Sec.pull t w y) = P.eval x (Sec.pull t w z)

lemma sameRow_slice (P : Bi A B) (a : Cart u A' A) (y z : Sec B u) :
    P.SameRow y z ↔ P.slice a y = P.slice a z := by
  refine ⟨fun h => h _ rfl _, fun h _ _ t w x => ?_⟩
  obtain ⟨x,rfl⟩ := (Sec.cart a w).surjective x
  rw [← picMap_slice, ← picMap_slice,h]

lemma sameRow_row (P : Bi A B) (y z : Sec B (𝟙 S)) :
    P.SameRow y z ↔ P.row y = P.row z := by
  rw [sameRow_slice P (.id A), slice_id, slice_id]

lemma sameRow_pull_right (P : Bi A B) {H : AGp S} (i : H ⟶ B) (y z : Sec H u) :
    (P.pull (𝟙 _) i).SameRow y z ↔ P.SameRow (Sec.map i y) (Sec.map i z) := by
  simp only [SameRow, eval_pull, Sec.map_id, Sec.pull_map]

lemma sameRow_base (P : Bi A B) (a : Cart u A' A) (b : Cart u B' B)
    {g : U ⟶ T} (w : g ≫ u = v) (y z : Sec B' g) :
    (P.base a b).SameRow y z ↔ P.SameRow (Sec.cart b w y) (Sec.cart b w z) := by
  constructor
  · intro h X s t e x
    have w' : (t ≫ g) ≫ u = s := by rw [Category.assoc,w,e]
    obtain ⟨x,rfl⟩ := (Sec.cart a w').surjective x
    rw [Sec.pull_cart _ rfl, Sec.pull_cart _ rfl, ← eval_base, ← eval_base]
    exact h ..
  · intro h X s t e x
    have q := h t (show _ = s ≫ u by rw [← w,← Category.assoc,e]) (Sec.cart a rfl x)
    rw [Sec.pull_cart _ e, Sec.pull_cart _ e, ← eval_base, ← eval_base] at q
    exact q

def Faithful (P : Bi A B) : Prop :=
  ∀ {T : Scheme} {u : T ⟶ S} (y z : Sec B u), P.SameRow y z → y = z

namespace Faithful

variable {P : Bi A B}

lemma row_injective (h : P.Faithful) : Function.Injective P.row :=
  fun _ _ e => h _ _ ((P.sameRow_row ..).mpr e)

lemma base (h : P.Faithful) (a : Cart u A' A) (b : Cart u B' B) :
    (P.base a b).Faithful :=
  fun _ _ e => (Sec.cart b rfl).injective (h _ _ ((P.sameRow_base ..).mp e))

lemma pull_right (h : P.Faithful) {H : AGp S} (i : H ⟶ B) [Mono i.alg.hom] :
    (P.pull (𝟙 _) i).Faithful := by
  intro T u y z e
  exact Sec.ext ((cancel_mono i.alg.hom).mp (congrArg Sec.hom
    (h _ _ ((P.sameRow_pull_right ..).mp e))))

end Faithful
end Bi
end OAI.NumberTheory.Transcendence.AGp
