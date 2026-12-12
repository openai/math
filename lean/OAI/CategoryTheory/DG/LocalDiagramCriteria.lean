import OAI.CategoryTheory.DG.PrismReflection

/-!
Comparisons of composable strings and categories of elements give criteria for equivalence of local
diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

structure EdgeString (C : Type u) [Category.{v} C] (n : ℕ) where
  obj : Fin (n+1) → C
  edge (i : Fin n) : obj i.castSucc ⟶ obj i.succ

namespace EdgeString

variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D]
  {E : Type*} [Category* E] {n : ℕ}

abbrev apply (F : C ⥤ D) (s : EdgeString C n) : EdgeString D n :=
  ⟨fun i => F.obj (s.obj i), fun i => F.map (s.edge i)⟩

lemma ext {s t : EdgeString C n} (h : ∀ i, s.obj i = t.obj i)
    (e : ∀ j, s.edge j ≫ eqToHom (h _) = eqToHom (h _) ≫ t.edge j) : s = t := by
  cases s with | mk a f =>
  cases t with | mk b g =>
  have : a = b := funext h
  subst b
  have : f = g := funext fun j => by simpa using e j
  subst g; rfl

/-- Assemble strings to functors. -/
def assemble (s : EdgeString C n) : ComposableArrows C n :=
  ComposableArrows.mkOfObjOfMapSucc s.obj s.edge

/-- Extract strings from functors. -/
abbrev split (f : ComposableArrows C n) : EdgeString C n :=
  ⟨f.obj, fun _ => f.map (homOfLE Fin.castSucc_lt_succ.le)⟩

def splitEquiv : ComposableArrows C n ≃ EdgeString C n where
  toFun := split
  invFun := assemble
  left_inv f := by
    refine ComposableArrows.ext (fun _ => rfl) fun i hi => ?_
    simp only [eqToHom_refl, id_comp, comp_id]
    exact ComposableArrows.mkOfObjOfMapSucc_map_succ f.obj (split f).edge i hi
  right_inv s := by
    refine ext (fun _ => rfl) fun j => ?_
    simp only [eqToHom_refl, id_comp, comp_id]
    exact ComposableArrows.mkOfObjOfMapSucc_map_succ s.obj s.edge j j.2

end EdgeString

namespace IndexedCat

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {B : I → Type} [∀ i, SmallCategory (B i)]
  {D : J → Type} [∀ j, SmallCategory (D j)]
  (s : IndexedCat B)

def strings (n : ℕ) : I ⥤ Type where
  obj i := EdgeString (B i) n
  map f := ↾(EdgeString.apply (s.act f))
  map_id i := by rw [s.id_act]; rfl
  map_comp f g := by rw [s.comp_act]; rfl

def chains (n : ℕ) : I ⥤ Type where
  obj i := ComposableArrows (B i) n
  map f := ↾(fun x => x ⋙ s.act f)
  map_id i := by rw [s.id_act]; rfl
  map_comp f g := by rw [s.comp_act]; rfl

def splitChains (n : ℕ) : s.chains n ≅ s.strings n :=
  NatIso.ofComponents (fun _ => EdgeString.splitEquiv.toIso) (by intros; rfl)

variable {s} {t : IndexedCat D} {u : I ⥤ J}

namespace Change

variable (c : s.Change t u)

def strings (n : ℕ) : s.strings n ⟶ u ⋙ t.strings n where
  app i := ↾(EdgeString.apply (c.fiberMap i))
  naturality _ _ f := by
    ext x
    exact congrArg (fun F => EdgeString.apply F x) (c.match_act f).symm

def StringEquivalences : Prop :=
  ∀ n : ℕ, DiscreteHocolimEquiv u (c.strings n)

def chains (n : ℕ) : s.chains n ⟶ u ⋙ t.chains n where
  app i := ↾(fun x => x ⋙ c.fiberMap i)
  naturality _ _ f := by
    ext x
    exact congrArg (fun F => x ⋙ F) (c.match_act f).symm

lemma strings_iff_chains : c.StringEquivalences ↔ ∀ n : ℕ, DiscreteHocolimEquiv u (c.chains n) := by
  unfold StringEquivalences
  refine forall_congr' fun n => ?_
  rw [← DiscreteHocolimEquiv.pre_iff (Resolves.iso (s.splitChains n).hom),
    ← DiscreteHocolimEquiv.post_iff (Resolves.iso (t.splitChains n).hom) (f := c.chains n)]
  rfl

end Change

structure ConstantObjects (s : IndexedCat B) (O : Type) where
  obj (i : I) : O → B i
  agree {i j : I} (f : i ⟶ j) (o : O) : (s.act f).obj (obj i o) = obj j o
  bijective (i : I) : Function.Bijective (obj i)

namespace ConstantObjects

variable {O : Type} (r : s.ConstantObjects O)

def sec (o : O) : I ⥤ Grothendieck s where
  obj i := ⟨i, r.obj i o⟩
  map f := ⟨f, eqToHom (r.agree f o)⟩
  map_id _ := rfl
  map_comp _ _ := Grothendieck.ext rfl (by simp [eqToHom_map])

end ConstantObjects
end IndexedCat

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

namespace ElementsComparison

open _root_.CategoryTheory.Prod

local notation "Δ" => SimplexCategory

abbrev overSteps {I : Type} [SmallCategory I]
    {B : I → Type} [∀ i, SmallCategory (B i)]
    (s : IndexedCat B) (X : Grothendieck s ⥤ Type) : MorphismProperty X.Elements :=
  (Grothendieck.cocart s).inverseImage (Functor.Elements.π X)

class StringTest : Prop where
  localDiagramEquiv {I J : Type} [SmallCategory I] [SmallCategory J]
      {B : I → Type} [∀ i, SmallCategory (B i)]
      {D : J → Type} [∀ j, SmallCategory (D j)]
      {s : IndexedCat B} {t : IndexedCat D} {u : I ⥤ J} {c : s.Change t u}
      (h : c.StringEquivalences) :
    LocalDiagramEquiv SmallSSet (Grothendieck.cocart s) (Grothendieck.cocart t) c.totalMap

class ElementTest : Prop where
  preservesHolim
      {B : Topology.Prismᵒᵖ → Type} [∀ i, SmallCategory (B i)]
      {s : IndexedCat B} {O : Type} (r : s.ConstantObjects O)
      {X F : Grothendieck s ⥤ Type} (a : F ⟶ X)
      (h : ∀ o, WeakEq (whiskerLeft (Topology.Prism.simplexFunctor.op ⋙ r.sec o) a))
      {Y : X.Elements ⥤ SmallSSet} (hY : Inverts (overSteps s X) Y) :
    PreservesHolim a.mapElements Y
  preservesHolim_diag
      {B : Topology.Prismᵒᵖ → Type} [∀ i, SmallCategory (B i)]
      {s : IndexedCat B} {O : Type} (r : s.ConstantObjects O)
      {X : Grothendieck s ⥤ Type} {F : Δᵒᵖ × Grothendieck s ⥤ Type}
      (a : F ⟶ snd _ _ ⋙ X)
      (h : ∀ o, WeakEq (whiskerLeft ((𝟭 _).prod' (Topology.Prism.simplexFunctor.op ⋙ r.sec o)) a))
      {Y : X.Elements ⥤ SmallSSet} (hY : Inverts (overSteps s X) Y) :
    PreservesHolim (mapElements _ a) Y

end ElementsComparison

section

variable {I : Type} [SmallCategory I] {B : I → Type} [∀ i, SmallCategory (B i)]
  {s : IndexedCat B} {C : Type u} [Category.{v} C] [Relative C]
  {X : Grothendieck s ⥤ C}

lemma Grothendieck.InvertsCocart.inverts (h : InvertsCocart X) :
    Inverts (Grothendieck.cocart s) X :=
  fun _ _ _ => h.cocart

lemma Inverts.stable (h : Inverts (Grothendieck.cocart s) X) : Grothendieck.InvertsCocart X :=
  fun _ _ _ _ => h _ (Grothendieck.cocart_lift ..)

end

namespace IndexedCat.Change.StringEquivalences

open Grothendieck

variable [ElementsComparison.StringTest]
  {I J : Type} [SmallCategory I] [SmallCategory J]
  {B : I → Type} [∀ i, SmallCategory (B i)]
  {D : J → Type} [∀ j, SmallCategory (D j)]
  {s : IndexedCat B} {t : IndexedCat D} {u : I ⥤ J} {c : s.Change t u}

lemma localDiagramEquiv (h : c.StringEquivalences) :
    LocalDiagramEquiv SmallSSet (cocart s) (cocart t) c.totalMap :=
  ElementsComparison.StringTest.localDiagramEquiv h

end IndexedCat.Change.StringEquivalences

end

end OAI.CategoryTheory.DG
