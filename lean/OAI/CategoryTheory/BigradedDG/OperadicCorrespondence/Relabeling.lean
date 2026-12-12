import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms

/-!
Relabeling objects preserves the homology comparison. Composition and duality are expressed through
the corresponding tensor maps.
-/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Morita.BundledCategory
open scoped Morita

namespace Morita.QuasiFunctor

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f : I → J}

private lemma readTarget (F : Morita.QuasiFunctor A B f) (i i' : I)
    (j j' : J) (e : f i = j) (e' : f i' = j')
    (x : A.cohomHom i i') (y : B.cohomHom j j')
    (h : Eq.mp (congrArg (F.bimodule.cohomology i') e') (F.mark i') ◁ y =
         x ▷ Eq.mp (congrArg (F.bimodule.cohomology i) e) (F.mark i)) :
    BundledHom.ofHom (S := B.bundled) y =
      BundledHom.ofHom (S := B.bundled) (x := f i) (y := f i') (F.mapCohomology (i := i)
          (i' := i') x) := by
  subst j j'
  exact congrArg (BundledHom.ofHom (S := B.bundled) (x := f i) (y := f i')) <| (F.universal i' _).injective <|
    h.trans (F.lift_mark x).symm

lemma bundledHom_sub (F : Morita.QuasiFunctor A B f) (s : K → I) (t : L → J)
    (g : K → L) (e : ∀ k, f (s k) = t (g k))
    (k k' : K) (x : (A.restrict s).cohomHom k k') :
    BundledHom.ofHom (S := B.bundled) (x := t (g k)) (y := t (g k'))
      ((F.sub s t g e).mapCohomology x) =
      BundledHom.ofHom (S := B.bundled) (x := f (s k)) (y := f (s k'))
        (F.mapCohomology (i := s k) (i' := s k') x) :=
  F.readTarget _ _ _ _ (e k) (e k') x _ ((F.sub s t g e).lift_mark x)

end Morita.QuasiFunctor

namespace OperadicCorrespondence

structure Relabeling (S : Morita.BundledCategory) where
  Obj : Type
  key : Obj ≃ S

namespace Relabeling

variable {S T U : Morita.BundledCategory} (P : Relabeling S) (Q : Relabeling T) (R : Relabeling U)

abbrev category : Morita.BundledCategory := ⟨P.Obj, S.underlying.restrict P.key⟩

def forgetClass (x : BundledHom P.category) : BundledHom S := ⟨P.key x.src, P.key x.tgt, x.val⟩

lemma low_id (x : P.category) : P.forgetClass (.id x) = .id (P.key x) := rfl

lemma low_injective : Function.Injective P.forgetClass := by
  rintro ⟨x, y, f⟩ ⟨x', y', g⟩ e
  obtain rfl : x = x' := P.key.injective (congrArg BundledHom.src e)
  obtain rfl : y = y' := P.key.injective (congrArg BundledHom.tgt e)
  obtain rfl : f = g := BundledHom.ofHom_inj (S := S) (x := P.key x) (y := P.key y) e
  rfl

abbrev identity (S : Morita.BundledCategory) : Relabeling S := ⟨S, .refl S⟩

section
variable (b : Binary S T U) (f : P.category → Q.category → R.category)
  (e : ∀ x y, R.key (f x y) = b (P.key x) (Q.key y))

abbrev binary (e : ∀ x y, R.key (f x y) = b (P.key x) (Q.key y)) :
    Binary P.category Q.category R.category where
  obj := f
  arrow := b.arrow.sub
    (fun xy : P.category × Q.category => (P.key xy.1, Q.key xy.2))
    R.key _ (fun xy => (e xy.1 xy.2).symm)

lemma low_binary (x : BundledHom P.category) (y : BundledHom Q.category) :
    R.forgetClass ((binary P Q R b f e).mapBundledHom x y) = b.mapBundledHom (P.forgetClass x)
      (Q.forgetClass y) :=
  b.arrow.bundledHom_sub
    (fun xy : P.category × Q.category => (P.key xy.1, Q.key xy.2)) R.key
    (Function.uncurry f) (fun xy => (e xy.1 xy.2).symm)
    (x.src, y.src) (x.tgt, y.tgt) (Morita.crossProduct x.val y.val)

end

open _root_.CategoryTheory DG

def forget : P.category.dgCategory ⟶ S.dgCategory := S.underlying.inclusionFunctor P.key

private lemma lift_forget (A : DG.DGCat) (f : A ⟶ S.dgCategory)
    (d : A.Obj → P.category) (e : f.obj = P.key ∘ d) :
    ∃ g : A ⟶ P.category.dgCategory, g ≫ P.forget = f := by
  rcases f with ⟨_, m, c, u⟩
  cases e
  exact ⟨⟨d, m, c, u⟩, rfl⟩

private lemma mono_forget {A : DG.DGCat} (f g : A ⟶ P.category.dgCategory)
    (e : f ≫ P.forget = g ≫ P.forget) : f = g := by
  have objs : f.obj = g.obj := funext fun x =>
    P.key.injective (congrArg (fun h => h.obj x) e)
  rcases f with ⟨d, m, c, u⟩
  rcases g with ⟨_, n, a, b⟩
  cases objs
  change (⟨P.key ∘ d, m, c, u⟩ : A ⟶ S.dgCategory) = ⟨_, n, a, b⟩ at e
  cases e
  rfl

instance : IsIso P.forget := by
  obtain ⟨g, eg⟩ := P.lift_forget S.dgCategory (𝟙 _) P.key.symm
    (funext fun x => (P.key.apply_symm_apply x).symm)
  refine ⟨g, P.mono_forget _ _ ?_, eg⟩
  rw [Category.assoc, eg, Category.comp_id, Category.id_comp]

def forgetOnHomology : P.category ⥤ₕ S :=
  ⟨P.key, Morita.toQuasiFunctor (show P.category ⥤₀ S from P.forget)⟩

lemma forgetOnHomology_h {x y : P.category} (f : P.category.cohomology x y) :
    P.forgetOnHomology.mapCohomology f = f := by
  refine (Morita.toQuasiFunctor_cohomology (show P.category ⥤₀ S from P.forget) _ _ f).trans ?_
  obtain ⟨_, _, rfl⟩ := (P.category.homComplex x y).surj f
  rfl

lemma forgetOnHomology_ff : P.forgetOnHomology.underlying.FullyFaithful := by
  intro x y
  change Function.Bijective (P.forgetOnHomology.mapCohomology (x := x) (y := y))
  rw [funext P.forgetOnHomology_h]
  exact Function.bijective_id

lemma forgetOnHomology_over (x : BundledHom P.category) :
    P.forgetOnHomology.mapBundledHom x = P.forgetClass x :=
  congrArg (BundledHom.ofHom (S := S)) (P.forgetOnHomology_h x.val)

end Relabeling
end OperadicCorrespondence

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open Morita.BundledCategory

structure Composition (P : Type) where
  rawHom : P → P → Morita.BundledCategory
  rawUnit (p) : rawHom p p
  rawComp {p q r} : Binary (rawHom p q) (rawHom q r) (rawHom p r)
  rawAssoc {p q r s} (f : BundledHom (rawHom p q)) (g : BundledHom (rawHom q r)) (h : BundledHom (rawHom r s)) :
    rawComp.mapBundledHom (rawComp.mapBundledHom f g) h = rawComp.mapBundledHom f (rawComp.mapBundledHom g h)
  rawLeftUnit {p q} (f : BundledHom (rawHom p q)) : rawComp.mapBundledHom (.id (rawUnit p)) f = f
  rawRightUnit {p q} (f : BundledHom (rawHom p q)) : rawComp.mapBundledHom f (.id (rawUnit q)) = f

variable {P : Type}

structure LeftAction (T : Composition P) where
  rawModule : P → Morita.BundledCategory
  rawLeftAction {p q} : Binary (T.rawHom p q) (rawModule q) (rawModule p)
  rawAssoc {p q r} (f : BundledHom (T.rawHom p q)) (g : BundledHom (T.rawHom q r)) (h : BundledHom (rawModule r)) :
    rawLeftAction.mapBundledHom (T.rawComp.mapBundledHom f g) h = rawLeftAction.mapBundledHom f (rawLeftAction.mapBundledHom g h)
  rawLeftUnit {p} (f : BundledHom (rawModule p)) : rawLeftAction.mapBundledHom (.id (T.rawUnit p)) f = f

structure RightAction (T : Composition P) where
  J : Type
  leftAction : J → LeftAction T
  rawModule : P → Morita.BundledCategory
  target : J → Morita.BundledCategory
  rawRightAction {p q} : Binary (rawModule p) (T.rawHom p q) (rawModule q)
  rawPairing (j) {p} : Binary (rawModule p) ((leftAction j).rawModule p) (target j)
  rawAssoc {p q r} (f : BundledHom (rawModule p)) (g : BundledHom (T.rawHom p q)) (h : BundledHom (T.rawHom q r)) :
    rawRightAction.mapBundledHom (rawRightAction.mapBundledHom f g) h = rawRightAction.mapBundledHom f (T.rawComp.mapBundledHom g h)
  rawRightUnit {p} (f : BundledHom (rawModule p)) : rawRightAction.mapBundledHom f (.id (T.rawUnit p)) = f
  rawMixedAssoc (j) {p q} (f : BundledHom (rawModule p)) (g : BundledHom (T.rawHom p q)) (h : BundledHom ((leftAction j).rawModule q)) :
    (rawPairing j).mapBundledHom (rawRightAction.mapBundledHom f g) h = (rawPairing j).mapBundledHom f ((leftAction j).rawLeftAction.mapBundledHom g h)

variable {p q r s : P}

namespace Composition
variable (T : Composition P)

lemma assoc_obj0 (a : T.rawHom p q) (b : T.rawHom q r) (c : T.rawHom r s) :
    T.rawComp (T.rawComp a b) c = T.rawComp a (T.rawComp b c) :=
  congrArg BundledHom.src (T.rawAssoc (.id a) (.id b) (.id c))

lemma left_obj0 (a : T.rawHom p q) : T.rawComp (T.rawUnit p) a = a :=
  congrArg BundledHom.src (T.rawLeftUnit (.id a))

lemma right_obj0 (a : T.rawHom p q) : T.rawComp a (T.rawUnit q) = a :=
  congrArg BundledHom.src (T.rawRightUnit (.id a))

structure Generator (p q : P) where
  call {r : P} : T.rawHom r p → T.rawHom r q
  law {r : P} (a : T.rawHom r p) : call a = T.rawComp a (call (T.rawUnit p))

lemma generator_ext {a b : T.Generator p q} (eq : ∀ {r : P} (x : T.rawHom r p), a.call x =
      b.call x) :
    a = b := by
  have : @Generator.call _ _ _ _ a = @Generator.call _ _ _ _ b :=
    funext fun _ => funext fun _ => eq _
  cases a; cases b; cases this; rfl

abbrev relabeling : Relabeling (T.rawHom p q) where
  Obj := T.Generator p q
  key := {
    toFun t := t.call (T.rawUnit p)
    invFun x := ⟨fun a => T.rawComp a x, fun _ => by rw [T.left_obj0]⟩
    left_inv t := T.generator_ext (fun a => (t.law a).symm)
    right_inv := T.left_obj0
  }

abbrev hom (p q : P) : Morita.BundledCategory := (T.relabeling (p := p) (q := q)).category

abbrev unit (p : P) : T.hom p p :=
  ⟨fun x => x, fun x => (T.right_obj0 x).symm⟩

abbrev make (a : T.Generator p q) (b : T.Generator q r) : T.Generator p r where
  call x := b.call (a.call x)
  law x := by
    rw [b.law (a.call x), b.law (a.call (T.rawUnit p))]
    rw [a.law x, T.assoc_obj0]

abbrev compose : Binary (T.hom p q) (T.hom q r) (T.hom p r) :=
  Relabeling.binary T.relabeling T.relabeling T.relabeling T.rawComp T.make
    (fun a b => Generator.law b (Generator.call a (T.rawUnit p)))

lemma key_unit (p : P) : T.relabeling.key (T.unit p) = T.rawUnit p := rfl

lemma key_compose (x : T.hom p q) (y : T.hom q r) :
    T.relabeling.key (T.compose x y) = T.rawComp (T.relabeling.key x) (T.relabeling.key y) :=
  Generator.law y (Generator.call x (T.rawUnit p))

lemma low_compose (f : BundledHom (T.hom p q)) (g : BundledHom (T.hom q r)) :
    T.relabeling.forgetClass (T.compose.mapBundledHom f g) = T.rawComp.mapBundledHom
      (T.relabeling.forgetClass f) (T.relabeling.forgetClass g) :=
  Relabeling.low_binary ..

lemma assoc_over (f : BundledHom (T.hom p q)) (g : BundledHom (T.hom q r))
    (h : BundledHom (T.hom r s)) :
    T.compose.mapBundledHom (T.compose.mapBundledHom f g) h = T.compose.mapBundledHom f
      (T.compose.mapBundledHom g h) := by
  apply T.relabeling.low_injective
  rw [low_compose, low_compose, low_compose, low_compose, T.rawAssoc]

lemma right_over (f : BundledHom (T.hom p q)) : T.compose.mapBundledHom f (.id (T.unit q)) = f := by
  apply T.relabeling.low_injective
  rw [low_compose, Relabeling.low_id, key_unit, T.rawRightUnit]

variable {a a' : T.hom p q} {b b' : T.hom q r} {c c' : T.hom r s}

lemma assoc (f : (T.hom p q).cohomology a a') (g : (T.hom q r).cohomology b b')
    (h : (T.hom r s).cohomology c c') :
    T.compose.map (T.compose.map f g) h = T.compose.map f (T.compose.map g h) :=
  BundledHom.ofHom_inj (T.assoc_over (.ofHom f) (.ofHom g) (.ofHom h))

lemma compose_unit (f : (T.hom p q).cohomology a a') :
    T.compose.map f ((T.hom q q).one (T.unit q)) = f :=
  BundledHom.ofHom_inj (T.right_over (.ofHom f))

end Composition

namespace LeftAction
variable {T : Composition P} (W : LeftAction T)

lemma assoc_obj0 (a : T.rawHom p q) (b : T.rawHom q r) (c : W.rawModule r) :
    W.rawLeftAction (T.rawComp a b) c = W.rawLeftAction a (W.rawLeftAction b c) :=
  congrArg BundledHom.src (W.rawAssoc (.id a) (.id b) (.id c))

lemma left_obj0 (a : W.rawModule p) : W.rawLeftAction (T.rawUnit p) a = a :=
  congrArg BundledHom.src (W.rawLeftUnit (.id a))

structure Generator (p : P) where
  call {r : P} : T.rawHom r p → W.rawModule r
  law {r : P} (a : T.rawHom r p) : call a = W.rawLeftAction a (call (T.rawUnit p))

lemma generator_ext {a b : W.Generator p} (eq : ∀ {r : P} (x : T.rawHom r p), a.call x = b.call x) :
    a = b := by
  have : @Generator.call _ _ _ _ a = @Generator.call _ _ _ _ b :=
    funext fun _ => funext fun _ => eq _
  cases a; cases b; cases this; rfl

abbrev relabeling : Relabeling (W.rawModule p) where
  Obj := W.Generator p
  key := {
    toFun t := t.call (T.rawUnit p)
    invFun x := ⟨fun a => W.rawLeftAction a x, fun _ => by rw [W.left_obj0]⟩
    left_inv t := W.generator_ext (fun a => (t.law a).symm)
    right_inv := W.left_obj0
  }

abbrev module (p : P) : Morita.BundledCategory := (W.relabeling (p := p)).category

abbrev make (a : T.Generator p q) (b : W.Generator q) : W.Generator p where
  call x := b.call (a.call x)
  law x := by
    rw [b.law (a.call x), b.law (a.call (T.rawUnit p))]
    rw [a.law x, W.assoc_obj0]

abbrev actLeft : Binary (T.hom p q) (W.module q) (W.module p) :=
  Relabeling.binary T.relabeling W.relabeling W.relabeling W.rawLeftAction W.make
    (fun a b => Generator.law b (Composition.Generator.call a (T.rawUnit p)))

lemma key_actLeft (x : T.hom p q) (y : W.module q) :
    W.relabeling.key (W.actLeft x y) = W.rawLeftAction (T.relabeling.key x) (W.relabeling.key y) :=
  Generator.law y (Composition.Generator.call x (T.rawUnit p))

lemma low_actLeft (f : BundledHom (T.hom p q)) (g : BundledHom (W.module q)) :
    W.relabeling.forgetClass (W.actLeft.mapBundledHom f g) = W.rawLeftAction.mapBundledHom
      (T.relabeling.forgetClass f) (W.relabeling.forgetClass g) :=
  Relabeling.low_binary ..

lemma assoc_over (f : BundledHom (T.hom p q)) (g : BundledHom (T.hom q r))
    (h : BundledHom (W.module r)) :
    W.actLeft.mapBundledHom (T.compose.mapBundledHom f g) h = W.actLeft.mapBundledHom f
      (W.actLeft.mapBundledHom g h) := by
  apply W.relabeling.low_injective
  rw [low_actLeft, T.low_compose, low_actLeft, low_actLeft, W.rawAssoc]

lemma left_over (f : BundledHom (W.module p)) : W.actLeft.mapBundledHom (.id (T.unit p)) f = f := by
  apply W.relabeling.low_injective
  rw [low_actLeft, Relabeling.low_id, T.key_unit, W.rawLeftUnit]

lemma assoc {a a' : T.hom p q} {b b' : T.hom q r} {c c' : W.module r}
    (f : (T.hom p q).cohomology a a') (g : (T.hom q r).cohomology b b')
      (h : (W.module r).cohomology c c') :
    W.actLeft.map (T.compose.map f g) h = W.actLeft.map f (W.actLeft.map g h) :=
  BundledHom.ofHom_inj (W.assoc_over (.ofHom f) (.ofHom g) (.ofHom h))

lemma unit_actLeft {a a' : W.module p} (f : (W.module p).cohomology a a') :
    W.actLeft.map ((T.hom p p).one (T.unit p)) f = f :=
  BundledHom.ofHom_inj (W.left_over (.ofHom f))

end LeftAction

namespace RightAction
variable {T : Composition P} (V : RightAction T)

lemma assoc_obj0 (a : V.rawModule p) (b : T.rawHom p q) (c : T.rawHom q r) :
    V.rawRightAction (V.rawRightAction a b) c = V.rawRightAction a (T.rawComp b c) :=
  congrArg BundledHom.src (V.rawAssoc (.id a) (.id b) (.id c))

lemma right_obj0 (a : V.rawModule p) : V.rawRightAction a (T.rawUnit p) = a :=
  congrArg BundledHom.src (V.rawRightUnit (.id a))

lemma join_obj0 (j : V.J) (a : V.rawModule p) (b : T.rawHom p q)
    (c : (V.leftAction j).rawModule q) :
    V.rawPairing j (V.rawRightAction a b) c = V.rawPairing j a
      ((V.leftAction j).rawLeftAction b c) :=
  congrArg BundledHom.src (V.rawMixedAssoc j (.id a) (.id b) (.id c))

structure Generator (p : P) where
  call {q : P} : T.hom p q → V.rawModule q
  eval (j : V.J) : (V.leftAction j).module p → V.target j
  law {q : P} (a : T.hom p q) : call a = V.rawRightAction (call (T.unit p)) (T.relabeling.key a)
  joint (j : V.J) (e : (V.leftAction j).module p) :
    eval j e = V.rawPairing j (call (T.unit p)) ((V.leftAction j).relabeling.key e)

lemma generator_ext {a b : V.Generator p}
    (e₁ : ∀ {q : P} (x : T.hom p q), a.call x = b.call x)
    (e₂ : ∀ (j : V.J) (x : (V.leftAction j).module p), a.eval j x = b.eval j x) :
    a = b := by
  have e : @Generator.call _ _ _ _ a = @Generator.call _ _ _ _ b := by
    funext q x; exact e₁ x
  have f : a.eval = b.eval := by
    funext j x; exact e₂ j x
  cases a; cases b; cases e; cases f; rfl

abbrev relabeling : Relabeling (V.rawModule p) where
  Obj := V.Generator p
  key := {
    toFun t := t.call (T.unit p)
    invFun x := {
      call a := V.rawRightAction x (T.relabeling.key a)
      eval j e := V.rawPairing j x ((V.leftAction j).relabeling.key e)
      law _ := by rw [T.key_unit, V.right_obj0]
      joint _ _ := by rw [T.key_unit, V.right_obj0]
    }
    left_inv t := V.generator_ext (fun _ => (t.law _).symm) (fun _ _ => (t.joint ..).symm)
    right_inv := V.right_obj0
  }

abbrev module (p : P) : Morita.BundledCategory := (V.relabeling (p := p)).category

abbrev make (d : V.Generator p) (a : T.hom p q) : V.Generator q where
  call b := d.call (T.compose a b)
  eval j e := d.eval j ((V.leftAction j).actLeft a e)
  law b := by
    change d.call (T.compose a b) = V.rawRightAction (d.call a) _
    rw [d.law (T.compose a b), d.law a, T.key_compose, V.assoc_obj0]
  joint j e := by
    change d.eval j _ = V.rawPairing j (d.call a) _
    rw [d.joint, d.law a, LeftAction.key_actLeft, V.join_obj0]

abbrev actRight : Binary (V.module p) (T.hom p q) (V.module q) :=
  Relabeling.binary V.relabeling T.relabeling V.relabeling V.rawRightAction V.make
    (fun d a => Generator.law d a)

abbrev pairModules (j : V.J) : Binary (V.module p) ((V.leftAction j).module p) (V.target j) :=
  Relabeling.binary V.relabeling (V.leftAction j).relabeling (.identity (V.target j))
    (V.rawPairing j)
    (fun d e => Generator.eval d j e) (fun d e => Generator.joint d j e)

lemma key_pairModules (j : V.J) (d : V.module p) (e : (V.leftAction j).module p) :
    V.pairModules j d e = V.rawPairing j (V.relabeling.key d) ((V.leftAction j).relabeling.key e) :=
  Generator.joint d j e

lemma low_actRight (f : BundledHom (V.module p)) (g : BundledHom (T.hom p q)) :
    V.relabeling.forgetClass (V.actRight.mapBundledHom f g) = V.rawRightAction.mapBundledHom
      (V.relabeling.forgetClass f) (T.relabeling.forgetClass g) :=
  Relabeling.low_binary ..

lemma low_pairModules (j : V.J) (f : BundledHom (V.module p))
    (g : BundledHom ((V.leftAction j).module p)) :
    (V.pairModules j).mapBundledHom f g = (V.rawPairing j).mapBundledHom
      (V.relabeling.forgetClass f) ((V.leftAction j).relabeling.forgetClass g) :=
  Relabeling.low_binary V.relabeling (V.leftAction j).relabeling (.identity (V.target j))
    (V.rawPairing j)
    (fun d e => Generator.eval d j e) (fun d e => Generator.joint d j e) f g

lemma assoc_over (f : BundledHom (V.module p)) (g : BundledHom (T.hom p q))
    (h : BundledHom (T.hom q r)) :
    V.actRight.mapBundledHom (V.actRight.mapBundledHom f g) h = V.actRight.mapBundledHom f
      (T.compose.mapBundledHom g h) := by
  apply V.relabeling.low_injective
  rw [low_actRight, low_actRight, low_actRight, T.low_compose, V.rawAssoc]

lemma right_over (f : BundledHom (V.module p)) :
    V.actRight.mapBundledHom f (.id (T.unit p)) = f := by
  apply V.relabeling.low_injective
  rw [low_actRight, Relabeling.low_id, T.key_unit, V.rawRightUnit]

lemma join_over (j : V.J) (f : BundledHom (V.module p)) (g : BundledHom (T.hom p q))
    (h : BundledHom ((V.leftAction j).module q)) :
    (V.pairModules j).mapBundledHom (V.actRight.mapBundledHom f g) h =
      (V.pairModules j).mapBundledHom f ((V.leftAction j).actLeft.mapBundledHom g h) := by
  rw [low_pairModules, low_pairModules, low_actRight, LeftAction.low_actLeft, V.rawMixedAssoc]

lemma assoc {a a' : V.module p} {b b' : T.hom p q} {c c' : T.hom q r}
    (f : (V.module p).cohomology a a') (g : (T.hom p q).cohomology b b')
      (h : (T.hom q r).cohomology c c') :
    V.actRight.map (V.actRight.map f g) h = V.actRight.map f (T.compose.map g h) :=
  BundledHom.ofHom_inj (V.assoc_over (.ofHom f) (.ofHom g) (.ofHom h))

lemma actRight_unit {a a' : V.module p} (f : (V.module p).cohomology a a') :
    V.actRight.map f ((T.hom p p).one (T.unit p)) = f :=
  BundledHom.ofHom_inj (V.right_over (.ofHom f))

lemma join_assoc (j : V.J) {a a' : V.module p} {b b' : T.hom p q} {c c' : (V.leftAction j).module q}
    (f : (V.module p).cohomology a a') (g : (T.hom p q).cohomology b b')
      (h : ((V.leftAction j).module q).cohomology c c') :
    (V.pairModules j).map (V.actRight.map f g) h = (V.pairModules j).map f
      ((V.leftAction j).actLeft.map g h) :=
  BundledHom.ofHom_inj (V.join_over j (.ofHom f) (.ofHom g) (.ofHom h))

end RightAction

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open scoped Morita

namespace Morita.BundledCategory.Binary
variable {S T U : BundledCategory} (b : Binary S T U)
variable {x x' x'' : S} {y y' y'' : T}

/-- Whiskering on the left by x. -/
@[elab_without_expected_type] def L (x : S) :
    CohomologyMap (T.homComplex y y') (U.homComplex (b x y) (b x y')) :=
  (b.arrow.mapCohomology (i := (x, y)) (i' := (x, y'))).comp
    (CohomologyMap.atLeft (product (S.homComplex x x) (T.homComplex y y'))
        (S.underlying.one_degree x))

/-- Whiskering on the right by y. -/
@[elab_without_expected_type] def R (y : T) :
    CohomologyMap (S.homComplex x x') (U.homComplex (b x y) (b x' y)) :=
  (b.arrow.mapCohomology (i := (x, y)) (i' := (x', y))).comp
    (CohomologyMap.atRight (product (S.homComplex x x') (T.homComplex y y))
        (T.underlying.one_degree y))

lemma L_apply (x : S) (g : T.cohomology y y') : b.L x g = b.map (S.one x) g := rfl

lemma R_apply (y : T) (f : S.cohomology x x') : b.R y f = b.map f (T.one y) := rfl

lemma L_one (x : S) (y : T) : b.L x (T.one y) = U.one _ := b.map_one x y

lemma R_one (y : T) (x : S) : b.R y (S.one x) = U.one _ := b.map_one x y

lemma L_mul (x : S) (f : T.cohomology y' y'') (g : T.cohomology y y') :
    b.L x (f ⋄ g) = b.L x f ⋄ b.L x g := by
  rw [L_apply, L_apply, L_apply,
    ← b.map_comp _ _ _ _ (.inr (S.underlying.one_degree x)), id_cohomComp]

lemma R_mul (y : T) (f : S.cohomology x' x'') (g : S.cohomology x x') :
    b.R y (f ⋄ g) = b.R y f ⋄ b.R y g := by
  rw [R_apply, R_apply, R_apply,
    ← b.map_comp _ _ _ _ (.inl (T.underlying.one_degree y)), id_cohomComp]

lemma R_L (f : S.cohomology x x') (g : T.cohomology y y') :
    b.R y' f ⋄ b.L x g = b.map f g := by
  rw [R_apply, L_apply, ← b.map_comp _ _ _ _ (.inr (S.underlying.one_degree x)),
    cohomComp_id, id_cohomComp]

lemma cross (f : S.cohomology x x') (g : T.cohomology y y') (hz : Homogeneous 0 f ∨
      Homogeneous 0 g) :
    b.L x' g ⋄ b.R y f = b.R y' f ⋄ b.L x g := by
  rw [R_L, L_apply, R_apply, ← b.map_comp _ _ _ _ hz.symm, id_cohomComp, cohomComp_id]

end Morita.BundledCategory.Binary

namespace OperadicCorrespondence.Composition

variable {P : Type} {p q r s : P} (T : Composition P)
variable {a a' : T.hom p q} {b b' : T.hom q r} {c c' : T.hom r s}

lemma Left_assoc (a : T.hom p q) (b : T.hom q r) (f : (T.hom r s).cohomology c c') :
    T.compose.L (T.compose a b) f = T.compose.L a (T.compose.L b f) := by
  rw [T.compose.L_apply, ← T.compose.map_one, T.assoc]
  rfl

lemma Mixed_assoc (a : T.hom p q) (f : (T.hom q r).cohomology b b') (c : T.hom r s) :
    T.compose.R c (T.compose.L a f) = T.compose.L a (T.compose.R c f) :=
  T.assoc ((T.hom p q).one a) f ((T.hom r s).one c)

lemma Right_assoc (f : (T.hom p q).cohomology a a') (b : T.hom q r) (c : T.hom r s) :
    T.compose.R c (T.compose.R b f) = T.compose.R (T.compose b c) f := by
  rw [T.compose.R_apply, T.compose.R_apply, T.assoc, T.compose.map_one]
  rfl

lemma unitR (f : (T.hom p q).cohomology a a') : T.compose.R (T.unit q) f = f := T.compose_unit f

/-- A dual pair, traversal left and right adjoint. -/
structure Duality (a : T.hom p q) (b : T.hom q p) where
  cup : (T.hom p p).cohomology (T.unit p) (T.compose a b)
  cap : (T.hom q q).cohomology (T.compose b a) (T.unit q)
  cup_gr : Morita.Homogeneous 0 cup
  cap_gr : Morita.Homogeneous 0 cap
  forward : T.compose.L a cap ⋄ T.compose.R a cup = (T.hom p q).one a
  backward : T.compose.R b cap ⋄ T.compose.L b cup = (T.hom q p).one b

namespace Duality

variable {T} {b : T.hom q p} (n : T.Duality a b)

variable {x : T.hom r p} {y : T.hom r q}

def right :
    Morita.CohomologyMap ((T.hom r q).homComplex (T.compose x a) y)
      ((T.hom r p).homComplex x (T.compose y b)) :=
  .comp (.atRight ((T.hom r p).underlying.compPair x (T.compose (T.compose x a) b) (T.compose y b))
      ((T.compose.L (y := T.unit p) (y' := T.compose a b) x).map_degree n.cup_gr))
    (T.compose.R (x := T.compose x a) (x' := y) b)

def rightInv :
    Morita.CohomologyMap ((T.hom r p).homComplex x (T.compose y b))
      ((T.hom r q).homComplex (T.compose x a) y) :=
  .comp (.atLeft ((T.hom r q).underlying.compPair (T.compose x a) (T.compose (T.compose y b) a) y)
      ((T.compose.L (y := T.compose b a) (y' := T.unit q) y).map_degree n.cap_gr))
    (T.compose.R (x := x) (x' := T.compose y b) a)

lemma right_apply (f : (T.hom r q).cohomology (T.compose x a) y) :
    n.right f = T.compose.R b f ⋄ T.compose.L x n.cup := rfl

lemma rightInv_apply (g : (T.hom r p).cohomology x (T.compose y b)) :
    n.rightInv g = T.compose.L y n.cap ⋄ T.compose.R a g := rfl

lemma rightInv_right (f : (T.hom r q).cohomology (T.compose x a) y) :
    n.rightInv (n.right f) = f := by
  rw [rightInv_apply, right_apply, T.compose.R_mul, T.Right_assoc, T.Mixed_assoc x n.cup a,
      ← Morita.cohomComp_assoc,
    T.compose.cross _ _ (.inr n.cap_gr), T.unitR, Morita.cohomComp_assoc, T.Left_assoc,
    ← T.compose.L_mul x (T.compose.L a n.cap) (T.compose.R a n.cup), n.forward, T.compose.L_one, Morita.cohomComp_id]

lemma right_rightInv (g : (T.hom r p).cohomology x (T.compose y b)) :
    n.right (n.rightInv g) = g := by
  rw [right_apply, rightInv_apply, T.compose.R_mul, T.Mixed_assoc y n.cap b, T.Right_assoc g,
      Morita.cohomComp_assoc,
    ← T.compose.cross g n.cup (.inr n.cup_gr), T.unitR, ← Morita.cohomComp_assoc, T.Left_assoc,
    ← T.compose.L_mul y (T.compose.R b n.cap) (T.compose.L b n.cup), n.backward, T.compose.L_one, Morita.id_cohomComp]

lemma rightInv_bij (x : T.hom r p) (y : T.hom r q) :
    Function.Bijective (n.rightInv (x := x) (y := y)) :=
  Function.bijective_iff_has_inverse.mpr ⟨n.right, n.right_rightInv, n.rightInv_right⟩

end Duality
end OperadicCorrespondence.Composition

end

end OAI.CategoryTheory.BigradedDG
