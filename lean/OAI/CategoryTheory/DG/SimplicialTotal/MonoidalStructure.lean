import OAI.CategoryTheory.DG.Grassmann.Colimits
import OAI.CategoryTheory.DG.SimplicialTotal.Shuffle

/-!
Dinaturality on coend generators extends the shuffle to a lax monoidal structure on realization.
-/

/-! Soft functions out of a colimit. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Opposite

set_option backward.isDefEq.respectTransparency false

open Grassmann

variable {I : Type} [SmallCategory I] {F : I ⥤ Cochain}
  {d : Cocone F} (hd : IsColimit d)
include hd

lemma colimit_linear_ext {Z : Cochain} {u v : Grassmann d.pt →ₗ[ℂ] Grassmann Z}
    (h : ∀ i x, u (map (d.ι.app i) x) = v (map (d.ι.app i) x)) (x) :
    u x = v x := by
  let f : (envelopeFunctor.mapCocone d).pt ⟶ envelopeFunctor.obj Z := ModuleCat.ofHom u
  let g : (envelopeFunctor.mapCocone d).pt ⟶ envelopeFunctor.obj Z := ModuleCat.ofHom v
  have eq : f = g := (isColimitOfPreserves envelopeFunctor hd).hom_ext fun i =>
    ModuleCat.hom_ext (LinearMap.ext (h i))
  exact ConcreteCategory.congr_hom eq x

lemma colimit_samples :
    Determining (fun p : Σ i, Grassmann (F.obj i) => map (d.ι.app p.1) p.2) :=
  fun hf hg h => colimit_linear_ext hd (u := hf.linear) (v := hg.linear) (fun i x => h ⟨i, x⟩)

lemma colimit_evenLinear {Z : Cochain}
    (k : ∀ i, Grassmann (F.obj i) → Grassmann Z) (s : ∀ i, EvenLinear (k i))
    (w : ∀ {i j} (f : i ⟶ j) (x), k j (map (F.map f) x) = k i x) :
    ∃ g : Grassmann d.pt → Grassmann Z, EvenLinear g ∧ ∀ i x, g (map (d.ι.app i) x) = k i x := by

  let e := isColimitOfPreserves envelopeFunctor hd
  let b : Cocone (F ⋙ envelopeFunctor) := {
    pt := envelopeFunctor.obj Z
    ι := {
      app := fun i => ModuleCat.ofHom (s i).linear
      naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext (w f)) } }
  let g : Grassmann d.pt →ₗ[ℂ] Grassmann Z := (e.desc b).hom
  have spec (i x) : g (map (d.ι.app i) x) = k i x :=
    ConcreteCategory.congr_hom (e.fac b i) x
  refine ⟨g, EvenLinear.mkLinear g ?_, spec⟩
  intro t ht
  refine colimit_linear_ext hd (u := g.comp (wedgeMul t)) (v := (wedgeMul t).comp g) ?_
  intro i x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (evenLinear_map _).wedgeMul ht,
    spec, spec, (s i).wedgeMul ht]

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Grassmann
open Category

variable {X Y : SimplexOp ⥤ Cochain} {i j : SimplexCategory}

def generator (X : SimplexOp ⥤ Cochain) (w : Grassmann (standardChains.obj i))
    (x : Grassmann (X.obj (op i))) :=
  map (coendIncl X i) (pair w x)

@[fun_prop] lemma evenLinear_generator_w (x : Grassmann (X.obj (op i))) :
    EvenLinear (fun w => generator X w x) := by
  unfold generator
  fun_prop

@[fun_prop] lemma evenLinear_generator_x (w : Grassmann (standardChains.obj i)) :
    EvenLinear (fun x => generator X w x) := by
  unfold generator
  fun_prop

@[simp] lemma transform_generator (t) (w : Grassmann (standardChains.obj i)) (x) :
    transform t (generator X w x) = generator X (transform t w) (transform t x) := by simp [generator]

lemma generator_dinatural (X : SimplexOp ⥤ Cochain) (g : i ⟶ j) (w x) :
    generator X w (map (X.map g.op) x) =
      generator X (map (standardChains.map g) w) x := by
  unfold generator
  rw [← map_whiskerLeft, ← map_whiskerRight,
    ← map_comp, ← map_comp, dinatural]

lemma map_generator (f : X ⟶ Y) (w : Grassmann (standardChains.obj i)) (x) :
    map (realize.map f) (generator X w x) = generator Y w (map (f.app (op i)) x) := by
  rw [generator, ← map_comp, coendIncl_map, map_comp, map_whiskerLeft]
  rfl

lemma generator_ext {Z : Cochain} {f g : Grassmann (realize.obj X) → Grassmann Z}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ i (w : Grassmann (standardChains.obj i)) x, f (generator X w x) = g (generator X w x)) :
    ∀ v, f v = g v := by
  have leg_ext (i) : ∀ x, f (map (coendIncl X i) x) = g (map (coendIncl X i) x) :=
    Grassmann.pair_ext (hf.comp (evenLinear_map _)) (hg.comp (evenLinear_map _)) (h i)
  refine colimit_samples (colimit.isColimit (coendDiagram.obj X)) hf hg ?_
  rintro ⟨s, x⟩
  dsimp only
  change f (map (colimit.ι _ s) x) = g (map (colimit.ι _ s) x)
  rw [← colimit.w _ s.left, map_comp]
  exact leg_ext _ _

lemma generator_samples :
    Determining (fun s : Σ i, Grassmann (standardChains.obj i) ×
        Grassmann (X.obj (op i)) => generator X s.2.1 s.2.2) :=
  fun hf hg h => generator_ext hf hg (fun i w x => h ⟨i, w, x⟩)

lemma hom_generator_ext {Z : Cochain} {f g : realize.obj X ⟶ Z}
    (h : ∀ i (w : Grassmann (standardChains.obj i)) x, map f (generator X w x) =
        map g (generator X w x)) :
    f = g :=
  Grassmann.faithful (generator_ext (evenLinear_map _) (evenLinear_map _) h)

/-- Data to read a point from totalization. -/
structure DinaturalPairing (X : SimplexOp ⥤ Cochain) (Z : Cochain) where
  read : ∀ {i}, Grassmann (standardChains.obj i) → Grassmann (X.obj (op i)) → Grassmann Z
  evenLinear_w : ∀ {i} (x), EvenLinear (fun w : Grassmann (standardChains.obj i) => read w x)
  evenLinear_x : ∀ {i} (w : Grassmann (standardChains.obj i)), EvenLinear (read w)
  dinatural : ∀ {i j} (g : i ⟶ j) (w x),
    read w (map (X.map g.op) x) = read (map (standardChains.map g) w) x

namespace DinaturalPairing

attribute [fun_prop] evenLinear_w evenLinear_x

variable {Z : Cochain} (d : DinaturalPairing X Z)

private def componentMap (s : CoendIndex) : Grassmann ((coendDiagram.obj X).obj s) → Grassmann Z :=
  tensorLift (fun w x => d.read (map (standardChains.map s.mid) w) x)
    (by intro; fun_prop) (fun _ => d.evenLinear_x _)

private lemma componentMap_evenLinear (s : CoendIndex) : EvenLinear (d.componentMap s) :=
  evenLinear_tensorLift ..

private lemma componentMap_pair (s : CoendIndex) (w x) :
    d.componentMap s (pair w x) = d.read (map (standardChains.map s.mid) w) x := by rw [componentMap,tensorLift_pair]

private lemma componentMap_nat {s t : CoendIndex} (f : s ⟶ t) :
    ∀ p, d.componentMap t (map ((coendDiagram.obj X).map f) p) = d.componentMap s p := by
  refine Grassmann.pair_ext ((d.componentMap_evenLinear t).comp (evenLinear_map _))
    (d.componentMap_evenLinear s) ?_
  intro w x
  change d.componentMap t (map (standardChains.map f.l ⊗ₘ X.map f.r.op) (pair w x)) = _
  rw [map_tensorHom, componentMap_pair, componentMap_pair, d.dinatural, ← map_comp, ← map_comp,
    ← standardChains.map_comp, ← standardChains.map_comp, f.w]

lemma desc_exists :
    ∃ g : Grassmann (realize.obj X) → Grassmann Z, EvenLinear g ∧
      ∀ i (w : Grassmann (standardChains.obj i)) x,
      g (generator X w x) = d.read w x := by
  obtain ⟨g, hg, b⟩ := colimit_evenLinear (colimit.isColimit (coendDiagram.obj X))
    d.componentMap d.componentMap_evenLinear d.componentMap_nat
  refine ⟨g, hg, fun i w x => (b (TwistedArrow.point i) (pair w x)).trans ?_⟩
  rw [componentMap_pair]
  change d.read (map (standardChains.map (𝟙 _)) _) _ = _
  rw [standardChains.map_id, Grassmann.map_id]

def desc : Grassmann (realize.obj X) → Grassmann Z := d.desc_exists.choose

@[fun_prop] lemma evenLinear_desc : EvenLinear d.desc := d.desc_exists.choose_spec.1

lemma desc_generator (w : Grassmann (standardChains.obj i)) (x) :
    d.desc (generator X w x) = d.read w x := d.desc_exists.choose_spec.2 _ w x

def Equivariant : Prop :=
  ∀ t {i} (w : Grassmann (standardChains.obj i)) (x), transform t (d.read w x) =
    d.read (transform t w) (transform t x)

def descHom (e : d.Equivariant) : realize.obj X ⟶ Z :=
  form d.desc d.evenLinear_desc (fun t =>
    generator_samples.transform_ext t d.evenLinear_desc d.evenLinear_desc (by simp [d.desc_generator, e _]))

lemma descHom_generator (e : d.Equivariant) (w : Grassmann (standardChains.obj i)) (x) :
    map (d.descHom e) (generator X w x) = d.read w x := by
  rw [descHom, map_form, desc_generator]

end DinaturalPairing

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! The strong monoidal structure of constant diagrams. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Category

set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] {D : Type*} [Category* D] [MonoidalCategory D]

def constMonoidal : (Functor.const C (C := D)).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    change (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _ = 𝟙 (X ⊗ Y) ≫ 𝟙 _
    rw [id_tensorHom, whiskerLeft_id])
  μIso_hom_natural_left f Z := NatTrans.ext <| funext fun _ => by
    change f ▷ Z ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ Z
    simp
  μIso_hom_natural_right Z f := NatTrans.ext <| funext fun _ => by
    change Z ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ Z ◁ f
    simp
  associativity X Y Z := NatTrans.ext <| funext fun _ => by
    change 𝟙 _ ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality X := NatTrans.ext <| funext fun _ => by
    change (λ_ X).hom = 𝟙 _ ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
    simp
  right_unitality X := NatTrans.ext <| funext fun _ => by
    change (ρ_ X).hom = X ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X).hom
    simp

scoped instance : (Functor.const C (C := D)).Monoidal :=
  (constMonoidal C).toMonoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

scoped instance [BraidedCategory D] : (Functor.const C (C := D)).Braided where
  braided X Y := NatTrans.ext <| funext fun _ => by
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    simp

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Grassmann
open Category

variable {X Y : SimplexOp ⥤ Cochain} {K M : SSet.{0}} {i j : SimplexCategory}

/-- Label the simplices of K with points in X. -/
@[ext]
structure Label (X : SimplexOp ⥤ Cochain) (K : SSet.{0}) where
  atSimplex : ∀ {i}, K.obj (op i) → Grassmann (X.obj (op i))
  action : ∀ {i j} (f : i ⟶ j) (e),
    atSimplex (K.map f.op e) = map (X.map f.op) (atSimplex e)

/-- Label the standard simplex. -/
def representedLabel (X : SimplexOp ⥤ Cochain) (x : Grassmann (X.obj (op i))) :
    Label X (Δstd.obj i) where
  atSimplex e := map (X.map (SSet.stdSimplex.objEquiv e).op) x
  action f e := by
    change map (X.map ((f ≫ SSet.stdSimplex.objEquiv e).op)) x = _
    rw [op_comp, X.map_comp, map_comp]

def Label.pre (a : Label X M) (f : K ⟶ M) : Label X K where
  atSimplex e := a.atSimplex (f.app _ e)
  action g e := by rw [NatTrans.naturality_apply,a.action]

def Label.post (a : Label X K) (f : X ⟶ Y) : Label Y K where
  atSimplex e := map (f.app _) (a.atSimplex e)
  action g e := by rw [a.action, ← map_comp,f.naturality,map_comp]

def Label.transformLabel (a : Label X K) (t : Symmetry) : Label X K where
  atSimplex e := transform t (a.atSimplex e)
  action g e := by rw [a.action, transform_map]

def Label.mul (a : Label X K) (b : Label Y M) : Label (X ⊗ Y) (K ⊗ M) where
  atSimplex e := pair (a.atSimplex e.1) (b.atSimplex e.2)
  action f e := by
    change pair (a.atSimplex (K.map f.op e.1)) (b.atSimplex (M.map f.op e.2)) =
      map (X.map _ ⊗ₘ Y.map _) _
    rw [a.action, b.action, map_tensorHom]

lemma label_ext {a b : Label X K}
    (h : ∀ i (e : K.obj (op i)), a.atSimplex e = b.atSimplex e) :
    a = b := Label.ext (funext fun i => funext (h i))

lemma representedLabel_pre (X : SimplexOp ⥤ Cochain) (f : i ⟶ j) (y) :
    representedLabel X (map (X.map f.op) y) = (representedLabel X y).pre (Δstd.map f) := by
  apply label_ext
  intro n e
  let g : n ⟶ i := SSet.stdSimplex.objEquiv e
  change map (X.map g.op) _ = map (X.map (g ≫ f).op) _
  rw [op_comp, X.map_comp, map_comp]

lemma representedLabel_transform (X : SimplexOp ⥤ Cochain) (t) (x : Grassmann (X.obj (op i))) :
    representedLabel X (transform t x) = (representedLabel X x).transformLabel t :=
  label_ext (fun _ _ => (transform_map ..).symm)

def Label.atMap (a : Label X K) (e : Δstd.obj i ⟶ K) : Grassmann (X.obj (op i)) :=
  a.atSimplex (e.app _ (topSimplex _))

lemma Label.at_comp (a : Label X K) (f : i ⟶ j) (e : Δstd.obj j ⟶ K) :
    a.atMap (Δstd.map f ≫ e) = map (X.map f.op) (a.atMap e) := by
  unfold atMap
  rw [← a.action, ← NatTrans.naturality_apply]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  congr 2

lemma Label.representedLabel_at (a : Label X K) (e : Δstd.obj i ⟶ K) :
    representedLabel X (a.atMap e) = a.pre e := by
  apply label_ext
  intro j v
  let g : j ⟶ i := SSet.stdSimplex.objEquiv v
  change map (X.map g.op) _ = a.atSimplex (e.app _ v)
  rw [← a.at_comp, atMap, NatTrans.comp_app, ConcreteCategory.comp_apply]
  congr 2
  apply SSet.stdSimplex.objEquiv.injective
  exact id_comp g

lemma chain_ext {Z} {f g : Grassmann (normalizedChains.obj K) → Grassmann Z} (hf : EvenLinear f)
    (hg : EvenLinear g)
    (h : ∀ i (e : Δstd.obj i ⟶ K) w, f (map (normalizedChains.map e) w) =
        g (map (normalizedChains.map e) w)) :
    ∀ v, f v = g v :=
  colimit_samples (simplexCoconeColim K) hf hg (fun _ => h _ _ _)

lemma chain_samples :
    Determining (fun p : Σ i, (Δstd.obj i ⟶ K) × Grassmann (standardChains.obj i) => map
        (normalizedChains.map p.2.1) p.2.2) :=
  fun hf hg h => chain_ext hf hg (fun i e w => h ⟨i, e, w⟩)

variable (a : Label X K)

lemma evalLabel_exists :
    ∃ g : Grassmann (normalizedChains.obj K) → Grassmann (realize.obj X), EvenLinear g ∧
      ∀ i (e : Δstd.obj i ⟶ K) w,
        g (map (normalizedChains.map e) w) = generator X w (a.atMap e) := by
  obtain ⟨g, h, k⟩ := colimit_evenLinear (simplexCoconeColim K)
    (fun p w => generator X w (a.atMap p.hom))
    (fun _ => evenLinear_generator_w _)
    (by
      intro p q f w
      change generator X (map (standardChains.map f.left) w) _ = _
      rw [← generator_dinatural, ← a.at_comp, CostructuredArrow.w])
  exact ⟨g, h, fun _ e w => k (CostructuredArrow.mk e) w⟩

def evalLabel : Grassmann (normalizedChains.obj K) → Grassmann (realize.obj X) :=
  (evalLabel_exists a).choose

@[fun_prop] lemma evenLinear_evalLabel : EvenLinear (evalLabel a) :=
  (evalLabel_exists a).choose_spec.1

lemma evalLabel_generator (e : Δstd.obj i ⟶ K) (w) :
    evalLabel a (map (normalizedChains.map e) w) = generator X w (a.atMap e) :=
  (evalLabel_exists a).choose_spec.2 _ e w

lemma evalLabel_representedLabel (X : SimplexOp ⥤ Cochain) (x : Grassmann (X.obj (op i))) (w) :
    evalLabel (representedLabel X x) w = generator X w x := by
  have h := evalLabel_generator (representedLabel X x) (𝟙 _) w
  rw [normalizedChains.map_id, Grassmann.map_id] at h
  change _ = generator X _ (map (X.map (𝟙 _)) x) at h
  rwa [X.map_id, Grassmann.map_id] at h

lemma evalLabel_pre (f : M ⟶ K) :
    ∀ w, evalLabel a (map (normalizedChains.map f) w) = evalLabel (a.pre f) w := by
  refine chain_ext (by fun_prop) (evenLinear_evalLabel _) ?_
  intro i e w
  rw [← map_comp, ← normalizedChains.map_comp, evalLabel_generator, evalLabel_generator]
  rfl

lemma evalLabel_post (f : X ⟶ Y) :
    ∀ w, map (realize.map f) (evalLabel a w) = evalLabel (a.post f) w := by
  refine chain_ext (by fun_prop) (evenLinear_evalLabel _) ?_
  intro i e w
  rw [evalLabel_generator, evalLabel_generator, map_generator]
  rfl

@[simp] lemma transform_evalLabel (t) :
    ∀ w, transform t (evalLabel a w) = evalLabel (a.transformLabel t) (transform t w) := by
  apply chain_samples.transform_ext t (evenLinear_evalLabel _) (evenLinear_evalLabel _)
  rintro ⟨i, e, w⟩
  dsimp only
  rw [transform_map, evalLabel_generator, evalLabel_generator, transform_generator]
  rfl

lemma evenLinear_label_evalLabel {Z} (a : Grassmann Z → Label X K)
    (ha : ∀ i (e : K.obj (op i)), EvenLinear (fun z => (a z).atSimplex e)) (w) :
    EvenLinear (fun z => evalLabel (a z) w) := by
  refine chain_samples.external (fun z => evalLabel (a z)) (fun _ => evenLinear_evalLabel _) ?_ w
  rintro ⟨i, e, v⟩
  simp only [evalLabel_generator]
  exact (evenLinear_generator_x _).comp (ha _ _)

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open Grassmann

variable {X Y Z : SimplexOp ⥤ Cochain} {K M : SSet.{0}}
variable {i j : SimplexCategory}

section
variable (a : Label X K) (u : Grassmann (normalizedChains.obj K))

/-- Sweep a labelled simplex across the second factor. -/
def shuffleRight (Y : SimplexOp ⥤ Cochain) : DinaturalPairing Y (realize.obj (X ⊗ Y)) where
  read v y := evalLabel (a.mul (representedLabel Y y)) (map (shuffle _ _) (pair u v))
  evenLinear_w y := by fun_prop
  evenLinear_x v := evenLinear_label_evalLabel _ (fun _ _ => (evenLinear_pair_right _).comp (evenLinear_map _)) _
  dinatural g v y := by
    rw [representedLabel_pre]
    change _ = evalLabel _ (map _ (pair u (map (normalizedChains.map (Δstd.map g)) _)))
    rw [← map_whiskerLeft, ← map_comp, shuffle_right_nat,
      map_comp, evalLabel_pre]
    rfl

lemma shuffleRight_evalLabel (b : Label Y M) :
    ∀ v, (shuffleRight a u Y).desc (evalLabel b v) =
      evalLabel (a.mul b) (map (shuffle _ _) (pair u v)) := by
  refine chain_ext (by fun_prop) (by fun_prop) ?_
  intro i e v
  rw [evalLabel_generator, DinaturalPairing.desc_generator,
    ← map_whiskerLeft, ← map_comp, shuffle_right_nat, map_comp, evalLabel_pre]
  simp only [shuffleRight, b.representedLabel_at]
  rfl

lemma shuffleRight_pre (f : M ⟶ K) (v) :
    ∀ y, (shuffleRight a (map (normalizedChains.map f) v) Y).desc y =
      (shuffleRight (a.pre f) v Y).desc y := by
  refine generator_ext (by fun_prop) (by fun_prop) ?_
  intro i w x
  simp only [DinaturalPairing.desc_generator, shuffleRight]
  rw [← map_whiskerRight, ← map_comp, shuffle_left_nat, map_comp, evalLabel_pre]
  rfl

lemma evenLinear_shuffleRight (y : Grassmann (realize.obj Y)) :
    EvenLinear (fun u => (shuffleRight a u Y).desc y) := by
  refine generator_samples.external _ (fun _ => DinaturalPairing.evenLinear_desc _) ?_ y
  rintro ⟨i, v, z⟩
  simp only [DinaturalPairing.desc_generator, shuffleRight]
  fun_prop

end

def shuffleLeft (X : SimplexOp ⥤ Cochain) (y : Grassmann (realize.obj Y)) :
    DinaturalPairing X (realize.obj (X ⊗ Y)) where
  read w x := (shuffleRight (representedLabel X x) w Y).desc y
  evenLinear_w _ := evenLinear_shuffleRight _ _
  evenLinear_x w := by
    refine generator_samples.external _ (fun _ => DinaturalPairing.evenLinear_desc _) ?_ y
    rintro ⟨i, v, z⟩
    simp only [DinaturalPairing.desc_generator, shuffleRight]
    exact evenLinear_label_evalLabel _ (fun _ _ => (evenLinear_pair_left _).comp (evenLinear_map _))
      _
  dinatural g w x := by
    rw [representedLabel_pre]
    exact (shuffleRight_pre _ _ _ _).symm

/-- Product of points. -/
def shuffleProduct (x : Grassmann (realize.obj X)) (y : Grassmann (realize.obj Y)) :=
  (shuffleLeft X y).desc x

@[fun_prop] lemma evenLinear_shuffleProduct_left (X : SimplexOp ⥤ Cochain)
    (y : Grassmann (realize.obj Y)) :
    EvenLinear (fun x : Grassmann (realize.obj X) => shuffleProduct x y) :=
  DinaturalPairing.evenLinear_desc _

@[fun_prop] lemma evenLinear_shuffleProduct_right (Y : SimplexOp ⥤ Cochain)
    (x : Grassmann (realize.obj X)) :
    EvenLinear (fun y : Grassmann (realize.obj Y) => shuffleProduct x y) := by
  refine generator_samples.external _ (evenLinear_shuffleProduct_left X) ?_ x
  rintro ⟨i, v, z⟩
  simp only [shuffleProduct, DinaturalPairing.desc_generator, shuffleLeft]
  exact DinaturalPairing.evenLinear_desc _

lemma shuffleProduct_evalLabel_first (a : Label X K) (y : Grassmann (realize.obj Y)) :
    ∀ u, shuffleProduct (evalLabel a u) y = (shuffleRight a u Y).desc y := by
  refine chain_ext (by fun_prop) (evenLinear_shuffleRight _ _) ?_
  intro i e w
  rw [evalLabel_generator, shuffleRight_pre, shuffleProduct, DinaturalPairing.desc_generator]
  simp only [shuffleLeft, a.representedLabel_at]

lemma shuffleProduct_evalLabel (a : Label X K) (b : Label Y M) (u v) :
    shuffleProduct (evalLabel a u) (evalLabel b v) =
      evalLabel (a.mul b) (map (shuffle _ _) (pair u v)) := by
  rw [shuffleProduct_evalLabel_first, shuffleRight_evalLabel]

lemma evalLabel_ext {A : Cochain} {f g : Grassmann (realize.obj X) → Grassmann A}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ K (a : Label X K) u, f (evalLabel a u) = g (evalLabel a u)) :
    ∀ v, f v = g v :=
  generator_ext hf hg (by intros; rw [← evalLabel_representedLabel]; apply h)

lemma transformLabel_mul (a : Label X K) (b : Label Y M) (t) :
    (a.mul b).transformLabel t = (a.transformLabel t).mul (b.transformLabel t) :=
  label_ext (fun _ _ => transform_pair ..)

lemma transform_shuffleProduct (t) (x : Grassmann (realize.obj X)) (y : Grassmann (realize.obj Y)) :
    transform t (shuffleProduct x y) = shuffleProduct (transform t x) (transform t y) := by

  revert x
  refine generator_samples.transform_ext t (evenLinear_shuffleProduct_left X y)
    (evenLinear_shuffleProduct_left X (transform t y)) ?_
  rintro ⟨i, u, x⟩
  dsimp only
  revert y
  refine generator_samples.transform_ext t (evenLinear_shuffleProduct_right Y _)
    (evenLinear_shuffleProduct_right Y _) ?_
  rintro ⟨j, v, y⟩
  dsimp only
  rw [← evalLabel_representedLabel, ← evalLabel_representedLabel, shuffleProduct_evalLabel,
      transform_evalLabel,
    transform_evalLabel, transform_evalLabel, shuffleProduct_evalLabel, transformLabel_mul, transform_map, transform_pair]

def shuffleProductMap (X Y : SimplexOp ⥤ Cochain) :
    realize.obj X ⊗ realize.obj Y ⟶ realize.obj (X ⊗ Y) :=
  pairingMap shuffleProduct (evenLinear_shuffleProduct_left X) (evenLinear_shuffleProduct_right Y)
    transform_shuffleProduct

lemma map_shuffleProductMap (x : Grassmann (realize.obj X)) (y : Grassmann (realize.obj Y)) :
    map (shuffleProductMap X Y) (pair x y) = shuffleProduct x y := by
  rw [shuffleProductMap, map_pairingMap]

lemma post_mul (a : Label X K) (b : Label Y M) {X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') :
    (a.post f).mul (b.post g) = (a.mul b).post (f ⊗ₘ g) :=
  label_ext (fun _ _ => (map_tensorHom ..).symm)

lemma shuffleProduct_nat {X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') :
    (realize.map f ⊗ₘ realize.map g) ≫ shuffleProductMap X' Y' =
      shuffleProductMap X Y ≫ realize.map (f ⊗ₘ g) := by
  apply hom_pair_ext
  intro x y
  revert x
  refine evalLabel_ext (by fun_prop) (by fun_prop) ?_
  intro K a u
  revert y
  refine evalLabel_ext (by fun_prop) (by fun_prop) ?_
  intro M b v
  rw [map_comp, map_comp, map_tensorHom, map_shuffleProductMap, map_shuffleProductMap,
    evalLabel_post, evalLabel_post, shuffleProduct_evalLabel, shuffleProduct_evalLabel, post_mul, evalLabel_post]

lemma pre_swap (a : Label X K) (b : Label Y M) :
    (b.mul a).pre (β_ K M).hom =
      (a.mul b).post (β_ X Y).hom :=
  label_ext (fun _ _ => (map_braiding ..).symm)

lemma shuffleProduct_braid (X Y : SimplexOp ⥤ Cochain) :
    shuffleProductMap X Y ≫ realize.map (β_ X Y).hom =
      (β_ _ _).hom ≫ shuffleProductMap Y X := by
  apply hom_pair_ext
  intro x y
  revert x
  refine evalLabel_ext (by fun_prop) (by fun_prop) ?_
  intro K a u
  revert y
  refine evalLabel_ext (by fun_prop) (by fun_prop) ?_
  intro M b v

  rw [map_comp, map_comp, map_braiding, map_shuffleProductMap, map_shuffleProductMap,
    shuffleProduct_evalLabel, shuffleProduct_evalLabel, evalLabel_post, ← pre_swap, ← evalLabel_pre, ← map_comp,
    shuffle_braid, map_comp, map_braiding]

lemma pre_assoc {N} (a : Label X K) (b : Label Y M) (d : Label Z N) :
    (a.mul (b.mul d)).pre (α_ _ _ _).hom =
      ((a.mul b).mul d).post (α_ _ _ _).hom :=
  label_ext (fun _ _ => (map_associator ..).symm)

lemma shuffleProduct_assoc (X Y Z : SimplexOp ⥤ Cochain) :
    shuffleProductMap X Y ▷ₘ realize.obj Z ≫ shuffleProductMap _ _ ≫ realize.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ realize.obj X ◁ₘ shuffleProductMap Y Z ≫ shuffleProductMap _ _ := by
  apply hom_pair_ext
  intro xy z
  revert xy
  refine Grassmann.pair_ext (by fun_prop) (by fun_prop) ?_
  intro x y
  revert x
  refine evalLabel_ext (by fun_prop) (by fun_prop) ?_
  intro K a u
  revert y
  refine evalLabel_ext (by fun_prop) (by fun_prop) ?_
  intro M b v
  revert z
  refine evalLabel_ext (by fun_prop) (by fun_prop) ?_
  intro N d w
  simp only [map_comp, map_associator, map_whiskerLeft, map_whiskerRight,
    map_shuffleProductMap, shuffleProduct_evalLabel, evalLabel_post]
  have h := congrArg (fun f => map f (pair (pair u v) w)) (lhs_eq K M N)
  simp only [lhs, rhs, map_comp, map_tensorHom, map_id, map_associator] at h
  rw [← pre_assoc, ← evalLabel_pre, h]

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! Lax monoidal totalization. Tensoring with constants. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open Grassmann

variable {X Y Z : SimplexOp ⥤ Cochain} {K M : SSet.{0}}
variable {i j : SimplexCategory}

variable {A B : Cochain}

/-- Constant label. -/
def constantLabel (K : SSet.{0}) (a : Grassmann A) : Label (constDiagram.obj A) K where
  atSimplex _ := a
  action _ _ := (Grassmann.map_id _).symm

def includeConstantIso (A : Cochain) : A ≅ realize.obj (constDiagram.obj A) :=
  (asIso (constAug.app A)).symm

def includeConstant (a : Grassmann A) : Grassmann (realize.obj (constDiagram.obj A)) :=
  map (includeConstantIso A).hom a

@[fun_prop] lemma evenLinear_includeConstant :
    EvenLinear (fun a : Grassmann A => includeConstant a) :=
  evenLinear_map _

@[simp] lemma transform_includeConstant (t) (a : Grassmann A) :
    transform t (includeConstant a) = includeConstant (transform t a) := transform_map ..

lemma constant_includeConstant (a : Grassmann A) :
    map (constAug.app A) (includeConstant a) = a :=
  map_hom_inv (includeConstantIso A) a

lemma includeConstant_constant (a : Grassmann (realize.obj (constDiagram.obj A))) :
    includeConstant (map (constAug.app A) a) = a :=
  map_inv_hom (includeConstantIso A) a

lemma includeConstant_surjective (A : Cochain) :
    Function.Surjective (fun a : Grassmann A => includeConstant a) :=
  fun y => ⟨_, includeConstant_constant y⟩

def unitElement : Grassmann (normalizedChains.obj (𝟙_ SSet.{0})) := map unitIncl unitVec

lemma aug_unitElement : map (aug _) unitElement = unitVec := by
  rw [unitElement, ← map_comp, unitIncl_aug, map_id]

lemma constant_generator (a : Grassmann A) (w : Grassmann (standardChains.obj i)) :
    map (constAug.app A) (generator (constDiagram.obj A) w a) =
      map (λ_ A).hom (pair (map (aug _) w) a) := by
  rw [generator, ← map_comp, coendIncl_constant, map_comp, map_whiskerRight]

lemma constant_constantLabel (a : Grassmann A) :
    ∀ w, map (constAug.app A) (evalLabel (constantLabel K a) w) =
      map (λ_ A).hom (pair (map (aug K) w) a) := by
  refine chain_ext (by fun_prop) (by fun_prop) ?_
  intro i e v
  rw [evalLabel_generator, constant_generator, ← map_comp, aug_nat]
  rfl

lemma constantLabel_unitElement (a : Grassmann A) :
    evalLabel (constantLabel _ a) unitElement = includeConstant a := by
  rw [← includeConstant_constant (evalLabel _ _), constant_constantLabel, aug_unitElement,
      map_leftUnitor]

lemma shuffled_unitElement_left (w : Grassmann (normalizedChains.obj K)) :
    map (shuffle _ _) (pair unitElement w) = map (normalizedChains.map (λ_ K).inv) w := by
  have h := shuffle_left K
  replace h := congrArg (fun f => map f (pair unitVec w)) h
  simp only [map_leftUnitor, map_comp, map_whiskerRight] at h
  change w = map _ (map _ (pair unitElement w)) at h
  conv_rhs =>
    rw [h, ← map_comp, ← normalizedChains.map_comp, Iso.hom_inv_id, normalizedChains.map_id,
        Grassmann.map_id]

lemma includeConstant_left (a : Grassmann A) (w : Grassmann (standardChains.obj i))
    (x : Grassmann (X.obj (op i))) :
    shuffleProduct (includeConstant a) (generator X w x) =
      generator (constDiagram.obj A ⊗ X) w (pair a x) := by
  rw [← constantLabel_unitElement, ← evalLabel_representedLabel, shuffleProduct_evalLabel,
      shuffled_unitElement_left, evalLabel_pre,
    ← evalLabel_representedLabel]
  congr 1
  apply label_ext
  intro j e
  let g : j ⟶ i := SSet.stdSimplex.objEquiv e
  change pair a (map (X.map g.op) x) = map (𝟙 A ⊗ₘ X.map g.op) (pair a x)
  rw [map_tensorHom, map_id]

lemma includeConstant_right (a : Grassmann A) (w : Grassmann (standardChains.obj i))
    (x : Grassmann (X.obj (op i))) :
    shuffleProduct (generator X w x) (includeConstant a) =
      generator (X ⊗ constDiagram.obj A) w (pair x a) := by
  rw [← map_shuffleProductMap, ← map_braiding (includeConstant a), ← map_comp,
      ← shuffleProduct_braid,
    map_comp, map_shuffleProductMap, includeConstant_left, map_generator]
  congr 1
  exact map_braiding _ _

def shuffleProductUnit : 𝟙_ Cochain ⟶ realize.obj (𝟙_ _) := (includeConstantIso _).hom

lemma shuffleProduct_left (X : SimplexOp ⥤ Cochain) :
    (λ_ (realize.obj X)).hom =
      shuffleProductUnit ▷ₘ _ ≫ shuffleProductMap _ X ≫ realize.map (λ_ X).hom := by
  apply hom_pair_ext
  intro s x
  revert s
  refine unitVec_ext (by fun_prop) (by fun_prop) ?_
  revert x
  refine generator_ext (by fun_prop) (by fun_prop) ?_
  intro i w x
  rw [map_leftUnitor, map_comp, map_whiskerRight, map_comp, map_shuffleProductMap]

  erw [includeConstant_left unitVec, map_generator, map_leftUnitor]

lemma shuffleProduct_right (X : SimplexOp ⥤ Cochain) :
    (ρ_ (realize.obj X)).hom =
      _ ◁ₘ shuffleProductUnit ≫ shuffleProductMap X _ ≫ realize.map (ρ_ X).hom := by
  apply hom_pair_ext
  intro x s
  revert s
  refine unitVec_ext (by fun_prop) (by fun_prop) ?_
  revert x
  refine generator_ext (by fun_prop) (by fun_prop) ?_
  intro i w x
  rw [map_rightUnitor, map_comp, map_whiskerLeft, map_comp, map_shuffleProductMap]
  erw [includeConstant_right unitVec, map_generator, map_rightUnitor]

instance : realize.LaxBraided where
  ε := shuffleProductUnit
  μ := shuffleProductMap
  μ_natural_left f Y := by
    simpa only [realize.map_id, tensorHom_id] using shuffleProduct_nat f (𝟙 Y)
  μ_natural_right X f := by
    simpa only [realize.map_id, id_tensorHom] using shuffleProduct_nat (𝟙 X) f
  braided := shuffleProduct_braid
  associativity := shuffleProduct_assoc
  left_unitality := shuffleProduct_left
  right_unitality := shuffleProduct_right

open Functor.LaxMonoidal (μ)

lemma map_μ (x : Grassmann (realize.obj X)) (y : Grassmann (realize.obj Y)) :
    map (μ realize X Y) (pair x y) = shuffleProduct x y := map_shuffleProductMap x y

lemma realize_ε : Functor.LaxMonoidal.ε realize = inv (constAug.app _) := rfl

instance : IsIso (Functor.LaxMonoidal.ε realize) := by
  rw [realize_ε]
  infer_instance

lemma shuffleProduct_includeConstant (a : Grassmann A) (b : Grassmann B) :
    map (realize.map (μ constDiagram A B)) (shuffleProduct (includeConstant a)
        (includeConstant b)) = includeConstant (pair a b) := by
  rw [← constantLabel_unitElement, ← constantLabel_unitElement, shuffleProduct_evalLabel,
    shuffled_unitElement_left, evalLabel_pre, evalLabel_post,
    ← constantLabel_unitElement]
  congr 1
  exact label_ext (fun _ _ => Grassmann.map_id _)

instance : NatTrans.IsMonoidal constAug where
  unit := by
    change (Functor.LaxMonoidal.ε realize ≫ realize.map (𝟙 _)) ≫ _ = 𝟙 _
    rw [realize.map_id, comp_id, realize_ε, IsIso.inv_hom_id]
  tensor A B := by
    change (μ realize _ _ ≫ realize.map (μ constDiagram A B)) ≫ _ = _ ≫ 𝟙 _
    rw [comp_id]
    apply hom_pair_ext
    intro a b
    obtain ⟨a, rfl⟩ := includeConstant_surjective _ a
    obtain ⟨b, rfl⟩ := includeConstant_surjective _ b
    rw [map_comp, map_comp, map_μ, shuffleProduct_includeConstant, map_tensorHom,
      constant_includeConstant, constant_includeConstant, constant_includeConstant]

end

end OAI.CategoryTheory.DG.SimplicialTotal
