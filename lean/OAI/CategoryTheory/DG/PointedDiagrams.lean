import Mathlib.CategoryTheory.Monoidal.Types.Basic
import OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra
import OAI.CategoryTheory.DG.SplitColimits

/-!
Relabeling a DG diagram at distinguished objects extracts a diagram of endomorphism algebras.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory

universe v u

/-- Object set of DG category. -/
def objectsFunctor : DG.DGCat ⥤ Type where
  obj A := A.Obj
  map f := ↾f.obj
  map_id _ := rfl
  map_comp _ _ := rfl

instance : objectsFunctor.Braided where
  ε := 𝟙 _
  η := 𝟙 _
  μ _ _ := 𝟙 _
  δ _ _ := 𝟙 _
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl
  δ_natural_left _ _ := rfl
  δ_natural_right _ _ := rfl
  oplax_associativity _ _ _ := rfl
  oplax_left_unitality _ := rfl
  oplax_right_unitality _ := rfl
  ε_η := rfl
  η_ε := rfl
  μ_δ _ _ := rfl
  δ_μ _ _ := rfl
  braided _ _ := rfl

section DGC
open BigradedDG
open _root_.OAI.CategoryTheory.DGCat (DGFunctor)

variable {A B C : DG.DGCat}

def replaceObjMap (f : A ⟶ B) (g : A.Obj → B.Obj) (h : f.obj = g) : A ⟶ B where
  obj := g
  map := h ▸ f.map
  map_comp := by cases h; exact fun _ _ => f.map_comp _ _
  map_unit := by cases h; exact f.map_unit

theorem replaceObjMap_eq (f : A ⟶ B) (g : A.Obj → B.Obj) (h : f.obj = g) :
    replaceObjMap f g h = f := by cases h; rfl

variable {I K : Type}

/-- DG category with objects relabeled by `u`. -/
def relabel (u : I ⟶ objectsFunctor.obj A) : DG.DGCat where
  Obj := I
  homComplex i j := A.homComplex (u i) (u j)
  comp i j k := A.comp (u i) (u j) (u k)
  assoc' _ _ _ := A.assoc' _ _ _
  units := {
    u i := A.units.u (u i)
    deg i := A.units.deg (u i)
    d i := A.units.d (u i)
    after i j := A.units.after (u i) (u j)
    before i j := A.units.before (u i) (u j)
  }

def relabelMap (u : I ⟶ objectsFunctor.obj A) : relabel u ⟶ A where
  obj := u
  map _ _ := Cochain.id _
  map_comp _ _ := rfl
  map_unit _ := rfl

/-- Lift along the relabeling functor given a lift on objects. -/
def relabelLift (u : I ⟶ objectsFunctor.obj A) (f : B ⟶ A) (v : objectsFunctor.obj B ⟶ I)
    (h : v ≫ u = objectsFunctor.map f) : B ⟶ relabel u :=
  let g :=
    replaceObjMap f (fun b => u (v b)) (congrArg (fun (t : objectsFunctor.obj B ⟶
            objectsFunctor.obj A) => ⇑t) h.symm)
  {
    obj := v
    map := g.map
    map_comp _ _ := g.map_comp _ _
    map_unit := g.map_unit
  }

@[reassoc]
theorem relabelLift_map (u : I ⟶ objectsFunctor.obj A) (f : B ⟶ A) (v : objectsFunctor.obj B ⟶ I)
    (h : v ≫ u = objectsFunctor.map f) :
    relabelLift u f v h ≫ relabelMap u = f :=
  replaceObjMap_eq f (fun b => u (v b)) _

theorem relabel_ext (u : I ⟶ objectsFunctor.obj A) {f g : B ⟶ relabel u}
    (hob : objectsFunctor.map f = objectsFunctor.map g) (h : f ≫ relabelMap u = g ≫ relabelMap u) :
    f = g := by
  apply DGFunctor.ext' (congrArg (fun (t : objectsFunctor.obj B ⟶ I) => ⇑t) hob)
  intro i j
  change HEq ((f ≫ relabelMap u).map i j) ((g ≫ relabelMap u).map i j)
  rw [h]

abbrev jointLabels (u : I ⟶ objectsFunctor.obj A) (v : K ⟶ objectsFunctor.obj B) :
    (I ⊗ K) ⟶ objectsFunctor.obj (A ⊗ B) :=
  u ⊗ₘ v

theorem relabelMap_tensor (u : I ⟶ objectsFunctor.obj A) (v : K ⟶ objectsFunctor.obj B) :
    relabelMap (jointLabels u v) = relabelMap u ⊗ₘ relabelMap v := by
  refine DGFunctor.ext' rfl ?_
  intro i j
  have w :
      ∀ (f g : (relabel u ⊗ relabel v) ⟶ (relabel u ⊗ relabel v)), f = g →
        HEq (f.map i j) (g.map i j) :=
    fun _ _ e => by cases e; rfl
  exact w _ _ (id_tensorHom_id _ _).symm

/-- Transport an isomorphism along relabeling. -/
def relabelIso (u : I ⟶ objectsFunctor.obj A) (v : K ⟶ objectsFunctor.obj B)
    (f : A ≅ B) (e : I ≅ K)
    (h : e.hom ≫ v = u ≫ objectsFunctor.map f.hom) :
    relabel u ≅ relabel v where
  hom := relabelLift v (relabelMap u ≫ f.hom) e.hom h
  inv := relabelLift u (relabelMap v ≫ f.inv) e.inv (by
    change e.inv ≫ u = v ≫ objectsFunctor.map f.inv
    rw [Iso.inv_comp_eq, ←assoc, h, assoc, ←Functor.map_comp, f.hom_inv_id,
      objectsFunctor.map_id, comp_id])
  hom_inv_id := by
    apply relabel_ext u
    · exact e.hom_inv_id
    · erw [assoc, relabelLift_map, relabelLift_map_assoc, assoc, f.hom_inv_id,
        comp_id]
  inv_hom_id := by
    apply relabel_ext v
    · exact e.inv_hom_id
    · erw [assoc, relabelLift_map, relabelLift_map_assoc, assoc, f.inv_hom_id,
        comp_id]

end DGC

variable (J : Type u) [Category.{v} J] [HasProjections J]

/-- Diagram of object sets. -/
def SplitDiagram.objects : SplitDiagram J DG.DGCat ⥤ SplitDiagram J Type where
  obj X := {
    obj := fun x => objectsFunctor.obj (X.obj x)
    map := fun h => objectsFunctor.map (X.map h)
    map_id x := congrArg objectsFunctor.map (X.map_id x)
    map_comp hf hg := congrArg objectsFunctor.map (X.map_comp hf hg)
    unit := fun h => objectsFunctor.mapIso (X.unit h)
    unit_natural hf a b := congrArg objectsFunctor.map (X.unit_natural hf a b)
    split := fun c => objectsFunctor.map (X.split c)
    natural := fun c d f g h i j =>
      congrArg objectsFunctor.map (X.natural c d f g h i j)
    flip := fun c => congrArg objectsFunctor.map (X.flip c)
    cons c e b := congrArg objectsFunctor.map (X.cons c e b)
    coassoc d e f g h i j := congrArg objectsFunctor.map (X.coassoc d e f g h i j)
  }
  map u := {
    app := fun x => objectsFunctor.map (u.app x)
    natural h := congrArg objectsFunctor.map (u.natural h)
    unit b := congrArg objectsFunctor.map (u.unit b)
    split c := congrArg objectsFunctor.map (u.split c)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {J} {X : SplitDiagram J DG.DGCat} {L : SplitDiagram J Type}
  (u : L ⟶ (SplitDiagram.objects J).obj X)

namespace RelabelDiagram

abbrev label (x : J) : L.obj x ⟶ objectsFunctor.obj (X.obj x) := u.app x

abbrev val (x : J) : DGCat := relabel (label u x)

abbrev via (x : J) : val u x ⟶ X.obj x := relabelMap (label u x)

variable {x y : J}

def map {f : x ⟶ y} (hf : Active f) : val u x ⟶ val u y :=
  relabelLift (label u y) (via u x ≫ X.map hf) (L.map hf) (u.natural hf)

@[reassoc] theorem map_via {f : x ⟶ y} (hf : Active f) :
    map u hf ≫ via u y = via u x ≫ X.map hf :=
  relabelLift_map _ _ _ _

def unit (hx : IsEmpty (Slot x)) : val u x ≅ 𝟙_ DGCat :=
  relabelIso (label u x) (𝟙 (objectsFunctor.obj (𝟙_ DG.DGCat))) (X.unit hx) (L.unit hx)
    (by rw [comp_id]; exact (u.unit hx).symm)

@[reassoc] theorem unit_hom (hx : IsEmpty (Slot x)) :
    (unit u hx).hom = via u x ≫ (X.unit hx).hom := by
  rw [←comp_id (unit u hx).hom]
  exact relabelLift_map (𝟙 (objectsFunctor.obj (𝟙_ DG.DGCat))) (via u x ≫ (X.unit hx).hom)
    (L.unit hx).hom
    (by erw [comp_id]; exact (u.unit hx).symm)

variable {a b : J}

def split {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    val u x ⟶ val u a ⊗ val u b :=
  relabelLift (jointLabels (label u a) (label u b)) (via u x ≫ X.split c)
    (L.split c) (u.split c).symm

@[reassoc] theorem split_via {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    split u c ≫ (via u a ⊗ₘ via u b) = via u x ≫ X.split c := by
  unfold via
  rw [← relabelMap_tensor]
  exact relabelLift_map _ _ _ _

theorem ext2 {B : DG.DGCat} {f g : B ⟶ val u a ⊗ val u b}
    (e : objectsFunctor.map f = objectsFunctor.map g)
    (h : f ≫ (via u a ⊗ₘ via u b) = g ≫ (via u a ⊗ₘ via u b)) :
    f = g := by
  unfold via at h
  rw [← relabelMap_tensor] at h
  exact relabel_ext _ e h

theorem ext3 {c : J} {B : DG.DGCat} {f g : B ⟶ val u a ⊗ val u b ⊗ val u c}
    (e : objectsFunctor.map f = objectsFunctor.map g)
    (h : f ≫ (via u a ⊗ₘ via u b ⊗ₘ via u c) = g ≫ (via u a ⊗ₘ via u b ⊗ₘ via u c)) :
    f = g := by
  let la := label u a
  let lb := label u b
  let lc := label u c
  let lbc := jointLabels lb lc
  have eq : via u a ⊗ₘ via u b ⊗ₘ via u c =
      relabelMap (jointLabels la lbc) :=
    (congrArg (via u a ⊗ₘ ·) (relabelMap_tensor lb lc).symm).trans
      (relabelMap_tensor la lbc).symm
  rw [eq] at h
  exact relabel_ext _ e h

theorem ext1 {B : DG.DGCat} {f g : B ⟶ val u a}
    (e : objectsFunctor.map f = objectsFunctor.map g)
    (h : f ≫ via u a = g ≫ via u a) :
    f = g := relabel_ext _ e h

theorem cons {p : x ⟶ a} {q : x ⟶ x} (c : Cuts p q) (eq : q = 𝟙 x)
    (ha : IsEmpty (Slot a)) :
    split u c ≫ (unit u ha).hom ▷ val u x = (λ_ _).inv := by
  apply (cancel_mono (λ_ _).hom).mp
  apply ext1 u
  · exact congrArg (· ≫ (λ_ (L.obj x)).hom) (L.cons c eq ha)
  · rw [Iso.inv_hom_id, id_comp, assoc, assoc, ←leftUnitor_naturality,
      ←id_tensorHom, whiskerRight_comp_tensorHom_assoc, comp_id, unit_hom,
      ←tensorHom_comp_whiskerRight, assoc, split_via_assoc, X.cons_assoc c eq ha,
      Iso.inv_hom_id, comp_id]

theorem coassoc {c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
    {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
    (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
    (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) :
    split u f ≫ split u d ▷ val u c ≫ (α_ _ _ _).hom =
    split u g ≫ val u a ◁ split u e := by
  apply ext3 u
  · exact L.coassoc d e f g e₁ e₂ e₃
  · rw [assoc, assoc, ← associator_naturality, whiskerRight_comp_tensorHom_assoc,
      split_via, ←tensorHom_comp_whiskerRight_assoc, split_via_assoc,
      X.coassoc d e f g e₁ e₂ e₃, assoc, whiskerLeft_comp_tensorHom, split_via,
      ← tensorHom_comp_whiskerLeft, split_via_assoc]

end RelabelDiagram

open RelabelDiagram

def SplitDiagram.relabel (X : SplitDiagram J DG.DGCat) {L : SplitDiagram J Type}
    (u : L ⟶ (SplitDiagram.objects J).obj X) : SplitDiagram J DG.DGCat where
  obj := val u
  map := RelabelDiagram.map u
  map_id x := by
    apply ext1 u
    · exact L.map_id x
    · rw [map_via, X.map_id, comp_id, id_comp]
  map_comp hf hg := by
    apply ext1 u
    · exact L.map_comp hf hg
    · rw [map_via, X.map_comp, assoc, map_via, map_via_assoc]
  unit := RelabelDiagram.unit u
  unit_natural hf hx hy := by rw [unit_hom, map_via_assoc, X.unit_natural, unit_hom]
  split := RelabelDiagram.split u
  natural c d f l r i j := by
    apply ext2 u
    · exact L.natural c d f l r i j
    · rw [assoc, split_via, map_via_assoc, X.natural c d f l r i j,
        assoc, tensorHom_comp_tensorHom, map_via, map_via,
        ← tensorHom_comp_tensorHom, split_via_assoc]
  flip c := by
    apply ext2 u
    · exact L.flip c
    · rw [assoc, ←BraidedCategory.braiding_naturality, split_via_assoc, split_via, X.flip]
  cons := RelabelDiagram.cons u
  coassoc := RelabelDiagram.coassoc u

def SplitDiagram.relabelMap (X : SplitDiagram J DG.DGCat) {L : SplitDiagram J Type}
    (u : L ⟶ (SplitDiagram.objects J).obj X) : X.relabel u ⟶ X where
  app := via u
  natural := map_via u
  unit hx := (unit_hom u hx).symm
  split c := (split_via u c).symm

namespace RelabelDiagram
variable {Y : SplitDiagram J DG.DGCat} (f : Y ⟶ X) (v : (SplitDiagram.objects J).obj Y ⟶ L)
  (h : v ≫ u = (SplitDiagram.objects J).map f)

def lift (x : J) : Y.obj x ⟶ val u x :=
  relabelLift (label u x) (f.app x) (v.app x) (congrArg (·.app x) h)

@[reassoc] theorem lift_via (x : J) :
    lift u f v h x ≫ via u x = f.app x := relabelLift_map _ _ _ _

end RelabelDiagram

def SplitDiagram.relabelLift (X : SplitDiagram J DG.DGCat) {L : SplitDiagram J Type}
    (u : L ⟶ (SplitDiagram.objects J).obj X) {Y : SplitDiagram J DG.DGCat}
    (f : Y ⟶ X) (v : (SplitDiagram.objects J).obj Y ⟶ L)
    (h : v ≫ u = (SplitDiagram.objects J).map f) :
    Y ⟶ X.relabel u where
  app := lift u f v h
  natural hg := by
    apply ext1 u
    · exact v.natural hg
    · dsimp only [SplitDiagram.relabel]
      rw [assoc, lift_via, assoc, map_via, lift_via_assoc, f.natural]
  unit hx := by
    dsimp only [SplitDiagram.relabel]
    rw [unit_hom, lift_via_assoc, f.unit]
  split c := by
    apply ext2 u
    · exact v.split c
    · dsimp only [SplitDiagram.relabel]
      rw [assoc, split_via, lift_via_assoc, f.split, assoc, tensorHom_comp_tensorHom,
        lift_via, lift_via]

variable {Y : SplitDiagram J DG.DGCat}

@[reassoc] theorem SplitDiagram.relabelLift_map (f : Y ⟶ X) (v : (SplitDiagram.objects J).obj Y ⟶ L)
    (h : v ≫ u = (SplitDiagram.objects J).map f) :
    X.relabelLift u f v h ≫ X.relabelMap u = f :=
  SplitDiagram.Hom.ext (funext fun x => lift_via u f v h x)

theorem SplitDiagram.relabel_ext {f g : Y ⟶ X.relabel u}
    (hob : (SplitDiagram.objects J).map f = (SplitDiagram.objects J).map g)
    (h : f ≫ X.relabelMap u = g ≫ X.relabelMap u) : f = g := by
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  exact ext1 u (congrArg (·.app x) hob) (congrArg (·.app x) h)

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory

set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

open _root_.CategoryTheory.Functor LaxMonoidal

variable {J : Type*} [Category J] [HasProjections J]
  {C D : Type*} [Category C] [Category D]
  [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D]
  (F : C ⥤ D) [F.Braided] [F.Faithful] [F.Full]

private theorem ext {X Y : SplitDiagram J D} (o : X.obj = Y.obj)
    (m : HEq (@X.map) (@Y.map)) (u : HEq (@X.unit) (@Y.unit)) (s : HEq (@X.split) (@Y.split)) : X =
      Y := by
  cases X; cases Y; cases o; cases m; cases u; cases s; rfl

theorem strict_image (X : SplitDiagram J D) (A : J → C) (e : X.obj = fun x => F.obj (A x)) :
    ∃ Y, (SplitDiagram.post J F).obj Y = X := by
  rcases X with ⟨_, ρ, rid, rc, u, un, s, n, flip, cons, co⟩
  dsimp only at e
  subst e
  let v {x} (hx : IsEmpty (Slot x)) : A x ≅ 𝟙_ C :=
    F.preimageIso (u hx ≪≫ Monoidal.εIso F)
  have vh {x} (hx : IsEmpty (Slot x)) :
      F.map (v hx).hom = (u hx).hom ≫ ε F :=
    F.map_preimage _
  let Y : SplitDiagram J C := {
    obj := A
    map := fun h => F.preimage (ρ h)
    unit := v
    split := fun c => F.preimage (s c ≫ μ F _ _)
    map_id x := F.map_injective (by rw [F.map_preimage, F.map_id, rid])

    map_comp f g := F.map_injective (by
      rw [F.map_preimage, F.map_comp, F.map_preimage, F.map_preimage, rc])
    unit_natural f x y := F.map_injective (by
      rw [F.map_comp, F.map_preimage, vh, vh, ← assoc, un])
    natural c d f l r i j := F.map_injective (by
      rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_comp, F.map_preimage,
          assoc, ← μ_natural, F.map_preimage, F.map_preimage,
          ← assoc, n c d f l r i j, assoc])
    flip c := F.map_injective (by
      rw [F.map_preimage, F.map_comp, F.map_preimage, flip c,
        assoc, assoc, LaxBraided.braided])
    cons {x} _ _ _ c i h := F.map_injective (by
      rw [← cancel_mono (F.map (λ_ (A x)).hom), ← F.map_comp, ← F.map_comp,
        Iso.inv_hom_id, F.map_id, F.map_comp, F.map_comp, F.map_preimage,
        assoc, assoc, ← μ_natural_left_assoc, vh, comp_whiskerRight, assoc,
        ← left_unitality, ← assoc, cons c i h, Iso.inv_hom_id])
    coassoc d e f g i j k := F.map_injective (by
      rw [F.map_comp, F.map_comp, F.map_comp, F.map_preimage, F.map_preimage,
        assoc, assoc, ← μ_natural_left_assoc, ← μ_natural_right,
        F.map_preimage, F.map_preimage, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_comp, assoc, associativity]
      simp only [← assoc]
      have e' := co d e f g i j k
      rw [← assoc] at e'
      rw [e'])
  }
  refine ⟨Y, ?_⟩
  -- Compare structures by fields.
  refine ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_)
  · funext x y f h; exact F.map_preimage _
  · funext x h; apply Iso.ext
    change F.map (v h).hom ≫ _ = _
    rw [vh, assoc, Monoidal.ε_η, comp_id]
  · funext x a b p q c
    change F.map (F.preimage (s c ≫ μ F (A a) (A b)) : A x ⟶ _) ≫ OplaxMonoidal.δ F (A a) (A b) =
      s c
    rw [F.map_preimage, assoc, Monoidal.μ_δ, comp_id]

end DGLocalization

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

variable (J : Type) [SmallCategory J] [HasProjections J]

def unitDiagram : SplitDiagram J DG.DGCat where
  obj _ := 𝟙_ DG.DGCat
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := rfl
  unit _ := Iso.refl _
  unit_natural _ _ _ := rfl
  split _ := DGCat.point ((), ())
  natural _ _ _ _ _ _ _ := DGCat.unit_ext rfl
  flip _ := DGCat.unit_ext rfl
  cons _ _ _ := DGCat.unit_ext rfl
  coassoc _ _ _ _ _ _ _ := DGCat.unit_ext rfl

abbrev PointedDiagrams := Under (unitDiagram J)

abbrev includeAlgebras : SplitDiagram J Morita.DGAlgebra ⥤ SplitDiagram J DGCat :=
  SplitDiagram.post J Morita.DGAlgebra.asCategory

variable {J}

def distinguishedPoint (X : SplitDiagram J Morita.DGAlgebra) :
    unitDiagram J ⟶ (includeAlgebras J).obj X where
  app _ := DGCat.point ()
  natural _ := DGCat.unit_ext rfl
  unit _ := DGCat.unit_ext rfl
  split _ := DGCat.unit_ext rfl

theorem distinguishedPoint_unique (X : SplitDiagram J Morita.DGAlgebra)
    (p q : unitDiagram J ⟶ (includeAlgebras J).obj X) :
    p = q :=
  SplitDiagram.Hom.ext (funext fun _ => DGCat.unit_ext rfl)

def withPoint (J : Type) [SmallCategory J] [HasProjections J] :
    SplitDiagram J Morita.DGAlgebra ⥤ PointedDiagrams J where
  obj X := Under.mk (distinguishedPoint X)
  map f := Under.homMk ((includeAlgebras J).map f) (distinguishedPoint_unique _ _ _)
  map_id X := Under.UnderMorphism.ext ((includeAlgebras J).map_id X)
  map_comp f g := Under.UnderMorphism.ext ((includeAlgebras J).map_comp f g)

variable {X Y : SplitDiagram J Morita.DGAlgebra}

/-- Full faithfulness of viewed. -/
def extractAlgMap (f : (includeAlgebras J).obj X ⟶ (includeAlgebras J).obj Y) :
    X ⟶ Y where
  app := f.app
  natural h := f.natural h
  unit e := f.unit e
  split {_ a b} _ _ c := by
    exact congrArg (· ≫ (Morita.DGAlgebra.binary (Y.obj a) (Y.obj b)).hom) (f.split c)

theorem view_extractAlgMap (f : (includeAlgebras J).obj X ⟶ (includeAlgebras J).obj Y) :
    (includeAlgebras J).map (extractAlgMap f) = f := SplitDiagram.Hom.ext rfl

end DGLocalization

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

namespace DGLocalization

variable {J : Type} [SmallCategory J] [HasProjections J]

instance : (withPoint J).Full where
  map_surjective f := ⟨extractAlgMap f.right, Under.UnderMorphism.ext (view_extractAlgMap _)⟩

instance : (withPoint J).Faithful where
  map_injective {X Y} := by
    intro _ _ e
    exact congrArg (fun f : (withPoint J).obj X ⟶ (withPoint J).obj Y => extractAlgMap f.right) e

variable {P Q : PointedDiagrams J}

/-- Fully faithful on chains and universal among maps from algebras. -/
structure UniversalPoint (lead : Q ⟶ P) : Prop where
  preservesSlots (x : J) (u v) : ((lead.right.app x).map u v).QuasiIso
  universal (X : SplitDiagram J Morita.DGAlgebra) :
    ∀ g : (withPoint J).obj X ⟶ P, ∃! f, f ≫ lead = g

namespace PointedDiagrams

abbrev points (P : PointedDiagrams J) := (SplitDiagram.objects J).map P.hom

def pointRestriction (P : PointedDiagrams J) : PointedDiagrams J :=
  Under.mk (P.right.relabelLift P.points P.hom (𝟙 _) (id_comp _))

def inclPoint (P : PointedDiagrams J) : P.pointRestriction ⟶ P :=
  Under.homMk (P.right.relabelMap P.points)
    (P.right.relabelLift_map _ _ _ _)

private theorem pointId (X : SplitDiagram J Morita.DGAlgebra) :
    ((withPoint J).obj X).points = 𝟙 _ := rfl

private theorem mono_inclPoint (P : PointedDiagrams J) : Mono P.inclPoint := by
  constructor
  intro Q f g e
  apply Under.UnderMorphism.ext
  apply P.right.relabel_ext P.points
  · refine SplitDiagram.Hom.ext (funext fun _ => ?_)
    ext; exact (show (_ : Unit) = _ from rfl)
  · exact congrArg (fun k : Q ⟶ P => k.right) e

theorem universalPoint (P : PointedDiagrams J) : UniversalPoint P.inclPoint where
  preservesSlots x u v := CochainMap.quasiIso_id _
  universal X g := by
    have := mono_inclPoint P
    have e : 𝟙 _ ≫ P.points = (SplitDiagram.objects J).map g.right := by
      have h : ((withPoint J).obj X).points ≫ (SplitDiagram.objects J).map g.right = P.points :=
        ((SplitDiagram.objects J).map_comp ..).symm.trans
          (congrArg (SplitDiagram.objects J).map (Under.w g))
      rw [pointId, id_comp] at h
      exact (id_comp _).trans h.symm
    let f := P.right.relabelLift P.points g.right (𝟙 _) e
    let k : (withPoint J).obj X ⟶ P.pointRestriction :=
      Under.homMk f (SplitDiagram.Hom.ext (funext fun _ => DGCat.unit_ext rfl))
    have fac : k ≫ P.inclPoint = g :=
      Under.UnderMorphism.ext (P.right.relabelLift_map ..)
    exact ⟨k, fac, fun _ h => (cancel_mono P.inclPoint).mp (h.trans fac.symm)⟩

theorem pointRestriction_exists (P : PointedDiagrams J) :
    ∃ X, (withPoint J).obj X = P.pointRestriction := by
  let A (x : J) : Morita.DGAlgebra := Morita.IndexedCategory.ofCategory (P.pointRestriction.right.obj x)
  obtain ⟨X, e⟩ := strict_image Morita.DGAlgebra.asCategory P.pointRestriction.right A rfl
  refine ⟨X, aux X P.pointRestriction e⟩
where
  aux (X : SplitDiagram J Morita.DGAlgebra) (W : PointedDiagrams J)
      (e : (includeAlgebras J).obj X = W.right) :
      (withPoint J).obj X = W := by
    cases W
    cases e
    exact congrArg Under.mk (distinguishedPoint_unique X _ _)

theorem universalPoint_exists (P : PointedDiagrams J) :
    ∃ (X : SplitDiagram J Morita.DGAlgebra) (f : (withPoint J).obj X ⟶ P), UniversalPoint f := by
  obtain ⟨X, e⟩ := P.pointRestriction_exists
  refine ⟨X, ?_⟩
  rw [e]
  exact ⟨_, universalPoint P⟩

end PointedDiagrams
end DGLocalization

end

end OAI.CategoryTheory.DG
