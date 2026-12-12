import OAI.CategoryTheory.DG.SplitNormalization
import OAI.CategoryTheory.DG.SplitRestriction

/-!
The left adjoint to restriction along a slot-preserving functor is obtained by left Kan extension on
active arrows followed by normalization.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe v w u s

variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasColimitsOfSize.{0, 0} C]
  {K : Type} [SmallCategory K] [HasProjections K]
  {F : J ⥤ K} (h : PreservesSlots F)

namespace SplitExtension.ActiveLan

variable (X : SplitDiagram J C)

abbrev base := h.toPreservesCuts.activeCat.lan.obj X.activeCat

abbrev obj (y : K) := (base h X).obj ⟨y⟩

variable {x : J} {y : K}

def leg {f : F.obj x ⟶ y} (hf : Active f) : X.obj x ⟶ obj h X y :=
  PointwiseLan.leg h.activeCat X.activeCat (x := ⟨x⟩) (y := ⟨y⟩) ⟨f, hf⟩

def map {z : K} {g : y ⟶ z} (hg : Active g) : obj h X y ⟶ obj h X z :=
  (base h X).map ⟨g, hg⟩

@[reassoc]
lemma legPre {w : J} {u : w ⟶ x} (hu : Active u)
    {f : F.obj x ⟶ y} (hf : Active f) :
    X.map hu ≫ leg h X hf = leg h X ((h.active hu).comp hf) :=
  (PointwiseLan.legPre h.toPreservesCuts.activeCat X.activeCat (x := ⟨w⟩) (z := ⟨x⟩) (y := ⟨y⟩)
    ⟨u, hu⟩ ⟨f, hf⟩).symm

@[reassoc]
lemma legPost {f : F.obj x ⟶ y} (hf : Active f)
    {z : K} {g : y ⟶ z} (hg : Active g) :
    leg h X hf ≫ map h X hg = leg h X (hf.comp hg) :=
  PointwiseLan.legPost h.toPreservesCuts.activeCat X.activeCat (x := ⟨x⟩) (y := ⟨y⟩) (z := ⟨z⟩)
    ⟨f, hf⟩ ⟨g, hg⟩

lemma hom_ext {z : C} {l r : obj h X y ⟶ z}
    (H : ∀ {x : J} {f : F.obj x ⟶ y} (hf : Active f),
      leg h X hf ≫ l = leg h X hf ≫ r) : l = r :=
  PointwiseLan.hom_ext h.toPreservesCuts.activeCat X.activeCat (fun p => H p.active)

section reach
variable {z : C}
  (k : ∀ {x : J} {f : F.obj x ⟶ y}, Active f → (X.obj x ⟶ z))
  (H : ∀ {w x : J} {u : w ⟶ x}
    {f : F.obj x ⟶ y} (hu : Active u) (hf : Active f),
    X.map hu ≫ k hf = k ((h.active hu).comp hf))

def desc : obj h X y ⟶ z :=
  PointwiseLan.desc h.activeCat X.activeCat (y := ⟨y⟩) (fun p => k p.active)
    (fun u p => H u.active p.active)

lemma leg_desc {f : F.obj x ⟶ y} (hf : Active f) :
    leg h X hf ≫ desc h X k H = k hf :=
  PointwiseLan.leg_desc h.activeCat X.activeCat (x := ⟨x⟩) (y := ⟨y⟩)
    (fun p => k p.active) (fun u p => H u.active p.active) ⟨f, hf⟩

end reach

include h in
lemma blank {f : F.obj x ⟶ y} (hf : Active f) (e : IsEmpty (Slot y)) :
    IsEmpty (Slot x) :=
  ⟨fun s => (hf.isEmpty e).false (h.equivalence x s)⟩

def unit (e : IsEmpty (Slot y)) : obj h X y ⟶ 𝟙_ C :=
  desc h X (fun hf => (X.unit (blank h hf e)).hom)
    (fun hu _ => X.unit_natural hu _ _)

lemma leg_unit {f : F.obj x ⟶ y} (hf : Active f) (e : IsEmpty (Slot y)) :
    leg h X hf ≫ unit h X e = (X.unit (blank h hf e)).hom := by
  apply leg_desc
  exact fun hu _ => X.unit_natural hu _ _

variable {a b : K} {p : y ⟶ a} {q : y ⟶ b} {f : F.obj x ⟶ y}

def splitLeg (c : Cuts p q) (hf : Active f) :
    X.obj x ⟶ obj h X a ⊗ obj h X b :=
  let S : h.LiftedProjection hf c.fst := default
  let T : h.LiftedProjection hf c.snd := default
  X.split (S.cuts T c) ≫ (leg h X S.active ⊗ₘ leg h X T.active)

lemma splitLeg_eq (c : Cuts p q) (hf : Active f)
    (S : h.LiftedProjection hf c.fst) (T : h.LiftedProjection hf c.snd) :
    splitLeg h X c hf =
      X.split (S.cuts T c) ≫ (leg h X S.active ⊗ₘ leg h X T.active) := by
  rw [Subsingleton.elim S default, Subsingleton.elim T default]; rfl

variable {h} {hf : Active f}

def pre {hp : Projects p} (S : h.LiftedProjection hf hp)
    {w : J} {u : w ⟶ x} {hu : Active u} (L : (PreservesSlots.id J).LiftedProjection hu S.good) :
    h.LiftedProjection ((h.active hu).comp hf) hp where
  obj := L.obj
  projection := L.projection
  good := L.good
  tail := F.map L.tail ≫ S.tail
  active := (h.active L.active).comp S.active
  w := by
    have e : L.projection ≫ L.tail = u ≫ S.projection := L.w
    erw [← assoc, ← F.map_comp, e, F.map_comp, assoc, S.w, assoc]

def post {hp : Projects p} (S : h.LiftedProjection hf hp)
    {z a' : K} {g : y ⟶ z} (hg : Active g)
    {p' : z ⟶ a'} (hp' : Projects p') {l : a ⟶ a'} (hl : Active l)
    (e : g ≫ p' = p ≫ l) :
    h.LiftedProjection (hf.comp hg) hp' where
  obj := S.obj
  projection := S.projection
  good := S.good
  tail := S.tail ≫ l
  active := S.active.comp hl
  w := by rw [S.w_assoc, assoc, e]

variable (h)

lemma splitLeg_natural (c : Cuts p q) {w : J} {u : w ⟶ x} (hu : Active u) (hf : Active f) :
    X.map hu ≫ splitLeg h X c hf = splitLeg h X c ((h.active hu).comp hf) := by
  let S : h.LiftedProjection hf c.fst := default
  let T : h.LiftedProjection hf c.snd := default
  let L : (PreservesSlots.id J).LiftedProjection hu S.good := default
  let R : (PreservesSlots.id J).LiftedProjection hu T.good := default
  rw [splitLeg_eq h X c hf S T, X.natural_assoc (L.cuts R (S.cuts T c))
    _ hu L.active R.active L.w.symm R.w.symm, tensorHom_comp_tensorHom,
    legPre, legPre]
  exact (splitLeg_eq h X c _ (pre S L) (pre T R)).symm

def split (c : Cuts p q) : obj h X y ⟶ obj h X a ⊗ obj h X b :=
  desc h X (splitLeg h X c) (splitLeg_natural h X c)

@[reassoc]
lemma leg_split (c : Cuts p q) (hf : Active f)
    (S : h.LiftedProjection hf c.fst) (T : h.LiftedProjection hf c.snd) :
    leg h X hf ≫ split h X c =
      X.split (S.cuts T c) ≫ (leg h X S.active ⊗ₘ leg h X T.active) := by
  exact (leg_desc h X (splitLeg h X c) (splitLeg_natural h X c) hf).trans
    (splitLeg_eq h X c hf S T)

lemma coassoc {d ab bd : K} {i : y ⟶ ab} {j : y ⟶ bd}
    {l : y ⟶ a} {r : y ⟶ d}
    {u : ab ⟶ a} {v : ab ⟶ b} {s : bd ⟶ b} {t : bd ⟶ d}
    (c : Cuts u v) (e : Cuts s t) (A : Cuts i r) (B : Cuts l j)
    (e₁ : i ≫ u = l) (e₂ : i ≫ v = j ≫ s) (e₃ : j ≫ t = r) :
    split h X A ≫ split h X c ▷ _ ≫ (α_ _ _ _).hom =
      split h X B ≫ _ ◁ split h X e := by
  refine hom_ext h X (fun hf => ?_)

  let I : h.LiftedProjection hf A.fst := default
  let R : h.LiftedProjection hf A.snd := default
  let L : h.LiftedProjection hf B.fst := default
  let M : h.LiftedProjection hf (proj_comp B.snd e.fst) := default
  let N : h.LiftedProjection hf B.snd := default
  let U := I.quotient L c.fst e₁
  let V := I.quotient M c.snd e₂
  let S := N.quotient M e.fst rfl
  let T := N.quotient R e.snd e₃
  erw [leg_split_assoc h X A hf I R,
    tensorHom_comp_whiskerRight_assoc,
    leg_split h X c I.active U V,
    ← whiskerRight_comp_tensorHom, assoc, associator_naturality,
    X.coassoc_assoc (U.cuts V c) (S.cuts T e) (I.cuts R A) (L.cuts N B)
      (I.projection_factor L e₁)
      ((I.projection_factor M e₂).trans (N.projection_factor M rfl).symm)
      (N.projection_factor R e₃),
    whiskerLeft_comp_tensorHom,
    leg_split_assoc h X B hf L N,
    tensorHom_comp_whiskerLeft, leg_split h X e N.active S T]

def unnormalized : Unnormalized K C where
  obj := obj h X
  map := map h X
  map_id y := (base h X).map_id ⟨y⟩
  map_comp {x y z f g} hf hg :=
    (base h X).map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) ⟨f, hf⟩ ⟨g, hg⟩
  unit := unit h X
  unit_natural _ _ _ := hom_ext h X (fun hf => by rw [legPost_assoc, leg_unit, leg_unit])
  split := split h X
  natural c c' hg hl hr el er := hom_ext h X (fun hf => by
    let S : h.LiftedProjection hf c.fst := default
    let T : h.LiftedProjection hf c.snd := default
    rw [legPost_assoc, leg_split_assoc h X c hf S T, tensorHom_comp_tensorHom,
      legPost, legPost]
    exact leg_split h X c' _ (post S hg c'.fst hl el) (post T hg c'.snd hr er))
  flip c := hom_ext h X (fun hf => by
    let S : h.LiftedProjection hf c.fst := default
    let T : h.LiftedProjection hf c.snd := default
    rw [leg_split_assoc h X c hf S T, leg_split h X c.flip hf T S,
      BraidedCategory.braiding_naturality, ← assoc, ← X.flip])
  cons {_ _ p q} c eq he := hom_ext h X (fun hf => by
    subst q
    let S : h.LiftedProjection hf c.fst := default
    let T := PreservesSlots.LiftedProjection.id h hf
    erw [leg_split_assoc h X c hf S T, tensorHom_comp_whiskerRight, leg_unit,
      leftUnitor_inv_naturality, ← X.cons (S.cuts T c) rfl (S.obj_empty he),
      assoc, tensorHom_def]
    rfl)
  coassoc := coassoc h X

variable {X} {Y : SplitDiagram J C}

/-- Lan on maps, underlying natural transformation. -/
abbrev lanMap (g : X ⟶ Y) : base h X ⟶ base h Y :=
  h.activeCat.lan.map ((SplitDiagram.forget J C).map g)

def mapApp (g : X ⟶ Y) (y : K) : obj h X y ⟶ obj h Y y :=
  (lanMap h g).app ⟨y⟩

@[reassoc]
lemma leg_mapApp (hf : Active f) (g : X ⟶ Y) :
    leg h X hf ≫ mapApp h g y = g.app x ≫ leg h Y hf := by
  have eq :
      (h.activeCat.lanUnit.app X.activeCat).app ⟨x⟩ ≫ (lanMap h g).app ⟨F.obj x⟩ =
      g.app x ≫ (h.activeCat.lanUnit.app Y.activeCat).app ⟨x⟩ :=
    (NatTrans.congr_app (h.activeCat.lanUnit.naturality ((SplitDiagram.forget J C).map g)) ⟨x⟩).symm
  erw [leg, leg, PointwiseLan.leg, PointwiseLan.leg, mapApp, assoc, (lanMap h g).naturality,
    ← assoc, eq, assoc]

def unnormalizedMap (g : X ⟶ Y) : unnormalized h X ⟶ unnormalized h Y where
  app := mapApp h g
  natural {x y f} hf :=
    (lanMap h g).naturality (X := ⟨x⟩) (Y := ⟨y⟩) ⟨f, hf⟩
  unit e := hom_ext h X (fun hf => by
    change _ ≫ _ ≫ unit h Y e = leg h X hf ≫ unit h X e
    rw [leg_mapApp_assoc, leg_unit, g.unit, leg_unit])
  split c := hom_ext h X (fun hf => by
    let S : h.LiftedProjection hf c.fst := default
    let T : h.LiftedProjection hf c.snd := default
    change _ ≫ _ ≫ split h Y c = _ ≫ split h X c ≫ _
    rw [leg_mapApp_assoc, leg_split h Y c hf S T,
      g.split_assoc, tensorHom_comp_tensorHom,
      leg_split_assoc h X c hf S T, tensorHom_comp_tensorHom,
      leg_mapApp, leg_mapApp])

variable (C) in
def unnormalizedFunctor : SplitDiagram J C ⥤ Unnormalized K C where
  obj := unnormalized h
  map := unnormalizedMap h
  map_id X := Unnormalized.ext (fun y =>
    NatTrans.congr_app ((SplitDiagram.forget J C ⋙ h.activeCat.lan).map_id X) ⟨y⟩)
  map_comp g k := Unnormalized.ext (fun y =>
    NatTrans.congr_app ((SplitDiagram.forget J C ⋙ h.activeCat.lan).map_comp g k) ⟨y⟩)

theorem mapApp_blank (g : X ⟶ Y) (e : IsEmpty (Slot y)) : IsIso (mapApp h g y) := by
  have iso {x} {f : F.obj x ⟶ y} (hf : Active f) : IsIso (g.app x) := by
    have b := blank h hf e
    have : IsIso (g.app x ≫ (Y.unit b).hom) := by rw [g.unit]; infer_instance
    exact IsIso.of_isIso_comp_right _ (Y.unit b).hom
  let k {x} {f : F.obj x ⟶ y} (hf : Active f) : Y.obj x ⟶ obj h X y :=
    letI := iso hf; inv (g.app x) ≫ leg h X hf
  have eq {x} {f : F.obj x ⟶ y} (hf : Active f) :
      g.app x ≫ k hf = leg h X hf := by
    have := iso hf
    exact IsIso.hom_inv_id_assoc _ _
  have H {w x : J} {u : w ⟶ x} {f : F.obj x ⟶ y} (hu : Active u) (hf : Active f) :
      Y.map hu ≫ k hf = k ((h.active hu).comp hf) := by
    have := iso ((h.active hu).comp hf)
    rw [← cancel_epi (g.app _), eq, ← g.natural_assoc, eq, legPre]
  refine ⟨desc h Y k H,
    hom_ext h X (fun hf => ?_), hom_ext h Y (fun hf => ?_)⟩

  · rw [leg_mapApp_assoc, leg_desc h Y k H, eq, comp_id]
  · have := iso hf
    rw [← assoc, leg_desc h Y k H, comp_id, ← cancel_epi (g.app _),
      ← assoc, eq, leg_mapApp]

def identityLift {a : J} {p : x ⟶ a} (hp : Projects p) :
    h.LiftedProjection (Active.id _) (h.projects hp) where
  obj := a
  projection := p
  good := hp
  tail := 𝟙 _
  active := Active.id _
  w := by simp

variable {Z : SplitDiagram K C}

lemma leg_eq (hf : Active f) {f' : F.obj x ⟶ y} (hf' : Active f') (e : f = f') :
    leg h X hf = leg h X hf' := by subst f'; rfl

def restrictHom (g : unnormalized h X ⟶ Unnormalized.embedObj Z) : X ⟶ h.pullObj Z where
  app x := leg h X (Active.id _) ≫ g.app (F.obj x)
  natural hu := by
    erw [assoc _ (g.app _) _, legPre_assoc, ← g.natural (h.active hu), legPost_assoc]
    congr 1
    exact leg_eq h _ _ (by simp)
  unit e := by
    erw [assoc, g.unit (h.blank _ e)]
    exact leg_unit h X (Active.id _) (h.blank _ e)
  split c := by
    erw [assoc, g.split (h.cuts c),
      leg_split_assoc h X (h.cuts c) _ (identityLift h c.fst) (identityLift h c.snd),
      tensorHom_comp_tensorHom]

variable (g : X ⟶ h.pullObj Z)

omit [HasColimitsOfSize.{0, 0} C] in
lemma extendApp_natural {w : J} {u : w ⟶ x} (hu : Active u) (hf : Active f) :
    X.map hu ≫ g.app x ≫ Z.map hf =
      g.app w ≫ Z.map ((h.active hu).comp hf) := by
  erw [g.natural_assoc, Z.map_comp]
  rfl

def extendApp (y : K) : obj h X y ⟶ Z.obj y :=
  desc h X (fun hf => g.app _ ≫ Z.map hf) (extendApp_natural h g)

@[reassoc]
lemma leg_extendApp (hf : Active f) :
    leg h X hf ≫ extendApp h g y = g.app x ≫ Z.map hf :=
  leg_desc h X (fun hf => g.app _ ≫ Z.map hf) (extendApp_natural h g) hf

def extendHom : unnormalized h X ⟶ Unnormalized.embedObj Z where
  app := extendApp h g
  natural hu := hom_ext h X (fun hf => by
    erw [legPost_assoc h X hf hu, leg_extendApp, Z.map_comp, leg_extendApp_assoc]
    rfl)
  unit e := hom_ext h X (fun hf => by
    erw [leg_extendApp_assoc, Z.unit_natural hf (h.blank _ (blank h hf e)) e,
      g.unit (blank h hf e)]
    exact (leg_unit h X hf e).symm)
  split c := hom_ext h X (fun hf => by
    let S : h.LiftedProjection hf c.fst := default
    let T : h.LiftedProjection hf c.snd := default
    erw [leg_extendApp_assoc,
      Z.natural (h.cuts (S.cuts T c)) c hf S.active T.active S.w.symm T.w.symm,
      g.split_assoc (S.cuts T c), tensorHom_comp_tensorHom,
      leg_split_assoc h X c hf S T, tensorHom_comp_tensorHom, leg_extendApp, leg_extendApp])

variable (X Z) in
def homEquiv : (unnormalized h X ⟶ Unnormalized.embedObj Z) ≃ (X ⟶ h.pullObj Z) where
  toFun := restrictHom h
  invFun := extendHom h
  left_inv i := Unnormalized.ext (fun y => hom_ext h X (fun {x f} hf => by
    change _ ≫ extendApp h (restrictHom h i) y = _
    rw [leg_extendApp]
    change (leg h X (Active.id _) ≫ i.app (F.obj x)) ≫ _ = _
    erw [assoc, ← i.natural hf, legPost_assoc,
      leg_eq h ((Active.id _).comp hf) hf (id_comp _)]))
  right_inv i := SplitDiagram.Hom.ext (funext (fun x => by
    change leg h X (Active.id _) ≫ extendApp h i (F.obj x) = _
    erw [leg_extendApp, Z.map_id, comp_id]))

variable (C)

def normalization : Normalization (h.pull C) where
  unnormalized := unnormalizedFunctor C h
  blank_iso g _ e := mapApp_blank h g e
  adj := homEquiv h
  adj_left g _ i := SplitDiagram.Hom.ext (funext (fun _ => leg_mapApp_assoc h (Active.id _) g (i.app _)))
  adj_right i k := SplitDiagram.Hom.ext (funext (fun x =>
    (assoc (leg h _ (Active.id _)) (i.app (F.obj x)) (k.app _)).symm))

end SplitExtension.ActiveLan

namespace PreservesSlots
open SplitExtension

variable (C)

def splitExtension : SplitDiagram J C ⥤ SplitDiagram K C :=
  (ActiveLan.normalization C h).leftAdjoint

def splitExtensionAdj : h.splitExtension C ⊣ h.pull C := (ActiveLan.normalization C h).adjunction

instance : (h.splitExtension C).IsLeftAdjoint := (h.splitExtensionAdj C).isLeftAdjoint

def normalizeLan :
    SplitDiagram.forget J C ⋙ h.activeCat.lan ⟶ h.splitExtension C ⋙ SplitDiagram.forget K C where
  app X := (Unnormalized.forget K C).map ((ActiveLan.normalization C h).normalizationMap X)
  naturality _ _ f := by
    have e :=
      congrArg ((Unnormalized.forget K C).map)
        ((ActiveLan.normalization C h).normalizationMap_natural f)
    rw [map_comp, map_comp] at e
    exact e

variable {C}

theorem normalizeLan_unit (X : SplitDiagram J C) :
    h.activeCat.lanUnit.app X.activeCat ≫ whiskerLeft h.activeCat ((h.normalizeLan C).app X) =
    (SplitDiagram.forget J C).map ((h.splitExtensionAdj C).unit.app X) := by
  rw [splitExtensionAdj, Normalization.adjunction_unit]
  apply NatTrans.ext
  funext x
  exact congrArg (fun u => u ≫ ((h.normalizeLan C).app X).app (h.activeCat.obj x))
    (PointwiseLan.leg_id h.activeCat X.activeCat x).symm

theorem normalizeLan_push {X Y : SplitDiagram J C} (f : X ⟶ Y) :
    IsPushout (h.activeCat.lan.map ((SplitDiagram.forget J C).map f))
      ((h.normalizeLan C).app X) ((h.normalizeLan C).app Y)
      ((SplitDiagram.forget K C).map ((h.splitExtension C).map f)) :=
  ((ActiveLan.normalization C h).push f).map (Unnormalized.forget K C)

end PreservesSlots

end

end OAI.CategoryTheory.DG
