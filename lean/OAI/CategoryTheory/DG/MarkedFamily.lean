import OAI.CategoryTheory.DG.MarkedTensor
import OAI.CategoryTheory.DG.RightRoof
import OAI.CategoryTheory.DG.SplitRestriction

/-!
A family of evaluation functors equips objects with marks. A pair of marked roofs determines two
morphisms in the localized category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits

universe u v u' v' w

structure MarkedFamily {ι : Type w} {C : Type u} [Category.{v} C] [Relative C]
    (view : ι → C ⥤ MarkedDG) where
  base : C
  mark (i : ι) : ((view i).obj base).Obj

namespace MarkedFamily

variable {ι : Type w} {C : Type u} [Category.{v} C] [Relative C]
    {V : ι → C ⥤ MarkedDG}

@[ext] structure Hom (X Y : MarkedFamily V) where
  base : X.base ⟶ Y.base
  weakEq : WeakEq base
  arrowUnit (i : ι) : ArrowUnit ((V i).obj Y.base).dg
  representsIso (i : ι) :
    ArrowUnit.RepresentsIso (((V i).map base).obj (X.mark i)) (Y.mark i) (arrowUnit i)

variable {X Y Z : MarkedFamily V}

instance : CategoryStruct (MarkedFamily V) where
  Hom := Hom
  id X := {
    base := 𝟙 _
    weakEq := WeakEq.id _
    arrowUnit := fun _ => 1
    representsIso := by intro; rw [CategoryTheory.Functor.map_id]; exact ArrowUnit.representsIso_one.mpr rfl
  }
  comp f g := {
    base := f.base ≫ g.base
    weakEq := f.weakEq.comp g.weakEq
    arrowUnit := fun i => ((V i).map g.base).arrowUnit (f.arrowUnit i) * g.arrowUnit i
    representsIso := by
      intro i
      rw [Functor.map_comp]
      exact (((V i).map g.base).representsIso (f.representsIso i)).mul (g.representsIso i)
  }

lemma hom_ext {f g : X ⟶ Y} (b : f.base = g.base) (t : ∀ i, f.arrowUnit i = g.arrowUnit i) :
    f = g :=
  Hom.ext b (funext t)

@[simp] lemma comp_base (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = f.base ≫ g.base := rfl

@[simp] lemma comp_arrowUnit (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    (f ≫ g).arrowUnit i = ((V i).map g.base).arrowUnit (f.arrowUnit i) * g.arrowUnit i := rfl

@[simp] lemma id_arrowUnit (X : MarkedFamily V) (i) : (𝟙 X : X ⟶ X).arrowUnit i = 1 := rfl
@[simp] lemma id_base (X : MarkedFamily V) : (𝟙 X : X ⟶ X).base = 𝟙 X.base := rfl

instance : Category (MarkedFamily V) where
  comp_id f := hom_ext (comp_id _) (fun _ => by simp)
  id_comp f := hom_ext (id_comp _) (fun _ => by simp)
  assoc f g h :=
    hom_ext (assoc _ _ _) (fun i => by
      simp only [comp_arrowUnit, comp_base, Functor.map_comp, MarkedDG.comp_arrowUnit, map_mul, mul_assoc])

instance : Relative (MarkedFamily V) where
  weakEq := ⊤
  iso _ := trivial

lemma weakEq (f : X ⟶ Y) : WeakEq f := trivial

lemma isIso_path (p : DerivedHom X Y) : IsIso p := by
  induction p using DerivedHom.induct with
  | arr f => exact (weakEq f).isIso
  | rev _ => infer_instance
  | comp _ _ _ _ => infer_instance

/-- Lift an arrow out, carrying marks literally. -/
def push (X : MarkedFamily V) {B : C} (f : X.base ⟶ B) : MarkedFamily V where
  base := B
  mark i := ((V i).map f).obj (X.mark i)

def pushMap {B : C} {f : X.base ⟶ B} (wf : WeakEq f) : X ⟶ X.push f where
  base := f
  weakEq := wf
  arrowUnit _ := 1
  representsIso _ := ArrowUnit.representsIso_one.mpr rfl

lemma cancel_before (f : X ⟶ Y) {g g' : Y ⟶ Z} (b : g.base = g'.base)
    (h : f ≫ g = f ≫ g') : g = g' := by
  refine hom_ext b fun i => ?_
  have := congrArg (fun p => p.arrowUnit i) h
  rw [comp_arrowUnit, comp_arrowUnit, b] at this
  exact mul_left_cancel this

def PreservesDK (V : ι → C ⥤ MarkedDG) : Prop :=
  ∀ ⦃A B : C⦄ ⦃f : A ⟶ B⦄, WeakEq f → ∀ i, MarkedDG.QuasiFullyFaithful ((V i).map f)

lemma cancel_after (k : PreservesDK V) (g : Y ⟶ Z) {f f' : X ⟶ Y} (b : f.base = f'.base)
    (h : f ≫ g = f' ≫ g) : f = f' := by
  refine hom_ext b fun i => (k g.weakEq i).arrowUnit_inj (f.representsIso i) ?_ ?_
  · rw [b]; exact f'.representsIso i
  · have := congrArg (fun p => p.arrowUnit i) h
    rw [comp_arrowUnit, comp_arrowUnit] at this
    exact mul_right_cancel this

lemma lift_before (f : X ⟶ Y) (h : X ⟶ Z) (u : Y.base ⟶ Z.base)
    (b : f.base ≫ u = h.base) :
    ∃ g : Y ⟶ Z, g.base = u ∧ f ≫ g = h := by
  have wu : WeakEq u := f.weakEq.right.mp (b.symm ▸ h.weakEq)
  let g : Y ⟶ Z := {
    base := u
    weakEq := wu
    arrowUnit := fun i => (((V i).map u).arrowUnit (f.arrowUnit i))⁻¹ * h.arrowUnit i
    representsIso := by
      intro i
      have r := h.representsIso i
      rw [← b, Functor.map_comp] at r
      exact (((V i).map u).representsIso (f.representsIso i)).inv.mul r
  }
  exact ⟨g, rfl, hom_ext b fun i => mul_inv_cancel_left _ _⟩

lemma lift_after (k : PreservesDK V) (g : Y ⟶ Z) (h : X ⟶ Z) (u : X.base ⟶ Y.base)
    (b : u ≫ g.base = h.base) :
    ∃ f : X ⟶ Y, f.base = u ∧ f ≫ g = h := by
  have wu : WeakEq u := g.weakEq.left.mp (b.symm ▸ h.weakEq)
  have ex (i) : ∃ t, ArrowUnit.RepresentsIso (((V i).map u).obj (X.mark i)) (Y.mark i) t ∧
      ((V i).map g.base).arrowUnit t = h.arrowUnit i * (g.arrowUnit i)⁻¹ := by
    have r := h.representsIso i
    rw [← b, Functor.map_comp] at r
    exact (k g.weakEq i).arrowUnit_surj (r.mul (g.representsIso i).inv)
  choose t ht et using ex
  let f : X ⟶ Y := ⟨u, wu, t, ht⟩
  refine ⟨f, rfl, hom_ext b fun i => ?_⟩
  change ((V i).map g.base).arrowUnit (t i) * g.arrowUnit i = _
  simp [et]

section Stable

variable [HasBinaryCoproducts C] [HasCofFactorization C]

open MorphismProperty

private def joint (r : RightRoof X Z) : X.base ⨿ Z.base ⟶ r.tip.base :=
  coprod.desc r.left.base r.right.base

private def CofibrantRoof (r : RightRoof X Z) : Prop := cof C (joint r)

/-- A good cone lifts across a thin map. -/
private lemma cofibrantRoof_lift (k : PreservesDK V) {s r r' : RightRoof X Z}
    (hs : CofibrantRoof s)
    (p : r'.tip ⟶ r.tip) (hp : trivialFib C p.base)
    (pl : r'.left ≫ p = r.left)
    (pr : r'.right ≫ p = r.right)
    (l : s.Refines r) : s.Refines r' := by
  obtain ⟨h, hl, hr⟩ := l
  have sq : CommSq (joint r') (joint s) p.base h.base := by
    constructor
    ext
    · simp only [joint, coprod.inl_desc_assoc, ← comp_base, pl, hl]
    · simp only [joint, coprod.inr_desc_assoc, ← comp_base, pr, hr]
  have : HasLiftingProperty (joint s) p.base := hs _ hp
  obtain ⟨g, gb, e⟩ := lift_after k p h sq.lift sq.fac_right
  have L := congrArg (fun u => coprod.inl ≫ u) sq.fac_left
  have R := congrArg (fun u => coprod.inr ≫ u) sq.fac_left
  refine ⟨g, cancel_after k p ?_ ?_, cancel_after k p ?_ ?_⟩
  · simpa only [comp_base, gb, joint, coprod.inl_desc_assoc, coprod.inl_desc] using L
  · rw [assoc, e, hl, pl]
  · simpa only [comp_base, gb, joint, coprod.inr_desc_assoc, coprod.inr_desc] using R
  · rw [assoc, e, hr, pr]

variable [CofCategory C]

/-- Good cones suffice on the source side. -/
private lemma cofibrantRoof_exists (k : PreservesDK V) (r : RightRoof X Z) :
    ∃ r' : RightRoof X Z, CofibrantRoof r' ∧ r'.Refines r ∧
      ∀ s : RightRoof X Z, CofibrantRoof s → s.Refines r → s.Refines r' := by
  let m := factorizationData (cof C) (trivialFib C) (joint r)
  let a : X.base ⟶ m.Z := coprod.inl ≫ m.i
  let b : Z.base ⟶ m.Z := coprod.inr ≫ m.i
  have ha : a ≫ m.p = r.left.base := by dsimp only [a]; rw [assoc,m.fac]; exact coprod.inl_desc ..
  have hb : b ≫ m.p = r.right.base := by dsimp only [b]; rw [assoc,m.fac]; exact coprod.inr_desc ..
  have wa : WeakEq a := (trivialFib_weakEq m.hp).left.mp (ha.symm ▸ r.left.weakEq)
  let u : X ⟶ X.push a := pushMap wa
  obtain ⟨p, pb, pl⟩ := lift_before u r.left m.p ha
  obtain ⟨v, vb, pr⟩ := lift_after k p r.right b (by rw [pb]; exact hb)
  let r' : RightRoof X Z := ⟨_, u, v, weakEq v⟩
  have eq : joint r' = m.i :=
    coprod.hom_ext (coprod.inl_desc ..) ((coprod.inr_desc ..).trans vb)
  have hp : trivialFib C p.base := pb.symm ▸ m.hp
  exact ⟨r', show cof C _ from eq.symm ▸ m.hi, ⟨p, pl, pr⟩, fun _ hs =>
    cofibrantRoof_lift k hs p hp pl pr⟩

variable [HasPushouts C] [LeftProper C]

omit [CofCategory C] in
/-- At good cones push the left leg. -/
private lemma cofibrantRoof_push (r : RightRoof X Z) (hr : CofibrantRoof r)
    (f : X ⟶ Y) (hw : WeakEq (coprod.map f.base (𝟙 Z.base))) :
    ∃ p : RightRoof Y Z, r.Refines (p.pre f) ∧
      ∀ s : RightRoof Y Z, r.Refines (s.pre f) → p.Refines s := by
  let u := r.left
  let a := pushout.inl u.base f.base
  let b := pushout.inr u.base f.base
  have sq : IsPushout u.base f.base a b := .of_hasPushout _ _
  have wa : WeakEq a := by
    have sq' : IsPushout (coprod.inl ≫ joint r) f.base a b := by
      rw [joint, coprod.inl_desc]; exact sq
    exact LeftProper.cobase (sq'.of_left' (.of_coprod_inl_with_id _ _)) hr hw
  let A : r.tip ⟶ r.tip.push a := pushMap wa

  obtain ⟨B, Bb, e⟩ := lift_before f (u ≫ A) b sq.w.symm
  let p : RightRoof Y Z := ⟨_, B, r.right ≫ A, weakEq _⟩
  refine ⟨p, ⟨A, e.symm, rfl⟩, ?_⟩
  rintro s ⟨g, gl, gr⟩
  change u ≫ g = f ≫ s.left at gl
  have eq : u.base ≫ g.base = f.base ≫ s.left.base :=
    congrArg Hom.base gl
  obtain ⟨d, db, l⟩ := lift_before A g (sq.desc _ _ eq) (sq.inl_desc ..)
  refine ⟨d, show B ≫ d = _ from cancel_before f ?_ ?_, ?_⟩
  · rw [comp_base, Bb, db]
    exact sq.inr_desc ..
  · rw [← assoc, e, assoc, l]; exact gl
  · change (r.right ≫ A) ≫ d = _
    rw [assoc, l]; exact gr

private lemma pre_bijective (k : PreservesDK V)
    (f : X ⟶ Y) (hw : WeakEq (coprod.map f.base (𝟙 Z.base))) :
    Function.Bijective (RightRoof.Class.pre (Z := Z) f) := by
  choose r good le lifts using cofibrantRoof_exists k (X := X) (Z := Z)
  choose p le' lifts' using fun s => cofibrantRoof_push (r s) (good s) f hw
  have mono (s t) (l : RightRoof.Refines s t) : (p s).Refines (p t) :=
    lifts' s (p t) ((lifts t _ (good s) ((le s).trans l)).trans (le' t))
  let inv : RightRoof.Class X Z → RightRoof.Class Y Z :=
    Quot.lift (fun s => (p s).cls) (fun s t l => (mono s t l).cls)

  have li : Function.LeftInverse inv (RightRoof.Class.pre f) :=
    Quot.ind (fun s => (lifts' _ s (le _)).cls)
  exact ⟨li.injective, Quot.ind (fun s =>
    ⟨inv s.cls, (le' s).cls.symm.trans (le s).cls⟩)⟩

/-- Pointed cospan theorem for a fixed end of the path if binary coproduct with its underlying
object preserves weak equivalences. -/
theorem stable (k : PreservesDK V)
    (cop : ∀ ⦃M N : C⦄ ⦃f : M ⟶ N⦄, WeakEq f → WeakEq (coprod.map f (𝟙 Z.base))) :
    RightRoof.AdmitsFractions Z :=
  fun _ _ f _ => pre_bijective k f (cop f.weakEq)

end Stable

def roof {M : C} (f : X.base ⟶ M) (g : Y.base ⟶ M)
    (wf : WeakEq f) (wg : WeakEq g)
    (tone : ∀ i, ArrowUnit ((V i).obj M).dg)
    (say : ∀ i, ArrowUnit.RepresentsIso (((V i).map f).obj (X.mark i))
      (((V i).map g).obj (Y.mark i)) (tone i)) : RightRoof X Y where
  tip := Y.push g
  left := ⟨f, wf, tone, say⟩
  right := pushMap wg
  weakEq := weakEq _

/-- The comparison of marks in a roof. -/
def roofComponent (r : RightRoof X Y) (i : ι) : ArrowUnit ((V i).obj r.tip.base).dg :=
  r.left.arrowUnit i * (r.right.arrowUnit i)⁻¹

lemma representsIso_roofComponent (r : RightRoof X Y) (i : ι) :
    ArrowUnit.RepresentsIso (((V i).map r.left.base).obj (X.mark i))
      (((V i).map r.right.base).obj (Y.mark i)) (roofComponent r i) :=
  (r.left.representsIso i).mul (r.right.representsIso i).inv

lemma roofComponent_roof {M : C} (f : X.base ⟶ M) (g : Y.base ⟶ M) (wf : WeakEq f) (wg : WeakEq g)
    (tone : ∀ i, ArrowUnit ((V i).obj M).dg) (say) (i) :
    roofComponent (@roof _ _ _ _ V X Y _ f g wf wg tone say) i = tone i :=
  show tone i * (1 : ArrowUnit ((V i).obj M).dg)⁻¹ = tone i from by simp

lemma le_iff (r s : RightRoof X Y) :
    r.Refines s ↔
    ∃ g : r.tip.base ⟶ s.tip.base,
      WeakEq g ∧ r.left.base ≫ g = s.left.base ∧ r.right.base ≫ g = s.right.base ∧
      ∀ i, ((V i).map g).arrowUnit (roofComponent r i) = roofComponent s i := by
  constructor
  · rintro ⟨h, hl, hr⟩
    refine ⟨h.base, h.weakEq, congrArg Hom.base hl, congrArg Hom.base hr, ?_⟩
    intro i
    rw [roofComponent, roofComponent, ← hl, ← hr, comp_arrowUnit, comp_arrowUnit, map_mul, map_inv]
    simp [mul_assoc]
  · rintro ⟨g, _, gl, gr, e⟩
    obtain ⟨h, rfl, hl⟩ := lift_before r.left s.left g gl
    refine ⟨h, hl, hom_ext gr fun i => ?_⟩
    have key : ((V i).map h.base).arrowUnit (roofComponent r i) =
        (r.left ≫ h).arrowUnit i * ((r.right ≫ h).arrowUnit i)⁻¹ := by
      rw [roofComponent, comp_arrowUnit, comp_arrowUnit, map_mul, map_inv]
      simp [mul_assoc]
    rw [e, roofComponent, hl] at key
    exact inv_inj.mp (mul_left_cancel key.symm)

end MarkedFamily

end

end OAI.CategoryTheory.DG

/-! ## Two marked roofs -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
attribute [local instance] DGCat.relativeDK

universe v u v' u' v'' u'' w w'

namespace RoofComparison

variable {J : Type u} [Category.{v} J] [HasProjections J]

def view (x : J) : SplitDiagram J DG.DGCat ⥤ MarkedDG where
  obj A := MarkedDG.Q.obj (A.obj x)
  map f := MarkedDG.Q.map (f.app x)
  map_id _ := MarkedDG.Q.map_id _
  map_comp _ _ := MarkedDG.Q.map_comp _ _

end RoofComparison

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {L : Type u''} [Category.{v''} L] [HasProjections L]
  {ι : Type w} {κ : Type w'}

abbrev DiagramMarks (x : ι → J) := MarkedFamily (fun i => RoofComparison.view (x i))

namespace DiagramMarks

variable {F : J ⥤ K} {G : K ⥤ L}

lemma homotopical {C : Type u'} [Category.{v'} C] [Relative C]
    {x : ι → J} (f : C ⥤ DiagramMarks x) : Homotopical f :=
  fun _ _ _ _ => MarkedFamily.weakEq _

def choose (x : ι → J) (f : κ → ι) : DiagramMarks x ⥤ DiagramMarks (x ∘ f) where
  obj b := ⟨b.base, fun k => b.mark (f k)⟩
  map g := ⟨g.base, g.weakEq, (fun k => g.arrowUnit (f k)), (fun k => g.representsIso (f k))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def restrict (s : PreservesCuts F) (x : ι → J) : DiagramMarks (F.obj ∘ x) ⥤ DiagramMarks x where
  obj b := ⟨(s.pull DG.DGCat).obj b.base, b.mark⟩
  map g := ⟨(s.pull DG.DGCat).map g.base, s.homotopical_pull DG.DGCat g.weakEq, g.arrowUnit, g.representsIso⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma preservesDK (x : ι → J) : MarkedFamily.PreservesDK (fun i => RoofComparison.view (x i)) :=
  fun _ _ _ h _ => ((MarkedDG.Q_dk _).mpr (h _)).1

end DiagramMarks

namespace RoofComparison

open MarkedDG MonoidalCategory

abbrev ComponentRelation (B C T : DG.DGCat) := B.Obj → C.Obj → ArrowUnit T.marked.dg → Prop

namespace ComponentRelation

variable {B C T B₁ C₁ T₁ B₂ C₂ T₂ : DG.DGCat}

def Map (R : ComponentRelation B C T) (R₁ : ComponentRelation B₁ C₁ T₁)
    (f : B ⟶ B₁) (g : C ⟶ C₁) (h : T ⟶ T₁) : Prop :=
  ∀ ⦃b c p⦄, R b c p → R₁ (f.obj b) (g.obj c) ((strict h).arrowUnit p)

def Cut (R : ComponentRelation B C T) (R₁ : ComponentRelation B₁ C₁ T₁)
    (R₂ : ComponentRelation B₂ C₂ T₂)
    (f : B ⟶ B₁ ⊗ B₂) (g : C ⟶ C₁ ⊗ C₂) (h : T ⟶ T₁ ⊗ T₂)
    (s₁ : B₁ ⟶ T₁) (s₂ : B₂ ⟶ T₂) : Prop :=
  ∀ ⦃b c p⦄, R b c p → ∃ q r,
    R₁ (f.obj b).1 (g.obj c).1 q ∧
    R₂ (f.obj b).2 (g.obj c).2 r ∧
    (strict h).arrowUnit p = ArrowUnit.tensorCode (s₁.obj (f.obj b).1) (s₂.obj (f.obj b).2) q r

end ComponentRelation

/-- Two roofs, with compatible point data from the points marked in `W`. -/
structure RoofPair (W : SplitDiagram J DG.DGCat) where
  leftDiagram : SplitDiagram J DG.DGCat
  rightDiagram : SplitDiagram J DG.DGCat
  lowerDiagram : SplitDiagram J DG.DGCat
  upperLeft : leftDiagram ⟶ W
  upperRight : rightDiagram ⟶ W
  lowerLeft : leftDiagram ⟶ lowerDiagram
  lowerRight : rightDiagram ⟶ lowerDiagram
  upperLeft_we : WeakEq upperLeft
  upperRight_we : WeakEq upperRight
  lowerLeft_we : WeakEq lowerLeft
  lowerRight_we : WeakEq lowerRight
  relation {x : J} : ComponentRelation (leftDiagram.obj x) (rightDiagram.obj x) (lowerDiagram.obj x)
  match_up {x : J} {b c p} : relation (x := x) b c p → (upperLeft.app x).obj b = (upperRight.app x).obj c
  representsIso {x : J} {b c p} : relation (x := x) b c p → ArrowUnit.RepresentsIso ((lowerLeft.app x).obj b) ((lowerRight.app x).obj c) p
  cover {x : J} (u : (W.obj x).Obj) : ∃ b c p, (upperLeft.app x).obj b = u ∧ relation (x := x) b c p
  active {x y : J} {f : x ⟶ y} (hf : Active f) :
    ComponentRelation.Map (relation (x := x)) (relation (x := y)) (leftDiagram.map hf) (rightDiagram.map hf) (lowerDiagram.map hf)
  split {x y z : J} {f : x ⟶ y} {g : x ⟶ z} (d : Cuts f g) :
    ComponentRelation.Cut (relation (x := x)) (relation (x := y)) (relation (x := z))
      (leftDiagram.split d) (rightDiagram.split d) (lowerDiagram.split d) (lowerLeft.app y) (lowerLeft.app z)

namespace RoofPair

variable {W : SplitDiagram J DG.DGCat}

def HomCompatible (e : RoofPair W) (x : J) : Prop :=
  ∀ ⦃b b' : (e.leftDiagram.obj x).Obj⦄ ⦃c p c' p'⦄, e.relation (x := x) b c p →
    e.relation (x := x) b' c' p' →
    ∀ ⦃k l⦄, ArrowMonoid.Represents b b' k → ArrowMonoid.Represents c c' l →
      (strict (e.upperLeft.app x)).monoidMap k = (strict (e.upperRight.app x)).monoidMap l →
      (strict (e.lowerLeft.app x)).monoidMap k * p'.val = p.val *
        (strict (e.lowerRight.app x)).monoidMap l

structure Triple {A B T : Type} (r : A → B → T → Prop) where
  left : A
  right : B
  tag : T
  rel : r left right tag

abbrev RelatedPair (e : RoofPair W) (x : J) := Triple (e.relation (x := x))

variable (e : RoofPair W) {x : ι → J}
  (d : ∀ a, e.RelatedPair (x a))

def leftObj : DiagramMarks x :=
  ⟨e.leftDiagram, fun a => (d a).left⟩

def rightObj : DiagramMarks x :=
  ⟨e.rightDiagram, fun a => (d a).right⟩

def upperFraction : RightRoof (e.leftObj d) (e.rightObj d) :=
  MarkedFamily.roof e.upperLeft e.upperRight e.upperLeft_we e.upperRight_we (fun _ => 1)
    (fun a => ArrowUnit.representsIso_one.mpr (e.match_up (d a).rel))

def lowerFraction : RightRoof (e.leftObj d) (e.rightObj d) :=
  MarkedFamily.roof e.lowerLeft e.lowerRight e.lowerLeft_we e.lowerRight_we (fun a => (d a).tag)
    (fun a => e.representsIso (d a).rel)

/-- Marked paths through both points agree. -/
def EqualEverywhere : Prop :=
  ∀ ⦃ι : Type u⦄ ⦃x : ι → J⦄ (d : ∀ a, e.RelatedPair (x a)),
    (e.upperFraction d).toHomotopy = (e.lowerFraction d).toHomotopy

end RoofPair
end RoofComparison

namespace RightRoof

variable {A : Type u} [Category.{v} A] [Relative A]
  {C : Type u'} [Category.{v'} C] [Relative C]
  {x y : A} {F : A ⥤ C}

def send (h : Homotopical F) (r : RightRoof x y) :
    RightRoof (F.obj x) (F.obj y) :=
  ⟨_, F.map r.left, F.map r.right, h r.weakEq⟩

theorem toHomotopy_send (h : Homotopical F) (r : RightRoof x y) :
    (r.send h).toHomotopy = h.map r.toHomotopy := by
  have := (r.send h).weakEq.isIso
  rw [← cancel_mono (ho (r.send h).right), triangle]
  change ho (F.map _) = _ ≫ ho (F.map _)
  rw [← h.map_ho, ← h.map_ho, ← h.map_comp, triangle]

theorem send_congr (h : Homotopical F) {r s : RightRoof x y} (e : r.toHomotopy = s.toHomotopy) :
    (r.send h).toHomotopy = (s.send h).toHomotopy := by rw [toHomotopy_send,toHomotopy_send,e]

end RightRoof

namespace RoofComparison.RoofPair

variable {W : SplitDiagram J DG.DGCat}

theorem EqualEverywhere.any {e : RoofPair W} (h : e.EqualEverywhere)
    {x : ι → J} (d : ∀ a, e.RelatedPair (x a)) :
    (e.upperFraction d).toHomotopy = (e.lowerFraction d).toHomotopy :=
  RightRoof.send_congr (DiagramMarks.homotopical (DiagramMarks.choose
        (Sigma.fst (β := e.RelatedPair))
    (fun a => ⟨x a, d a⟩))) (h Sigma.snd)

def pull (e : RoofPair W) {F : K ⥤ J} (s : PreservesCuts F) :
    RoofPair (s.pullObj W) where
  leftDiagram := s.pullObj e.leftDiagram
  rightDiagram := s.pullObj e.rightDiagram
  lowerDiagram := s.pullObj e.lowerDiagram
  upperLeft := (s.pull _).map e.upperLeft
  upperRight := (s.pull _).map e.upperRight
  lowerLeft := (s.pull _).map e.lowerLeft
  lowerRight := (s.pull _).map e.lowerRight
  upperLeft_we := s.homotopical_pull _ e.upperLeft_we
  upperRight_we := s.homotopical_pull _ e.upperRight_we
  lowerLeft_we := s.homotopical_pull _ e.lowerLeft_we
  lowerRight_we := s.homotopical_pull _ e.lowerRight_we
  relation {x} := e.relation (x := F.obj x)
  match_up := e.match_up
  representsIso := e.representsIso
  cover := e.cover
  active hf := e.active (s.active hf)
  split c := e.split (s.cuts c)

end RoofComparison.RoofPair

end

end OAI.CategoryTheory.DG
