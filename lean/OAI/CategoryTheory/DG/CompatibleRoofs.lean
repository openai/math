import OAI.CategoryTheory.DG.PrismRecovery
import OAI.CategoryTheory.DG.StrictLifts
import OAI.Geometry.Skein.DiskDensity.Criterion
import OAI.Geometry.Skein.DiskDescent

/-!
Compatibility on cohomology and a square of label comparisons identify two roofs for every family of
marked objects.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! `VerticalCompatible` lets us connect any two witnesses for the same name. -/

namespace CategoryTheory.DG.RoofComparison.RoofPair

open _root_.CategoryTheory Category MarkedDG
attribute [local instance] DGCat.relativeDK

variable {J : Type} [SmallCategory J] [HasProjections J] {W : SplitDiagram J DG.DGCat}
  {e : RoofPair W} {x y : J}

def RelatedPair.commonObj (d : e.RelatedPair x) : (W.obj x).Obj :=
  (e.upperLeft.app x).obj d.left

lemma RelatedPair.right_commonObj (d : e.RelatedPair x) :
    (e.upperRight.app x).obj d.right = d.commonObj :=
  (e.match_up d.rel).symm

lemma commonObj_surj (e : RoofPair W) (x : J) :
    Function.Surjective (fun d : e.RelatedPair x => d.commonObj) := by
  intro z
  obtain ⟨l, r, δ, h, h'⟩ := e.cover z
  exact ⟨⟨l, r, δ, h'⟩, h⟩

lemma RelatedPair.commonObj_map (d : e.RelatedPair x) {f : x ⟶ y} (h : Active f) :
    (RelatedPair.map d h).commonObj = (W.map h).obj d.commonObj :=
  congrArg (fun f => f.obj d.left) (e.upperLeft.natural h)

private lemma qff {A B : DG.DGCat} {f : A ⟶ B} (h : WeakEq f) :
    QuasiFullyFaithful (strict f) := ((Q_dk _).mpr h).1

def VerticalIsoCompatible (e : RoofPair W) (x : J) : Prop :=
  ∀ (d d' : e.RelatedPair x) ⦃p q⦄, ArrowUnit.RepresentsIso d.left d'.left p →
    ArrowUnit.RepresentsIso d.right d'.right q →
    (strict (e.upperLeft.app x)).arrowUnit p = 1 → (strict (e.upperRight.app x)).arrowUnit q = 1 →
      (strict (e.lowerLeft.app x)).arrowUnit p * d'.tag = d.tag *
        (strict (e.lowerRight.app x)).arrowUnit q

lemma VerticalCompatible.verticalIsoCompatible (h : e.VerticalCompatible x) :
    e.VerticalIsoCompatible x := by
  intro d d' p q ep eq a b
  exact Units.ext (h d.rel d'.rel ep.represents eq.represents
    (congrArg Units.val a) (congrArg Units.val b))

lemma VerticalIsoCompatible.compatibleIso (h : e.VerticalIsoCompatible x) {d d' : e.RelatedPair x}
    (k : d.commonObj = d'.commonObj) :
    CompatibleIso d d' := by
  obtain ⟨p, ep, a⟩ := (qff (e.upperLeft_we x)).arrowUnit_surj (ArrowUnit.representsIso_one.mpr k)
  obtain ⟨q, eq, b⟩ := (qff (e.upperRight_we x)).arrowUnit_surj
    (ArrowUnit.representsIso_one.mpr (d.right_commonObj.trans (k.trans d'.right_commonObj.symm)))
  exact ⟨p, q, ep, eq, a.trans b.symm, h d d' ep eq a b⟩

variable {f : x ⟶ y} {d d' : e.RelatedPair x}

lemma CompatibleIso.symm (h : CompatibleIso d d') : CompatibleIso d' d := by
  obtain ⟨p, q, ep, eq, a, b⟩ := h
  refine ⟨_, _, ep.inv, eq.inv, by rw [map_inv, map_inv, a], ?_⟩
  rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, b, mul_assoc,
      mul_inv_cancel, mul_one]

def CommutesBelow (d d' : e.RelatedPair x) (p : ArrowUnit (e.leftDiagram.obj x).marked.dg)
    (q : ArrowUnit (e.rightDiagram.obj x).marked.dg) : Prop :=
  (strict (e.lowerLeft.app x)).arrowUnit p * d'.tag = d.tag *
    (strict (e.lowerRight.app x)).arrowUnit q

variable {p : ArrowUnit (e.leftDiagram.obj x).marked.dg}
  {q : ArrowUnit (e.rightDiagram.obj x).marked.dg}

private lemma natural {A B : SplitDiagram J DG.DGCat} (g : A ⟶ B) (h : Active f)
    (p : ArrowUnit (A.obj x).marked.dg) :
    (strict (g.app y)).arrowUnit ((strict (A.map h)).arrowUnit p) =
      (strict (B.map h)).arrowUnit ((strict (g.app x)).arrowUnit p) := by
  rw [← comp_arrowUnit, ← strict_comp, g.natural, strict_comp, comp_arrowUnit]

private lemma commutesBelow_map (h : Active f) :
    CommutesBelow (RelatedPair.map d h) (RelatedPair.map d' h)
      ((strict (e.leftDiagram.map h)).arrowUnit p) ((strict (e.rightDiagram.map h)).arrowUnit q) ↔
    (strict (e.lowerDiagram.map h)).arrowUnit ((strict (e.lowerLeft.app x)).arrowUnit p * d'.tag) =
      (strict (e.lowerDiagram.map h)).arrowUnit (d.tag * (strict (e.lowerRight.app x)).arrowUnit
          q) := by
  unfold CommutesBelow
  rw [map_mul, map_mul, natural, natural]
  rfl

lemma CompatibleIso.map (h : CompatibleIso d d') (a : Active f) :
    CompatibleIso (RelatedPair.map d a) (RelatedPair.map d' a) := by
  obtain ⟨p, q, ep, eq, s, t⟩ := h
  exact ⟨_, _, (strict _).representsIso ep, (strict _).representsIso eq,
    by rw [natural,natural,s],(commutesBelow_map _).mpr (by rw [t])⟩

private lemma weakEq_iff {A B : SplitDiagram J DG.DGCat} {g : A ⟶ B} (w : WeakEq g) (a : Active f) :
    WeakEq (A.map a) ↔ WeakEq (B.map a) := by
  rw [← (w y).left, g.natural, (w x).right]

private lemma CommutesBelow.reflect {a : Active f} (w : WeakEq (W.map a))
    (ep : ArrowUnit.RepresentsIso d.left d'.left p) (eq : ArrowUnit.RepresentsIso d.right d'.right
        q)
    (h : CommutesBelow (RelatedPair.map d a) (RelatedPair.map d' a)
      ((strict (e.leftDiagram.map a)).arrowUnit p) ((strict (e.rightDiagram.map a)).arrowUnit q)) :
    CommutesBelow d d' p q :=
  let w' := (weakEq_iff e.lowerLeft_we a).mp ((weakEq_iff e.upperLeft_we a).mpr w)
  (qff w').arrowUnit_inj (((strict _).representsIso ep).mul (e.representsIso d'.rel))
    ((e.representsIso d.rel).mul ((strict _).representsIso eq)) ((commutesBelow_map _).mp h)

lemma VerticalIsoCompatible.reflect {a : Active f} (w : WeakEq (W.map a))
    (h : e.VerticalIsoCompatible y) :
    e.VerticalIsoCompatible x := by
  intro d d' p q ep eq i j
  apply CommutesBelow.reflect w ep eq
  exact h _ _ ((strict _).representsIso ep) ((strict _).representsIso eq)
    (by rw [natural, i, map_one]) (by rw [natural, j, map_one])

lemma CompatibleIso.reflect {a : Active f} (w : WeakEq (W.map a))
    (h : CompatibleIso (RelatedPair.map d a) (RelatedPair.map d' a)) : CompatibleIso d d' := by
  obtain ⟨_, _, ep, eq, s, t⟩ := h
  obtain ⟨p, ep', rfl⟩ := (qff ((weakEq_iff e.upperLeft_we a).mpr w)).arrowUnit_surj ep
  obtain ⟨q, eq', rfl⟩ := (qff ((weakEq_iff e.upperRight_we a).mpr w)).arrowUnit_surj eq
  rw [natural, natural] at s
  have r :
      ArrowUnit.RepresentsIso ((e.upperRight.app x).obj d.right) ((e.upperRight.app x).obj d'.right)
        _ :=
    (strict (e.upperRight.app x)).representsIso eq'
  erw [← e.match_up d.rel, ← e.match_up d'.rel] at r
  exact ⟨p, q, ep', eq', (qff w).arrowUnit_inj ((strict _).representsIso ep') r s,
    CommutesBelow.reflect w ep' eq' t⟩

/-- Compare along two retractions `b,c` of a `DKEquivalence` `a`. -/
lemma CompatibleIso.retractions {x y : ActiveCat J} (a : x ⟶ y) (b c : y ⟶ x)
    (ab : a ≫ b = 𝟙 x) (ac : a ≫ c = 𝟙 x)
    (w : WeakEq (W.activeCat.map a)) (h : e.VerticalIsoCompatible x.underlying)
      (d : e.RelatedPair y.underlying) :
    CompatibleIso (RelatedPair.map d b.active) (RelatedPair.map d c.active) := by
  have s (r : y ⟶ x) (e : a ≫ r = 𝟙 x) :
      W.activeCat.map a ≫ W.activeCat.map r = 𝟙 _ := by
    rw [← W.activeCat.map_comp, e, W.activeCat.map_id]
  have wb : WeakEq (W.map b.active) :=
    w.right.mp (show WeakEq (W.activeCat.map a ≫ W.activeCat.map b) by rw [s b ab]; exact WeakEq.id _)

  have k (r : y ⟶ x) (er : a ≫ r = 𝟙 x) (m : e.RelatedPair x.underlying) :
      CompatibleIso (RelatedPair.map (RelatedPair.map m a.active) r.active) m := by
    apply h.compatibleIso
    rw [RelatedPair.commonObj_map, RelatedPair.commonObj_map]
    exact congrArg (fun f => f.obj m.commonObj) (s r er)
  exact (k c ac _).symm.trans ((CompatibleIso.reflect wb (k b ab _)).map c.active)

lemma CompatibleIso.eqvGen {R : (W.obj x).Obj → (W.obj x).Obj → Prop}
    (h : e.VerticalIsoCompatible x)
    (g : ∀ d d' : e.RelatedPair x, R d.commonObj d'.commonObj → CompatibleIso d d')
    (r : Relation.EqvGen R d.commonObj d'.commonObj) : CompatibleIso d d' := by
  generalize en : d.commonObj = n at r
  generalize en' : d'.commonObj = n' at r
  induction r generalizing d d' with
  | rel => exact g _ _ (by rwa [en,en'])
  | refl => exact h.compatibleIso (en.trans en'.symm)
  | symm _ _ _ ih => exact (ih en' en).symm
  | trans _ z _ _ _ ih ik =>
    obtain ⟨m, k⟩ := e.commonObj_surj x z
    exact (ih en k).trans (ik k en')

end CategoryTheory.DG.RoofComparison.RoofPair

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG

/-! Methods for `DiagramConnected` and marked roofs. -/

open _root_.CategoryTheory Category
universe v u v' u'

namespace DiagramConnected

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (F : C ⥤ D) (hf : ∀ ⦃a b : C⦄ (f : a ⟶ b), IsIso (F.map f))

include hf in
lemma nonempty_iso_comp (h : DiagramConnected C) {I : Type} [SmallCategory I] (A B : I ⥤ C) :
    Nonempty (A ⋙ F ≅ B ⋙ F) := by
  have k {X Y : I ⥤ C} (g : X ⟶ Y) : Nonempty (X ⋙ F ≅ Y ⋙ F) := by
    let t := CategoryTheory.Functor.whiskerRight g F
    have (i : I) : IsIso (t.app i) := hf _
    have : IsIso t := NatIso.isIso_of_isIso_app t
    exact ⟨asIso t⟩
  induction h.zigzag A B with
  | refl => exact ⟨Iso.refl _⟩
  | tail _ w ih =>
    rcases w with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
    · exact ⟨ih.some ≪≫ (k g).some⟩
    · exact ⟨ih.some ≪≫ (k g).some.symm⟩

open Limits

private abbrev shape : MulticospanShape := ⟨Bool, Bool, fun _ => false, fun _ => true⟩

include hf

lemma ratio (h : DiagramConnected C) {x y z w : C} (a : x ⟶ z) (b : y ⟶ z)
    (c : x ⟶ w) (d : y ⟶ w)
    {f g : F.obj x ⟶ F.obj y}
    (k : f ≫ F.map b = F.map a) (l : g ≫ F.map d = F.map c) :
    f = g := by
  let A : MulticospanIndex shape C :=
    ⟨fun | false => x | true => y,
     fun | false => z | true => w,
     fun | false => a | true => c,
     fun | false => b | true => d⟩
  obtain ⟨t⟩ := h.nonempty_iso_comp F hf A.multicospan ((CategoryTheory.Functor.const _).obj x)
  have e {i j} (p : i ⟶ j) :
      F.map (A.multicospan.map p) ≫ t.hom.app j = t.hom.app i :=
    (t.hom.naturality p).trans (by
      change _ ≫ F.map (𝟙 _) = _
      rw [F.map_id, comp_id])
  rw [← cancel_mono (t.hom.app (.left true))]
  refine Eq.trans (b := t.hom.app (.left false)) ?_ (Eq.symm ?_)
  · erw [← e (.snd false), ← assoc, k]
    exact e (.fst false)
  · erw [← e (.snd true), ← assoc, l]
    exact e (.fst true)

end DiagramConnected

namespace MarkedFamily

universe w
variable {ι : Type w} {C : Type u} [Category.{v} C] [Relative C]
  {V : ι → C ⥤ MarkedDG} {X Y Z : MarkedFamily V}

lemma roof_triangle (a : X ⟶ Z) (b : Y ⟶ Z) {δ}
    (say) (k : ∀ i, δ i = a.arrowUnit i * (b.arrowUnit i)⁻¹) :
    (roof (X := X) (Y := Y) a.base b.base a.weakEq b.weakEq δ say).toHomotopy ≫ ho b = ho a := by
  let r := roof (X := X) (Y := Y) a.base b.base a.weakEq b.weakEq δ say
  let s : RightRoof X Y := ⟨Z, a, b, weakEq _⟩
  have l : r.Refines s := (le_iff r s).mpr
    ⟨𝟙 _, WeakEq.id _, comp_id _, comp_id _, fun i => by
      erw [CategoryTheory.Functor.map_id, MarkedDG.id_arrowUnit, roofComponent_roof]
      exact k i⟩
  obtain ⟨f, hg, hr⟩ := l
  change r.toHomotopy ≫ ho s.right = ho s.left
  rw [← hg, ← hr, ho_comp, ho_comp, r.triangle_assoc]

end MarkedFamily
end CategoryTheory.DG
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.RoofComparison.RoofPair

open _root_.CategoryTheory Category MonoidalCategory MarkedDG ArrowUnit
attribute [local instance] DGCat.relativeDK
attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

/-! `VerticalIsoCompatible` matches are unique up to unique `ArrowUnit` comparison. -/

variable {J : Type} [SmallCategory J] [HasProjections J]
  {W : SplitDiagram J DG.DGCat} {e : RoofPair W} {x y z : J}

namespace VerticalComparison

variable {X Y X' Y' : MarkedDG}

structure VerticalIso (i : X ⟶ X') (a b : X.Obj) (p : ArrowUnit X.dg) : Prop where
  representsIso : RepresentsIso a b p
  one : i.arrowUnit p = 1

variable {i : X ⟶ X'} {j : Y ⟶ Y'} {a b : X.Obj} {p : ArrowUnit X.dg}
  {c d : Y.Obj} {q : ArrowUnit Y.dg}

lemma VerticalIso.eq (h : VerticalIso i a b p) : i.obj a = i.obj b :=
  representsIso_one.mp (h.one ▸ i.representsIso h.representsIso)

lemma lift (w : QuasiFullyFaithful i) (k : i.obj a = i.obj b) : ∃ p, VerticalIso i a b p :=
  (w.arrowUnit_surj (representsIso_one.mpr k)).imp fun _ h => ⟨h.1, h.2⟩

lemma VerticalIso.unique (w : QuasiFullyFaithful i) (h : VerticalIso i a b p) {r}
    (k : VerticalIso i a b r) :
    p = r :=
  w.arrowUnit_inj h.representsIso k.representsIso (h.one.trans k.one.symm)

lemma over_one (k : a = b) : VerticalIso i a b 1 := ⟨representsIso_one.mpr k, map_one _⟩

lemma VerticalIso.map (f : X ⟶ Y) (g : X' ⟶ Y') (k : i ≫ g = f ≫ j)
    (h : VerticalIso i a b p) :
    VerticalIso j (f.obj a) (f.obj b) (f.arrowUnit p) :=
  ⟨f.representsIso h.representsIso, by rw [← comp_arrowUnit, ← k, comp_arrowUnit, h.one, map_one]⟩

lemma VerticalIso.tensor (h : VerticalIso i a b p) (k : VerticalIso j c d q) :
    VerticalIso (i ⊗ₘ j) (a, c) (b, d) (tensorCode a c p q) :=
  ⟨h.representsIso.tensorCode
      k.representsIso, by rw [tensor_arrowUnit _ _ h.representsIso k.representsIso, h.one, k.one, tensorCode_one]⟩

lemma VerticalIso.factors {r} (w : QuasiFullyFaithful i) (v : QuasiFullyFaithful j)
    (h : VerticalIso (i ⊗ₘ j) (a, c) (b, d) r) :
    ∃ p q, VerticalIso i a b p ∧ VerticalIso j c d q ∧ tensorMarked a c p q = r := by
  obtain ⟨p, hp⟩ := lift w (a := a) (b := b) (congrArg Prod.fst h.eq)
  obtain ⟨q, hq⟩ := lift v (a := c) (b := d) (congrArg Prod.snd h.eq)
  exact ⟨p, q, hp, hq, (hp.tensor hq).unique (w.tensor v) h⟩

end VerticalComparison

open VerticalComparison

lemma verticalComparison_dk {A B : SplitDiagram J DG.DGCat} {f : A ⟶ B} (h : WeakEq f) (x : J) :
    DKEquivalence (f.named.app x) :=
  (SplitDiagram.named_weakEq _ _).mpr (h x)

local notation:max f "♠[" i "]" => SplitDiagram.Hom.app (SplitDiagram.Hom.named f) i
local notation:max f "♠[" i "," j "]" =>
  SplitDiagram.Hom.app (SplitDiagram.Hom.named f) i ⊗ₘ SplitDiagram.Hom.app (SplitDiagram.Hom.named f) j
local notation:max A "♣[" x "," y "]" => SplitDiagram.obj (SplitDiagram.named A) x ⊗ SplitDiagram.obj (SplitDiagram.named A) y

variable {f : x ⟶ y} {g : x ⟶ z}

abbrev related (e : RoofPair W) (x : J) (b : (e.leftDiagram.named.obj x).Obj)
    (c : (e.rightDiagram.named.obj x).Obj) (p : ArrowUnit (e.lowerDiagram.named.obj x).dg) :=
  e.relation (x := x) b c p

lemma related_representsIso (e : RoofPair W) {x : J} {b c p} (r : e.related x b c p) :
    RepresentsIso (e.lowerLeft♠[x].obj b) (e.lowerRight♠[x].obj c) p :=
  e.representsIso r

lemma VerticalIsoCompatible.vertical (h : e.VerticalIsoCompatible x) {b c b' c' p p' u v}
    (r : e.related x b c p) (r' : e.related x b' c' p')
    (k : VerticalIso e.upperLeft♠[x] b b' u) (l : VerticalIso e.upperRight♠[x] c c' v) :
    e.lowerLeft♠[x].arrowUnit u * p' = p * e.lowerRight♠[x].arrowUnit v :=
  h ⟨_, _, _, r⟩ ⟨_, _, _, r'⟩ k.representsIso l.representsIso k.one l.one

def ProductRelation (e : RoofPair W) (y z : J) (b : e.leftDiagram♣[y, z].Obj)
    (c : e.rightDiagram♣[y, z].Obj)
    (p : ArrowUnit e.lowerDiagram♣[y, z].dg) : Prop :=
  ∃ u v, e.related y b.1 c.1 u ∧ e.related z b.2 c.2 v ∧
    p = tensorMarked (e.lowerLeft♠[y].obj b.1) (e.lowerLeft♠[z].obj b.2) u v

lemma split_productRelation (k : Cuts f g) {b c p} (r : e.related x b c p) :
    e.ProductRelation y z ((e.leftDiagram.named.split k).obj b)
      ((e.rightDiagram.named.split k).obj c)
      ((e.lowerDiagram.named.split k).arrowUnit p) :=
  e.split k r

lemma VerticalIsoCompatible.productRelation (cy : e.VerticalIsoCompatible y)
    (cz : e.VerticalIsoCompatible z) {b c b' c' p p' u v}
    (r : e.ProductRelation y z b c p) (r' : e.ProductRelation y z b' c' p')
    (k : VerticalIso e.upperLeft♠[y, z] b b' u) (l : VerticalIso e.upperRight♠[y, z] c c' v) :
    e.lowerLeft♠[y, z].arrowUnit u * p' = p * e.lowerRight♠[y, z].arrowUnit v := by
  obtain ⟨_, _, ry, rz, rfl⟩ := r
  obtain ⟨_, _, ry', rz', rfl⟩ := r'
  obtain ⟨_, _, ky, kz, rfl⟩ :=
    k.factors (verticalComparison_dk e.upperLeft_we _).1 (verticalComparison_dk e.upperLeft_we _).1
  obtain ⟨_, _, ly, lz, rfl⟩ :=
    l.factors (verticalComparison_dk e.upperRight_we _).1
      (verticalComparison_dk e.upperRight_we _).1
  unfold tensorMarked
  rw [tensor_arrowUnit _ _ ky.representsIso kz.representsIso,
      tensor_arrowUnit _ _ ly.representsIso lz.representsIso,
    ← tensorCode_mul (e.lowerLeft♠[y].representsIso ky.representsIso) (e.related_representsIso ry') (e.lowerLeft♠[z].representsIso kz.representsIso) (e.related_representsIso rz'),
    ← tensorCode_mul (e.related_representsIso ry) (e.lowerRight♠[y].representsIso ly.representsIso) (e.related_representsIso rz) (e.lowerRight♠[z].representsIso lz.representsIso),
    cy.vertical ry ry' ky ly, cz.vertical rz rz' kz lz]

private lemma split_iff {A B : SplitDiagram J DG.DGCat} {i : A ⟶ B} (w : WeakEq i) (d : Cuts f g) :
    DKEquivalence (A.named.split d) ↔ DKEquivalence (B.named.split d) := by
  have wx := verticalComparison_dk w x
  have wy := (verticalComparison_dk w y).tensor (verticalComparison_dk w z)
  exact ⟨fun h => wx.of_comp_right (by rw [i.named.split]; exact h.comp wy),
    fun h => wy.of_comp_left (by rw [← i.named.split]; exact wx.comp h)⟩

private lemma verticalIsoCompatible_of {e : RoofPair W}
    (h : ∀ ⦃b c b' c' p p' u v⦄, e.related x b c p → e.related x b' c' p' →
      VerticalIso e.upperLeft♠[x] b b' u → VerticalIso e.upperRight♠[x] c c' v →
      e.lowerLeft♠[x].arrowUnit u * p' = p * e.lowerRight♠[x].arrowUnit v) :
    e.VerticalIsoCompatible x :=
  fun d d' _ _ k l k1 l1 => h d.rel d'.rel ⟨k, k1⟩ ⟨l, l1⟩

lemma VerticalIsoCompatible.cut (s : W.named.Strong) (d : Cuts f g) (cy : e.VerticalIsoCompatible y)
    (cz : e.VerticalIsoCompatible z) :
    e.VerticalIsoCompatible x := by
  have := s d
  have t := (split_iff e.lowerLeft_we d).mp ((split_iff e.upperLeft_we d).mpr (dk_of_iso _))
  refine verticalIsoCompatible_of ?_
  intro _ _ _ _ _ _ _ _ r r' k l
  apply t.1.arrowUnit_inj ((e.lowerLeft♠[x].representsIso k.representsIso).mul
      (e.related_representsIso r'))
    ((e.related_representsIso r).mul (e.lowerRight♠[x].representsIso l.representsIso))

  rw [map_mul, map_mul, ← comp_arrowUnit, ← comp_arrowUnit, e.lowerLeft.named.split,
      e.lowerRight.named.split, comp_arrowUnit, comp_arrowUnit]
  exact cy.productRelation cz (split_productRelation d r) (split_productRelation d r')
    (k.map _ _ (e.upperLeft.named.split d)) (l.map _ _ (e.upperRight.named.split d))

section
variable (h : IsEmpty (Slot x))
include h

private theorem obj_eq_of_empty (X : SplitDiagram J MarkedDG) {a b : (X.obj x).Obj} : a = b :=
  (obj_bij_of_iso (X.unit h).hom).injective (Subsingleton.elim (α := Unit) _ _)

private theorem VerticalIsoCompatible.comparison_unique (k : e.VerticalIsoCompatible x)
    {b c b' c' p q}
    (r : e.related x b c p) (r' : e.related x b' c' q) : q = p := by
  simpa only [map_one, mul_one, one_mul] using
    k.vertical r r' (over_one (obj_eq_of_empty h _)) (over_one (obj_eq_of_empty h _))

omit h in
private theorem tensorCode_double {p : ArrowUnit (𝟙_ MarkedDG).dg} (s : RepresentsIso () () p) :
    (λ_ (𝟙_ MarkedDG)).hom.arrowUnit (tensorCode () () p p) = p * p := by
  have o : RepresentsIso () () (1 : ArrowUnit (𝟙_ MarkedDG).dg) := representsIso_one.mpr rfl
  have t := tensorCode_mul o s s o
  rw [one_mul, mul_one] at t
  rw [t, map_mul, left_tensorUnitCode s, unitors_equal, right_tensorUnitCode s]

lemma VerticalIsoCompatible.unit_eq (k : e.VerticalIsoCompatible x) {b c p}
    (r : e.related x b c p) :
    (e.lowerDiagram.named.unit h).hom.arrowUnit p = 1 := by
  have d : Cuts (𝟙 x) (𝟙 x) := ⟨proj_id _, proj_id _, by ext i; exact isEmptyElim i⟩
  let u := (e.lowerDiagram.named.unit h).hom
  have a : e.lowerDiagram.named.split d ≫ (u ⊗ₘ u) ≫ (λ_ _).hom = u := by
    rw [tensorHom_def, assoc, leftUnitor_naturality, ← assoc, e.lowerDiagram.named.cons d rfl h,
      Iso.inv_hom_id_assoc]

  obtain ⟨_, _, s, t, w⟩ := split_productRelation d r
  have q := congrArg (fun f => f.arrowUnit p) a

  unfold tensorMarked at w
  rw [comp_arrowUnit, comp_arrowUnit, w, tensor_arrowUnit _ _ (e.related_representsIso s)
      (e.related_representsIso t),
      k.comparison_unique h r s, k.comparison_unique h r t] at q
  have q := (tensorCode_double (u.representsIso (e.related_representsIso r))).symm.trans q
  exact mul_left_cancel (q.trans (mul_one _).symm)

end

abbrev ObjectLabels (W : SplitDiagram J DG.DGCat) := (DiagramLabelling.labels J).obj W.named

structure LabelLift {X : SplitDiagram J DG.DGCat} (i : X ⟶ W) where
  labelling : DiagramLabelling X.named (ObjectLabels W)
  labelHom : labelling.Hom (DiagramLabelling.canonical W.named) i.named (𝟙 _)
  strictLabels : labelHom.StrictLabels

namespace LabelLift
variable {X : SplitDiagram J DG.DGCat} {i : X ⟶ W} (v : LabelLift i)

lemma lift (wi : WeakEq i)
    (m : DiagramLabelling.Marks X.named (ObjectLabels W)) (k : ∀ x u, i♠[x].obj (m x u) = u) :
    ∃ v : LabelLift i, v.labelling.mark = m :=
  let a :=
    (DiagramLabelling.canonical W.named).liftCart i.named (𝟙 _)
      (fun x => (verticalComparison_dk wi x).1) m 1
    (fun x u => representsIso_one.mpr (k x u))
  ⟨⟨_, a, fun _ _ => rfl⟩, rfl⟩

lemma map (h : Active f) (u : (ObjectLabels W).obj x) :
    VerticalIso i♠[y] ((X.named.map h).obj (v.labelling.mark x u))
      (v.labelling.mark y ((ObjectLabels W).map h u)) (v.labelling.map h u) :=
  ⟨v.labelling.representsIso_map h u, v.strictLabels.map h u⟩

lemma split (d : Cuts f g) (u : (ObjectLabels W).obj x) :
    VerticalIso i♠[y, z] ((X.named.split d).obj (v.labelling.mark x u))
      (v.labelling.mark y ((ObjectLabels W).split d u).1, v.labelling.mark z
          ((ObjectLabels W).split d u).2)
      (v.labelling.split d u) :=
  ⟨v.labelling.representsIso_split d u, v.strictLabels.split d u⟩

lemma unit (h : IsEmpty (Slot x)) (u : (ObjectLabels W).obj x) :
    v.labelling.unit h u = 1 :=
  v.strictLabels.unit h u

end LabelLift

structure LabelSquare (e : RoofPair W) where
  left : LabelLift e.upperLeft
  right : LabelLift e.upperRight
  lower : DiagramLabelling e.lowerDiagram.named (ObjectLabels W)
  lowerLeft : left.labelling.Hom lower e.lowerLeft.named (𝟙 _)
  lowerRight : right.labelling.Hom lower e.lowerRight.named (𝟙 _)
  lowerRight_strict : lowerRight.StrictLabels
  compatibility (x u) : e.related x (left.labelling.mark x u) (right.labelling.mark x u) (lowerLeft.arrowUnit x u)

private def comparisonMap (c : ∀ x, e.VerticalIsoCompatible x)
    {a : LabelLift e.upperLeft} {b : LabelLift e.upperRight} {δ : DiagramLabelling.Components
        (ObjectLabels W) e.lowerDiagram.named}
    (r : ∀ x u, e.related x (a.labelling.mark x u) (b.labelling.mark x u) (δ x u)) :
    a.labelling.Hom (b.labelling.push e.lowerRight.named) e.lowerLeft.named (𝟙 _) where
  arrowUnit := δ
  representsIso x u := e.related_representsIso (r x u)
  natural {x y} {_} h u :=
    (c y).vertical (e.active h (r x u)) (r _ _) (a.map h u) (b.map h u)
  split {x y z} {_ _} d u :=
    ((c y).productRelation (c z) (split_productRelation d (r x u)) ⟨_, _, r _ _, r _ _, rfl⟩
      (a.split d u) (b.split d u)).symm
  unit {x} h u := by
    rw [(c x).unit_eq h (r x u), one_mul]
    exact (b.unit h u).trans (a.unit h u).symm

lemma labelSquare (c : ∀ x, e.VerticalIsoCompatible x) : Nonempty (LabelSquare e) := by
  choose m n δ k r using (fun x => @e.cover x)
  obtain ⟨a, hm⟩ := LabelLift.lift e.upperLeft_we m k
  obtain ⟨b, hn⟩ := LabelLift.lift e.upperRight_we n
    (fun x u => (e.match_up (r x u)).symm.trans (k x u))
  subst m; subst n
  exact ⟨⟨a, b, _, comparisonMap c r, DiagramLabelling.toPush _ _,
        DiagramLabelling.strictLabels_toPush, r⟩⟩

structure LabelComparison {P X : SplitDiagram J MarkedDG}
    (s : DiagramLabelling X ((DiagramLabelling.labels J).obj P)) where
  essentiallySurjective : s.EssentiallySurjective
  inducedIso : P ≅ s.induced
  «over» (x : J) (u : (P.obj x).Obj) : (inducedIso.hom.app x).obj u = u

/-- Reduction test for enhanced monodromy. -/
def DetectsIdentity (P : SplitDiagram J MarkedDG) (D : J → Prop) : Prop :=
  ∀ g : P ⟶ P, (∀ x u, (g.app x).obj u = u) →
    (∀ x, D x → ∀ ⦃u v : (P.obj x).Obj⦄ ⦃k⦄, ArrowMonoid.Represents u v k → (g.app x).monoidMap k =
        k) →
      g = 𝟙 _

namespace LabelComparison

variable {P X Y : SplitDiagram J MarkedDG}
  {s : DiagramLabelling X ((DiagramLabelling.labels J).obj P)}
  {t : DiagramLabelling Y ((DiagramLabelling.labels J).obj P)}
  {i : X ⟶ Y}

def align (a : LabelComparison s) : LabelledComparison X P :=
  ⟨s, a.essentiallySurjective, a.inducedIso, a.over⟩

def canonical (P : SplitDiagram J MarkedDG) : LabelComparison (DiagramLabelling.canonical P) where
  essentiallySurjective := DiagramLabelling.essentiallySurjective_canonical _
  inducedIso := by
    have := (DiagramLabelling.strictLabels_canonical P).embed_iso (fun _ => Function.bijective_id)
    exact (asIso (DiagramLabelling.strictLabels_canonical P).embed).symm
  «over» x u := by
    have := (DiagramLabelling.strictLabels_canonical P).embed_iso (fun _ => Function.bijective_id)
    exact congrArg (fun g => (g.app x).obj u)
      (IsIso.inv_hom_id (DiagramLabelling.strictLabels_canonical P).embed)

def eval (a : LabelComparison s) (x : J) : P.obj x ⟶ X.obj x :=
  a.inducedIso.hom.app x ≫ s.inc x

lemma eval_obj (a : LabelComparison s) (x : J) (u : (P.obj x).Obj) :
    (a.eval x).obj u = s.mark x u :=
  congrArg (s.inc x).obj (a.over x u)

lemma eval_read (a : LabelComparison s) {u v : (P.obj x).Obj} {k}
    (h : ArrowMonoid.Represents u v k) :
    ArrowMonoid.Represents (s.mark x u) (s.mark x v) ((a.eval x).monoidMap k) := by
  simpa only [eval_obj] using (a.eval x).read h

def Along (a : LabelComparison s) (b : LabelComparison t) (f : s.Hom t i (𝟙 _)) : Prop :=
  a.inducedIso.hom ≫ f.induced = b.inducedIso.hom

variable {a : LabelComparison s} {b : LabelComparison t} {f : s.Hom t i (𝟙 _)}

lemma Along.via (h : Along a b f) (x : J) :
    MarkedDG.Comparison (a.eval x ≫ i.app x) (b.eval x) (f.arrowUnit x) := by
  unfold eval
  rw [assoc, ← h, SplitDiagram.comp_app, assoc]
  exact ((f.comparison x).pre _).congr (fun u => congrArg _ (a.over x u))

lemma Along.eq (h : Along a b f) (k : f.StrictLabels) (x : J) :
    a.eval x ≫ i.app x = b.eval x :=
  comparison_one.mp ((h.via x).congr (k x))

lemma exists_along_target (a : LabelComparison s) (f : s.Hom t i (𝟙 _))
    (d : ∀ x, DKEquivalence (i.app x)) :
    ∃ b, Along a b f := by
  have := f.induced_iso (fun x => (d x).1) (DiagramLabelling.bij_id _)
  exact ⟨⟨f.essentiallySurjective d a.essentiallySurjective, a.inducedIso ≪≫ asIso f.induced,
        a.over⟩, rfl⟩

lemma exists_along_source (b : LabelComparison t) (f : s.Hom t i (𝟙 _))
    (d : ∀ x, DKEquivalence (i.app x)) :
    ∃ a, Along a b f := by
  have := f.induced_iso (fun x => (d x).1) (DiagramLabelling.bij_id _)
  let g := b.inducedIso ≪≫ (asIso f.induced).symm
  have h : g.hom ≫ f.induced = b.inducedIso.hom := by simp [g]
  exact ⟨⟨(f.essentiallySurjective_iff d (fun x => (DiagramLabelling.bij_id _ x).surjective)).mpr
        b.essentiallySurjective, g,
    fun x u => (congrArg (fun j => (j.app x).obj u) h).trans (b.over x u)⟩, h⟩

lemma qff_eval (a : LabelComparison s) (x : J) : QuasiFullyFaithful (a.eval x) := by
  have := LabelledComparison.iso_app (f := a.inducedIso.hom) x
  exact (qff_of_iso _).comp (s.qff_inc _)

lemma compare {D : J → Prop} (h : DetectsIdentity P D) (a b : LabelComparison s)
    (test : ∀ x, D x → ∀ ⦃u v : (P.obj x).Obj⦄ ⦃k⦄, ArrowMonoid.Represents u v k →
      (a.eval x).monoidMap k = (b.eval x).monoidMap k) :
    a.inducedIso.hom = b.inducedIso.hom := by
  let g := a.inducedIso.hom ≫ b.inducedIso.inv
  have k : g ≫ b.inducedIso.hom = a.inducedIso.hom := by simp [g]
  have o (x : J) (u : (P.obj x).Obj) : (g.app x).obj u = u :=
    (b.over x _).symm.trans ((congrArg (fun i => (i.app x).obj u) k).trans (a.over x u))
  suffices g = 𝟙 _ by rw [← k,this,id_comp]
  refine h g o fun x dx u v l r => ?_
  have e := (g.app x).read r
  rw [o, o] at e
  apply (b.qff_eval x).monoidMap_inj e r
  rw [← comp_monoidMap, ← test x dx r]
  erw [eval, eval, ← assoc, ← k]
  rfl

end LabelComparison

/-- Square of alignments compatible with a `RelatedPair` for each label. -/
structure ComparisonSquare (e : RoofPair W) where
  left : LabelledComparison e.leftDiagram.named W.named
  right : LabelledComparison e.rightDiagram.named W.named
  upper : LabelledComparison W.named W.named
  lower : LabelledComparison e.lowerDiagram.named W.named
  upperLeft : left.Hom upper e.upperLeft.named
  upperRight : right.Hom upper e.upperRight.named
  lowerLeft : left.Hom lower e.lowerLeft.named
  lowerRight : right.Hom lower e.lowerRight.named
  upper_mark (x u) : upper.labelling.mark x u = u
  upperLeft_strict : upperLeft.labelling.StrictLabels
  upperRight_strict : upperRight.labelling.StrictLabels
  lowerRight_strict : lowerRight.labelling.StrictLabels
  compatibility (x u) : e.related x (left.labelling.mark x u) (right.labelling.mark x u) (lowerLeft.labelling.arrowUnit x u)

namespace LabelSquare
open LabelComparison

lemma agree (m : LabelSquare e)
    {a : LabelComparison m.left.labelling} {b : LabelComparison m.right.labelling}
      {r t : LabelComparison m.lower}
    (ha : a.Along (canonical _) m.left.labelHom) (hb : b.Along (canonical _) m.right.labelHom)
    (hr : a.Along r m.lowerLeft) (ht : b.Along t m.lowerRight)
    (c : e.HomCompatible x) {u v : (W.named.obj x).Obj} {k} (p : ArrowMonoid.Represents u v k) :
    (r.eval x).monoidMap k = (t.eval x).monoidMap k := by
  apply (m.lowerLeft.arrowUnit x u).isUnit.mul_right_inj.mp
  rw [(hr.via x).natural p, ← ht.eq m.lowerRight_strict x, comp_monoidMap, comp_monoidMap]
  refine c (m.compatibility x u) (m.compatibility x v) (a.eval_read p) (b.eval_read p) ?_
  change e.upperLeft♠[x].monoidMap _ = e.upperRight♠[x].monoidMap _
  rw [← comp_monoidMap, ← comp_monoidMap, ha.eq m.left.strictLabels, hb.eq m.right.strictLabels]

theorem comparisonSquare {D : J → Prop} (h : DetectsIdentity W.named D)
    (c : ∀ x, D x → e.HomCompatible x)
    (m : LabelSquare e) : Nonempty (ComparisonSquare e) := by
  obtain ⟨a, ha⟩ :=
    (canonical W.named).exists_along_source m.left.labelHom (verticalComparison_dk e.upperLeft_we)
  obtain ⟨b, hb⟩ :=
    (canonical W.named).exists_along_source m.right.labelHom (verticalComparison_dk e.upperRight_we)
  obtain ⟨r, hr⟩ := a.exists_along_target m.lowerLeft (verticalComparison_dk e.lowerLeft_we)
  obtain ⟨t, ht⟩ := b.exists_along_target m.lowerRight (verticalComparison_dk e.lowerRight_we)
  have k := compare h r t (fun x dx _ _ _ p => m.agree ha hb hr ht (c x dx) p)
  exact ⟨⟨a.align, b.align, (canonical _).align, t.align, ⟨m.left.labelHom, ha⟩,
        ⟨m.right.labelHom, hb⟩,
    ⟨m.lowerLeft, hr.trans k⟩, ⟨m.lowerRight, ht⟩,
    fun _ _ => rfl, m.left.strictLabels, m.right.strictLabels, m.lowerRight_strict, m.compatibility⟩⟩

end LabelSquare

namespace ComparisonSquare

variable {K : Type} [SmallCategory K] [HasProjections K] {U : K ⥤ J}

section
variable {X Y P : SplitDiagram J MarkedDG}

def restrict (a : LabelledComparison X P) (p : PreservesCuts U) :
    LabelledComparison (p.pullObj X) (p.pullObj P) where
  labelling := a.labelling.restrict p
  essentiallySurjective := a.essentiallySurjective.restrict p
  isoToInduced := (p.pull _).mapIso a.isoToInduced
  fixesLabels x := a.fixesLabels (U.obj x)

def restrictHom {a : LabelledComparison X P} {b : LabelledComparison Y P} {i : X ⟶ Y}
    (h : a.Hom b i) (p : PreservesCuts U) :
    (restrict a p).Hom (restrict b p) ((p.pull _).map i) where
  labelling := h.labelling.restrict p
  square := congrArg (p.pull _).map h.square

end

def pull (m : ComparisonSquare e) (p : PreservesCuts U) : ComparisonSquare (e.pull p) where
  left := restrict m.left p
  right := restrict m.right p
  upper := restrict m.upper p
  lower := restrict m.lower p
  upperLeft := restrictHom m.upperLeft p
  upperRight := restrictHom m.upperRight p
  lowerLeft := restrictHom m.lowerLeft p
  lowerRight := restrictHom m.lowerRight p
  upper_mark x := m.upper_mark (U.obj x)
  upperLeft_strict := m.upperLeft_strict.restrict p
  upperRight_strict := m.upperRight_strict.restrict p
  lowerRight_strict := m.lowerRight_strict.restrict p
  compatibility x := m.compatibility (U.obj x)

universe w

open StrictLifts

variable {P : SplitDiagram J MarkedDG} {ι : Type w} {X : ι → J}

def markLift (u : ∀ i, (P.obj (X i)).Obj) : StrictLifts P ⥤ DiagramMarks X where
  obj a := ⟨a.base, fun i => (alignment a).labelling.mark (X i) (u i)⟩
  map g := ⟨g.base, StrictLifts.dk g, fun i => (under g).labelling.arrowUnit (X i) (u i),
    fun i => (under g).labelling.representsIso (X i) (u i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def relatedPair (m : ComparisonSquare e) (x : J) (u : (W.obj x).Obj) : e.RelatedPair x :=
  ⟨_, _, _, m.compatibility x u⟩

lemma relatedPair_commonObj (m : ComparisonSquare e) (x : J) (u : (W.obj x).Obj) :
    (m.relatedPair x u).commonObj = u :=
  (m.upperLeft_strict.mark x u).trans (m.upper_mark x u)

theorem equalAt_relatedPair (m : ComparisonSquare e) (h : DiagramConnected (StrictLifts W.named))
    (u : ∀ i, (W.named.obj (X i)).Obj) :
    e.EqualAt (fun i => m.relatedPair (X i) (u i)) := by
  let a : StrictLifts W.named := ⟨_, m.left⟩
  let b : StrictLifts W.named := ⟨_, m.right⟩
  let c : StrictLifts W.named := ⟨_, m.upper⟩
  let t : StrictLifts W.named := ⟨_, m.lower⟩
  let ac : a ⟶ c := ⟨_, m.upperLeft⟩
  let bc : b ⟶ c := ⟨_, m.upperRight⟩
  let at' : a ⟶ t := ⟨_, m.lowerLeft⟩
  let bt : b ⟶ t := ⟨_, m.lowerRight⟩
  let F := markLift u
  apply (e.equalAt_iff _).mpr
  refine h.ratio (F ⋙ localizationFunctor _) (fun _ _ g => (MarkedFamily.weakEq (F.map g)).isIso)
    ac bc at' bt
    (MarkedFamily.roof_triangle (F.map ac) (F.map bc) _ (fun i => ?_))
    (MarkedFamily.roof_triangle (F.map at') (F.map bt) _ (fun i => ?_))
  · change 1 = m.upperLeft.labelling.arrowUnit _ _ * (m.upperRight.labelling.arrowUnit _ _)⁻¹
    rw [m.upperLeft_strict, m.upperRight_strict, inv_one, mul_one]
  · change m.lowerLeft.labelling.arrowUnit _ _ = m.lowerLeft.labelling.arrowUnit _ _ *
      (m.lowerRight.labelling.arrowUnit _ _)⁻¹
    rw [m.lowerRight_strict, inv_one, mul_one]

theorem equalEverywhere (m : ComparisonSquare e) (c : ∀ x, e.VerticalIsoCompatible x)
    (h : DiagramConnected (StrictLifts W.named)) : e.EqualEverywhere := by
  intro ι X d
  exact (m.equalAt_relatedPair h (fun i => (d i).commonObj)).compatibleIso
    (fun i => (c _).compatibleIso (m.relatedPair_commonObj _ _))

end ComparisonSquare

theorem equalEverywhere_pull {D : J → Prop} {K : Type} [SmallCategory K] [HasProjections K]
    {U : K ⥤ J} (p : PreservesCuts U) (s : DetectsIdentity W.named D) (c : ∀ x, D x →
        e.HomCompatible x)
    (a : ∀ x, e.VerticalIsoCompatible x) (h : DiagramConnected (StrictLifts (p.pullObj W.named))) :
    (e.pull p).EqualEverywhere := by
  obtain ⟨m⟩ := labelSquare a
  obtain ⟨v⟩ := m.comparisonSquare s c
  exact (v.pull p).equalEverywhere (fun x => a (U.obj x)) h

end CategoryTheory.DG.RoofComparison.RoofPair

end

end OAI
