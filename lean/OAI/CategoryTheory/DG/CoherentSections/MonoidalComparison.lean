import OAI.CategoryTheory.DG.CoherentSections.SectionSystem

/-!
A monoidal comparison between lax braided functors induces maps of values along arrows into the
comparison functor.
-/

/-! ## Signalling along a monoidal comparison -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' v₁ v₂ v₃ u u' u'' u₁ u₂ u₃

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections
open MonoidalCategory BarGluing

variable
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {Φ : C ⥤ DG.DGCat} [Φ.LaxBraided]
  {Ψ : D ⥤ DG.DGCat} [Ψ.LaxBraided]
  {H : D ⥤ C} [H.LaxBraided]
  {r : Bool}

variable {X Y Z : C} {U V W : D}

open LaxMonoidal

def laxTensor (a : X ⟶ H.obj U) (b : Y ⟶ H.obj V) :
    X ⊗ Y ⟶ H.obj (U ⊗ V) :=
  (a ⊗ₘ b) ≫ μ H U V

def RespectsMap (a : X ⟶ H.obj U) (b : Y ⟶ H.obj V) (f : X ⟶ Y) (g : U ⟶ V) :=
  f ≫ b = a ≫ H.map g

namespace RespectsMap

omit [H.LaxBraided] [SymmetricCategory C] [SymmetricCategory D]
     [MonoidalCategory C] [MonoidalCategory D] in
lemma refl (a : X ⟶ H.obj U) : RespectsMap a a (𝟙 _) (𝟙 _) := by
  rw [RespectsMap, H.map_id, comp_id, id_comp]

lemma tensor {a : X ⟶ H.obj U} {b : Y ⟶ H.obj V} {f : X ⟶ Y} {g : U ⟶ V}
    {X' Y' : C} {U' V' : D}
    {a' : X' ⟶ H.obj U'} {b' : Y' ⟶ H.obj V'} {f' : X' ⟶ Y'} {g' : U' ⟶ V'}
    (p : RespectsMap a b f g) (q : RespectsMap a' b' f' g') :
    RespectsMap (laxTensor a a') (laxTensor b b') (f ⊗ₘ f') (g ⊗ₘ g') := by
  unfold RespectsMap at *
  unfold laxTensor
  rw [tensorHom_comp_tensorHom_assoc, p, q, ← tensorHom_comp_tensorHom_assoc,
    μ_natural, assoc]

lemma right {a : X ⟶ H.obj U} {b : Y ⟶ H.obj V} {f : X ⟶ Y} {g : U ⟶ V}
    (p : RespectsMap a b f g) (c : Z ⟶ H.obj W) :
    RespectsMap (laxTensor a c) (laxTensor b c) (f ▷ Z) (g ▷ W) := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact p.tensor (refl _)

lemma left {a : X ⟶ H.obj U} {b : Y ⟶ H.obj V} {f : X ⟶ Y} {g : U ⟶ V}
    (p : RespectsMap a b f g) (c : Z ⟶ H.obj W) :
    RespectsMap (laxTensor c a) (laxTensor c b) (Z ◁ f) (W ◁ g) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact (refl _).tensor p

lemma flip (a : X ⟶ H.obj U) (b : Y ⟶ H.obj V) :
    RespectsMap (laxTensor a b) (laxTensor b a) (β_ _ _).hom (β_ _ _).hom := by
  unfold RespectsMap laxTensor
  rw [← BraidedCategory.braiding_naturality_assoc,
    assoc (a ⊗ₘ b) (μ H _ _), LaxBraided.braided]

lemma associator (a : X ⟶ H.obj U) (b : Y ⟶ H.obj V) (c : Z ⟶ H.obj W) :
    RespectsMap (laxTensor (laxTensor a b) c) (laxTensor a (laxTensor b c))
      (α_ _ _ _).hom (α_ _ _ _).hom := by
  unfold RespectsMap laxTensor
  have e₁ : a ⊗ₘ ((b ⊗ₘ c) ≫ μ H V W) =
      (a ⊗ₘ (b ⊗ₘ c)) ≫ (H.obj U ◁ μ H V W) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, comp_id]
  have e₂ : ((a ⊗ₘ b) ≫ μ H U V) ⊗ₘ c =
      ((a ⊗ₘ b) ⊗ₘ c) ≫ (μ H U V ▷ H.obj W) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, comp_id]
  rw [e₁, e₂, assoc, ← associator_naturality_assoc]
  simp only [assoc, LaxMonoidal.associativity]

end RespectsMap

variable (r H Φ Ψ) in
structure MonoidalComparison where
  cmp : H ⋙ Φ ⟶ Ψ ⋙ variance r
  isMonoidal : cmp.IsMonoidal

namespace MonoidalComparison

variable (B : MonoidalComparison Φ Ψ H r)

def map (a : X ⟶ H.obj U) :
    Φ.obj X ⟶ (variance r).obj (Ψ.obj U) :=
  Φ.map a ≫ B.cmp.app U

abbrev val (a : X ⟶ H.obj U) (x : (Φ.obj X).Obj) : (Ψ.obj U).Obj :=
  orientObj r ((B.map a).obj x)

abbrev mapArrow (a : X ⟶ H.obj U) (x : BundledGrassmannHom (Φ.obj X)) :
    BundledGrassmannHom (Ψ.obj U) :=
  orientArrow r (x.map (B.map a))

abbrev mapIso (a : X ⟶ H.obj U) (x : BundledGrassmannHom (Φ.obj X)) :
    BundledGrassmannHom (Ψ.obj U) :=
  orientIso r (x.map (B.map a))

lemma map_pair (a : X ⟶ H.obj U) (b : Y ⟶ H.obj V) :
    μ Φ X Y ≫ B.map (laxTensor a b) =
      (B.map a ⊗ₘ B.map b) ≫ μ (variance r) _ _ ≫ (variance r).map (μ Ψ U V) := by
  have := B.isMonoidal
  unfold map laxTensor
  rw [Φ.map_comp, assoc, ← μ_natural_assoc,
      ← assoc (μ Φ _ _), ← comp_μ, NatTrans.IsMonoidal.tensor,
      comp_μ, tensorHom_comp_tensorHom_assoc]

lemma tensorArrow_map (a : X ⟶ H.obj U) (b : Y ⟶ H.obj V)
    (x : BundledGrassmannHom (Φ.obj X)) (y : BundledGrassmannHom (Φ.obj Y)) :
    (tensorArrow Φ x y).map (B.map (laxTensor a b)) =
      (tensorArrow (variance r) (x.map (B.map a)) (y.map (B.map b))).map
        ((variance r).map (μ Ψ U V)) := by
  rw [tensorArrow, ← BundledGrassmannHom.map_comp, B.map_pair, BundledGrassmannHom.map_comp, BundledGrassmannHom.map_pair, BundledGrassmannHom.map_comp]; rfl

lemma mapArrow_tensorArrow (a : X ⟶ H.obj U) (b : Y ⟶ H.obj V)
    (x : BundledGrassmannHom (Φ.obj X)) (y : BundledGrassmannHom (Φ.obj Y)) :
    B.mapArrow (laxTensor a b) (tensorArrow Φ x y) = tensorArrow Ψ (B.mapArrow a x)
      (B.mapArrow b y) := by
  rw [mapArrow, tensorArrow_map, orientArrow_map, orientArrow_tensorArrow]; rfl

lemma orientIso_tensorArrow' (a : X ⟶ H.obj U) (b : Y ⟶ H.obj V)
    {x : BundledGrassmannHom (Φ.obj X)} {y : BundledGrassmannHom (Φ.obj Y)}
    (hx : Invertible x) (hy : Invertible y) :
    B.mapIso (laxTensor a b) (tensorArrow Φ x y) = tensorArrow Ψ (B.mapIso a x) (B.mapIso b y) := by
  rw [mapIso, tensorArrow_map,
    orientIso_map _ (invertible_tensorArrow (hx.pushforward _) (hy.pushforward _)),
    orientIso_tensorArrow _ (hx.pushforward _) (hy.pushforward _)]
  rfl

lemma orientIso_one' (a : X ⟶ H.obj U) (x : (Φ.obj X).Obj) :
    B.mapIso a (.one x) = .one (B.val a x) := by
  rw [mapIso, BundledGrassmannHom.map_one, orientIso_one]

lemma orientIso_compose' (a : X ⟶ H.obj U)
    {x y : BundledGrassmannHom (Φ.obj X)}
    (hx : Invertible x) (hy : Invertible y) (e : x.dst = y.src) :
    B.mapIso a (x.compTotal y) = (B.mapIso a x).compTotal (B.mapIso a y) := by
  rw [mapIso, BundledGrassmannHom.map_compTotal _ e]
  exact orientIso_compose _ (hx.pushforward _) (hy.pushforward _) (congrArg (B.map a).obj e)

lemma val_tensorObj (a : X ⟶ H.obj U) (b : Y ⟶ H.obj V)
    (x : (Φ.obj X).Obj) (y : (Φ.obj Y).Obj) :
    B.val (laxTensor a b) (tensorObj Φ x y) = tensorObj Ψ (B.val a x) (B.val b y) := by
  have h :=
    B.orientIso_tensorArrow' a b (inversePair_one x).invertible (inversePair_one y).invertible
  rw [tensorArrow_one, B.orientIso_one', B.orientIso_one', B.orientIso_one', tensorArrow_one] at h
  exact congrArg BundledGrassmannHom.src h

lemma map_unit :
    ε Φ ≫ B.map (ε H) = ε (variance r) ≫ (variance r).map (ε Ψ) := by
  have := B.isMonoidal
  rw [map, ← assoc, ← comp_ε, NatTrans.IsMonoidal.unit, comp_ε]

lemma val_unit : B.val (ε H) (unitObj Φ) = unitObj Ψ := by
  rw [val, unitObj]
  change orientObj r ((ε Φ ≫ B.map (ε H)).obj ()) = _
  rw [B.map_unit]
  exact orientObj_map r (ε Ψ) _

variable {a : X ⟶ H.obj U} {b : Y ⟶ H.obj V} {f : X ⟶ Y} {g : U ⟶ V}

lemma map_natural (e : RespectsMap a b f g) :
    Φ.map f ≫ B.map b = B.map a ≫ (variance r).map (Ψ.map g) := by
  rw [map, map, ← assoc, ← Φ.map_comp, e, Φ.map_comp, assoc, assoc]
  congr 1
  exact B.cmp.naturality g

lemma val_natural (e : RespectsMap a b f g) (x : (Φ.obj X).Obj) :
    B.val b ((Φ.map f).obj x) = (Ψ.map g).obj (B.val a x) := by
  rw [val, val, ← orientObj_map]
  exact congrArg (fun k => orientObj r (k.obj x)) (B.map_natural e)

lemma mapArrow_natural (e : RespectsMap a b f g) (x : BundledGrassmannHom (Φ.obj X)) :
    B.mapArrow b (x.map (Φ.map f)) = (B.mapArrow a x).map (Ψ.map g) := by
  rw [mapArrow, ← BundledGrassmannHom.map_comp, B.map_natural e, BundledGrassmannHom.map_comp,
      orientArrow_map]

lemma orientIso_natural (e : RespectsMap a b f g) {x : BundledGrassmannHom (Φ.obj X)}
    (hx : Invertible x) :
    B.mapIso b (x.map (Φ.map f)) = (B.mapIso a x).map (Ψ.map g) := by
  rw [mapIso, ← BundledGrassmannHom.map_comp, B.map_natural e, BundledGrassmannHom.map_comp,
      orientIso_map _ (hx.pushforward _)]

lemma orientIso_splitLeft {XY : C} {UV : D}
    {a : X ⟶ H.obj U} {b : Y ⟶ H.obj V} {ab : XY ⟶ H.obj UV}
    (c : Z ⟶ H.obj W) {k : XY ⟶ X ⊗ Y} {k' : UV ⟶ U ⊗ V}
    (e : RespectsMap ab (laxTensor a b) k k')
    {u : BundledGrassmannHom (Φ.obj (XY ⊗ Z))} {v : BundledGrassmannHom (Φ.obj (X ⊗ Y))}
    (bu : Invertible u) (bv : Invertible v)
    {x : (Φ.obj XY).Obj} {y : (Φ.obj Z).Obj}
    (du : u.dst = tensorObj Φ x y) (sv : v.src = (Φ.map k).obj x) :
    B.mapIso (laxTensor a (laxTensor b c)) (splitLeft Φ k u v y) =
      splitLeft Ψ k' (B.mapIso (laxTensor ab c) u) (B.mapIso (laxTensor a b) v) (B.val c y) := by
  have bb := invertible_tensorArrow bv (inversePair_one y).invertible
  have meets : (u.map (Φ.map (k ▷ Z))).dst = (tensorArrow Φ v (.one y)).src := by
    rw [BundledGrassmannHom.map_dst, du, tensorObj_right, tensorArrow_src, sv]; rfl
  unfold splitLeft
  rw [B.orientIso_natural (RespectsMap.associator a b c) ((bu.pushforward _).compose bb meets),
      B.orientIso_compose' _ (bu.pushforward _) bb meets,
      B.orientIso_natural (e.right c) bu,
      B.orientIso_tensorArrow' _ _ bv (inversePair_one y).invertible, B.orientIso_one']

lemma orientIso_splitRight {YZ : C} {VW : D}
    {b : Y ⟶ H.obj V} {c : Z ⟶ H.obj W} {bc : YZ ⟶ H.obj VW}
    (a : X ⟶ H.obj U) {k : YZ ⟶ Y ⊗ Z} {k' : VW ⟶ V ⊗ W}
    (e : RespectsMap bc (laxTensor b c) k k')
    {u : BundledGrassmannHom (Φ.obj (X ⊗ YZ))} {v : BundledGrassmannHom (Φ.obj (Y ⊗ Z))}
    (bu : Invertible u) (bv : Invertible v)
    {x : (Φ.obj X).Obj} {y : (Φ.obj YZ).Obj}
    (du : u.dst = tensorObj Φ x y) (sv : v.src = (Φ.map k).obj y) :
    B.mapIso (laxTensor a (laxTensor b c)) (splitRight Φ k u x v) =
      splitRight Ψ k' (B.mapIso (laxTensor a bc) u) (B.val a x) (B.mapIso (laxTensor b c) v) := by
  have bb := invertible_tensorArrow (inversePair_one x).invertible bv
  have meets : (u.map (Φ.map (X ◁ k))).dst = (tensorArrow Φ (.one x) v).src := by
    rw [BundledGrassmannHom.map_dst, du, tensorObj_left, tensorArrow_src, sv]; rfl
  unfold splitRight
  rw [B.orientIso_compose' _ (bu.pushforward _) bb meets,
      B.orientIso_natural (e.left a) bu,
      B.orientIso_tensorArrow' _ _ (inversePair_one x).invertible bv, B.orientIso_one']

end MonoidalComparison

end CoherentSections

end

end OAI.CategoryTheory.DG
