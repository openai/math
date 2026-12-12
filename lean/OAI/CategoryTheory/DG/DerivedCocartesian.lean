import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.CocartesianModules
import OAI.CategoryTheory.DG.RepresentationLifts

/-!
Derived cocartesian maps compose and tensor. They propagate fiberwise quasi-isomorphisms through a
recursive lift.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits _root_.CategoryTheory.Preadditive
open scoped ZeroObject

universe v v' u u'

open MonoidalCategory DGModule RepLift TotalRepOver

namespace TotalRep
variable {X Y Z X' Y' : TotalRep}

def DerivedCocartesian (f : X ⟶ Y) : Prop := UniversalArrow (derivedRestrict f.base) (ho f.hom)

namespace DerivedCocartesian

variable {f : X ⟶ Y}

theorem of_cocartesian (hf : Cocartesian forgetRep f) (hx : ProjectivelyCofibrant X.rep) :
    DerivedCocartesian f :=
  hx.universalArrow_of _ _ ((cocartesian_iff f).mp hf)

theorem right (hf : DerivedCocartesian f) (g : Y ⟶ Z) :
    DerivedCocartesian (f ≫ g) ↔ DerivedCocartesian g := by
  change UniversalArrow (derivedRestrict (f.base ≫ g.base)) (ho (f.hom ≫ (pull f.base).map g.hom)) ↔
    _
  rw [ho_comp, ← derivedRestrict_ho]
  exact universalArrow_trans _ _ hf _

theorem comp (hf : DerivedCocartesian f) {g : Y ⟶ Z} (hg : DerivedCocartesian g) :
    DerivedCocartesian (f ≫ g) :=
  (hf.right g).mpr hg

theorem morita (h : WeakEq f.base) :
    DerivedCocartesian f ↔ TotalRepOver.FiberQuasi f := by
  have := DGCat.MoritaEquivalence.equivalence h
  rw [DerivedCocartesian, universalArrow_equivalence]
  exact ⟨CofCategory.sat _, WeakEq.isIso⟩

theorem id (X : TotalRep) : DerivedCocartesian (𝟙 X) :=
  (morita (WeakEq.id _)).mpr (FiberQuasi.ofIso (𝟙 X))

variable {A B : DG.DGCat}

theorem vertical_iff {M N : DGModule A} (g : M ⟶ N) :
    DerivedCocartesian (X := ⟨A, M⟩) (Y := ⟨A, N⟩) ⟨𝟙 A, g⟩ ↔ WeakEq g :=
  morita (WeakEq.id _)

private theorem verticalIff_tensor {M N : DGModule A} {P Q : DGModule B}
    {g : M ⟶ N} {k : P ⟶ Q} (wg : WeakEq g) (wk : WeakEq k) :
    DerivedCocartesian (X := (⟨A, M⟩ : TotalRep) ⊗ ⟨B, P⟩)
      (Y := (⟨A, N⟩ : TotalRep) ⊗ ⟨B, Q⟩)
      (⟨𝟙 A, g⟩ ⊗ₘ ⟨𝟙 B, k⟩) := by
  apply (morita ?_).mpr
  · exact FiberQuasi.tensor wg wk
  · change WeakEq (𝟙 A ⊗ₘ 𝟙 B)
    simp

private def pushforward (X : TotalRep) (F : X.base ⟶ A) : TotalRep :=
  ⟨A, (push F).obj X.rep⟩

private def η (X : TotalRep) (F : X.base ⟶ A) : X ⟶ pushforward X F :=
  ⟨F, (pushPullAdj F).unit.app X.rep⟩

private theorem factor (hf : DerivedCocartesian f) (hx : ProjectivelyCofibrant X.rep) :
    ∃ t : (pushforward X f.base).rep ⟶ Y.rep,
      WeakEq t ∧ η X f.base ≫ (⟨𝟙 _, t⟩ : pushforward X f.base ⟶ Y) = f :=
  ⟨_, (hx.universalArrow_iff _ f.hom).mp hf, TotalRepOver.Hom.ext rfl (heq_of_eq
    (((pushPullAdj f.base).homEquiv _ _).apply_symm_apply f.hom))⟩

theorem tensor_iff (f : X ⟶ Y) (g : X' ⟶ Y') :
    DerivedCocartesian (f ⊗ₘ g) ↔ UniversalArrow (derivedRestrict (f.base ⊗ₘ g.base))
      (y := Y.rep.externalTensor Y'.rep)
      (ho (externalMapOver f.hom g.hom)) := .rfl

private theorem tensor_η (F : X.base ⟶ A) (G : X'.base ⟶ B)
    (hx : ProjectivelyCofibrant X.rep) (hx' : ProjectivelyCofibrant X'.rep) :
    DerivedCocartesian (η X F ⊗ₘ η X' G) :=
  (tensor_iff _ _).mpr ((ProjectivelyCofibrant.universalArrow_iff (F ⊗ₘ G)
        (hx.externalTensor hx') _).mpr
    (WeakEq.iso (PushTensor.comparison F G X.rep X'.rep)))

private theorem tensor_hp (hf : DerivedCocartesian f) {g : X' ⟶ Y'} (hg : DerivedCocartesian g)
    (hx : ProjectivelyCofibrant X.rep) (hx' : ProjectivelyCofibrant X'.rep) :
    DerivedCocartesian (f ⊗ₘ g) := by
  obtain ⟨t, wt, et⟩ := factor hf hx
  obtain ⟨s, ws, es⟩ := factor hg hx'
  rw [← et, ← es, ← tensorHom_comp_tensorHom]
  exact (tensor_η _ _ hx hx').comp (verticalIff_tensor wt ws)

theorem tensor (hf : DerivedCocartesian f) {g : X' ⟶ Y'} (hg : DerivedCocartesian g) :
    DerivedCocartesian (f ⊗ₘ g) := by
  have a := weakEq_augment X.rep
  have b := weakEq_augment X'.rep
  rw [← (verticalIff_tensor a b).right, tensorHom_comp_tensorHom]
  exact tensor_hp (((vertical_iff _).mpr a).comp hf) (((vertical_iff _).mpr b).comp hg)
    (projCof_resolve _) (projCof_resolve _)

end DerivedCocartesian
end TotalRep

end

end OAI.CategoryTheory.DG

/-! ## Weak equivalences in `Recursion` recursion -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open RepLift TotalRepOver DGModule

namespace TotalRep.DerivedCocartesian

lemma ofIso {X Y : TotalRep} (f : X ⟶ Y) [IsIso f] : DerivedCocartesian f :=
  (morita (WeakEq.iso (forgetRep.map f))).mpr (FiberQuasi.ofIso f)

/-- Strictly cocartesian implies derived cocartesian if the base push preserves weak
equivalences. -/
lemma of_cocartesian_homotopical {X Y : TotalRep} {f : X ⟶ Y}
    (hf : Cocartesian forgetRep f) (d : Homotopical (push f.base)) :
    DerivedCocartesian f := by
  have := (TotalRepOver.cocartesian_iff f).mp hf
  rw [← push_factor f]
  exact DerivedCocartesian.comp (show DerivedCocartesian (pushArrow _ _ _) from
    universalArrow_unit_homotopical (pushPullAdj _) d (homotopical_pull _) _) (ofIso _)

end TotalRep.DerivedCocartesian

open TotalRep

namespace TotalRepOver.FiberQuasi

variable {X Y X' Y' : TotalRep} {f : X ⟶ Y} {g : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}

lemma of_square_left (w : f ≫ b = a ≫ g)
    (cf : Cartesian forgetRep f) (cg : Cartesian forgetRep g)
    (hb : FiberQuasi b) : FiberQuasi a :=
  (ofCartesian cg).cancel (w ▸ (ofCartesian cf).comp hb)

lemma of_square_right (w : f ≫ b = a ≫ g) (cf : DerivedCocartesian f) (cg : DerivedCocartesian g)
    (wa : WeakEq a.base) (wb : WeakEq b.base)
    (ha : FiberQuasi a) : FiberQuasi b := by
  rw [← DerivedCocartesian.morita wb, ← cf.right, w]
  exact ((DerivedCocartesian.morita wa).mpr ha).comp cg

end TotalRepOver.FiberQuasi

namespace RepLift

variable {J : Type*} [Category* J]

def Recursion.DerivedPushCocartesian (R : Recursion J) (X : J ⥤ TotalRep) : Prop :=
  ∀ {x} (h : R.CanPush x), DerivedCocartesian (X.map (R.pushStep h))

namespace Recursion

variable {R : Recursion J} {X Y : J ⥤ TotalRep}

lemma derivedPushCocartesian (c : R.PushCocartesian forgetRep X)
    (d : ∀ {x} (h : R.CanPush x), Homotopical (push (X.map (R.pushStep h)).base)) :
    R.DerivedPushCocartesian X :=
  fun h => DerivedCocartesian.of_cocartesian_homotopical (c h) (d h)

/-- A natural transformation is a pointwise module quasi-isomorphism if so at the `Recursion`
bases, provided. -/
lemma fiberQuasi_all (xc : R.PullCartesian forgetRep X) (xe : R.DerivedPushCocartesian X)
    (yc : R.PullCartesian forgetRep Y) (ye : R.DerivedPushCocartesian Y)
    (f : X ⟶ Y)
    (over : ∀ x, WeakEq (f.app x).base)
    (base : ∀ {x}, R.Base x → FiberQuasi (f.app x))
    (x) : FiberQuasi (f.app x) := by
  induction x using R.ind with
  | base h => exact base h
  | c h ih => exact FiberQuasi.of_square_left (f.naturality _) (xc h) (yc h) ih
  | e h ih => exact FiberQuasi.of_square_right (f.naturality _) (xe h) (ye h) (over _) (over _) ih

end Recursion

end RepLift

end

end OAI.CategoryTheory.DG
