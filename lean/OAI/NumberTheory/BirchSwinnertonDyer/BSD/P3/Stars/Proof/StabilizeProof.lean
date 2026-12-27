module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aligned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.WideFace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationExists

/-!
# Stabilization proof
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace Proof

open SharedCat HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable [LinearOrder ι] [Abelian C] {ℓ : ℝ} {bw : ι → ℝ}
variable {X Y : Subtype p ⥤ C} (F : FaceLimit X) (H : FaceLimit Y)

private def forward (A : Sample p) (hp : Domain b p) (E : Extension X hp.valid) (d i : ℤ) :
    (((A.relax hp.valid).cochain d).obj E.wide).homology i ≅
      ((A.cochain d).obj X).homology i :=
  (homologyFunctor C _ i).mapIso ((A.cochain d).mapIso E.iso)

private lemma eval_forward (A : Sample p) (hp : Domain b p) (E : Extension X hp.valid)
    (d i : ℤ) :
    homologyMap (F.eval d A) i =
      homologyMap ((F.wide hp E).eval d (A.relax hp.valid)) i ≫ (forward A hp E d i).hom := by
  erw [← F.wide_eval hp E, homologyMap_comp]
  rfl

private lemma forward_nat (A : Sample p) (hp : Domain b p)
    (E : Extension X hp.valid) (D : Extension Y hp.valid)
    (η : X ⟶ Y) (d i : ℤ) :
    homologyMap ((A.cochain d).map η) i ≫ (forward A hp D d i).inv =
      (forward A hp E d i).inv ≫
        homologyMap (((A.relax hp.valid).cochain d).map (E.map hp D η)) i := by

  have sq : η ≫ D.iso.inv = E.iso.inv ≫ (restrict hp.valid).map (E.map hp D η) := by
    rw [← cancel_mono D.iso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, E.map_iso_hom, Iso.inv_hom_id_assoc]
  let U := A.cochain d (C:=C) ⋙ homologyFunctor C _ i
  exact (U.map_comp _ _).symm.trans ((congrArg U.map sq).trans (U.map_comp _ _))

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

theorem mono_eval (hX : Stable X b ℓ bw)
    (A : Sample p) (firm : A.test.val.Firm ℓ bw)
    (d i : ℤ) (size : i - d + 1 ≤ A.block.card) :
    Mono (homologyMap (F.eval d A) i) := by
  obtain ⟨E,_⟩ := hX.regular.exists_epic
  have hp := hX.stage.domain
  obtain ⟨σ⟩ := Station.nonempty_long (A.relax hp.valid) firm
  have := (F.wide hp E).mono_eval_long d i σ (hX.extend E) size
  rw [eval_forward F A hp E]
  exact (inferInstance : Mono (homologyMap ((F.wide hp E).eval d (A.relax hp.valid)) i ≫
    (forward A hp E d i).hom))

theorem isIso_eval_bottom (hX : Stable X b ℓ bw)
    (A : Sample p) (firm : A.test.val.Firm ℓ bw) (size : 3 ≤ A.block.card)
    (d : ℤ) :
    IsIso (homologyMap (F.eval d A) (1 + d)) := by
  obtain ⟨E,_⟩ := hX.regular.exists_epic
  have hp := hX.stage.domain
  obtain ⟨σ⟩ := Station.nonempty_long (A.relax hp.valid) firm
  have := (F.wide hp E).bottom d σ (hX.extend E) size
  rw [eval_forward F A hp E]
  exact (inferInstance : IsIso (homologyMap ((F.wide hp E).eval d (A.relax hp.valid)) (1+d) ≫
    (forward A hp E d (1+d)).hom))

variable (A : Sample p) (hp : Domain b p) (σ : Station (A.relax hp.valid) ℓ bw)
    (d i : ℤ) (size : i - d + 2 ≤ A.block.card)

private def turn (hX : Stable X b ℓ bw) (E : Extension X hp.valid) :
    ((A.cochain d).obj X).homology i ⟶
        ((faceCochain d A.block).obj F.diagram).homology i :=
  (forward A hp E d i).inv ≫
    (F.wide hp E).back d i σ ((hX.extend E).largeIso (.long b) d i size)

private lemma turn_section (hX : Stable X b ℓ bw) (E : Extension X hp.valid) :
    homologyMap (F.eval d A) i ≫ turn F A hp σ d i size hX E = 𝟙 _ := by
  unfold turn
  erw [eval_forward F A hp E, Category.assoc, Iso.hom_inv_id_assoc]
  exact (F.wide hp E).back_section d i σ _

private lemma turn_nat (hX : Stable X b ℓ bw) (hY : Stable Y b ℓ bw)
    (E : Extension X hp.valid) (D : Extension Y hp.valid) (η : X ⟶ Y) :
    homologyMap ((A.cochain d).map η) i ≫ turn H A hp σ d i size hY D =
      turn F A hp σ d i size hX E ≫
        homologyMap ((faceCochain d A.block).map (F.map H η)) i := by
  unfold turn
  erw [← Category.assoc, forward_nat A hp E D, Category.assoc,
    (F.wide hp E).back_natural d i σ
      ((hX.extend E).largeIso (.long b) d i size), F.map_wide H hp E D,
    ← Category.assoc]
  rfl

theorem natural_split
    (b : Base ι G) (A : Sample p) (firm : A.test.val.Firm ℓ bw)
    (d i : ℤ) (size : i - d + 2 ≤ A.block.card) :
    ∃ r : ∀ ⦃X : Subtype p ⥤ C⦄ (F : FaceLimit X), Stable X b ℓ bw →
      (((A.cochain d).obj X).homology i ⟶
        ((faceCochain d A.block).obj F.diagram).homology i),
      (∀ ⦃X⦄ (F : FaceLimit X) hX, homologyMap (F.eval d A) i ≫ r F hX = 𝟙 _) ∧
      ∀ ⦃X Y⦄ (F : FaceLimit X) (H : FaceLimit Y) hX hY (η : X ⟶ Y),
        homologyMap ((A.cochain d).map η) i ≫ r H hY =
          r F hX ≫ homologyMap ((faceCochain d A.block).map (F.map H η)) i := by
  let station (h : Domain b p) : Station (A.relax h.valid) ℓ bw :=
    (Station.nonempty_long _ firm).some
  refine ⟨fun _ U hx => turn U A hx.stage.domain (station hx.stage.domain) d i size hx
    hx.regular.exists_epic.choose, ?_, ?_⟩
  · intro _ U hx
    exact turn_section ..
  · intro _ _ U V hx hy e
    exact turn_nat ..

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
