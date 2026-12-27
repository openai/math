module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Pro.Inner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PIP
import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.TailMap

/-!
Comparison lemmas used in proving that the port is pro-pro valued
and stable.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open BSD.SharedCat

namespace BSD.P4.Rect.Comp

variable {A B : Type*} [Category* A] [Category* B]

variable {F G : A ⥤ B} (δ : F ⟶ G)
  {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z}

section
variable [Abelian A] [Abelian B] [F.Additive] [G.Additive]
section
variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G]

lemma iso_ext (s : IsSES f g) (hx : IsIso (δ.app X)) (hz : IsIso (δ.app Z)) : IsIso (δ.app Y) :=
  (s.map F).isIso_middle (s.map G) _ _ _ (δ.naturality f).symm (δ.naturality g).symm
end

lemma iso_bin (s : BinSum X Y) (hx : IsIso (δ.app X)) (hy : IsIso (δ.app Y)) :
    IsIso (δ.app s.pt) := by
  rw [s.image_naturality F G δ]
  infer_instance

variable {I : Type*} {U : I → A}

lemma iso_parts (s : Parts U X) (h : ∀ i, IsIso (δ.app (U i))) :
    IsIso (δ.app X) :=
  (s.map F).isIso_diag (s.map G) (fun i ↦ asIso (δ.app (U i))) (fun _ ↦ δ.naturality _)
end

variable {I : Type*}
variable [Category* I] {V : I ⥤ A} {c : Cone V}

lemma iso_limit [PreservesLimit V F] [PreservesLimit V G] (hc : IsLimit c)
    (h : ∀ i, IsIso (δ.app (V.obj i))) : IsIso (δ.app c.pt) :=
  iso_via_lim (isLimitOfPreserves F hc) (isLimitOfPreserves G hc)
    (Functor.whiskerLeft V δ) h (fun i ↦ (δ.naturality (c.π.app i)).symm)

lemma iso_colimit [PreservesColimit V F] [PreservesColimit V G] {c : Cocone V}
    (hc : IsColimit c) (h : ∀ i, IsIso (δ.app (V.obj i))) : IsIso (δ.app c.pt) :=
  iso_via_colim (isColimitOfPreserves F hc) (isColimitOfPreserves G hc)
    (Functor.whiskerLeft V δ) h (fun i ↦ δ.naturality (c.ι.app i))

universe v
variable {C C' : Type*} [Category.{v} C] [Category.{v} C']
  {F G : C ⥤ C'} (δ : F ⟶ G) {X : C}

lemma iso_pro :
    IsIso ((Pro.mapNatTrans δ).app (Pro.const.obj X)) ↔ IsIso (δ.app X) := by
  rw [Pro.mapNatTrans_const, isIso_comp_left_iff, isIso_comp_right_iff,
    isIso_iff_of_reflects_iso]

lemma iso_ind :
    IsIso ((Ind.mapNatTrans δ).app (Ind.yoneda.obj X)) ↔ IsIso (δ.app X) := by
  rw [Ind.mapNatTrans_yoneda, isIso_comp_left_iff, isIso_comp_right_iff,
    isIso_iff_of_reflects_iso]

end BSD.P4.Rect.Comp

namespace BSD.P4.Rect.Comp

open P3.Stars

variable {A B : Type*} [Category* A] [Category* B]
  {F G : A ⥤ B} (δ : F ⟶ G)

variable [HasZeroMorphisms A] {ι H : Type} [Group H] {p : Aster ι H → Prop}
  {S : Subtype p ⥤ A} (U : FaceLimit S)

variable [PreservesLimitsOfSize.{0,0} F] [PreservesLimitsOfSize.{0,0} G]

lemma iso_face (hs : ∀ s, IsIso (δ.app (S.obj s))) (i) :
    IsIso (δ.app (U.diagram.obj i)) :=
  iso_limit δ (U.complete.here i).isLimit fun s ↦ hs s.1

end BSD.P4.Rect.Comp

namespace BSD.P4.Rect.Comp


variable {C : Type*} [Category* C] [Abelian C] {L G K A T : C}
attribute [local instance] Abelian.hasFiniteBiproducts

lemma eliminate (kg : K ⟶ G) (gl : G ⟶ L) (gr : G ⟶ A ⊞ T)
    [Mono gl] (s : IsSES kg (gr ≫ biprod.snd)) :
    ∃ q, IsSES (biprod.inl ≫ biprod.inr ≫ cokernel.π (biprod.lift gl gr))
      (q : _ ⟶ cokernel (kg ≫ gl)) := by
  let ins : L ⊞ A ⟶ L ⊞ (A ⊞ T) := biprod.map (𝟙 _) biprod.inl
  have z : IsSES ins (biprod.snd ≫ biprod.snd) := by
    apply IsSES.of_split (biprod.map (𝟙 _) biprod.fst) (biprod.inr ≫ biprod.inr)
    · simp [ins, biprod.map_snd_assoc]
    · ext <;> simp [ins]
    · simp
    · ext <;> simp [ins]
  let k := biprod.lift (kg ≫ gl) (kg ≫ gr ≫ biprod.fst)
  let p := ins ≫ cokernel.π (biprod.lift gl gr)
  -- Stage quotient re-expressed on L and A only: the tail coordinate
  -- cancels by its epicity.
  have h : IsSES k p := by
    have : Mono (biprod.lift gl gr) := mono_of_mono_fac (biprod.lift_fst _ _)
    refine IsSES.nine_left s z (.id_zero _) (.cokernel _) (.id_zero _) ?_
      (by simp) (by simp [p]) (by simp)
    ext <;> simp [ins, k, s.zero]
  -- Quotient therefore an extension.
  have := s.mono
  refine ⟨h.desc (biprod.fst ≫ cokernel.π (kg ≫ gl)) (by simp [k]), ?_⟩
  exact IsSES.nine_right (.zero_id _) h (.cokernel _) (.zero_id _) (.biprod_inr ..)
    (by simp) (by simp [p, ins]) (by simp [k]) (by rw [h.g_desc])

end BSD.P4.Rect.Comp

namespace BSD.P4.Rect.Comp

universe v
variable {C : Type*} [Category.{v} C] [Abelian C]
  {X Y Z : PIP C}

abbrev middle (C : Type*) [Category.{v} C] :=
  Pro.mapNatTrans (Ind.dup (C := Pro C))

lemma ofPro_iff : PIP.ofPro.essImage X ↔
    IsIso ((middle C).app X) ∧ IsIso (Pro.dup.app X) := by
  rw [Pro.isIso_dup_iff]
  constructor
  · rintro ⟨W, ⟨e⟩⟩
    exact ⟨((middle C).isIso_app_iff_of_iso e).mp ((iso_pro Ind.dup).mpr inferInstance),
      ⟨_, ⟨e⟩⟩⟩
  · rintro ⟨h, W, ⟨e⟩⟩
    obtain ⟨A, ⟨d⟩⟩ := (Ind.isIso_dup_iff W).mp ((iso_pro Ind.dup).mp
      (((middle C).isIso_app_iff_of_iso e).mpr h))
    exact ⟨A, ⟨Pro.const.mapIso d ≪≫ e⟩⟩

lemma ofPro_extension {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g)
    (x : PIP.ofPro.essImage X) (z : PIP.ofPro.essImage Z) : PIP.ofPro.essImage Y :=
  ofPro_iff.mpr ⟨iso_ext _ s (ofPro_iff.mp x).1 (ofPro_iff.mp z).1,
    iso_ext _ s (ofPro_iff.mp x).2 (ofPro_iff.mp z).2⟩

end BSD.P4.Rect.Comp

end OAI.NumberTheory.BirchSwinnertonDyer
