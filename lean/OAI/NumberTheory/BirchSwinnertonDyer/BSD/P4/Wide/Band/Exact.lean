module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit

/-!
# Exact sequences of tails and heads

Tail-tail-band, band-head-head, and tail-laur-head are short exact.
In particular tails are subobjects; the heads jointly embed the Laurent object
in the sense of projections jointly monic (we don't require a product).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P4.Wide.Band

universe v
variable {C : Type*} [Category.{v} C] [Abelian C]
variable (X : Band C)


open Opposite

def startAt (l : ℝ) : ℝᵒᵖ ⥤ ℝᵒᵖ :=
  (show Monotone (max l) from fun _ _ h => max_le_max_left l h).functor.op

def endAt (k : ℝ) : ℝᵒᵖ ⥤ ℝᵒᵖ :=
  (show Monotone (min k) from fun _ _ h => min_le_min_left k h).functor.op

lemma initial_depth {J : Type*} [Category* J] [IsCofilteredOrEmpty J]
    (F : J ⥤ ℝᵒᵖ) (h : ∀ l, ∃ j, l ≤ (F.obj j).unop) : F.Initial :=
  F.initial_of_exists_of_isCofiltered
    (fun d => let ⟨j,hj⟩ := h d.unop; ⟨j, ⟨(homOfLE hj).op⟩⟩)
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim ..⟩)

lemma final_depth {J : Type*} [Category* J] [IsFilteredOrEmpty J]
    (F : J ⥤ ℝᵒᵖ) (h : ∀ k, ∃ j, (F.obj j).unop ≤ k) : F.Final :=
  F.final_of_exists_of_isFiltered
    (fun d => let ⟨j,hj⟩ := h d.unop; ⟨j, ⟨(homOfLE hj).op⟩⟩)
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim ..⟩)

instance (l : ℝ) : (startAt l).Initial :=
  initial_depth _ fun x => ⟨op x, le_max_right l x⟩

instance (k : ℝ) : (endAt k).Final :=
  final_depth _ fun x => ⟨op x, min_le_right k x⟩

@[reassoc]
lemma tailπPro_tr (k : ℝ) {l l' : ℝ} (hl : l' ≤ l) :
    X.tailπPro k l ≫ Pro.const.map (X.tr le_rfl hl) = X.tailπPro k l' :=
  limit.w (X.tailDiagram k ⋙ Pro.const) (homOfLE hl).op

set_option backward.isDefEq.respectTransparency false

def startπ {D : Type*} [Category* D] (T : ℝᵒᵖ ⥤ D) (l : ℝ) :
    startAt l ⋙ T ⟶ (CategoryTheory.Functor.const _).obj (T.obj (op l)) where
  app d := T.map (homOfLE (le_max_left l d.unop)).op
  naturality := by
    intro d e f
    erw [Functor.comp_map, Functor.const_obj_map, Category.comp_id, ← T.map_comp]
    congr 1

def endι {D : Type*} [Category* D] (T : ℝᵒᵖ ⥤ D) (k : ℝ) :
    (CategoryTheory.Functor.const _).obj (T.obj (op k)) ⟶ endAt k ⋙ T where
  app d := T.map (homOfLE (min_le_left k d.unop)).op
  naturality := by
    intro d e f
    erw [Functor.comp_map, Functor.const_obj_map, Category.id_comp, ← T.map_comp]
    congr 1

attribute [local instance] IsFiltered.isConnected

lemma isSES_tailPro {k l : ℝ} (h : k ≤ l) :
    IsSES (X.tailTrPro h) (X.tailπPro k l) := by
  let T (b : ℝ) := X.tailDiagram b ⋙ Pro.const
  let ht (b : ℝ) :=
    (Functor.Initial.isLimitWhiskerEquiv (startAt l) _).symm (limit.isLimit (T b))
  refine IsSES.of_isLimit (ht l) (ht k) (isLimitConstCone ℝᵒᵖ (Pro.const.obj (X.B k l)))
    (Functor.whiskerLeft _ (Functor.whiskerRight (X.tailDiagramTr h) Pro.const))
    (startπ (T k) l) ?_ ?_ ?_
  · exact fun d => (X.concat h (le_max_left l d.unop)).isSES.map Pro.const
  · exact fun d => X.tailTrPro_π h (max l d.unop)
  · exact fun d => (Category.comp_id _).trans (X.tailπPro_tr k (le_max_left l d.unop)).symm

lemma isSES_tail {k l : ℝ} (h : k ≤ l) :
    IsSES (X.tailTr h) (X.tailπ k l) :=
  (X.isSES_tailPro h).map Ind.yoneda

lemma isSES_head {k l : ℝ} (h : k ≤ l) :
    IsSES (X.headι k l) (X.headTr h) := by
  let ht (b : ℝ) :=
    (Functor.Final.isColimitWhiskerEquiv (endAt k) _).symm (X.isColimitHead b)
  refine IsSES.of_isColimit (isColimitConstCocone ℝᵒᵖ (IP.const.obj (X.B k l))) (ht l) (ht k)
    (endι (X.headDiagram l ⋙ IP.const) k)
    (Functor.whiskerLeft _ (Functor.whiskerRight (X.headDiagramTr h) IP.const))
    ?_ ?_ ?_
  · exact fun d => (X.concat (min_le_left k d.unop) h).isSES.map IP.const
  · exact fun d => (Category.id_comp _).trans (X.tr_headι (min_le_left k d.unop) l).symm
  · exact fun d => X.headι_tr (min k d.unop) h

def tailπNat (l : ℝ) : X.tails ⟶ X.headDiagram l ⋙ IP.const where
  app k := X.tailπ k.unop l
  naturality _ _ f := X.tailTr_π (leOfHom f.unop) l

lemma isSES_laur (k : ℝ) : IsSES (X.tailι k) (X.headπ k) := by
  refine IsSES.of_isColimit
    (isColimitConstCocone ℝᵒᵖ (X.tail k))
    ((Functor.Final.isColimitWhiskerEquiv (endAt k) _).symm X.isColimitLaur)
    ((Functor.Final.isColimitWhiskerEquiv (endAt k) _).symm (X.isColimitHead k))
    (endι X.tails k) (Functor.whiskerLeft _ (X.tailπNat k)) ?_ ?_ ?_
  · exact fun d => X.isSES_tail (min_le_left k d.unop)
  · exact fun d => (Category.id_comp _).trans (X.tailTr_ι (min_le_left k d.unop)).symm
  · exact fun d => X.tailι_headπ (min k d.unop) k

instance (k : ℝ) : Mono (X.tailι k) := (X.isSES_laur k).mono
instance (k : ℝ) : Epi (X.headπ k) := (X.isSES_laur k).epi
instance {k l : ℝ} (h : k ≤ l) : Mono (X.tailTr h) := (X.isSES_tail h).mono
instance {k l : ℝ} (h : k ≤ l) : Mono (X.tailTrPro h) := (X.isSES_tailPro h).mono
instance {k l : ℝ} (h : k ≤ l) : Epi (X.headTr h) := (X.isSES_head h).epi

instance (k l : ℝ) : Epi (X.tailπPro k l) := by
  rcases le_total k l with h | h
  · exact (X.isSES_tailPro h).epi
  · exact (Pro.const.map_isZero (X.empty h)).epi _

instance (k l : ℝ) : Epi (X.tailπ k l) :=
  inferInstanceAs (Epi (Ind.yoneda.map (X.tailπPro k l)))

instance (k l : ℝ) : Mono (X.headι k l) := by
  rcases le_total k l with h | h
  · exact (X.isSES_head h).mono
  · exact (IP.const.map_isZero (X.empty h)).mono _

lemma eq_zero_of_headπ {Z : IP C} {f : Z ⟶ X.laur} (h : ∀ l, f ≫ X.headπ l = 0) :
    f = 0 := by
  let g := (X.isSES_laur 0).lift f (h 0)
  have hg : g ≫ X.tailι 0 = f := (X.isSES_laur 0).lift_f ..
  have h0 : g = 0 := by
    apply X.tail_ext
    intro l
    rw [← cancel_mono (X.headι 0 l), Category.assoc, ← tailι_headπ,
      ← Category.assoc, hg, h, zero_comp, zero_comp]
  rw [← hg, h0, zero_comp]

lemma into_laur_ext {Z : IP C} {f g : Z ⟶ X.laur}
    (h : ∀ l, f ≫ X.headπ l = g ≫ X.headπ l) :
    f = g := by
  apply sub_eq_zero.mp
  apply X.eq_zero_of_headπ
  intro l
  rw [Preadditive.sub_comp, h, sub_self]

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
