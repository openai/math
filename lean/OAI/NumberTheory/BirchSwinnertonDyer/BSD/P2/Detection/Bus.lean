module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss

/-! # Block diagonal at one depth, low rank at another -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Finset _root_.CategoryTheory CategoryTheory Limits
open scoped Classical

namespace BSD.P2.Detection
open H SharedCat

variable {A : Arith} {X Y : A.C}

public lemma deg_yield [Neutral X] (f : X ⟶ Y) [Epi (A.η.map f)] : 0 ≤ deg Y := by
  apply (deg_nonneg_of_epi (factorThruImageSubobject f)).trans
  apply deg_le_of_mono (imageSubobject f).arrow
  rw [← size_liftCut,← pushCut_top,pushCut_top_of_epi,size_top]; rfl

public lemma red_bounds (d : Depth A) [Neutral X] [Bundle Y] (f : X ⟶ Y)
    {Q : A.C} [Neutral Q] (q : Q ⟶ Y) [Epi (A.η.map q)] :
    let m := size (imageSubobject (d.redMap f))
    let r := size (pushCut f ⊤)
    m ≤ r * d.cost ∧ r * d.cost ≤ m + deg Y := by
  let I := imageSubobject f
  let U := liftCut I
  have h : I.push (d.π _) ≤ d.spec U := Subobject.push_mono _ (le_sat_liftCut _)
  rw [d.redMap_image,pushCut_top]
  dsimp only
  rw [← d.size_spec (rational_liftCut _)]
  refine ⟨size_mono h, ?_⟩
  have he := Depth.loss_le I d
  rw [dirDist_eq_size_sup_sub,sup_eq_left.mpr h] at he
  have h1 : 0 ≤ subdeg I := deg_nonneg_of_epi (factorThruImageSubobject f)
  have h2 : cutDeg U ≤ deg Y := by
    rw [← sub_nonneg]
    change 0 ≤ deg Y - subdeg (sat U)
    rw [← deg_quot]
    refine @deg_yield _ _ _ _ (q ≫ (sat U).proj) ?_
    rw [Functor.map_comp]; infer_instance
  exact sub_le_iff_le_add'.mp (he.trans ((sub_le_self _ h1).trans h2))

/-- Compare ranks at two depths, paying for the smaller one by a
degree loss. -/
lemma compare_images (d e : Depth A) [Neutral X] [Bundle Y] (f : X ⟶ Y)
    {Q : A.C} [Neutral Q] (q : Q ⟶ Y) [Epi (A.η.map q)] :
    size (imageSubobject (d.redMap f)) * e.cost ≤
      (size (imageSubobject (e.redMap f)) + deg Y) * d.cost := by
  apply (mul_le_mul_of_nonneg_right (red_bounds d f q).1 e.cost_nonneg).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (red_bounds e f q).2 d.cost_nonneg

lemma image_via [Torsion Y] (f : X ⟶ Y) {P : A.C} [Torsion P] (g : X ⟶ P) (h : P ⟶ Y)
    (he : f = g ≫ h) :
    size (imageSubobject f) ≤ deg P := by
  rw [he]; apply (size_mono (imageSubobject_comp_le g h)).trans
  rw [size_eq_subdeg]
  exact deg_le_of_epi (factorThruImageSubobject h)
    ((Torsion.mass_zero inferInstance).trans (Torsion.mass_zero inferInstance).symm)

lemma image_diag [Torsion Y] (f : X ⟶ Y) {P : A.C} (g : X ⟶ P) (h : P ⟶ Y)
    [Epi g] [Mono h] (he : f = g ≫ h) :
    size (imageSubobject f) = deg P := by
  rw [he,Subobject.image_comp_epi,size_eq_subdeg,imageSubobject_mono, subdeg_mk]

variable {I : Type} [Fintype I] {U V : I → A.C}

lemma matrix_diag (f : ∀ i j, U i ⟶ V j) (h : ∀ i j, i ≠ j → f i j = 0) :
    biproduct.matrix f =
      biproduct.map (fun i => factorThruImageSubobject (f i i)) ≫
      biproduct.map (fun i => (imageSubobject (f i i)).arrow) := by
  apply biproduct.hom_ext; intro j
  apply biproduct.hom_ext'; intro i
  rw [biproduct.matrix_π,biproduct.ι_desc,Category.assoc,biproduct.map_π,
    biproduct.map_π_assoc,imageSubobject_arrow_comp]
  by_cases e : i = j
  · subst i; simp
  · simp [e,h i j e]

lemma matrix_factor (f : ∀ i j, U i ⟶ V j)
    {K : Type} [Fintype K] {Z : K → A.C}
    (l : ∀ i k, U i ⟶ Z k) (r : ∀ k j, Z k ⟶ V j)
    (h : ∀ i j, f i j = ∑ k, l i k ≫ r k j) :
    biproduct.matrix f = biproduct.matrix l ≫ biproduct.matrix r := by
  apply biproduct.hom_ext; intro j
  apply biproduct.hom_ext'; intro i
  rw [biproduct.matrix_π,biproduct.ι_desc,Category.assoc,biproduct.ι_matrix_assoc,
    biproduct.matrix_π,biproduct.lift_desc, h]

variable (d : Depth A)

def changeRed (X : I → A.C) : d.red (⨁ X) ≅ ⨁ (fun i => d.red (X i)) :=
  d.R.mapBiproduct X

lemma red_matrix (f : ∀ i j, U i ⟶ V j) :
    d.redMap (biproduct.matrix f) =
      (changeRed d U).hom ≫ biproduct.matrix (fun i j => d.redMap (f i j)) ≫
        (changeRed d V).inv := by
  rw [← Iso.inv_comp_eq, ← cancel_mono (changeRed d V).hom,Category.assoc,
    Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change (biproduct.desc fun i => d.redMap (biproduct.ι U i)) ≫
      d.redMap (biproduct.matrix f) ≫
      (biproduct.lift fun j => d.redMap (biproduct.π V j)) = _
  apply biproduct.hom_ext; intro j
  apply biproduct.hom_ext'; intro i
  rw [Category.assoc,Category.assoc,biproduct.lift_π,biproduct.ι_desc_assoc,
    ← d.redMap_comp,← d.redMap_comp,biproduct.matrix_π,biproduct.ι_desc,
    biproduct.matrix_π,biproduct.ι_desc]

lemma red_matrix_diag (f : ∀ i j, U i ⟶ V j)
    (h : ∀ i j, i ≠ j → d.redMap (f i j) = 0) :
    size (imageSubobject (d.redMap (biproduct.matrix f))) =
      ∑ i, size (imageSubobject (d.redMap (f i i))) := by
  let m := fun i j => d.redMap (f i j)
  rw [image_diag _ ((changeRed d U).hom ≫
      biproduct.map (fun i => factorThruImageSubobject (m i i)))
      (biproduct.map (fun i => (imageSubobject (m i i)).arrow) ≫
        (changeRed d V).inv) ?_, deg_biproduct]
  · refine sum_congr rfl fun i _ => (size_eq_subdeg _).symm
  · rw [red_matrix,matrix_diag m h]; simp only [Category.assoc]

lemma red_matrix_factor (f : ∀ i j, U i ⟶ V j)
    {B : ℕ} {Z : A.C} [Bundle Z]
    (l : ∀ i, Fin B → (d.red (U i) ⟶ d.red Z))
    (r : Fin B → ∀ j, d.red Z ⟶ d.red (V j))
    (h : ∀ i j, d.redMap (f i j) = ∑ k, l i k ≫ r k j) :
    size (imageSubobject (d.redMap (biproduct.matrix f))) ≤
      B * (mass Z * d.cost) := by
  apply (image_via _ ((changeRed d U).hom ≫ biproduct.matrix l)
    (biproduct.matrix r ≫ (changeRed d V).inv) ?_).trans
  · simp [deg_biproduct,d.deg_red]
  · rw [red_matrix,matrix_factor _ l r h]; simp only [Category.assoc]

/-- Block diagonal at `d`, low rank at `e`. -/
public theorem bus (e : Depth A) [∀ i, Neutral (U i)] [∀ j, Bundle (V j)]
    (f : ∀ i j, U i ⟶ V j) (hd : ∀ i j, i ≠ j → d.redMap (f i j) = 0)
    {Q : I → A.C} [∀ i, Neutral (Q i)] (q : ∀ i, Q i ⟶ V i) [∀ i, Epi (A.η.map (q i))]
    {B : ℕ} {Z : A.C} [Bundle Z]
    (l : ∀ i, Fin B → (e.red (U i) ⟶ e.red Z))
    (r : Fin B → ∀ j, e.red Z ⟶ e.red (V j))
    (h : ∀ i j, e.redMap (f i j) = ∑ k, l i k ≫ r k j) :
    (∑ i, size (imageSubobject (d.redMap (f i i)))) * e.cost ≤
      (B * (mass Z * e.cost) + ∑ j, deg (V j)) * d.cost := by
  rw [← red_matrix_diag d f hd, ← deg_biproduct]
  have : Epi (A.η.map (biproduct.map q)) := by
    constructor; intro R f g eq
    rw [← cancel_epi (A.η.mapBiproduct V).inv]
    apply biproduct.hom_ext'; intro i
    change biproduct.ι _ i ≫ biproduct.desc (fun j => A.η.map (biproduct.ι V j)) ≫ f =
      biproduct.ι _ i ≫ biproduct.desc (fun j => A.η.map (biproduct.ι V j)) ≫ g
    rw [biproduct.ι_desc_assoc,biproduct.ι_desc_assoc,← cancel_epi (A.η.map (q i)),
      ← Functor.map_comp_assoc,← Functor.map_comp_assoc,← biproduct.ι_map,
      Functor.map_comp,Category.assoc,Category.assoc,eq]
  apply (compare_images d e _ (biproduct.map q)).trans
  exact mul_le_mul_of_nonneg_right
    (add_le_add (red_matrix_factor e f l r h) le_rfl) d.cost_nonneg

end BSD.P2.Detection

end OAI.NumberTheory.BirchSwinnertonDyer
