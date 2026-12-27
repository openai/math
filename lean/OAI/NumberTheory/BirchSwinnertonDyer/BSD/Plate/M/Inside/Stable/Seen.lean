module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PID
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCupAssoc

/-!
# The effective category: realization and degrees

More on the effective symmetric category as preparation for stabilization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X Y Z W : Obj}

lemma see_iso {f : X ⟶ Y} (h : Bijective (see f)) : IsIso f :=
  ⟨Eff.iso h⟩

lemma see_bij (f : X ⟶ Y) [IsIso f] : Bijective (see f) := by
  let h := see (inv f)
  refine ⟨(strong_iso f).inj, fun x => ⟨h x,?_⟩⟩
  unfold h
  rw [← CM.comp_apply, ← see_comp, IsIso.hom_inv_id, see_id, CM.id_apply]

lemma see_hom_inv (e : X ≅ Y) (x) : see e.hom (see e.inv x) = x := by
  rw [← CM.comp_apply, ← see_comp, e.hom_inv_id, see_id, CM.id_apply]

lemma see_inv_hom (e : X ≅ Y) (x) : see e.inv (see e.hom x) = x :=
  see_hom_inv e.symm x

def edge (f : X ⟶ Y) : (H Y).Ext (H X) := Eff.edge f

@[simp] lemma edge_zero : edge (0 : X ⟶ Y) = 0 := Eff.edge_zero

variable {f : X ⟶ Y}

lemma edge_add {g : X ⟶ Y} (h : see f = 0) (k : see g = 0) :
    edge (f+g) = edge f + edge g :=
  Eff.edge_add h k

lemma detect (h : see f = 0) (k : edge f = 0) : f = 0 :=
  Eff.detect h k

lemma edge_left (h : see f = 0) (g : Y ⟶ Z) :
    edge (f ≫ g) = (see g).pull (edge f) :=
  Eff.edge_left h g

lemma edge_right (g : Z ⟶ X) (h : see f = 0) :
    edge (g ≫ f) = (see g).push (edge f) :=
  Eff.edge_right g h

lemma edge_right_tensor (h : see f = 0) (Z) :
    (cross X Z).push (Cord.Ext.tensorRight (H Z) (edge f)) =
    (cross Y Z).pull (edge (f ▷ Z)) :=
  Eff.edge_right_tensor h Z

lemma edge_square {g : Z ⟶ W} (h : see f = 0) (k : see g = 0)
    {s : Z ⟶ X} {t : W ⟶ Y} (e : s ≫ f = g ≫ t) :
    (see s).push (edge f) = (see t).pull (edge g) := by
  rw [← edge_right _ h, e, edge_left k]

/-! ## Degree -/

lemma see_part (f : X ⟶ Y) (i) : proj X i ⊚ see f = see f ⊚ proj Y i :=
  Eff.degree f i

lemma edge_part (h : see f = 0) (i) :
    (proj X (i-1)).push (edge f) = (proj Y i).pull (edge f) :=
  Eff.edge_degree h i


lemma see_grade (f : X ⟶ Y) : Y.BQ.Graded X.BQ (see f) := by
  intro i y hy
  change proj Y i y = y at hy
  change proj X i (see f y) = _
  rw [← CM.comp_apply,see_part,CM.comp_apply,hy]

lemma proj_zero {i} (h : X.BQ.Vanishes i) : proj X i = 0 :=
  CM.ext h.part

lemma finite_proj (X : Obj) : ∃ s : Finset ℤ, ∑ i ∈ s, proj X i = CM.id _ := by
  let : Module.Finite ℚ X.BQ := (H X).finite ()
  let h : {i | ¬ X.BQ.Vanishes i}.Finite := DG.finite_vanish X.BQ ℚ
  refine ⟨h.toFinset,CM.ext fun x => ?_⟩
  rw [CM.sum_apply]
  exact (DG.sum_part_iff _).mpr fun i hi =>
    (Classical.byContradiction fun k => hi (h.mem_toFinset.mpr k) : X.BQ.Vanishes i).part x

lemma proj_ext {A : CR} {x y : (H X).Ext A}
    (h : ∀ i, (proj X i).pull x = (proj X i).pull y) : x = y := by
  obtain ⟨s,hs⟩ := finite_proj X
  rw [← CM.id_pull x,← CM.id_pull y,← hs]
  clear hs
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,CM.add_pull,CM.add_pull,h,ih]


lemma gap (h : see f = 0)
    (k : ∀ i, ¬ Y.BQ.Vanishes i → X.BQ.Vanishes (i-1)) : f = 0 := by
  refine detect h (proj_ext fun i => ?_)
  rw [map_zero]
  by_cases w : Y.BQ.Vanishes i
  · rw [proj_zero w,CM.zero_pull]
  · rw [← edge_part h,proj_zero (k i w),CM.zero_push]

lemma single_ext {i} (a : X.BQ.Single i) (b : Y.BQ.Single i)
    {g : X ⟶ Y} (e : see f = see g) : f = g := by
  apply sub_eq_zero.mp
  apply gap (by rw [map_sub,e,sub_self])
  intro j hj
  have : j = i := by_contra fun h => hj (b.vanishes h)
  exact a.vanishes (by omega)

/-! ## Parity -/

lemma parity_exists (X : Obj) (i : ℤ) :
    ∃ p : H X ⇒ᶜ H X, ∀ x, p x = X.BQ.par i x := by
  obtain ⟨s,h⟩ := finite_proj X
  refine ⟨∑ j ∈ s, Dia.sg (i*j) • proj X j, fun x => ?_⟩
  conv_rhs => rw [← CM.id_apply x,← h]
  rw [CM.sum_apply,CM.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [CM.zsmul_apply,proj_apply,DG.par_part]
    -- Keep zsmul instances explicitly the DG ones (after DG.rez).
    exact @Dia.sg_smul X.BQ X.BQ.inst (i*j) (X.BQ.part j x)

@[no_expose] def parity (X) (i : ℤ) : H X ⇒ᶜ H X :=
  (parity_exists X i).choose

lemma parity_apply (X i x) : parity X i x = X.BQ.par i x :=
  (parity_exists X i).choose_spec x

lemma parity_twice (X i x) : parity X i (parity X i x) = x := by simp [parity_apply]

lemma parity_proj (X i j) : parity X i ⊚ proj X j = tw (i*j) (proj X j) := by
  ext x
  rw [CM.comp_apply,parity_apply,proj_apply,DG.par_part]
  unfold tw
  split <;> rfl

-- Compatibility of part and edge gives anticommutation.
lemma edge_parity (h : see f = 0) (i) :
    (parity X i).push (edge f) = tw i ((parity Y i).pull (edge f)) := by
  have l (j k) : (tw j (proj X k)).push (edge f) = tw j ((proj X k).push (edge f)) := by
    unfold tw; split; rfl
    exact CM.neg_push ..
  have r (j k) : (tw j (proj Y k)).pull (edge f) = tw j ((proj Y k).pull (edge f)) := by
    unfold tw; split; rfl
    exact CM.neg_pull ..
  apply proj_ext
  intro j
  rw [← CM.push_pull, ← edge_part h, CM.push_push, parity_proj, l, edge_part h,
    map_tw, CM.pull_pull, parity_proj, r, mul_sub,mul_one,tw_sub_apply]
  exact tw_comm ..

/-! ## Cross product -/

def pair (X Y : Obj) : X.BQ →ₗ[ℚ] Y.BQ →ₗ[ℚ] (X ⊗ Y).BQ :=
  (X.bqCross Y).overQ

open scoped TensorProduct in
lemma cross_pair (X Y : Obj) (x : X.BQ) (y : Y.BQ) :
    cross X Y (x ⊗ₜ[ℚ] y) = pair X Y x y :=
  cross_tmul ..

lemma pair_grade {x : X.BQ} {y : Y.BQ} {i j}
    (hx : X.BQ.Deg i x) (hy : Y.BQ.Deg j y) : (X ⊗ Y).BQ.Deg (i+j) (pair X Y x y) :=
  (X.bqCross Y).deg hx hy

def one : (𝟙_ Obj).BQ := QP.bqOne (QP.trivial ℚ)

lemma one_grade : (𝟙_ Obj).BQ.Deg 0 one := QP.deg_bqOne _

lemma see_assoc (X Y Z : Obj) (x y z) :
    see (α_ X Y Z).hom (pair X (Y ⊗ Z) x (pair Y Z y z)) =
    pair (X ⊗ Y) Z (pair X Y x y) z := by
  erw [← put_assoc, see_put]
  exact (Dia.cupAlong_assoc X Y Z _ ℚ ..).symm

lemma see_assoc_inv (X Y Z : Obj) (x y z) :
    see (α_ X Y Z).inv (pair (X ⊗ Y) Z (pair X Y x y) z) =
    pair X (Y ⊗ Z) x (pair Y Z y z) := by rw [← see_assoc,see_inv_hom]

lemma see_lu (X : Obj) (x) : see (λ_ X).hom x = pair _ X one x := by
  erw [← put_lu, see_put]
  exact Dia.pr₂_bq ..

lemma see_ru (X : Obj) (x) : see (ρ_ X).hom x = pair X _ x one := by
  erw [← put_ru, see_put]
  exact Dia.pr₁_bq ..

lemma see_braid_deg {x : X.BQ} {y : Y.BQ} {i j}
    (hx : X.BQ.Deg i x) (hy : Y.BQ.Deg j y) :
    see (β_ Y X).hom (pair X Y x y) = tw (i*j) (pair Y X y x) := by
  erw [← put_braid, see_put]
  exact Dia.cupAlong_comm_deg X Y _ ℚ hx hy

lemma see_braid {y : Y.BQ} {j} (hy : Y.BQ.Deg j y) (x : X.BQ) :
    see (β_ Y X).hom (pair X Y x y) = pair Y X y (parity X j x) := by
  induction x using DG.induction with
  | add x z h k => rw [map_add,LinearMap.add_apply,map_add,h,k,map_add,map_add]
  | deg i x hx => rw [see_braid_deg hx hy,parity_apply,hx.par,map_tw,mul_comm]

lemma see_pairR (f : X ⟶ Y) (Z) (y z) :
    see (f ▷ Z) (pair Y Z y z) = pair X Z (see f y) z := by
  rw [see_right]
  exact CM.right_cross ..

open BraidedCategory SymmetricCategory

lemma see_pairL_deg (f : X ⟶ Y) {y : Y.BQ} {j} (hy : Y.BQ.Deg j y) (z : Z.BQ) :
    see (Z ◁ f) (pair Z Y z y) = pair Z X z (see f y) := by
  apply (see_bij (β_ X Z).hom).1
  rw [← CM.comp_apply, ← see_comp,← braiding_naturality_left,
    see_comp, CM.comp_apply,see_braid hy, see_braid (see_grade f hy), see_pairR]

lemma see_pairL (f : X ⟶ Y) (Z : Obj) (z y) :
    see (Z ◁ f) (pair Z Y z y) = pair Z X z (see f y) := by
  induction y using DG.induction with
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | deg _ _ hy => exact see_pairL_deg f hy z

lemma see_pair (f : X ⟶ Y) (g : Z ⟶ W) (y w) :
    see (f ⊗ₘ g) (pair Y W y w) = pair X Z (see f y) (see g w) := by
  rw [tensorHom_def,see_comp,CM.comp_apply,see_pairL,see_pairR]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
