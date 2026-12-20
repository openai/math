module

public import OAI.NumberTheory.BSD.C02.Mosaic.Assign
public import OAI.NumberTheory.BSD.C02.Mosaic.Seed
public import OAI.NumberTheory.BSD.C02.Win.Matrix

/-!
# Rational matrix arrows and slot mixing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Atom
variable {F : Frame} {I J K : Slots}

namespace Shape
variable {x : Shape F} (a : Atom F)

@[simp] theorem rational_add (M N : Matrix J I ℚ) :
    rational a (M+N) = rational a M + rational a N := by
  simp [rational,add_smul,Finset.sum_add_distrib]

@[simp] theorem rational_single [DecidableEq I] [DecidableEq J] (j : J) (i : I) (r : ℚ) :
    rational a (Matrix.single j i r) = r • elementary i j (Move.refl a) := by
  simp [rational,Matrix.single,ite_smul, ite_and]

@[simp] theorem rational_one [DecidableEq I] :
    rational a (1 : Matrix I I ℚ) = identity (array I a) := by
  simp [rational,identity,Matrix.one_apply,ite_smul]

theorem elementary_rational (i : x.I) (j : I) (u : Move (x i) a) (M : Matrix J I ℚ) :
    seq (elementary i j u) (rational a M) = ∑ k : J, M k j • elementary i k u := by
  rw [rational,map_sum,Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [Ne.symm h]
  · simp

theorem rational_elementary (M : Matrix J I ℚ) (j : J) (k : x.I) (u : Move a (x k)) :
    seq (rational a M) (elementary j k u) = ∑ i : I, M j i • elementary i k u := by
  rw [rational,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,LinearMap.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [h]
  · simp

theorem rational_mul (N : Matrix K J ℚ) (M : Matrix J I ℚ) :
    rational a (N * M) = seq (rational a M) (rational a N) := by
  apply hom_ext
  intro i
  rw [elementary_rational, ← seq_assoc, elementary_rational, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, elementary_rational, Finset.smul_sum,
    ← mul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext k
  rw [mul_comm]

def mixer (g : I.GLQ) : Hom (array I a) (array I a) :=
  rational a (Win.mat I g)

@[simp] theorem mixer_id : mixer a (.refl ℚ (I → ℚ)) = identity (array I a) := by
  classical
  rw [mixer,Win.mat_refl,rational_one]

theorem mixer_trans (g h : I.GLQ) :
    mixer a (g.trans h) = seq (mixer a g) (mixer a h) := by
  rw [mixer,Win.mat_trans,rational_mul]
  rfl

@[simp] theorem mixer_symm (g : I.GLQ) :
    seq (mixer a g) (mixer a g.symm) = identity _ := by rw [← mixer_trans]; simp
@[simp] theorem symm_mixer (g : I.GLQ) :
    seq (mixer a g.symm) (mixer a g) = identity _ := by rw [← mixer_trans]; simp

def mixerIso (g : I.GLQ) : (seed F).Iso (array I a) (array I a) where
  hom := mixer a g
  inv := mixer a g.symm
  hom_inv := symm_mixer ..
  inv_hom := mixer_symm ..

theorem has_mixer_transvection {i j : I} (h : i ≠ j) (r : ℚ) :
    ∃ g, mixer a g = identity (array I a) + r • elementary i j (Move.refl a) := by
  classical
  let g : I.GLQ :=
    { Win.act ℚ (Matrix.transvection j i r) with
      invFun := Win.act ℚ (Matrix.transvection j i (-r))
      left_inv := by
        intro x
        change Win.act ℚ _ (Win.act ℚ _ x) = x
        rw [← Win.act_mul, Matrix.transvection_mul_transvection_same j i (Ne.symm h)]
        simp [Win.act_one]
      right_inv := by
        intro x
        change Win.act ℚ _ (Win.act ℚ _ x) = x
        rw [← Win.act_mul, Matrix.transvection_mul_transvection_same j i (Ne.symm h)]
        simp [Win.act_one] }
  have gm : Win.mat I g = Matrix.transvection j i r :=
    Win.matrix_ext fun x => by rw [Win.act_rat_mat]; rfl
  exact ⟨g, by rw [mixer, gm, Matrix.transvection, rational_add, rational_one, rational_single]⟩

theorem outer_mat [DecidableEq J] (g : I.GLQ) (i i' : I) (j j' : J) :
    Win.mat (I.prod J) (Win.outer I J g) (i,j) (i',j') =
      if j = j' then Win.mat I g i i' else 0 := by
  classical
  rw [Win.mat_apply,Win.mat_apply]
  change g (fun k => (I.prod J).only (i',j') 1 0 (k,j)) i = _
  by_cases h : j = j'
  · subst j'
    simp [Slots.only]
    rfl
  · simp [Slots.only,h]
    exact congrFun (map_zero g) i

theorem mixer_outer (b : Atom F) (g : I.GLQ) :
    cross (mixer a g) (identity (array J b)) =
      mixer (a.mul b) (Win.outer I J g) := by
  classical
  rw [mixer,mixer,rational,rational,identity]
  have sp (f : I.prod J → Hom (array (I.prod J) (a.mul b)) (array (I.prod J) (a.mul b))) :
      ∑ p, f p = ∑ i : I, ∑ j : J, f (i,j) := Fintype.sum_prod_type _
  rw [map_sum cross, LinearMap.sum_apply, sp]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum _ (fun j => elementary j j _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum, LinearMap.sum_apply, sp]
  simp [outer_mat,ite_smul]

end Shape

open Shape

theorem Assign.run_rational (A : Assign F) (a : Atom F) (M : Matrix J I ℚ)
    (t : I → A.V a) :
    A.run (rational a M) t = Win.act _ M t := by
  classical
  ext j
  rw [rational,map_sum, LinearMap.sum_apply, Finset.sum_apply, Win.act_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single j]
  · simp [A.run_elementary]
  · intro k _ h
    simp [A.run_elementary,h]
  · simp

theorem Assign.run_mixer (A : Assign F) (a : Atom F) (g : I.GLQ) (t : I → A.V a) :
    A.run (mixer a g) t = Win.act _ (Win.mat I g) t := A.run_rational ..

end OAI.NumberTheory.BSD.C02.Mosaic
