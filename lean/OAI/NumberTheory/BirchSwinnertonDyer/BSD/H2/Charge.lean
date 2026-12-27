module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MaxDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.Cross

/-!
# Array charges

The charges of a system obey tensor and direct sum formulas.
These are also the tensor and direct sum formulas for test demand Q,
with tensor cross terms cancelling in Q.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology CategoryTheory MonoidalCategory

namespace BSD.H2
open CAT

theorem Solar.J_limit {X Y : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
    [CAT0 X] [IsCone X]
    [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y]
    (R : Solar X Y) (x : X) (z : Y) :
    Tendsto (fun t => pair (R (scale t x)) z / t) atTop (𝓝 (R.J x z)) := by
  have h : Tendsto (fun t : ℝ => (dist 0 z ^ 2 / 2) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h' := h.const_add (R.J x z)
  rw [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (le_div_iff₀' ht).mpr (R.J_le_pair ht.le ..)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [div_le_iff₀' ht,mul_add,mul_div_cancel₀ _ ht.ne']
    exact R.pair_le_J ht.le ..

variable {P : Places} {G : Rig} {A B C : G}


section Cross
variable {X : Raw G} [X.Geo]

theorem pair_ten_cross (x : X.pt A) (y : X.pt B) (x' y') :
    pair (x ⊗ₛ y) (x' ⊗ₛ y') =
      pair x x' + pair y y' + cross 0 x 0 y' + cross 0 y 0 x' := by
  rw [pair,pair,pair,norm_ten_sq,norm_ten_sq,dist_ten_sq,
    ← add_cross_left x 0 x' y y',cross_flip_left 0 x,
    ← add_cross_right 0 x y 0 y',cross_flip_right 0 x 0 y,
    ← add_cross_right 0 x' y 0 y',cross_flip_right 0 x' 0 y,
    cross_comm 0 y 0 x']
  ring

theorem cross_tenPow_left (x x' : X.pt A) (y y' : X.pt B) (n : ℕ) :
    cross (tenPow x n) (tenPow x' n) y y' = n * cross x x' y y' := by
  induction n with
  | zero => simp [tenPow_zero]
  | succ n ih => rw [tenPow_succ,tenPow_succ,cross_ten_left,ih,Nat.cast_succ,add_mul,one_mul]

theorem dist_sq_tenPow (x x' : X.pt A) (n : ℕ) :
    dist (tenPow x n) (tenPow x' n) ^ 2 =
      n * dist x x' ^ 2 + n * (n-1:ℝ) * cross x x' x x' := by
  induction n with
  | zero => simp [tenPow_zero]
  | succ n ih =>
    rw [tenPow_succ,tenPow_succ,dist_ten_sq,ih,cross_tenPow_left,Nat.cast_succ]
    ring

theorem pair_tenPow (x y : X.pt A) (n : ℕ) :
    pair (tenPow x n) (tenPow y n) = n * pair x y + n * (n-1:ℝ) * cross 0 x 0 y := by
  induction n with
  | zero => simp [tenPow_zero]
  | succ n ih =>
    rw [tenPow_succ,tenPow_succ,pair_ten_cross,ih,
      cross_comm 0 x 0 (tenPow y n),
      ← tenPow_zero_state X A,cross_tenPow_left,cross_tenPow_left,
      cross_comm 0 y 0 x,Nat.cast_succ]
    ring

end Cross

namespace System
variable (S : System P G) (v : P) (T : Finset P)

@[simp] theorem J_act (e : A ≅ B) (x : S.gen.pt A) (z : (S.loc v).pt A) :
    (S.solar B v).J (e ◃ x) (e ◃ z) = (S.solar A v).J x z := by
  apply tendsto_nhds_unique ((S.solar B v).J_limit ..)
  simpa only [solar_apply, ← Raw.act_scale,S.R_act,pair_act] using (S.solar A v).J_limit x z

theorem J_blk (s : SumFrame A B C)
    (x : S.gen.pt A) (y : S.gen.pt B)
    (z : (S.loc v).pt A) (w : (S.loc v).pt B) :
    (S.solar C v).J s⟬x,y⟭ s⟬z,w⟭ =
      share A B * (S.solar A v).J x z + share B A * (S.solar B v).J y w := by
  apply tendsto_nhds_unique ((S.solar C v).J_limit ..)
  apply ((((S.solar A v).J_limit x z).const_mul _).add
    (((S.solar B v).J_limit y w).const_mul _)).congr
  intro t
  rw [← Raw.blk_scale, solar_apply,solar_apply,solar_apply, S.R_blk, pair_blk]
  ring

theorem pair_R_ten (x : S.gen.pt A) (y : S.gen.pt B)
    (z : (S.loc v).pt A) (w : (S.loc v).pt B) :
    pair (S.R v x ⊗ₛ S.R v y) (z ⊗ₛ w) =
      pair (S.R v x) z + pair (S.R v y) w + vol x * vol w + vol y * vol z := by
  rw [pair_ten_cross, (S.pureMean_R v x).eq, (S.pureMean_R v y).eq,
    S.vol_R,S.vol_R,vol_zero,vol_zero,sub_zero,sub_zero]

theorem J_ten (x : S.gen.pt A) (y : S.gen.pt B)
    (z : (S.loc v).pt A) (w : (S.loc v).pt B) :
    (S.solar (A ⊗ B) v).J (x ⊗ₛ y) (z ⊗ₛ w) =
      (S.solar A v).J x z + (S.solar B v).J y w + vol x * vol w + vol y * vol z := by
  apply tendsto_nhds_unique ((S.solar _ v).J_limit ..)
  apply (((((S.solar A v).J_limit x z).add
    ((S.solar B v).J_limit y w)).add_const _).add_const _).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [← Raw.ten_scale, solar_apply,solar_apply,solar_apply, S.R_ten, S.pair_R_ten,
    vol_scale ht.le,vol_scale ht.le,add_div,add_div,add_div,mul_assoc t,mul_assoc t,
    mul_div_cancel_left₀ _ ht.ne',mul_div_cancel_left₀ _ ht.ne']

@[simp] theorem defect_act (e : A ≅ B) (x y : S.gen.pt A) :
    (S.solar B v).defect (e ◃ x) (e ◃ y) = (S.solar A v).defect x y := by
  simp [Solar.defect]

theorem defect_blk (s : SumFrame A B C)
    (x : S.gen.pt A) (y : S.gen.pt B) (z w) :
    (S.solar C v).defect s⟬x,y⟭ s⟬z,w⟭ =
      share A B * (S.solar A v).defect x z + share B A * (S.solar B v).defect y w := by
  simp only [Solar.defect, solar_apply, R_blk,J_blk,pair_blk]
  ring

@[simp] theorem defect_ten (x : S.gen.pt A) (y : S.gen.pt B) (z w) :
    (S.solar (A ⊗ B) v).defect (x ⊗ₛ y) (z ⊗ₛ w) =
      (S.solar A v).defect x z + (S.solar B v).defect y w := by
  simp only [Solar.defect, solar_apply,R_ten,J_ten,pair_ten,vol_R]
  ring

@[simp] theorem Q_act (e : A ≅ B) (x y : S.gen.pt A) :
    S.Q T (e ◃ x) (e ◃ y) = S.Q T x y := by simp [Q]

theorem Q_blk (s : SumFrame A B C)
    (x : S.gen.pt A) (y : S.gen.pt B) (z w) :
    S.Q T s⟬x,y⟭ s⟬z,w⟭ =
      share A B * S.Q T x z + share B A * S.Q T y w := by
  simp only [Q, Finset.mul_sum, ← Finset.sum_add_distrib, defect_blk]
  apply Finset.sum_congr rfl
  intros
  ring

@[simp] theorem Q_ten (x : S.gen.pt A) (y : S.gen.pt B) (z w) :
    S.Q T (x ⊗ₛ y) (z ⊗ₛ w) = S.Q T x z + S.Q T y w := by
  simp [Q,mul_add,Finset.sum_add_distrib]

@[simp] theorem Q_tenPow (x y : S.gen.pt A) (n : ℕ) :
    S.Q T (tenPow x n) (tenPow y n) = n * S.Q T x y := by
  induction n with
  | zero => simp [tenPow_zero]
  | succ n ih => rw [tenPow_succ,tenPow_succ,Q_ten,ih,Nat.cast_succ,add_mul,one_mul]

theorem Jsum_act (e : A ≅ B) (x : S.gen.pt A) (z : ∀ v, (S.loc v).pt A) :
    Jsum P.weight (S.solar B) T (fun v => e ◃ z v) (e ◃ x) =
      Jsum P.weight (S.solar A) T z x := by simp [Jsum]

theorem Jsum_blk (s : SumFrame A B C)
    (x : S.gen.pt A) (y : S.gen.pt B)
    (z : ∀ v, (S.loc v).pt A) (w : ∀ v, (S.loc v).pt B) :
    Jsum P.weight (S.solar C) T (fun v => s⟬z v,w v⟭) s⟬x,y⟭ =
      share A B * Jsum P.weight (S.solar A) T z x +
      share B A * Jsum P.weight (S.solar B) T w y := by
  simp only [Jsum,Finset.mul_sum,← Finset.sum_add_distrib,J_blk]
  apply Finset.sum_congr rfl
  intros
  ring

theorem Jsum_ten (x : S.gen.pt A) (y : S.gen.pt B)
    (z : ∀ v, (S.loc v).pt A) (w : ∀ v, (S.loc v).pt B) :
    Jsum P.weight (S.solar (A ⊗ B)) T (fun v => z v ⊗ₛ w v) (x ⊗ₛ y) =
      Jsum P.weight (S.solar A) T z x +
      Jsum P.weight (S.solar B) T w y +
      vol x * ∑ v ∈ T, P.weight v * vol (w v) +
      vol y * ∑ v ∈ T, P.weight v * vol (z v) := by
  simp only [Jsum,Finset.mul_sum,← Finset.sum_add_distrib,J_ten]
  apply Finset.sum_congr rfl
  intros
  ring

end System

variable {X : Raw G}

section Scale
variable [X.Geo] [X.Conical]

theorem tenPow_scale (t : ℝ) (x : X.pt A) (n : ℕ) :
    tenPow (scale t x) n = scale t (tenPow x n) := by
  induction n with
  | zero => simp [tenPow_zero]
  | succ n ih => rw [tenPow_succ,tenPow_succ,ih,Raw.ten_scale]

theorem Test.eval_rescale {t : ℝ} (ht : 0 ≤ t) (m : Test A) :
    (m.rescale t).eval X = scale t (m.eval X) :=
  (Test.naturality_id t (scale t)
    (fun A => by simp)
    (scale_shift ht)
    (fun e x => (Raw.act_scale ..).symm)
    (fun s x y => (Raw.blk_scale ..).symm)
    (fun x y => (Raw.ten_scale ..).symm) m).symm

end Scale

section Factor
variable [X.Geo] [X.Factor]

theorem dist_sq_tenPow_factor (x y : X.pt A) (n : ℕ) :
    dist (tenPow x n) (tenPow y n) ^ 2 =
      n * dist x y ^ 2 + n * (n-1:ℝ) * (vol x - vol y)^2 := by
  rw [dist_sq_tenPow,Raw.Factor.eq]
  ring

theorem thin_factor (x y : X.pt A) (n : ℕ) :
    ∃ t : ℝ, dist (tenPow x n) (shift t (tenPow y n)) ^ 2 ≤ dist x y ^ 2 * n := by
  refine ⟨n * (vol x - vol y), ?_⟩
  rw [dist_comm,dist_sq_shift,dist_sq_tenPow_factor,vol_tenPow,vol_tenPow,
    Raw.mass_eq,dist_comm y x]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (vol x - vol y))]

theorem norm_sq_tenPow_factor {x : X.pt A} (hx : vol x = 0) (n : ℕ) :
    dist 0 (tenPow x n) ^ 2 = n * dist 0 x ^ 2 := by
  rw [← tenPow_zero_state X A,dist_sq_tenPow_factor,hx,vol_zero]
  ring

end Factor
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
