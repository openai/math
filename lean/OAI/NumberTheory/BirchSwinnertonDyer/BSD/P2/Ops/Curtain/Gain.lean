module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Curtain.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter BSD.SharedCat
open scoped Topology

/-!
# Adding operators on separate tensor factors

We add one square-zero summand at a time. Define the Boolean
invariant tracking associated-graded pieces of this construction.
-/

namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
variable {S D X Y Z : C}

set_option backward.isDefEq.respectTransparency false

/-- Adding an operator from S to D (zero on D). -/
def tri (e : S ⟶ D) : S ⊞ D ⟶ S ⊞ D :=
  biprod.fst ≫ e ≫ biprod.inr

variable [MonoidalCategory C]

/-- External sum of operators. -/
def join (u : X ⟶ X) (v : Y ⟶ Y) : X ⊗ Y ⟶ X ⊗ Y :=
  u ▷ Y + X ◁ v

/-- Object after adding n factors to Z. -/
def stage (S D : C) : ℕ → C → C
  | 0, Z => Z
  | n+1, Z => stage S D n (Z ⊗ (S ⊞ D))

/-- External sum with n copies of the square-zero operator. -/
def act (e : S ⟶ D) : (n : ℕ) → {Z : C} → (Z ⟶ Z) →
    (stage S D n Z ⟶ stage S D n Z)
  | 0, _, u => u
  | n+1, _, u => act e n (join u (tri e))

lemma len_stage [Length.Multiplicative C] (S D) (n : ℕ) (Z : C) :
    len (stage S D n Z) = len Z * (len S + len D) ^ n := by
  induction n generalizing Z with
  | zero => simp [stage]
  | succ n ih => rw [stage, ih, len_tensor_obj, len_biprod, pow_succ', mul_assoc]

omit [Length C]

lemma join_comm {u u' : X ⟶ X} {v v' : Y ⟶ Y}
    (hu : u ≫ u' = u' ≫ u) (hv : v ≫ v' = v' ≫ v) :
    join u v ≫ join u' v' = join u' v' ≫ join u v := by
  simp only [join, ← tensorHom_id, ← id_tensorHom, Preadditive.add_comp,
    Preadditive.comp_add, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [hu, hv]
  abel

lemma act_comm (e e' : S ⟶ D) (n : ℕ) {u u' : X ⟶ X} (hu : u ≫ u' = u' ≫ u) :
    act e n u ≫ act e' n u' = act e' n u' ≫ act e n u := by
  induction n generalizing X with
  | zero => exact hu
  | succ n ih =>
    unfold act
    exact ih (join_comm hu (by simp [tri]))

variable [TensorExact C]

lemma act_add (e e' : S ⟶ D) (n : ℕ) (u u' : X ⟶ X) :
    act (e + e') n (u + u') = act e n u + act e' n u' := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    unfold act
    rw [← ih]
    apply congrArg
    simp [tri, join]
    abel

variable [Linear ℚ C] {k : ℕ} {c : Cube k} {u : X ⟶ X}

namespace Frame

open scoped Classical

omit [MonoidalCategory C] [TensorExact C] in
lemma start (X : C) : Nonempty (Frame Cube.start (0 : X ⟶ X)) :=
  ⟨{ X := X
     ι := fun _ => 𝟙 _
     π := fun _ => 𝟙 _
     dual := by rintro ⟨⟩ ⟨⟩; simp
     total := by simp [Cube.start]
     entry := by simp [Cube.start] }⟩

private lemma scale (X Y : C) (q : ℚ) :
    (q • 𝟙 X) ⊗ₘ 𝟙 Y = q • 𝟙 (X ⊗ Y) := by
  simpa using! (tensorRight Y).map_smul q (𝟙 X)

lemma add_zero_factor (f : Frame c u) (Y : C) :
    Nonempty (Frame c (join u (0 : Y ⟶ Y))) := by
  refine ⟨⟨f.X ⊗ Y, fun i => f.ι i ▷ Y, fun i => f.π i ▷ Y, ?_, ?_, ?_⟩⟩
  · intro i j
    rw [← comp_whiskerRight, f.dual]
    split <;> simp
  · simp_rw [← comp_whiskerRight]
    rw [← sum_whiskerRight, f.total]
    simp
  · intro i j
    rw [join, MonoidalPreadditive.whiskerLeft_zero, add_zero, ← comp_whiskerRight,
      ← comp_whiskerRight, f.entry, ← tensorHom_id, scale]

lemma add_middle (f : Frame c u) (Y : C) :
    Nonempty (Frame c.double (join u (tri (𝟙 Y)))) := by
  let ι : c.I ⊕ c.I → (f.X ⊗ Y ⟶ X ⊗ (Y ⊞ Y)) :=
    Sum.elim (fun i => f.ι i ⊗ₘ biprod.inl) (fun i => f.ι i ⊗ₘ biprod.inr)
  let π : c.I ⊕ c.I → (X ⊗ (Y ⊞ Y) ⟶ f.X ⊗ Y) :=
    Sum.elim (fun i => f.π i ⊗ₘ biprod.fst) (fun i => f.π i ⊗ₘ biprod.snd)
  refine ⟨⟨f.X ⊗ Y, ι, π, ?_, ?_, ?_⟩⟩
  · rintro (i|i) (j|j) <;> by_cases h : i = j <;>
      simp [Cube.double, ι, π, tensorHom_comp_tensorHom, f.dual, h]
  · change ∑ i : c.I ⊕ c.I, π i ≫ ι i = _
    rw [Fintype.sum_sum_type]
    simp only [ι, π, Sum.elim_inl, Sum.elim_inr, tensorHom_comp_tensorHom]
    rw [← sum_tensor, ← sum_tensor, f.total, ← MonoidalPreadditive.tensor_add,
      biprod.total]
    simp
  · rintro (i|i) (j|j) <;>
      simp only [ι, π, Sum.elim_inl, Sum.elim_inr, join, ← tensorHom_id, ← id_tensorHom,
        Preadditive.add_comp, Preadditive.comp_add, tensorHom_comp_tensorHom,
        Category.id_comp, f.entry, f.dual]
      <;> simp [Cube.double, tri]
    · rw [← tensorHom_id, scale]
    · rw [Matrix.one_apply, eq_comm (a := i)]
      split <;> simp
    · rw [← tensorHom_id, scale]

end Frame
end BSD.P2.Ops.Curtain


namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
variable {S D X Y Z : C} {x : X ⟶ X} {y : Y ⟶ Y} {z : Z ⟶ Z}

set_option backward.isDefEq.respectTransparency false

/-- A short exact sequence with endomorphism.
We record exactness just by the length equation, besides mono/epi and zero. -/
def Step (x : X ⟶ X) (y : Y ⟶ Y) (z : Z ⟶ Z) : Prop :=
  ∃ (i : X ⟶ Y) (p : Y ⟶ Z),
  Mono i ∧ Epi p ∧ i ≫ p = 0 ∧ len Y = len X + len Z ∧
  i ≫ y = x ≫ i ∧ p ≫ z = y ≫ p

namespace Step

lemma kernel_le (s : Step x y z) :
    len (kernel y) ≤ len (kernel x) + len (kernel z) := by
  obtain ⟨i,p,hi,hp,hzero,hl,hi',hp'⟩ := s
  have : rk x + rk z ≤ rk y := by
    rw [← size_inf_add_rk_comp y p, ← hp', rk_epi_comp,
      ← rk_comp_mono x i, ← hi', ← size_imageSubobject]
    refine add_le_add (size_mono (le_inf (imageSubobject_comp_le ..)
      (Subobject.image_le_kernel_iff.mpr ?_))) le_rfl
    rw [hi', Category.assoc, hzero, comp_zero]
  linarith [len_kernel_add_rk x, len_kernel_add_rk y, len_kernel_add_rk z]

lemma upper (e : S ⟶ D) :
    Step (tri (factorThruImage e)) (tri e) (0 : cokernel e ⟶ cokernel e) := by
  refine ⟨biprod.map (𝟙 S) (image.ι e), biprod.snd ≫ cokernel.π e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · have h : image.ι e ≫ cokernel.π e = 0 := by
      rw [← cancel_epi (factorThruImage e), comp_zero, ← Category.assoc, image.fac,
        cokernel.condition]
    rw [biprod.map_snd_assoc, h, comp_zero]
  · rw [len_biprod, len_biprod, add_assoc, ← rk_eq_len_image,
      rk_add_len_cokernel]
  · simp [tri]
  · simp [tri]

lemma lower (e : S ⟶ D) :
    Step (0 : kernel e ⟶ kernel e) (tri (factorThruImage e)) (tri (𝟙 (image e))) := by
  have h : kernel.ι e ≫ factorThruImage e = 0 := by
    rw [← cancel_mono (image.ι e), zero_comp, Category.assoc, image.fac, kernel.condition]
  refine ⟨kernel.ι e ≫ biprod.inl, biprod.map (factorThruImage e) (𝟙 _),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · rw [Category.assoc, biprod.inl_map, ← Category.assoc, h, zero_comp]
  · rw [len_biprod, len_biprod, ← add_assoc, ← rk_eq_len_image,
      len_kernel_add_rk]
  · rw [tri, Category.assoc, biprod.inl_fst_assoc, ← Category.assoc, h, zero_comp, zero_comp]
  · simp [tri]

variable [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C] {W : C}

lemma left (s : Step x y z) (w : W ⟶ W) :
    Step (join w x) (join w y) (join w z) := by
  obtain ⟨i,p,hi,hp,hzero,hl,hi',hp'⟩ := s
  refine ⟨𝟙 W ⊗ₘ i, 𝟙 W ⊗ₘ p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · rw [tensorHom_comp_tensorHom, hzero]; simp
  · simp only [len_tensor_obj, hl, mul_add]
  all_goals
    simp only [join, ← tensorHom_id, ← id_tensorHom, Preadditive.comp_add,
      Preadditive.add_comp, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
    first | rw [hi'] | rw [hp']

lemma right (s : Step x y z) (w : W ⟶ W) :
    Step (join x w) (join y w) (join z w) := by
  obtain ⟨i,p,hi,hp,hzero,hl,hi',hp'⟩ := s
  refine ⟨i ⊗ₘ 𝟙 W, p ⊗ₘ 𝟙 W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · rw [tensorHom_comp_tensorHom, hzero]; simp
  · simp only [len_tensor_obj, hl, add_mul]
  all_goals
    simp only [join, ← tensorHom_id, ← id_tensorHom, Preadditive.comp_add,
      Preadditive.add_comp, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
    first | rw [hi'] | rw [hp']

lemma more (s : Step x y z) (e : S ⟶ D) (n : ℕ) :
    Step (act e n x) (act e n y) (act e n z) := by
  induction n generalizing X Y Z with
  | zero => exact s
  | succ n ih => exact ih (s.right (tri e))

end Step
end BSD.P2.Ops.Curtain


namespace BSD.P2.Ops.Curtain

def fraction (k : ℕ) : ℝ := k.choose (k / 2) / 2 ^ k

private lemma even_step (n : ℕ) :
    (2 * (n+1 : ℝ)) * fraction (2*(n+1)) = (2*n+1 : ℝ) * fraction (2*n) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  simp only [fraction, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    ← Nat.centralBinom_eq_two_mul_choose]
  rw [mul_add 2 n, mul_one, pow_add]
  field_simp
  linarith

private lemma odd_pair (n : ℕ) :
    fraction (2*n + 1) = fraction (2*(n+1)) := by
  have h := Nat.choose_symm (by omega : n ≤ 2*n+1)
  rw [show 2*n+1-n = n+1 by omega] at h
  rw [fraction, fraction, show (2*n+1)/2 = n by omega,
    show 2*(n+1)/2 = n+1 by omega, show 2*(n+1) = 2*n+1+1 by omega,
    Nat.choose_succ_succ, h, pow_succ _ (2*n+1)]
  push_cast
  ring

private lemma fraction_sq (k : ℕ) : (k + 1 : ℝ) * fraction k ^ 2 ≤ 1 := by
  have even_bound (n : ℕ) : (2*n+1 : ℝ) * fraction (2*n) ^ 2 ≤ 1 := by
    induction n with
    | zero => simp [fraction]
    | succ n ih =>
      push_cast
      apply le_of_mul_le_mul_right _ (show 0 < (2*(n+1 : ℝ))^2 by positivity)
      have h := congrArg (fun x : ℝ => x ^ 2) (even_step n)
      linear_combination
        (2*(n+1)+1) * h + ((2*(n+1)+1) * (2*n+1)) * ih
  obtain ⟨n, rfl | rfl⟩ : ∃ n, k = 2*n ∨ k = 2*n+1 := ⟨k/2, by omega⟩
  · push_cast
    exact even_bound _
  · rw [odd_pair]
    refine le_trans ?_ (even_bound (n+1))
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Expectation with k successes in hand and n more trials. -/
def expect (p : ℝ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => g k
  | n+1, k => p * expect p g n (k+1) + (1-p) * expect p g n k

private lemma quad (p a b c : ℝ) (n k : ℕ) :
    expect p (fun t => a + b * (t - c)^2) n k =
      a + b * ((k + n*p - c)^2 + n*p*(1-p)) := by
  induction n generalizing k with
  | zero => simp [expect]
  | succ n ih => rw [expect, ih, ih]; push_cast; ring

private lemma mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {g h : ℕ → ℝ} (le : ∀ k, g k ≤ h k) (n k : ℕ) :
    expect p g n k ≤ expect p h n k := by
  induction n generalizing k with
  | zero => exact le k
  | succ n ih =>
    rw [expect, expect]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hp)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp'))

private lemma majorize {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ)
    (big : 2 / δ^2 ≤ μ) (k : ℕ) :
    fraction k ≤ δ + (4 / μ^2) * (k - μ)^2 := by
  rcases lt_or_ge (k : ℝ) (μ/2) with hk | hk
  · calc
      _ ≤ 1 := by
        have := fraction_sq k
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (fraction k))]
      _ ≤ (4 / μ^2) * (k - μ)^2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      _ ≤ _ := le_add_of_nonneg_left hδ.le
  · refine le_trans (b := δ) ?_ (le_add_of_nonneg_right (by positivity))
    rw [div_le_iff₀ (by positivity)] at big
    have hs : fraction k ^ 2 ≤ δ ^ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) + 1 by positivity)
      nlinarith [fraction_sq k]
    nlinarith

def threshold (ε : ℝ) := max (2 / (ε/2)^2) (4 / (ε/2))

lemma threshold_pos {ε : ℝ} (hε : 0 < ε) : 0 < threshold ε := by
  unfold threshold
  positivity

lemma expect_le {p ε : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hε : 0 < ε)
    {n : ℕ} (big : threshold ε ≤ n * p) :
    expect p fraction n 0 ≤ ε := by
  have h := (threshold_pos hε).trans_le big
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp big
  refine (mono hp hp' (majorize (half_pos hε) h h₁) n 0).trans ?_
  rw [quad, Nat.cast_zero, zero_add, sub_self, zero_pow (by decide), zero_add]
  have hr : 4 / (n * p) ≤ ε/2 := by
    rw [div_le_iff₀ h, mul_comm]
    exact (div_le_iff₀ (half_pos hε)).mp h₂
  refine le_trans (add_le_add (le_refl _) (show _ ≤ ε/2 from ?_)) (by linarith)
  refine le_trans ?_ hr
  rw [← mul_assoc, show 4 / (n * p)^2 * (n * p) = 4 / (n * p) by
    rw [sq, ← div_div, div_mul_cancel₀ _ h.ne']]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

end BSD.P2.Ops.Curtain


namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
variable [Linear ℚ C] [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]
variable {S D : C} (e : S ⟶ D)

set_option backward.isDefEq.respectTransparency false

def chance : ℝ := 2 * rk e / (len S + len D)

private lemma bound (pos : 0 < len S + len D) (n : ℕ) {Z : C} {u : Z ⟶ Z}
    {k : ℕ} {c : Cube k} (f : Frame c u) :
    len (kernel (act e n u)) ≤
      len Z * (len S + len D)^n * expect (chance e) fraction n k := by
  induction n generalizing Z k with
  | zero =>
    change len (kernel u) ≤ _
    rw [pow_zero, mul_one, f.nullity]
    exact le_rfl
  | succ n ih =>
    obtain ⟨lo⟩ := f.add_zero_factor (kernel e)
    obtain ⟨mid⟩ := f.add_middle (image e)
    obtain ⟨hi⟩ := f.add_zero_factor (cokernel e)
    refine le_trans (((Step.upper e).left u).more e n).kernel_le ?_
    refine le_trans (add_le_add
      ((((Step.lower e).left u).more e n).kernel_le.trans (add_le_add (ih lo) (ih mid)))
      (ih hi)) ?_
    rw [len_tensor_obj, len_tensor_obj, len_tensor_obj, len_biprod, ← rk_eq_len_image,
      pow_succ, expect]
    have h : chance e * (len S + len D) = 2 * rk e := div_mul_cancel₀ _ pos.ne'
    rw [eq_sub_iff_add_eq.mpr (len_kernel_add_rk e),
      show len (cokernel e) = len D - rk e by linarith [rk_add_len_cokernel e]]
    generalize (len S + len D)^n = a, expect (chance e) fraction n k = b,
      expect (chance e) fraction n (k+1) = d
    apply le_of_eq
    linear_combination (a * len Z * (b - d)) * h

def power (S D : C) (n : ℕ) : C := stage S D n (𝟙_ C)

def amp (n : ℕ) : power S D n ⟶ power S D n :=
  act e n (0 : 𝟙_ C ⟶ 𝟙_ C)

omit [Linear ℚ C] [TensorExact C] in
lemma len_power (S D : C) (n : ℕ) : len (power S D n) = (len S + len D)^n := by
  rw [power, len_stage, len_unit, one_mul]

lemma gain {ε : ℝ} (hε : 0 < ε) (pos : 0 < len S + len D) (n : ℕ)
    (big : threshold ε ≤ n * chance e) :
    len (kernel (amp e n)) ≤ len (power S D n) * ε := by
  obtain ⟨f⟩ := Frame.start (𝟙_ C)
  refine (bound e pos n f).trans ?_
  rw [len_unit, one_mul, ← len_power]
  refine mul_le_mul_of_nonneg_left (expect_le ?_ ?_ hε big) (len_nonneg _)
  · exact div_nonneg (mul_nonneg (by norm_num) (rk_nonneg _)) pos.le
  · rw [chance, div_le_one pos]
    linarith [rk_le_len_source e, rk_le_len_target e]

end BSD.P2.Ops.Curtain

end OAI.NumberTheory.BirchSwinnertonDyer
