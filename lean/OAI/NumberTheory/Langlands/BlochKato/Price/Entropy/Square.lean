module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Strike

/-!
# The square of two comparisons

A specialization of binary-factor comparison (price:entropy:compare)
sufficient for price:entropy:tails. Assumes the rectangle property at
product weights. We increase the 10 entry, starting with 01 already
equal to 00 (harmless on the measure side).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open MeasureTheory Set

def Model (H : (Bool → ℝ) → ℝ) (μ : Measure unitInterval) : Prop :=
  ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
    H (duo a b) = ∫ x : unitInterval, max a (b * (x : ℝ)) ∂μ

theorem Shape.exists_model {H : (Bool → ℝ) → ℝ} (h : Shape H) {d : ℝ}
    (lo : ∀ x ≤ 0, H (duo x 1) = H (duo 0 1))
    (hi : ∀ {x y}, 0 ≤ y → y ≤ x → H (duo x y) = x * d) :
    ∃ μ : Measure unitInterval, IsFiniteMeasure μ ∧ μ.real univ = d ∧ Model H μ := by
  have cv : ConvexOn ℝ univ (fun x => H (duo x 1)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb e
    dsimp
    rw [show duo (a * x + b * y) 1 = a • duo x 1 + b • duo y 1 by
      funext i; cases i <;> simp [e]]
    exact h.convex.2 (mem_univ _) (mem_univ _) ha hb e
  obtain ⟨μ, fin, mass, eq⟩ := strike cv (h.cont.comp (by fun_prop)) lo
    (fun _ hx => hi zero_le_one hx)
  refine ⟨μ, fin, mass, ?_⟩
  intro a b ha hb
  rcases hb.eq_or_lt with rfl|pos
  · rw [hi le_rfl ha]
    simp only [zero_mul, max_eq_left ha, integral_const, mass, smul_eq_mul]
    exact mul_comm ..
  have k : b * (a / b) = a := mul_div_cancel₀ _ pos.ne'
  calc
    _ = b * H (duo (a / b) 1) := by rw [← h.scale hb, duo_scale, k, mul_one]
    _ = _ := by rw [eq _ (by positivity), ← integral_const_mul]
                simp only [mul_max_of_nonneg _ _ hb, k]

lemma Model.dom {H μ} (m : Model H μ) {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    H (duo a b) = a * μ.real univ := by
  rw [m (hb.trans ha) hb]
  have k (x : unitInterval) : max a (b * (x : ℝ)) = a :=
    max_eq_left ((mul_le_of_le_one_right hb x.2.2).trans ha)
  simp only [k, integral_const, smul_eq_mul]
  exact mul_comm ..

def tile (a b c d : ℝ) : Bool × Bool → ℝ :=
  fun i => duo (duo a b) (duo c d) i.1 i.2

@[fun_prop] lemma tile_cont {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => tile (a x) (b x) (c x) (d x)) :=
  continuous_pi (by rintro ⟨_|_, _|_⟩; exact ha; exact hb; exact hc; exact hd)

private lemma tile_grid (a b c d) :
    grid (duo a c) (duo b d) = tile (a * b) (a * d) (c * b) (c * d) :=
  funext (by rintro ⟨_|_, _|_⟩ <;> rfl)

structure Square (A B : (Bool → ℝ) → ℝ) (C : (Bool × Bool → ℝ) → ℝ) : Prop where
  left : Shape A
  right : Shape B
  both : Shape C
  prod {z w} : 0 ≤ z → 0 ≤ w → C (grid z w) = A z * B w
  rect {z w x y} : 0 ≤ z → 0 ≤ w → Binary x → Binary y →
    change C (grid z w) (grid (z * x) (w * y)) =
      change A z (z * x) * change B w (w * y)

variable {A B : (Bool → ℝ) → ℝ} {C : (Bool × Bool → ℝ) → ℝ}

namespace Square

variable (s : Square A B C)
include s

theorem lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (A (duo a 1) - A (duo a 0)) * (B (duo b 1) - B (duo b 0)) ≤
      C (tile (a * b) 0 0 1) - A (duo a 0) * B (duo b 0) := by
  have h₁ : C (tile (a * b) 0 0 0) + C (tile (a * b) a b 0) ≤
      C (tile (a * b) a 0 0) + C (tile (a * b) 0 b 0) := by
    convert s.both.sub (tile (a * b) a 0 0) (tile (a * b) 0 b 0) using 3 <;>
      funext ⟨i, j⟩ <;> cases i <;> cases j <;> simp [tile, ha, hb]
  have h₂ : C (tile (a * b) 0 0 0) + C (tile (a * b) a b 1) ≤
      C (tile (a * b) a b 0) + C (tile (a * b) 0 0 1) := by
    convert s.both.sub (tile (a * b) a b 0) (tile (a * b) 0 0 1) using 3 <;>
      funext ⟨i, j⟩ <;> cases i <;> cases j <;> simp [tile, ha, hb]
  have aa := s.prod (duo_nn ha le_rfl) (duo_nn hb le_rfl)
  have ab := s.prod (duo_nn ha le_rfl) (duo_nn hb zero_le_one)
  have ba := s.prod (duo_nn ha zero_le_one) (duo_nn hb le_rfl)
  have bb := s.prod (duo_nn ha zero_le_one) (duo_nn hb zero_le_one)
  simp only [tile_grid, one_mul, mul_one, zero_mul, mul_zero] at aa ab ba bb
  linarith

private lemma rectangle {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    change C (tile a (a / t) t 1) (tile 0 0 1 0) =
      change A (duo (a / t) 1) (duo 0 1) * change B (duo t 1) (duo 1 0) := by
  have h := s.rect (duo_nn (div_nonneg ha ht.le) zero_le_one)
    (duo_nn ht.le zero_le_one)
    (show Binary (duo 0 1) by rintro (_|_) <;> simp)
    (show Binary (duo 1 0) by rintro (_|_) <;> simp)
  rw [tile_grid, div_mul_cancel₀ _ ht.ne', mul_one, one_mul, one_mul,
    show duo (a / t) 1 * duo 0 1 = duo 0 1 by funext i; cases i <;> simp,
    show duo t 1 * duo 1 0 = t • duo 1 0 by funext i; cases i <;> simp,
    show grid (duo 0 1) (t • duo 1 0) = t • tile 0 0 1 0 by
      funext ⟨i, j⟩; cases i <;> cases j <;> simp [tile, grid],
    s.both.change_scale _ ht.le, s.right.change_scale _ ht.le, mul_left_comm _ t] at h
  exact mul_left_cancel₀ ht.ne' h

private lemma move (a b t : ℝ) :
    RightD (fun u => C (tile a b (t + u) 1)) (change C (tile a b t 1) (tile 0 0 1 0)) := by
  have e (u : ℝ) : tile a b (t + u) 1 = tile a b t 1 + u • tile 0 0 1 0 := by
    funext ⟨i, j⟩; cases i <;> cases j <;> simp [tile]
  simp only [e]
  exact s.both.line ..

private lemma move_le {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Ioo 0 1) :
    change C (tile a (a / t) t 1) (tile 0 0 1 0) ≤
      change C (tile a a t 1) (tile 0 0 1 0) := by
  have le : a ≤ a / t :=
    (le_div_iff₀ ht.1).mpr (mul_le_of_le_one_right ha ht.2.le)
  refine rightD_le ((s.move _ _ _).const_add (C (tile a a t 1)))
    ((s.move _ _ _).add_const (C (tile a (a / t) t 1))) (by simp) ?_
  intro u hu
  have tu : t ≤ t + u := le_add_of_nonneg_right hu.le
  convert s.both.sub (tile a a (t + u) 1) (tile a (a / t) t 1) using 3 <;>
    funext ⟨i, j⟩ <;> cases i <;> cases j <;> simp [tile, le, tu]

variable {μ : Measure unitInterval} [IsFiniteMeasure μ]

private lemma threshold (m : Model A μ) {a : ℝ} (ha : 0 ≤ a) :
    change A (duo a 1) (duo 0 1) =
      ∫ x : unitInterval, if a ≤ (x : ℝ) then (x : ℝ) else 0 ∂μ := by
  have d := s.left.line (duo a 1) (duo 0 1)
  rw [← d.derivWithin (uniqueDiffWithinAt_Ioi _)]
  have eq t (ht : 0 ≤ t) :
      A (duo a 1 + t • duo 0 1) = ∫ x : unitInterval, max ((1 + t) * (x : ℝ)) a ∂μ := by
    rw [show duo a 1 + t • duo 0 1 = duo a (1 + t) by funext i; cases i <;> simp,
      m ha (by positivity)]
    simp only [max_comm a]
  refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_Ioi _)
  refine HasDerivWithinAt.congr
    (f := fun t => ∫ x : unitInterval, max ((1 + t) * (x : ℝ)) a ∂μ)
    ?_ (fun t ht => eq t (mem_Ioi.mp ht).le) (eq _ le_rfl)
  refine rightD_integral (by intro; fun_prop) ?_ 1 ?_
  · intro x
    have d₀ : RightD (fun t => (1 + t) * (x : ℝ)) x := by
      simpa using (((hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).const_add 1).mul_const (x : ℝ))
    simpa using rightD_cut (p := fun t => (1 + t) * (x : ℝ)) (F := id) a (by fun_prop)
      (fun _ _ le => mul_le_mul_of_nonneg_right (add_le_add le_rfl le) x.2.1) d₀
  · intro t ht x
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [← sub_mul, add_zero, add_sub_cancel_left, abs_of_nonneg (mul_nonneg ht.le x.2.1)]
    exact mul_le_mul_of_nonneg_left x.2.2 ht.le

private lemma center (m : Model A μ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    RightD (fun u => ∫ x : unitInterval,
      B (duo (max ((t + u) * (x : ℝ)) a) x) ∂μ)
      (change C (tile a (a / t) t 1) (tile 0 0 1 0)) := by
  rw [s.rectangle ha ht, s.threshold m (div_nonneg ha ht.le), ← integral_mul_const]
  have cb := s.right.cont
  refine rightD_integral (by intro; fun_prop) ?_ (B (duo 1 0)) ?_
  · intro x
    have e u : B (duo ((t + u) * (x : ℝ)) x) =
        (x : ℝ) * B (duo t 1 + u • duo 1 0) := by
      rw [← s.right.scale x.2.1]
      congr 1
      funext i; cases i <;> simp [mul_comm]
    simp only [ite_mul, zero_mul, div_le_iff₀' ht]
    have d := rightD_cut (p := fun u => (t + u) * (x : ℝ)) (F := fun v => B (duo v x)) a
      (by fun_prop) (fun _ _ le => mul_le_mul_of_nonneg_right (add_le_add le_rfl le) x.2.1)
      (d := (x : ℝ) * change B (duo t 1) (duo 1 0)) (by
        simp only [e]; exact (s.right.line ..).const_mul _)
    simpa using d
  · intro u hu x
    have mx : max ((t + 0) * (x : ℝ)) a ≤ max ((t + u) * (x : ℝ)) a :=
      max_le_max (mul_le_mul_of_nonneg_right (by linarith) x.2.1) le_rfl
    have mx' : max ((t + u) * (x : ℝ)) a ≤ u + max ((t + 0) * (x : ℝ)) a := by
      rw [add_max, add_zero, add_mul]
      refine max_le_max ?_ (le_add_of_nonneg_left hu.le)
      linarith [mul_le_of_le_one_right hu.le x.2.2]
    rw [abs_of_nonneg (sub_nonneg.mpr (s.right.mono (duo_le mx le_rfl))),
      ← s.right.scale hu.le, sub_le_iff_le_add]
    refine le_trans (s.right.mono ?_) (s.right.add ..)
    rintro (_|_) <;> simp
    simpa using mx'

variable {ν : Measure unitInterval}

theorem upper (m : Model A μ) (n : Model B ν) {a : ℝ} (ha : 0 ≤ a) :
    C (tile a 0 0 1) ≤ ∫ x : unitInterval, B (duo a x) ∂μ := by
  let g t := ∫ x : unitInterval, B (duo (max (t * (x : ℝ)) a) x) ∂μ
  have cg : Continuous g :=
    continuous_integral (by
      unfold Function.uncurry
      have := s.right.cont
      fun_prop)
  calc
    _ ≤ C (tile a a 0 1) := s.both.mono (by rintro ⟨_|_, _|_⟩ <;> simp [tile, ha])
    _ ≤ g 0 := by
      refine fence (f := fun t => C (tile a a t 1)) (s.both.cont.comp (by fun_prop))
        cg zero_le_one ?_ (fun t ht =>
          ⟨_, _, s.move .., s.center m ha ht.1, s.move_le ha ht⟩)
      have h := s.prod (duo_nn ha zero_le_one) (duo_nn zero_le_one zero_le_one)
      rw [tile_grid, mul_one, one_mul] at h
      rw [h, m ha zero_le_one, n.dom zero_le_one le_rfl, one_mul, ← integral_mul_const]
      have k (x : unitInterval) : B (duo (max (x : ℝ) a) x) =
          max a (x : ℝ) * ν.real univ := by
        rw [n.dom x.2.1 (le_max_left ..), max_comm]
      simp only [g, one_mul, k, le_refl]
    _ = _ := by simp only [g, zero_mul, max_eq_right ha]

theorem upper_tail [IsFiniteMeasure ν] (m : Model A μ) (n : Model B ν)
    {a : ℝ} (ha : 0 ≤ a) :
    C (tile a 0 0 1) - a * (μ.real univ * ν.real univ) ≤
      ∫ x : unitInterval, ∫ y : unitInterval, max ((x : ℝ) * (y : ℝ) - a) 0 ∂ν ∂μ := by
  have val : a * (μ.real univ * ν.real univ) =
      ∫ _ : unitInterval, ∫ _ : unitInterval, a ∂ν ∂μ := by
    rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul]
    ring
  refine (sub_le_sub (s.upper m n ha) val.ge).trans_eq ?_
  have cb := s.right.cont
  rw [← integral_sub (integrable (by fun_prop)) (integrable_const _)]
  congr 1
  funext x
  rw [n ha x.2.1, ← integral_sub (integrable (by fun_prop)) (integrable_const _)]
  congr 1
  funext y
  rw [← max_sub_sub_right, sub_self, max_comm]

end Square

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
