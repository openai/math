module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeCore
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Algebra estimates on cubes

A discrete product rule (`cdif_bilinear`) and its consequences: bounded bilinear
operations and lossless solution of linear equations in cube norm. The latter
requires a *vertexwise* estimate on the inverse (`Box.N_solve_le`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false
@[expose] public section

noncomputable section

section

open Finset

private theorem conv {G : Type*} [AddCommMonoid G] (m : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → G) :
    ∑ s ∈ m.powerset, ∑ t ∈ s.powerset, f t (s \ t) =
      ∑ t ∈ m.powerset, ∑ u ∈ (m \ t).powerset, f t u := by
  rw [sum_comm' (s' := fun t => m.powerset.filter (t ⊆ ·)) (t' := m.powerset)]
  · apply sum_congr rfl
    intro t ht
    rw [mem_powerset] at ht
    apply sum_bij' (fun s _ => s \ t) (fun u _ => t ∪ u)
    · intro s hs
      exact mem_powerset.mpr (sdiff_subset_sdiff
        (mem_powerset.mp (mem_filter.mp hs).1) Subset.rfl)
    · intro u hu
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset ht
        ((mem_powerset.mp hu).trans sdiff_subset)), subset_union_left⟩
    · exact fun s hs => union_sdiff_of_subset (mem_filter.mp hs).2
    · exact fun u hu =>
        union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.mp hu))
    · intros; rfl
  · intro s t
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h, h.2.trans h.1⟩, And.left⟩

variable {E F G : Type*}

section

variable [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]

structure Biadditive (f : E → F → G) : Prop where
  left : ∀ x x' y, f (x + x') y = f x y + f x' y
  right : ∀ x y y', f x (y + y') = f x y + f x y'

private theorem sum_apply {ι : Type*} {f : E → G}
    (h : ∀ x y, f (x + y) = f x + f y) (s : Finset ι) (x : ι → E) :
    ∑ i ∈ s, f (x i) = f (∑ i ∈ s, x i) :=
  (map_sum (AddMonoidHom.mk' f h) x s).symm

/-- Discrete product rule. -/
theorem cdif_bilinear {f : E → F → G} (hf : Biadditive f)
    (s : Finset ℕ) (x : Cu E) (y : Cu F) :
    cdif s (f x y) =
      ∑ t ∈ s.powerset, f (cdif t x) (cdif (s \ t) (cshift t y)) := by
  apply cdif_eq_of_sum (fun s => ∑ t ∈ s.powerset,
    f (cdif t x) (cdif (s \ t) (cshift t y)))
  intro r _
  rw [conv r (fun t u => f (cdif t x) (cdif u (cshift t y)))]
  calc
    _ = ∑ t ∈ r.powerset, f (cdif t x) (vertex r y) := by
      apply sum_congr rfl
      intro t ht
      rw [sum_apply (hf.right _), sum_cdif, vertex_cshift,
          sdiff_union_of_subset (mem_powerset.mp ht)]
    _ = _ := by
      rw [sum_apply (f := fun x => f x _) (fun x y => hf.left x y _), sum_cdif]; rfl

end

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable {C K : ℝ}

namespace Box

variable (b : Box)

theorem N_le_mul_of_cdif {x : Cu E} {y : Cu F}
    (h : ∀ s ⊆ b.axes, ‖cdif s x‖ ≤ C * ‖cdif s y‖) : b.N x ≤ C * b.N y := by
  unfold N
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h s (mem_powerset.mp hs)) (b.step_nonneg s)

theorem osc_le_mul_of_cdif {x : Cu E} {y : Cu F}
    (h : ∀ s ⊆ b.axes, s.Nonempty → ‖cdif s x‖ ≤ C * ‖cdif s y‖) :
    b.osc x ≤ C * b.osc y := by
  unfold osc
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  rw [← mul_div_assoc]
  obtain ⟨hne, hs⟩ := mem_erase.mp hs
  exact div_le_div_of_nonneg_right (h s (mem_powerset.mp hs)
    (nonempty_iff_ne_empty.mpr hne)) (b.step_nonneg s)

theorem N_map_le {A : Type*} [FunLike A E F] [AddMonoidHomClass A E F] (f : A)
    (h : ∀ v, ‖f v‖ ≤ C * ‖v‖) (x : Cu E) : b.N (f x) ≤ C * b.N x :=
  b.N_le_mul_of_cdif fun s _ => by rw [← map_cdif]; exact h _

theorem osc_map_le {A : Type*} [FunLike A E F] [AddMonoidHomClass A E F] (f : A)
    (h : ∀ v, ‖f v‖ ≤ C * ‖v‖) (x : Cu E) : b.osc (f x) ≤ C * b.osc x :=
  b.osc_le_mul_of_cdif fun s _ _ => by rw [← map_cdif]; exact h _

theorem N_map_le' {A : Type*} [FunLike A E F] [AddMonoidHomClass A E F] (f : A)
    (h : ∀ v, ‖f v‖ ≤ ‖v‖) (x : Cu E) : b.N (f x) ≤ b.N x := by
  simpa only [one_mul] using b.N_map_le (C := 1) f
    (fun v => by simpa only [one_mul] using h v) x

theorem osc_map_le' {A : Type*} [FunLike A E F] [AddMonoidHomClass A E F] (f : A)
    (h : ∀ v, ‖f v‖ ≤ ‖v‖) (x : Cu E) : b.osc (f x) ≤ b.osc x := by
  simpa only [one_mul] using b.osc_map_le (C := 1) f
    (fun v => by simpa only [one_mul] using h v) x

theorem N_sum_le {ι : Type*} (s : Finset ι) (x : Cu (ι → E)) :
    b.N (∑ i ∈ s, x i) ≤ ∑ i ∈ s, b.N (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (b.N_add_le ..).trans (add_le_add le_rfl ih)

theorem osc_sum_le {ι : Type*} (s : Finset ι) (x : Cu (ι → E)) :
    b.osc (∑ i ∈ s, x i) ≤ ∑ i ∈ s, b.osc (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (b.osc_add_le ..).trans (add_le_add le_rfl ih)

/-! ## Bilinear operations -/

variable {f : E → F → G}

theorem N_bilinear_faces (hf : Biadditive f)
    (h : ∀ x y, ‖f x y‖ ≤ C * (‖x‖ * ‖y‖)) (x : Cu E) (y : Cu F) :
    b.N (f x y) ≤ C * ∑ t ∈ b.axes.powerset, ‖cdif t x‖ / b.step t *
      (b.withAxes (b.axes \ t)).N (cshift t y) := by
  simp only [N, axes_withAxes, step_withAxes, mul_sum]
  rw [← conv b.axes (fun t u => C * (‖cdif t x‖ / b.step t *
    (‖cdif u (cshift t y)‖ / b.step u)))]
  apply sum_le_sum
  intro s _
  rw [cdif_bilinear hf]
  refine (div_le_div_of_nonneg_right (norm_sum_le ..) (b.step_nonneg s)).trans ?_
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro t ht
  rw [← div_eq_mul_inv, div_mul_div_comm, step_mul_sdiff _ (mem_powerset.mp ht), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h ..) (b.step_nonneg s)

private theorem N_bilinear_aux (hf : Biadditive f)
    (h : ∀ x y, ‖f x y‖ ≤ C * (‖x‖ * ‖y‖)) (hC : 0 ≤ C)
    (x : Cu E) (y : Cu F) (R : ℝ)
    (hy : ∀ t ⊆ b.axes, cdif t x ≠ 0 →
      (b.withAxes (b.axes \ t)).N (cshift t y) ≤ R) :
    b.N (f x y) ≤ C * (b.N x * R) := by
  refine (b.N_bilinear_faces hf h x y).trans (mul_le_mul_of_nonneg_left ?_ hC)
  conv_rhs => unfold N; rw [sum_mul]
  apply sum_le_sum
  intro t ht
  by_cases h0 : cdif t x = 0
  · simp [h0]
  exact mul_le_mul_of_nonneg_left (hy t (mem_powerset.mp ht) h0)
    (div_nonneg (norm_nonneg _) (b.step_nonneg t))

theorem N_bilinear_le (hf : Biadditive f) (hC : 0 ≤ C)
    (h : ∀ x y, ‖f x y‖ ≤ C * (‖x‖ * ‖y‖)) (x : Cu E) (y : Cu F) :
    b.N (f x y) ≤ C * (b.N x * b.N y) :=
  b.N_bilinear_aux hf h hC x y _ (fun _ ht _ =>
    (b.N_withAxes_le sdiff_subset _).trans (b.N_cshift_le ht y))

private theorem bilinear_split (hf : Biadditive f) (x x₀ : E) (y : F) :
    f x y = f (x - x₀) y + f x₀ y := by
  rw [← hf.left, sub_add_cancel]

theorem osc_bilinear_le (hf : Biadditive f) (hC : 0 ≤ C)
    (h : ∀ x y, ‖f x y‖ ≤ C * (‖x‖ * ‖y‖)) (x : Cu E) (y : Cu F) :
    b.osc (f x y) ≤ C * (b.osc x * b.N y + b.N x * b.osc y) := by
  let x₀ := vertex ∅ x
  rw [b.osc_congr (y := f (x - x₀) y + f x₀ y)
    (fun _ _ => bilinear_split hf x x₀ y), mul_add]
  refine (b.osc_add_le ..).trans (add_le_add ?_ ?_)
  · rw [← b.N_sub_vertex x]
    exact (b.osc_le_N _).trans (b.N_bilinear_le hf hC h (x - x₀) y)
  · rw [← mul_assoc]
    exact b.osc_map_le (AddMonoidHom.mk' (f x₀) (hf.right x₀)) (fun v => by
      rw [mul_assoc]
      exact (h x₀ v).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (b.vertex_le (empty_subset _) x) (norm_nonneg v)) hC)) y

theorem N_bilinear_le' (hf : Biadditive f)
    (h : ∀ x y, ‖f x y‖ ≤ ‖x‖ * ‖y‖) (x : Cu E) (y : Cu F) :
    b.N (f x y) ≤ b.N x * b.N y := by
  simpa only [one_mul] using b.N_bilinear_le hf zero_le_one
    (fun u v => by simpa only [one_mul] using h u v) x y

theorem osc_bilinear_le' (hf : Biadditive f)
    (h : ∀ x y, ‖f x y‖ ≤ ‖x‖ * ‖y‖) (x : Cu E) (y : Cu F) :
    b.osc (f x y) ≤ b.osc x * b.N y + b.N x * b.osc y := by
  simpa only [one_mul] using b.osc_bilinear_le hf zero_le_one
    (fun u v => by simpa only [one_mul] using h u v) x y

/-! ## Linear solution -/

theorem N_solve_step (hf : Biadditive f) (hC : 0 ≤ C)
    (h : ∀ x y, ‖f x y‖ ≤ C * (‖x‖ * ‖y‖)) (hK : 0 ≤ K)
    (x : Cu E) (y : Cu F) (ha : ∀ v, ‖v‖ ≤ K * ‖f (vertex ∅ x) v‖)
    (R : ℝ) (hy : ∀ t ⊆ b.axes, t.Nonempty →
      (b.withAxes (b.axes \ t)).N (cshift t y) ≤ R) :
    b.N y ≤ K * b.N (f x y) + K * C * b.osc x * R := by
  let x₀ := vertex ∅ x
  calc
    _ ≤ K * b.N (f x₀ y) := b.N_le_mul_of_cdif fun s _ => by
        rw [← (show f x₀ (cdif s y) = cdif s (f x₀ y) from
          map_cdif (AddMonoidHom.mk' _ (hf.right x₀)) s y)]
        exact ha _
    _ ≤ K * (b.N (f x y) + C * (b.osc x * R)) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [b.N_congr (y := f x y - f (x - x₀) y) (fun _ _ =>
          eq_sub_of_add_eq' (bilinear_split hf x x₀ y).symm), ← N_sub_vertex]
        refine (b.N_sub_le ..).trans (add_le_add le_rfl
          (b.N_bilinear_aux hf h hC (x - x₀) y R (fun t ht hn =>
            hy t ht (nonempty_iff_ne_empty.mpr ?_))))
        rintro rfl
        simp [x₀, vertex] at hn
    _ = _ := by rw [mul_add]; simp only [mul_assoc]

/-- Quantitative linear solution bound from vertexwise estimates. -/
theorem N_solve_le (hf : Biadditive f) (hC : 0 ≤ C)
    (h : ∀ x y, ‖f x y‖ ≤ C * (‖x‖ * ‖y‖)) (hK : 0 ≤ K)
    (x : Cu E) (y : Cu F) (ha : b.At (∀ v, ‖v‖ ≤ K * ‖f x v‖)) :
    b.N y ≤ (1 + K * C * b.osc x) ^ b.dim * (K * b.N (f x y)) := by
  suffices ∀ n, b.dim ≤ n → b.N y ≤
      (1 + K * C * b.osc x) ^ n * (K * b.N (f x y)) from this _ le_rfl
  intro n
  induction n generalizing b x y with
  | zero =>
    intro hn
    have he : b.axes = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [pow_zero, one_mul, N_empty b he, N_empty b he]
    exact ha.vertex (empty_subset _) (vertex ∅ y)
  | succ n ih =>
    intro hn
    have hKC := mul_nonneg hK hC
    let p := 1 + K * C * b.osc x
    let Z := K * b.N (f x y)
    have hp : 1 ≤ p := le_add_of_nonneg_right (mul_nonneg hKC (b.osc_nonneg x))
    have hZ : 0 ≤ Z := mul_nonneg hK (b.N_nonneg _)
    refine (b.N_solve_step hf hC h hK x y
      (ha.vertex (empty_subset _)) (p ^ n * Z) ?_).trans ?_
    · intro t ht hne
      let c := b.withAxes (b.axes \ t)
      have hc : c.dim ≤ n := by
        change (b.axes \ t).card ≤ n
        rw [card_sdiff_of_subset ht]
        exact Nat.sub_le_iff_le_add.mpr (hn.trans (Nat.add_le_add_left hne.card_pos n))
      refine (ih c (cshift t x) (cshift t y)
        ((ha.shift ht).subset sdiff_subset) hc).trans ?_
      refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left ?_ hK)
        (mul_nonneg hK (c.N_nonneg _)) (pow_nonneg (zero_le_one.trans hp) _)
      · refine pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hKC (c.osc_nonneg _)))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hKC)) _
        exact (b.osc_withAxes_le sdiff_subset _).trans (b.osc_cshift_le ht x)
      · exact (b.N_withAxes_le sdiff_subset _).trans (b.N_cshift_le ht (f x y))
    · conv_rhs => rw [pow_succ', mul_assoc, add_mul, one_mul]
      exact add_le_add (le_mul_of_one_le_left hZ (one_le_pow₀ hp)) le_rfl

theorem N_solve_le' (hf : Biadditive f) (h : ∀ x y, ‖f x y‖ ≤ ‖x‖ * ‖y‖)
    (hK : 0 ≤ K) (x : Cu E) (y : Cu F) (ha : b.At (∀ v, ‖v‖ ≤ K * ‖f x v‖)) :
    b.N y ≤ (1 + K * b.osc x) ^ b.dim * (K * b.N (f x y)) := by
  simpa only [mul_one] using b.N_solve_le hf zero_le_one
    (fun u v => by simpa only [one_mul] using h u v) hK x y ha

theorem osc_solve_le (hf : Biadditive f) (hC : 0 ≤ C)
    (h : ∀ x y, ‖f x y‖ ≤ C * (‖x‖ * ‖y‖)) (hK : 0 ≤ K)
    (x : Cu E) (y : Cu F) (ha : ∀ v, ‖v‖ ≤ K * ‖f (vertex ∅ x) v‖) :
    b.osc y ≤ K * (b.osc (f x y) + C * (b.osc x * b.N y)) := by
  let x₀ := vertex ∅ x
  calc
    _ ≤ K * b.osc (f x₀ y) := b.osc_le_mul_of_cdif fun s _ _ => by
        rw [← (show f x₀ (cdif s y) = cdif s (f x₀ y) from
          map_cdif (AddMonoidHom.mk' _ (hf.right x₀)) s y)]
        exact ha _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [b.osc_congr (y := f x y - f (x - x₀) y) (fun _ _ =>
          eq_sub_of_add_eq' (bilinear_split hf x x₀ y).symm),
          ← b.N_sub_vertex x]
        exact (b.osc_sub_le ..).trans (add_le_add le_rfl
          ((b.osc_le_N _).trans (b.N_bilinear_le hf hC h (x - x₀) y)))

theorem osc_solve_le' (hf : Biadditive f) (h : ∀ x y, ‖f x y‖ ≤ ‖x‖ * ‖y‖)
    (hK : 0 ≤ K) (x : Cu E) (y : Cu F) (ha : ∀ v, ‖v‖ ≤ K * ‖f (vertex ∅ x) v‖) :
    b.osc y ≤ K * (b.osc (f x y) + b.osc x * b.N y) := by
  simpa only [one_mul] using b.osc_solve_le hf zero_le_one
    (fun u v => by simpa only [one_mul] using h u v) hK x y ha

end Box

/-! ## Multiplication -/

variable {R : Type*} (b : Box)

theorem biadditive_mul [NonUnitalNonAssocRing R] : Biadditive (fun x y : R => x * y) :=
  ⟨add_mul, mul_add⟩

theorem cdif_mul [NonUnitalNonAssocRing R] (s : Finset ℕ) (x y : Cu R) :
    cdif s (x * y) =
      ∑ t ∈ s.powerset, cdif t x * cdif (s \ t) (cshift t y) :=
  cdif_bilinear biadditive_mul s x y

namespace Box

theorem N_mul_le [NonUnitalSeminormedRing R] (x y : Cu R) :
    b.N (x * y) ≤ b.N x * b.N y :=
  b.N_bilinear_le' biadditive_mul norm_mul_le x y

theorem osc_mul_le [NonUnitalSeminormedRing R] (x y : Cu R) :
    b.osc (x * y) ≤ b.osc x * b.N y + b.N x * b.osc y :=
  b.osc_bilinear_le' biadditive_mul norm_mul_le x y

section

variable [SeminormedRing R] [NormOneClass R]

theorem N_pow_le (x : Cu R) (n : ℕ) : b.N (x ^ n) ≤ b.N x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    exact (b.N_mul_le ..).trans (mul_le_mul_of_nonneg_right ih (b.N_nonneg _))

theorem osc_pow_le (x : Cu R) (n : ℕ) :
    b.osc (x ^ n) ≤ n * b.N x ^ (n - 1) * b.osc x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _|n
    · simp
    calc
      _ ≤ b.osc (x ^ (n+1)) * b.N x + b.N (x ^ (n+1)) * b.osc x := by
          simpa only [pow_succ] using b.osc_mul_le (x ^ (n+1)) x
      _ ≤ _ := by
          rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul]
          refine add_le_add ((mul_le_mul_of_nonneg_right ih (b.N_nonneg _)).trans ?_)
            (mul_le_mul_of_nonneg_right (b.N_pow_le ..) (b.osc_nonneg _))
          rw [Nat.add_sub_cancel, mul_right_comm, pow_succ, mul_assoc _ _ (b.N x)]

end

theorem N_prod_le [SeminormedCommRing R] [NormOneClass R] {ι : Type*}
    (s : Finset ι) (x : Cu (ι → R)) :
    b.N (∏ i ∈ s, x i) ≤ ∏ i ∈ s, b.N (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (b.N_mul_le ..).trans (mul_le_mul_of_nonneg_left ih (b.N_nonneg _))

section

variable [NormedDivisionRing R] {x : Cu R}

private theorem mul_aux {x : R} (h : 1 ≤ K * ‖x‖) (v : R) :
    ‖v‖ ≤ K * ‖x * v‖ := by
  rw [norm_mul, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) h

private theorem inv_aux (h : b.At (1 ≤ K * ‖x‖)) :
    b.At (x * x⁻¹ = 1) := by
  intro _ hs
  refine mul_inv_cancel₀ (fun hx => ?_)
  have : 1 ≤ K * ‖x‖ := h hs
  simp [hx] at this
  exact not_le_of_gt zero_lt_one this

theorem N_inv_le (hK : 0 ≤ K) (h : b.At (1 ≤ K * ‖x‖)) :
    b.N (x⁻¹) ≤ (1 + K * b.osc x) ^ b.dim * K := by
  have H := b.N_solve_le' biadditive_mul norm_mul_le hK x (x⁻¹)
    (fun _ hs => mul_aux (h hs))
  rwa [b.N_congr (b.inv_aux h), N_const, norm_one, mul_one] at H

theorem osc_inv_le (hK : 0 ≤ K) (h : b.At (1 ≤ K * ‖x‖)) :
    b.osc (x⁻¹) ≤ K * b.osc x * b.N (x⁻¹) := by
  have H := b.osc_solve_le' biadditive_mul norm_mul_le hK x (x⁻¹)
    (mul_aux (h.vertex (empty_subset _)))
  rwa [b.osc_congr (b.inv_aux h), osc_const, zero_add, ← mul_assoc] at H

end

end Box

/-! ## Scalar action -/

theorem biadditive_smul {M : Type*} [AddCommGroup M] [Ring R] [Module R M] :
    Biadditive (fun (x : R) (y : M) => x • y) :=
  ⟨add_smul, smul_add⟩

theorem cdif_smul {M : Type*} [AddCommGroup M] [Ring R] [Module R M]
    (s : Finset ℕ) (x : Cu R) (y : Cu M) :
    cdif s (x • y) =
      ∑ t ∈ s.powerset, cdif t x • cdif (s \ t) (cshift t y) :=
  cdif_bilinear biadditive_smul s x y

namespace Box

section

variable [SeminormedRing R] [Module R E] [IsBoundedSMul R E]

theorem N_smul_le (x : Cu R) (y : Cu E) :
    b.N (x • y) ≤ b.N x * b.N y :=
  b.N_bilinear_le' biadditive_smul norm_smul_le x y

theorem osc_smul_le (x : Cu R) (y : Cu E) :
    b.osc (x • y) ≤ b.osc x * b.N y + b.N x * b.osc y :=
  b.osc_bilinear_le' biadditive_smul norm_smul_le x y

end

section

variable [Norm R] [DistribSMul R E] [NormSMulClass R E]

theorem N_const_smul (c : R) (x : Cu E) : b.N (c • x) = ‖c‖ * b.N x := by
  simp only [N, cdif_const_smul, norm_smul, mul_div_assoc, mul_sum]

theorem osc_const_smul (c : R) (x : Cu E) : b.osc (c • x) = ‖c‖ * b.osc x := by
  simp only [osc, cdif_const_smul, norm_smul, mul_div_assoc, mul_sum]

end

end Box

theorem cdif_smul_const {M : Type*} [AddCommGroup M] [Ring R] [Module R M]
    (s : Finset ℕ) (x : Cu R) (y : M) :
    cdif s (x • y) = cdif s x • y :=
  (map_cdif (AddMonoidHom.mk' (· • y) (fun u v => add_smul u v y)) s x).symm

namespace Box

variable [SeminormedRing R] [Module R E] [NormSMulClass R E]

theorem N_smul_const (x : Cu R) (y : E) : b.N (x • y) = b.N x * ‖y‖ := by
  simp only [N, cdif_smul_const, norm_smul, ← div_mul_eq_mul_div, sum_mul]

theorem osc_smul_const (x : Cu R) (y : E) : b.osc (x • y) = b.osc x * ‖y‖ := by
  simp only [osc, cdif_smul_const, norm_smul, ← div_mul_eq_mul_div, sum_mul]

end Box

/-! ## Products and finite families -/

section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem fst_cdif (s : Finset ℕ) (x : Cu (A × B)) :
    (cdif s x).1 = cdif s x.1 :=
  map_cdif (AddMonoidHom.fst A B) s x

theorem snd_cdif (s : Finset ℕ) (x : Cu (A × B)) :
    (cdif s x).2 = cdif s x.2 :=
  map_cdif (AddMonoidHom.snd A B) s x

theorem cdif_prodMk (s : Finset ℕ) (x : Cu A) (y : Cu B) :
    cdif s (x, y) = (cdif s x, cdif s y) :=
  Prod.ext (fst_cdif s (x, y)) (snd_cdif s (x, y))

end

namespace Box

theorem N_prodMk_le (x : Cu E) (y : Cu F) :
    b.N (x, y) ≤ b.N x + b.N y := by
  unfold N
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [cdif_prodMk, Prod.norm_def, ← add_div]
  exact div_le_div_of_nonneg_right (max_le
    (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))) (b.step_nonneg s)

theorem osc_prodMk_le (x : Cu E) (y : Cu F) :
    b.osc (x, y) ≤ b.osc x + b.osc y := by
  rw [← N_sub_vertex, ← N_sub_vertex, ← N_sub_vertex]
  exact b.N_prodMk_le (x - vertex ∅ x) (y - vertex ∅ y)

theorem N_fst_le (x : Cu (E × F)) : b.N x.1 ≤ b.N x :=
  b.N_map_le' (AddMonoidHom.fst E F)
    (fun z => le_max_left ‖z.1‖ ‖z.2‖) x

theorem N_snd_le (x : Cu (E × F)) : b.N x.2 ≤ b.N x :=
  b.N_map_le' (AddMonoidHom.snd E F)
    (fun z => le_max_right ‖z.1‖ ‖z.2‖) x

theorem osc_fst_le (x : Cu (E × F)) : b.osc x.1 ≤ b.osc x :=
  b.osc_map_le' (AddMonoidHom.fst E F)
    (fun z => le_max_left ‖z.1‖ ‖z.2‖) x

theorem osc_snd_le (x : Cu (E × F)) : b.osc x.2 ≤ b.osc x :=
  b.osc_map_le' (AddMonoidHom.snd E F)
    (fun z => le_max_right ‖z.1‖ ‖z.2‖) x

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, SeminormedAddCommGroup (A i)]

theorem N_apply_le (x : Cu (∀ i, A i)) (i : ι) : b.N (x i) ≤ b.N x :=
  b.N_map_le' (Pi.evalAddMonoidHom A i) (fun z => norm_le_pi_norm z i) x

theorem osc_apply_le (x : Cu (∀ i, A i)) (i : ι) : b.osc (x i) ≤ b.osc x :=
  b.osc_map_le' (Pi.evalAddMonoidHom A i) (fun z => norm_le_pi_norm z i) x

theorem N_pi_le (hC : 0 ≤ C) (x : Cu (∀ i, A i)) (h : ∀ i, b.N (x i) ≤ C) :
    b.N x ≤ 2 ^ b.dim * C := by
  apply b.N_le
  intro s hs
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (b.step_nonneg s))).mpr (fun i => ?_)
  rw [cdif_apply]
  exact (b.cdif_le hs (x i)).trans (mul_le_mul_of_nonneg_right (h i) (b.step_nonneg s))

theorem osc_pi_le (hC : 0 ≤ C) (x : Cu (∀ i, A i)) (h : ∀ i, b.osc (x i) ≤ C) :
    b.osc x ≤ 2 ^ b.dim * C := by
  rw [← N_sub_vertex]
  exact b.N_pi_le hC _ (fun i => (b.N_sub_vertex (x i)).le.trans (h i))

theorem N_pi_le_sum (x : Cu (∀ i, A i)) : b.N x ≤ ∑ i, b.N (x i) := by
  unfold N
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  simp only [div_eq_mul_inv, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (b.step_nonneg s))
  refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).mpr (fun i => ?_)
  rw [cdif_apply]
  exact single_le_sum (f := fun j => ‖cdif s (x j)‖)
    (fun _ _ => norm_nonneg _) (mem_univ i)

theorem osc_pi_le_sum (x : Cu (∀ i, A i)) : b.osc x ≤ ∑ i, b.osc (x i) := by
  simp only [← N_sub_vertex]
  exact b.N_pi_le_sum _

end Box

/-! ## Continuous linear maps -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

open ContinuousLinearMap

theorem cdif_clm_apply (s : Finset ℕ) (L : Cu (E →L[𝕜] F)) (x : E) :
    cdif s L x = cdif s (L x) :=
  map_cdif (AddMonoidHom.mk' (fun T : E →L[𝕜] F => T x) (fun _ _ => rfl)) s L

theorem biadditive_clm_apply : Biadditive (fun (L : E →L[𝕜] F) (x : E) => L x) :=
  ⟨fun _ _ _ => rfl, fun L => map_add L⟩

theorem biadditive_clm_comp :
    Biadditive (fun (L : F →L[𝕜] G) (T : E →L[𝕜] F) => L ∘L T) :=
  ⟨add_comp, comp_add⟩

namespace Box

theorem N_clm_apply_le (L : Cu (E →L[𝕜] F)) (x : Cu E) :
    b.N (L x) ≤ b.N L * b.N x :=
  b.N_bilinear_le' biadditive_clm_apply le_opNorm L x

theorem osc_clm_apply_le (L : Cu (E →L[𝕜] F)) (x : Cu E) :
    b.osc (L x) ≤ b.osc L * b.N x + b.N L * b.osc x :=
  b.osc_bilinear_le' biadditive_clm_apply le_opNorm L x

theorem N_clm_le (L : E →L[𝕜] F) (x : Cu E) : b.N (L x) ≤ ‖L‖ * b.N x :=
  b.N_map_le L L.le_opNorm x

theorem osc_clm_le (L : E →L[𝕜] F) (x : Cu E) : b.osc (L x) ≤ ‖L‖ * b.osc x :=
  b.osc_map_le L L.le_opNorm x

theorem N_clm_comp_le (L : Cu (F →L[𝕜] G)) (T : Cu (E →L[𝕜] F)) :
    b.N (L ∘L T) ≤ b.N L * b.N T :=
  b.N_bilinear_le' biadditive_clm_comp opNorm_comp_le L T

theorem osc_clm_comp_le (L : Cu (F →L[𝕜] G)) (T : Cu (E →L[𝕜] F)) :
    b.osc (L ∘L T) ≤ b.osc L * b.N T + b.N L * b.osc T :=
  b.osc_bilinear_le' biadditive_clm_comp opNorm_comp_le L T

theorem N_le_of_clm_apply (hC : 0 ≤ C) (L : Cu (E →L[𝕜] F))
    (h : ∀ x : E, b.N (L x) ≤ C * ‖x‖) :
    b.N L ≤ 2 ^ b.dim * C := by
  apply b.N_le
  intro s hs
  refine opNorm_le_bound _ (mul_nonneg hC (b.step_nonneg s)) (fun x => ?_)
  rw [cdif_clm_apply, mul_right_comm]
  exact (b.cdif_le hs (L x)).trans (mul_le_mul_of_nonneg_right (h x) (b.step_nonneg s))

theorem osc_le_of_clm_apply (hC : 0 ≤ C) (L : Cu (E →L[𝕜] F))
    (h : ∀ x : E, b.osc (L x) ≤ C * ‖x‖) :
    b.osc L ≤ 2 ^ b.dim * C := by
  rw [← N_sub_vertex]
  exact b.N_le_of_clm_apply hC _ (fun x => (b.N_sub_vertex (L x)).le.trans (h x))

theorem N_clm_solve_le (hK : 0 ≤ K) (L : Cu (E →L[𝕜] F))
    (h : b.At (∀ v, ‖v‖ ≤ K * ‖L v‖)) (x : Cu E) :
    b.N x ≤ (1 + K * b.osc L) ^ b.dim * (K * b.N (L x)) :=
  b.N_solve_le' biadditive_clm_apply le_opNorm hK L x h

theorem osc_clm_solve_le (hK : 0 ≤ K) (L : Cu (E →L[𝕜] F))
    (h : ∀ v, ‖v‖ ≤ K * ‖vertex ∅ L v‖) (x : Cu E) :
    b.osc x ≤ K * (b.osc (L x) + b.osc L * b.N x) :=
  b.osc_solve_le' biadditive_clm_apply le_opNorm hK L x h

private theorem inv_comp_aux (hK : 0 ≤ K) {L : E →L[𝕜] F}
    (h : ∀ v, ‖v‖ ≤ K * ‖L v‖) (T : G →L[𝕜] E) :
    ‖T‖ ≤ K * ‖L ∘L T‖ := by
  refine opNorm_le_bound _ (mul_nonneg hK (norm_nonneg _)) (fun x => ?_)
  rw [mul_assoc]
  exact (h (T x)).trans (mul_le_mul_of_nonneg_left ((L ∘L T).le_opNorm x) hK)

theorem N_clm_inv_le (hK : 0 ≤ K) (L : Cu (E →L[𝕜] F)) (T : Cu (F →L[𝕜] E))
    (h : b.At (∀ v, ‖v‖ ≤ K * ‖L v‖))
    (he : b.At (L ∘L T = ContinuousLinearMap.id 𝕜 F)) :
    b.N T ≤ (1 + K * b.osc L) ^ b.dim * K := by
  refine (b.N_solve_le' biadditive_clm_comp opNorm_comp_le hK L T
    (fun _ hs => inv_comp_aux hK (h hs))).trans ?_
  rw [b.N_congr he, N_const]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hK norm_id_le)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hK (b.osc_nonneg _))) _)

theorem osc_clm_inv_le (hK : 0 ≤ K) (L : Cu (E →L[𝕜] F)) (T : Cu (F →L[𝕜] E))
    (h : ∀ v, ‖v‖ ≤ K * ‖vertex ∅ L v‖)
    (he : b.At (L ∘L T = ContinuousLinearMap.id 𝕜 F)) :
    b.osc T ≤ K * b.osc L * b.N T := by
  have H := b.osc_solve_le' biadditive_clm_comp opNorm_comp_le hK L T
    (inv_comp_aux hK h)
  rwa [b.osc_congr he, osc_const, zero_add, ← mul_assoc] at H

end Box

end

/-! ## Test coefficients

To bound `b.N x`, it suffices (up to a dimension factor) to bound a single suitably
chosen `cdif`. Similarly for oscillation and operator-valued cubes.
-/

open Finset

section

variable {E : Type*} [SeminormedAddCommGroup E] (b : Box)

theorem Box.testN (x : Cu E) :
    ∃ s ⊆ b.axes, b.N x * b.step s ≤ 2 ^ b.dim * ‖cdif s x‖ := by
  obtain ⟨s, hs, h⟩ := exists_max_image b.axes.powerset
    (fun t => ‖cdif t x‖ / b.step t)
    ⟨_, mem_powerset.mpr Subset.rfl⟩
  refine ⟨s, mem_powerset.mp hs, ?_⟩
  rw [← le_div_iff₀ (b.step_pos s), mul_div_assoc]
  exact b.N_le (fun t ht => (div_le_iff₀ (b.step_pos t)).mp
    (h t (mem_powerset.mpr ht)))

theorem Box.testOsc (ha : b.axes.Nonempty) (x : Cu E) :
    ∃ s ⊆ b.axes, s.Nonempty ∧ b.osc x * b.step s ≤ 2 ^ b.dim * ‖cdif s x‖ := by
  obtain ⟨s, hs, h⟩ := exists_max_image (b.axes.powerset.erase ∅)
    (fun t => ‖cdif t x‖ / b.step t)
    ⟨_, mem_erase.mpr ⟨ha.ne_empty, mem_powerset.mpr Subset.rfl⟩⟩
  obtain ⟨hne, hs⟩ := mem_erase.mp hs
  refine ⟨s, mem_powerset.mp hs, nonempty_iff_ne_empty.mpr hne, ?_⟩
  rw [← le_div_iff₀ (b.step_pos s), mul_div_assoc]
  exact b.osc_le (div_nonneg (norm_nonneg _) (b.step_nonneg s))
    (fun t ht hne => (div_le_iff₀ (b.step_pos t)).mp (h t
      (mem_erase.mpr ⟨hne.ne_empty, mem_powerset.mpr ht⟩)))

variable {F : Type*} [SeminormedAddCommGroup F]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

theorem exists_testCLM (L : E →L[𝕜] F) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖L‖ ≤ 2 * ‖L x‖ := by
  by_contra h
  have g : ∀ x : E, ‖x‖ ≤ 1 → ‖L x‖ < ‖L‖ / 2 := fun x hx =>
    (lt_div_iff₀' zero_lt_two).mpr (lt_of_not_ge (fun hx' => h ⟨x, hx, hx'⟩))
  have hL := (norm_nonneg _).trans_lt (g 0 (by simp))
  exact (half_lt_self ((div_pos_iff_of_pos_right zero_lt_two).mp hL)).not_ge
    (L.opNorm_le_of_unit_norm hL.le (fun x hx => (g x hx.le).le))

theorem Box.testNCLM (L : Cu (E →L[𝕜] F)) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ b.N L ≤ 2 ^ b.dim * (2 * b.N (L x)) := by
  obtain ⟨s, hs, h⟩ := b.testN L
  obtain ⟨x, hx, hx'⟩ := exists_testCLM (cdif s L)
  rw [cdif_clm_apply] at hx'
  refine ⟨x, hx, le_of_mul_le_mul_right ?_ (b.step_pos s)⟩
  rw [mul_assoc, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (hx'.trans
    (mul_le_mul_of_nonneg_left (b.cdif_le hs (L x)) zero_le_two))
    (pow_nonneg zero_le_two _))

theorem Box.testOscCLM (L : Cu (E →L[𝕜] F)) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ b.osc L ≤ 2 ^ b.dim * (2 * b.osc (L x)) := by
  obtain ⟨x, hx, h⟩ := b.testNCLM (L - vertex ∅ L)
  refine ⟨x, hx, ?_⟩
  rw [← b.N_sub_vertex, ← b.N_sub_vertex]
  exact h

end

/-! ## Hyper tests -/

theorem ev_onCube {s : Hy (Finset ℕ)} {p : HC Prop} :
    Ev (OnCube s p) ↔ ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → Ev (vertex t p) := by
  simp only [onCube_iff, ev_forall, ev_imp]

theorem ev_at {b : Hy Box} {p : HC Prop} :
    Ev (b.At p) ↔ ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → Ev (vertex s p) :=
  ev_onCube

variable (b : Hy Box) {E : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E]

theorem testN (x : [UIdx] → Cu E) :
    ∃ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) ∧
      Ev (b.N x * b.step s ≤ 2 ^ b.dim * ‖cdif s x‖) := by
  have h := Ev.of_forall (b.testN x)
  simpa only [ev_exists, ev_and] using h

theorem testOsc (x : [UIdx] → Cu E) :
    Ev (b.osc x = 0) ∨
    ∃ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) ∧ Ev s.Nonempty ∧
      Ev (b.osc x * b.step s ≤ 2 ^ b.dim * ‖cdif s x‖) := by
  rcases ev_or.mp (Ev.of_forall b.axes.eq_empty_or_nonempty) with h | h
  · exact .inl (h.mono fun hb => b.osc_empty hb x)
  · right
    simpa only [ev_exists, ev_and] using h.mono fun hb => b.testOsc hb x

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
variable {F : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup F]
variable [∀ [UIdx], NormedSpace 𝕜 E] [∀ [UIdx], NormedSpace 𝕜 F]

theorem testNCLM (L : [UIdx] → Cu (E →L[𝕜] F)) :
    ∃ x : ([UIdx] → E), Ev (‖x‖ ≤ 1) ∧ Ev (b.N L ≤ 2 ^ b.dim * (2 * b.N (L x))) := by
  simpa only [ev_exists', ev_and] using Ev.of_forall (b.testNCLM L)

theorem testOscCLM (L : [UIdx] → Cu (E →L[𝕜] F)) :
    ∃ x : ([UIdx] → E), Ev (‖x‖ ≤ 1) ∧ Ev (b.osc L ≤ 2 ^ b.dim * (2 * b.osc (L x))) := by
  simpa only [ev_exists', ev_and] using Ev.of_forall (b.testOscCLM L)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
