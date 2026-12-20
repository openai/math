module
public import OAI.NumberTheory.HeckeWeil.T.Exact.Anchor

/-!
# Algebraic slope comparison by tilting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open Filter Topology
open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- Sublinear with positive homogeneity tested on naturals only. -/
structure Sublinear (f : G → ℝ) : Prop where
  add (x y) : f (x + y) ≤ f x + f y
  smul (n : ℕ) (x) : f (n • x) = n * f x

namespace Sublinear

variable {f : G → ℝ}

lemma zero (h : Sublinear f) : f 0 = 0 := by simpa using h.smul 0 0

lemma sum {I : Type*} (h : Sublinear f) (s : Finset I) (g : I → G) :
    f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h.add ..).trans (add_le_add le_rfl ih)

/-- Derivative at `v` in direction `x`, via translation to infinity. -/
def tilt (f : G → ℝ) (v x : G) :=
  ⨅ n : ℕ, (f (x + n • v) - n * f v)

variable (h : Sublinear f)
include h

lemma lim (v x : G) :
    Tendsto (fun n : ℕ => f (x + n • v) - n * f v) atTop (𝓝 (tilt f v x)) := by
  apply tendsto_atTop_ciInf
  · refine antitone_nat_of_succ_le fun n => ?_
    rw [succ_nsmul, ← add_assoc, Nat.cast_add, Nat.cast_one]
    linarith only [h.add (x + n • v) v]
  · refine ⟨-f (-x), Set.forall_mem_range.mpr fun n => ?_⟩
    have g := h.add (-x) (x + n • v)
    rw [neg_add_cancel_left, h.smul] at g
    linarith only [g]

lemma tilt_zero (v : G) : tilt f v 0 = 0 := by simp [tilt, h.smul]

lemma tilt_sublinear (v : G) : Sublinear (tilt f v) where
  add x y := by
    refine le_of_tendsto_of_tendsto' ((h.lim v (x + y)).comp (tendsto_atTop_mono
      (g := fun n => n + n) (f := id) (fun _ => Nat.le_add_right ..) tendsto_id))
      ((h.lim v x).add (h.lim v y)) fun n => ?_
    dsimp
    rw [add_nsmul, add_add_add_comm, Nat.cast_add]
    linarith only [h.add (x + n • v) (y + n • v)]
  smul m x := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h.tilt_zero]
    refine tendsto_nhds_unique ((h.lim v (m • x)).comp (tendsto_atTop_mono
      (g := fun n => m * n) (f := id) (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id))
      (((h.lim v x).const_mul (m : ℝ)).congr (fun n => ?_))
    simp only [Function.comp_apply, Nat.cast_mul, mul_smul, ← smul_add, h.smul]
    ring

lemma tilt_add (v z : G) : tilt f v (z + v) = tilt f v z + f v := by
  refine tendsto_nhds_unique (h.lim _ _) ((((h.lim v z).comp (tendsto_add_atTop_nat 1)).add
    (tendsto_const_nhds (x := f v))).congr (fun n => ?_))
  simp only [Function.comp_apply, succ_nsmul', add_assoc, Nat.cast_add, Nat.cast_one]
  ring

lemma tilt_twice (v w : G) : tilt (tilt f v) w v = f v := by
  have g (n : ℕ) := h.tilt_add v (n • w)
  rw [tilt]
  simp [add_comm v, g, (h.tilt_sublinear v).smul]

variable {I : Type*} {s : Finset I} {x : I → G} {b : ℝ}

lemma tilt_slope (hf : ∀ z, ∑ i ∈ s, (f z - f (z - x i)) ≤ b) (v z) :
    ∑ i ∈ s, (tilt f v z - tilt f v (z - x i)) ≤ b := by
  refine le_of_tendsto' (tendsto_finsetSum s (fun i _ => (h.lim v z).sub (h.lim v _))) fun n => ?_
  simp only [sub_sub_sub_cancel_right, sub_add_eq_add_sub]
  exact hf _

/-- A discrete difference inequality in several directions bounds already the slope at
the sum of directions. -/
lemma slope (hf : ∀ z, ∑ i ∈ s, (f z - f (z - x i)) ≤ b) :
    f (∑ i ∈ s, x i) ≤ b := by
  induction s using Finset.induction_on generalizing f b with
  | empty => simpa [h.zero] using hf 0
  | insert i s hi ih =>
    let y := ∑ j ∈ insert i s, x j
    rw [← h.tilt_twice _ (x i)]
    change tilt (tilt f y) (x i) (∑ j ∈ insert i s, x j) ≤ _
    rw [Finset.sum_insert hi, add_comm (x i), (h.tilt_sublinear y).tilt_add, ← le_sub_iff_add_le]
    refine ih ((h.tilt_sublinear y).tilt_sublinear _) fun z => ?_
    have g := (h.tilt_sublinear y).tilt_slope (h.tilt_slope hf y) (x i) z
    have k := (h.tilt_sublinear y).tilt_add (x i) (z - x i)
    rw [sub_add_cancel] at k
    rw [Finset.sum_insert hi] at g
    linarith only [g, k]

end Sublinear

variable {I : Type*} [Finite I] {J : I → Type*} [∀ i, Fintype (J i)]

/-- Fix all groups at base points `z`, perturb wires just in group `i`. -/
def focus (x : ∀ i, J i → G) (z : I → G) (i : I) : ∀ b, J b → G :=
  fun b j => if b = i then z b - x b j else z b

/-- Lower bound assuming single-group perturbations recover sums of values of `δ`. -/
lemma sublinear_groups {f : (∀ i, J i → G) → ℝ} {δ : (I → G) → ℝ}
    (hf : Sublinear f) (hd : Sublinear δ)
    (rot : ∀ (x : ∀ i, J i → G) (z : I → G) (i : I),
      f (focus x z i) = ∑ j, δ (z - Pi.single i (x i j))) (x : ∀ i, J i → G) :
    δ (fun i => ∑ j, x i j) ≤ f x := by
  let := Fintype.ofFinite I
  let g (p : Sigma J) : I → G := Pi.single p.1 (x p.1 p.2)
  have eq : ∑ p, g p = (fun i => ∑ j, x i j) := by
    rw [Fintype.sum_sigma]
    funext i
    simp [g, Pi.single_apply]
  rw [← eq]
  refine hd.slope (fun z => ?_)
  let t : ∀ i, J i → G := fun i _ => z i
  have e (i : I) : (∑ _ : J i, δ z) = f t := by
    rw [show t = focus (0 : ∀ i, J i → G) z i by funext; simp [focus, t], rot]
    simp
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_sub_distrib, g, e, ← rot, Finset.sum_const, nsmul_eq_mul, ← hf.smul]
  rw [sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl (hf.sum _ _))
  refine le_trans ?_ (hf.add ..)
  refine (congrArg f ?_).le
  funext i j
  have q (k : I) : focus x z k i j = z i - if i = k then x i j else 0 := by
    by_cases h : i = k <;> simp [focus, h]
  simp [t, q, Finset.sum_sub_distrib]

end OAI.NumberTheory.HeckeWeil.T
