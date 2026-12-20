module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Cubical Toeplitz amplification, algebraic skeleton

For a family `f i` of maps, make matrices by labelling shifts along
each axis of an `I`-dimensional box. `cell f p q` : entry from `p`
in the small box to `q` in the big one, or vice versa.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Cuboid

/-- Cube of side-length `n`. -/
abbrev Box (I : Type*) (n : ℕ) := I → Fin n

variable {I : Type*} {n : ℕ}

open scoped Classical

/-- Entry height along `i`: reversed `i`-coordinate. -/
def level (i : I) (p : Box I n) : ℕ := n - p i

/-- Shift by standard basis vector. -/
def shift (i : I) (p : Box I n) : Box I (n+1) :=
  fun j => if j = i then (p j).succ else (p j).castSucc

@[simp] theorem shift_same (i : I) (p : Box I n) : shift i p i = (p i).succ := by
  simp [shift]

theorem shift_other {i j : I} (hne : j ≠ i) (p : Box I n) :
    shift i p j = (p j).castSucc := by
  simp [shift, hne]

theorem shift_left_cancel (i : I) {p p' : Box I n} (h : shift i p = shift i p') :
    p = p' := by
  funext j
  have := congrArg Fin.val (congrFun h j)
  simp only [shift] at this
  split at this <;> simp only [Fin.val_succ, Fin.val_castSucc] at this <;> omega

theorem unique {i j : I} {p p' : Box I n} (h : shift i p = shift j p')
    (hle : level i p ≤ level i p') : i = j ∧ p = p' := by
  by_cases h' : i = j
  · subst j
    exact ⟨rfl, shift_left_cancel i h⟩
  · have := congrFun h i
    rw [shift_same, shift_other h'] at this
    simp only [level] at hle
    have : (p i).val + 1 = (p' i).val := congrArg Fin.val this
    omega

variable {Z W : Type*} [Zero Z]

/-- Matrix entry. -/
def cell (f : I → Z) (p : Box I n) (q : Box I (n+1)) : Z :=
  if h : ∃ i, q = shift i p then f h.choose else 0

@[simp] theorem cell_shift (f : I → Z) (i : I) (p : Box I n) :
    cell f p (shift i p) = f i := by
  have h : ∃ j, shift i p = shift j p := ⟨i,rfl⟩
  rw [cell, dite_eq_left h]
  exact congrArg _ (unique h.choose_spec le_rfl).1.symm

theorem cell_zero (f : I → Z) {i : I} {p p' : Box I n} (hne : p' ≠ p)
    (hle : level i p ≤ level i p') : cell f p' (shift i p) = 0 := by
  rw [cell, dite_eq_right]
  rintro ⟨j,hj⟩
  exact hne (unique hj hle).2.symm

theorem map_cell (f : I → Z) [Zero W] (g : Z → W) (hg : g 0 = 0)
    (p : Box I n) (q : Box I (n+1)) :
    g (cell f p q) = cell (g ∘ f) p q := by
  rw [cell, cell]
  split
  · rfl
  · exact hg

open Filter Topology

theorem le_of_card_mul_le (I : Type*) [Fintype I] [DecidableEq I] {x y : ℝ}
    (h : ∀ n, (Fintype.card (Box I n) : ℝ) * x ≤ (Fintype.card (Box I (n+1)) : ℝ) * y) :
    x ≤ y := by
  let d := Fintype.card I
  have hz : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have := (hz.pow d).mul_const y
  rw [one_pow, one_mul] at this
  apply ge_of_tendsto this
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (pow_pos hn' d)
  rw [← mul_assoc, ← mul_pow, mul_add, mul_one, mul_inv_cancel₀ hn'.ne']
  simpa [Box, d] using h n


section Mat

variable [Fintype I] [DecidableEq I]
variable {R A B X Y : Type*} [Ring R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

open Function

/-- Cube matrix from small to big box: injective if one entry direction injective. -/
theorem injective
    (f : I → A →ₗ[R] B) (T : X →ₗ[R] Y)
    (a : Box I n → A →ₗ[R] X) (b : Box I (n+1) → Y →ₗ[R] B)
    (e : Box I n → X →ₗ[R] A) (ha : ∀ x, ∑ p, a p (e p x) = x)
    (mat : ∀ p q, (b q).comp (T.comp (a p)) = cell f p q)
    (h : ∃ i, Injective (f i)) :
    Injective T := by
  obtain ⟨i,h⟩ := h
  apply (injective_iff_map_eq_zero T).mpr
  intro x hx
  have kill (p : Box I n) : e p x = 0 := by
    induction p using (measure (level i)).wf.induction with
    | h p ih =>
      have hsum : ∑ p', (cell f p' (shift i p)) (e p' x) = 0 := by
        simp_rw [← mat, LinearMap.comp_apply]
        rw [← map_sum, ← map_sum, ha, hx, map_zero]
      rw [Finset.sum_eq_single p, cell_shift] at hsum
      · exact h (hsum.trans (map_zero _).symm)
      · intro p' _ hne
        rcases le_or_gt (level i p) (level i p') with hl|hl
        · rw [cell_zero f hne hl]; rfl
        · rw [ih p' hl, map_zero]
      · simp
  rw [← ha x]
  simp [kill]

/-- Cube matrix from big to small box: surjective if one entry direction surjective. -/
theorem surjective
    (f : I → A →ₗ[R] B) (T : X →ₗ[R] Y)
    (a : Box I (n+1) → A →ₗ[R] X) (b : Box I n → Y →ₗ[R] B)
    (e : Box I n → B →ₗ[R] Y) (hb : ∀ y, ∑ p, e p (b p y) = y)
    (mat : ∀ p q, (b p).comp (T.comp (a q)) = cell f p q)
    (h : ∃ i, Surjective (f i)) :
    Surjective T := by
  obtain ⟨i,h⟩ := h
  have lift (p : Box I n) (y : B) : e p y ∈ LinearMap.range T := by
    induction p using (measure (level i)).wf.induction generalizing y with
    | h p ih =>
      obtain ⟨x,rfl⟩ := h y
      have hsum : ∑ p', e p' ((cell f p' (shift i p)) x) ∈ LinearMap.range T := by
        simp_rw [← mat, LinearMap.comp_apply]
        rw [hb]
        exact ⟨_,rfl⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), cell_shift] at hsum
      refine (Submodule.add_mem_iff_left _ ?_).mp hsum
      apply Submodule.sum_mem
      intro p' hp'
      rcases le_or_gt (level i p) (level i p') with hl|hl
      · rw [cell_zero f (Finset.mem_erase.mp hp').1 hl]
        simp
      · exact ih p' hl _
  intro y
  change y ∈ LinearMap.range T
  rw [← hb y]
  exact Submodule.sum_mem _ (fun p _ => lift p _)

end Mat

/-! Dimension-many separating maps suffice -/

open Module

variable {K V W : Type*} [Field K]
variable [AddCommGroup V] [AddCommGroup W]
variable [Module K V] [Module K W] [FiniteDimensional K V]
variable {ι : Type*}

theorem exists_separating
    (f : ι → V →ₗ[K] W) (hf : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    {n : ℕ} (hn : n = finrank K V) :
    ∃ g : Fin n → ι, ∀ x, (∀ j, f (g j) x = 0) → x = 0 := by
  suffices aux : ∀ S : Submodule K V,
      ∃ g : Fin (finrank K S) → ι, ∀ x ∈ S, (∀ j, f (g j) x = 0) → x = 0 by
    obtain hin := aux ⊤
    rw [finrank_top, ← hn] at hin
    simpa using hin
  intro S
  induction S using (measure (fun T : Submodule K V => finrank K T)).wf.induction with
  | h S ih =>
    by_cases h : S = ⊥
    · subst S
      rw [finrank_bot]
      exact ⟨Fin.elim0, fun x hx _ => hx⟩
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨i,hi⟩ := not_forall.mp (mt (hf x) hx')
    let T := S ⊓ LinearMap.ker (f i)
    have hlt : T < S := lt_of_le_not_ge inf_le_left fun hge => hi (hge hx).2
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨g,hg⟩ := ih T hdim
    refine ⟨fun j => if hj : j.val < finrank K T then g ⟨_, hj⟩ else i, ?_⟩
    intro y hy he
    refine hg y ⟨hy, ?_⟩ (fun j => ?_)
    · simpa using he ⟨_, hdim⟩
    · simpa [j.isLt] using he ⟨_, lt_trans j.isLt hdim⟩

end OAI.NumberTheory.BSD.AG.Cuboid
