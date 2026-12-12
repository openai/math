module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiDivided
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift

/-!
# Binary symmetric-power formulas

We use the symmetric tensors convention of Pat.Betti.Divided; here
we collect APIs that will help us lift ordered flags, connection and
pairing to symmetric powers via the bit-word formulas.
Cf. also OAI.NumberTheory.Transcendence.PeriodRelations.Veronese, OAI.NumberTheory.Transcendence.MixedTate.Andre and Shared.TensorPower for related
constructions.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym

open OAI.NumberTheory.Transcendence Modularity.Pat
open Matrix

open Finset

variable {m : ℕ} {R S : Type}

def bits (i : Fin (m+1)) : DP.Bit m :=
  (DP.count_surjective i).choose

lemma count_bits (i : Fin (m+1)) : DP.count (bits i) = i :=
  (DP.count_surjective i).choose_spec

def fiber (i : Fin (m+1)) : Finset (DP.Bit m) := {b | DP.count b = i}

lemma mem_fiber {i : Fin (m+1)} {b : DP.Bit m} : b ∈ fiber i ↔ DP.count b = i := by
  simp [fiber]

def multiplicity (i : Fin (m+1)) : ℕ := (fiber i).card

lemma multiplicity_pos (i : Fin (m+1)) : 0 < multiplicity i :=
  card_pos.mpr ⟨bits i, mem_fiber.mpr (count_bits _)⟩

section
variable [AddCommMonoid R]

/-- Lift a vector to weights. -/
def grade (m : ℕ) (d : Fin 2 → R) (i : Fin (m+1)) : R :=
  (m - i.val) • d 0 + i.val • d 1

-- As in OAI.NumberTheory.Transcendence.PeriodRelations.Veronese.Proof.weight_zero
lemma count_zero (b : DP.Bit m) :
    #{k | b k = 0} = m - (DP.count b).val := by
  have h := sum_fiberwise univ b (fun _ => (1:ℕ))
  simp [Fin.sum_univ_two] at h
  simp only [DP.count]
  omega

lemma grade_count (d : Fin 2 → R) (b : DP.Bit m) :
    grade m d (DP.count b) = ∑ k, d (b k) := by
  rw [← sum_fiberwise' univ b d, Fin.sum_univ_two, sum_const, sum_const, count_zero]
  rfl

lemma grade_bits (d : Fin 2 → R) (i : Fin (m+1)) :
    grade m d i = ∑ k, d (bits i k) := by rw [← grade_count, count_bits]

lemma grade_zero (m : ℕ) (d : Fin 2 → R) : grade m d 0 = m • d 0 := by
  simp [grade]

lemma grade_last (m : ℕ) (d : Fin 2 → R) : grade m d (Fin.last m) = m • d 1 := by
  simp [grade]

end

lemma grade_diff {R : Type} [AddCommGroup R] (d : Fin 2 → R)
    {i j : Fin (m+1)} {b : DP.Bit m} (hb : b ∈ fiber j)
    {k : Fin m} (eq : ∀ l, l ≠ k → bits i l = b l) :
    grade m d i - grade m d j = d (bits i k) - d (b k) := by
  -- subst j by count
  obtain rfl := mem_fiber.mp hb
  rw [grade_count, grade_bits, ← sum_sub_distrib, Fintype.sum_eq_single k]
  intro l h
  rw [eq l h, sub_self]

section inf

variable [AddCommMonoid R]

/-- Infinitesimal binary symmetric power. Applied to 1-forms too. -/
def tangent (m : ℕ) (A : DP.Mat R) : DP.MatDP m R :=
  .of fun i j => ∑ b ∈ fiber j, ∑ k, if ∀ l, l ≠ k → bits i l = b l then A (bits i k) (b k) else 0

lemma tangent_apply (A : DP.Mat R) (i j : Fin (m+1)) :
    tangent m A i j =
      ∑ b ∈ fiber j, ∑ k, if ∀ l, l ≠ k → bits i l = b l then A (bits i k) (b k) else 0 := rfl

lemma tangent_map {S F : Type} [AddCommMonoid S] [FunLike F R S] [AddMonoidHomClass F R S]
    (f : F) (A : DP.Mat R) :
    tangent m (A.map f) = (tangent m A).map f := by
  ext
  simp only [tangent_apply, map_apply, map_sum, apply_ite f, map_zero]

lemma tangent_add (A B : DP.Mat R) :
    tangent m (A + B) = tangent m A + tangent m B := by
  ext
  simp only [tangent_apply, Matrix.add_apply, ← sum_add_distrib]
  simp only [ite_add_ite, add_zero]

lemma tangent_zero : tangent m (0 : DP.Mat R) = 0 := by ext; simp [tangent_apply]

lemma tangent_smul [Semiring S] [Module S R] (x : S) (A : DP.Mat R) :
    tangent m (x • A) = x • tangent m A := by
  ext
  simp only [tangent_apply, Matrix.smul_apply, smul_sum, smul_ite, smul_zero]

lemma tangent_diagonal (d : Fin 2 → R) :
    tangent m (diagonal d) = diagonal (grade m d) := by
  ext i j
  rw [diagonal_apply, tangent_apply]
  have off (b : DP.Bit m) (h : b ≠ bits i) (k : Fin m) :
      (if ∀ l, l ≠ k → bits i l = b l then diagonal d (bits i k) (b k) else 0) = 0 := by
    split
    · rw [diagonal_apply_ne]
      intro e; exact h (funext fun l => by by_cases l = k <;> grind)
    · rfl
  split
  · subst j
    rw [sum_eq_single_of_mem (bits i) (mem_fiber.mpr (count_bits _))
      (fun b _ h => sum_eq_zero fun k _ => off b h k), grade_bits]
    simp
  · rename_i h
    exact sum_eq_zero fun b hb => sum_eq_zero fun k _ => off b (by
      rintro rfl
      exact h ((count_bits _).symm.trans (mem_fiber.mp hb))) k

lemma tangent_shift {d : Fin 2 → ℤ} {w : ℤ} {A : DP.Mat R}
    (ha : ShiftGE d d w A) :
    ShiftGE (grade m d) (grade m d) w (tangent m A) := by
  intro i j hij
  rw [tangent_apply]
  apply sum_eq_zero
  intro b hb
  apply sum_eq_zero
  intro k _
  split
  · rename_i h
    have := grade_diff d hb h
    exact ha (by omega)
  · rfl

end inf

variable [CommRing R]

lemma mat_count (A : DP.Mat R) (p : DP.Bit m) (j : Fin (m+1)) :
    DP.mat m A (DP.count p) j =
      ∑ b ∈ fiber j, ∏ k, A (p k) (b k) := by
  rw [DP.mat_count, fiber, sum_filter]
  simp [MatrixApprox.piKronecker_apply]

lemma mat_apply (A : DP.Mat R) (i j : Fin (m+1)) :
    DP.mat m A i j = ∑ b ∈ fiber j, ∏ k, A (bits i k) (b k) := by
  rw [← mat_count, count_bits]

lemma mat_shift {d e : Fin 2 → ℤ} {w : ℤ} {A : DP.Mat R} (ha : ShiftGE d e w A) :
    ShiftGE (grade m d) (grade m e) (m * w) (DP.mat m A) := by
  intro i j h
  rw [mat_apply]
  refine sum_eq_zero fun b hb => ?_
  obtain rfl := mem_fiber.mp hb
  obtain ⟨k,hk⟩ : ∃ k : Fin m, d (bits i k) - e (b k) < w := by
    by_contra! h'
    apply not_le.mpr h
    rw [grade_count, grade_bits, ← sum_sub_distrib]
    simpa using sum_le_sum (s := univ) (fun k _ => h' k)
  exact prod_eq_zero (mem_univ k) (ha hk)

lemma mat_smul (x : R) (A : DP.Mat R) : DP.mat m (x • A) = x ^ m • DP.mat m A := by
  ext
  simp [mat_apply, prod_mul_distrib, mul_sum]

lemma mat_diagonal (d : Fin 2 → R) :
    DP.mat m (diagonal d) = diagonal (fun i => ∏ k, d (bits i k)) := by
  ext i j
  rw [mat_apply, fiber, sum_filter, Fintype.sum_eq_single (bits i)]
  · simp [count_bits, diagonal_apply]
  · intro b h
    split
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ k) (diagonal_apply_ne _ hk.symm)
    · rfl

def gl (m : ℕ) : GL (Fin 2) R →* GL (Fin (m+1)) R :=
  Units.map { toFun := DP.mat m, map_one' := DP.mat_one _, map_mul' := DP.mat_mul }

lemma gl_val (A : GL (Fin 2) R) : (gl m A).val = DP.mat m A.val := rfl

lemma gl_map [CommRing S] (f : R →+* S) (A : GL (Fin 2) R) :
    gl m (GeneralLinearGroup.map f A) = GeneralLinearGroup.map f (gl m A) :=
  Units.ext (DP.mat_map ..)

lemma gl_gradeUnit (d : Fin 2 → ℤ) (z : Rˣ) :
    gl m (gradeUnit d z) = gradeUnit (grade m d) z := by
  apply Units.ext
  rw [gl_val]
  change DP.mat m (diagonal _) = diagonal _
  rw [mat_diagonal]
  congr 1
  funext i
  rw [grade_bits]
  induction (univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [prod_insert hj, sum_insert hj, ih, zpow_add, Units.val_mul]

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym
