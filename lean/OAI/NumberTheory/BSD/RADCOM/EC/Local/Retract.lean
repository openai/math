module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Sector
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa

/-!
# Finite nonarchimedean linear descent

Choose a global linear retraction onto a subfield such that finitely
many absolute-value bounds are preserved at a given finite place.
Does not require completeness.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AV

variable {p : Nat.Primes} (v : Abs (some p)) (F : NF)


private theorem unconstrained :
    ∃ f : KB →ₗ[F] KB, f 1 = 1 ∧ ∀ x, f x ∈ F := by
  let i := Algebra.linearMap F KB
  obtain ⟨g, hg⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F KB).injective)
  refine ⟨i.comp g, ?_, fun x => (g x).property⟩
  have h1 : g (i 1) = 1 := DFunLike.congr_fun hg 1
  rw [LinearMap.comp_apply, ← show i 1 = 1 from map_one (algebraMap F KB), h1]

private theorem aux (n : ℕ) :
    ∀ s : Finset KB, s.card = n →
      ∃ f : KB →ₗ[F] KB, f 1 = 1 ∧ (∀ x, f x ∈ F) ∧ ∀ x ∈ s, v.abs (f x) ≤ v.abs x := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    obtain ⟨f,h1,hF⟩ := unconstrained F
    let D := LinearMap.id - f
    by_cases hz : ∀ x ∈ s, D x = 0
    · exact ⟨f, h1, hF, fun x hx => (congrArg v.abs (sub_eq_zero.mp (hz x hx)).symm).le⟩
    push Not at hz
    obtain ⟨x,hx,dx⟩ := hz
    let score (x : KB) := v.abs (D x) / v.abs x
    have pos : 0 < score x :=
      div_pos (v.abs.pos dx) (v.abs.pos (by rintro rfl; simp at dx))
    obtain ⟨y,hy,hmax⟩ := s.exists_max_image score ⟨x,hx⟩
    have dy : D y ≠ 0 := by
      intro h
      simpa [score,h] using pos.trans_le (hmax x hx)
    have yp : 0 < v.abs y := v.abs.pos (by rintro rfl; simp at dy)
    let g : KB →ₗ[F] KB := LinearMap.id - D.smulRight (y / D y)
    have ge (z : KB) : g z = z - D z * (y / D y) := rfl
    have gy : g y = 0 := by rw [ge, mul_div_cancel₀ _ dy, sub_self]
    have g1 : g 1 = 1 := by simp [ge, D, h1]
    have gb (z) (hz : z ∈ s) : v.abs (g z) ≤ v.abs z := by
      rcases eq_or_ne z 0 with rfl|zne
      · simp
      rw [ge, sub_eq_add_neg]
      refine (v.nonarch ..).trans (max_le le_rfl ?_)
      rw [AbsoluteValue.map_neg, map_mul, map_div₀, ← mul_div_assoc, div_le_iff₀ (v.abs.pos dy),
        mul_comm (v.abs z)]
      exact (div_le_div_iff₀ (v.abs.pos zne) yp).mp (hmax z hz)
    let t := (s.erase y).image g
    have tc : t.card < n := hs ▸ Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hy)
    obtain ⟨h,h1',hF',hb⟩ := ih _ tc t rfl
    refine ⟨h.comp g, by rw [LinearMap.comp_apply, g1, h1'], fun z => hF' _, ?_⟩
    intro z hz
    rw [LinearMap.comp_apply]
    rcases eq_or_ne z y with rfl|hne
    · rw [gy, map_zero, map_zero]; exact v.abs.nonneg _
    exact (hb _ (Finset.mem_image_of_mem g (Finset.mem_erase.mpr ⟨hne,hz⟩))).trans (gb z hz)

theorem exists_retract (s : Set KB) (hs : s.Finite) :
    ∃ f : KB →ₗ[F] KB, f 1 = 1 ∧ (∀ x, f x ∈ F) ∧ ∀ x ∈ s, v.abs (f x) ≤ v.abs x := by
  simpa using aux v F _ hs.toFinset rfl

end OAI.NumberTheory.BSD.RADCOM.AV

namespace OAI.NumberTheory.BSD.RADCOM.NF

variable (F : NF) (f : KB →ₗ[F] KB)

theorem map_mul_left {x : KB} (hx : x ∈ F) (y) : f (x*y) = x*f y := by
  let a : F := ⟨x, hx⟩
  change f (algebraMap F KB a * y) = algebraMap F KB a * f y
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

theorem map_mul_right (x) {y : KB} (hy : y ∈ F) : f (x*y) = f x*y := by
  rw [mul_comm, F.map_mul_left f hy, mul_comm]

theorem map_eq_self (h : f 1 = 1) {x : KB} (hx : x ∈ F) : f x = x := by
  simpa [h] using F.map_mul_left f hx 1

variable {ι κ μ : Type*}

theorem matrix_map_eq (h : f 1 = 1) (A : Matrix ι κ KB) (ha : ∀ i j, A i j ∈ F) :
    A.map f = A := by ext i j; exact F.map_eq_self f h (ha i j)

variable [Fintype κ]

theorem matrix_map_mul_left (A : Matrix ι κ KB) (ha : ∀ i j, A i j ∈ F)
    (B : Matrix κ μ KB) :
    (A * B).map f = A * B.map f := by
  ext i j
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl (fun k _ => F.map_mul_left f (ha i k) _)

theorem matrix_map_mul_right (A : Matrix ι κ KB)
    (B : Matrix κ μ KB) (hb : ∀ i j, B i j ∈ F) :
    (A * B).map f = A.map f * B := by
  ext i j
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl (fun k _ => F.map_mul_right f _ (hb k j))

end OAI.NumberTheory.BSD.RADCOM.NF
