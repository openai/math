module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Tune
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Mix
import Mathlib.Tactic.Linarith

/-!
# Ring-form input and square test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Set

/-- Forward-edge tests on a triple. -/
def Triangle {K L : Type} [MetricSpace K] [Group K]
    {R : Type*} [Ring R] [Lab R]
    (δ α : ℝ) (k : L → K) (a b c : L → R) : Prop :=
  (∀ i j, rk (cm (a i) (b j)) ≤ α) ∧
  (∀ i l, rk (cm (a i) (c l)) ≤ α) ∧
  (∀ j l, rk (cm (b j) (c l)) ≤ α) ∧
  (∀ i j l, δ < dist (k i * k j) (k l) → rk (a i * b j * c l) ≤ α)

variable {K L : Type} [MetricSpace K] [Group K] [Fintype L] {g : Grid K}

/-- Ring-form input on infinitely many vertices. Diagonal values can
use a constant measurement. -/
structure Input (t : Tune g L) (R : Type*) [Ring R] [Lab R] where
  p : ℕ → ℕ → L → R
  k : L → K
  loc (x y i) : On {x,y} (p x y i)
  rename (σ : Equiv.Perm ℕ) (x y i) : ren σ (p x y i) = p (σ x) (σ y) i
  meas (x y) : CompleteOrthogonalIdempotents (p x y)
  tests {x y z} : x ≠ y → y ≠ z → x ≠ z →
    Triangle g.δ t.α k (p x y) (p y z) (p x z)

variable {R : Type*} [Ring R] [Lab R]

lemma Lab.On.cm {s : Set ℕ} {f g : R} (hf : On s f) (hg : On s g) :
    On s (cm f g) := (hf.mul hg).sub (hg.mul hf)

lemma rk_cm_symm (a b : R) : rk (cm a b) = rk (cm b a) := rk_sub_comm ..

omit [Lab R] in
lemma cm_zero {a b : R} (h : Commute a b) : cm a b = 0 := sub_eq_zero.mpr h

lemma rk_reverse (a b c : R) :
    rk (c*b*a) ≤ rk (a*b*c) + rk (cm a b) + rk (cm a c) + rk (cm b c) := by
  have h₁ : rk (b*a*c) ≤ rk (a*b*c) + rk (cm a b) := by
    rw [show b*a*c = a*b*c - cm a b*c by simp [cm,sub_mul]]
    exact (rk_sub_le ..).trans (add_le_add le_rfl (Lab.mul_le_l ..))
  have h₂ : rk (b*c*a) ≤ rk (a*b*c) + rk (cm a b) + rk (cm a c) := by
    rw [show b*c*a = b*a*c - b*cm a c by simp [cm,mul_sub,mul_assoc]]
    exact (rk_sub_le ..).trans (add_le_add h₁ (Lab.mul_le_r ..))
  rw [show c*b*a = b*c*a - cm b c*a by simp [cm,sub_mul]]
  exact (rk_sub_le ..).trans (add_le_add h₂ (Lab.mul_le_l ..))


namespace Input
variable {t : Tune g L} (E : Input t R) {x y z w : ℕ}

lemma on {s : Set ℕ} (hx : x ∈ s) (hy : y ∈ s) (i : L) :
    On s (E.p x y i) :=
  (E.loc x y i).mono (insert_subset hx (singleton_subset_iff.mpr hy))

lemma same (x y) (i j) : Commute (E.p x y i) (E.p x y j) := by
  rcases eq_or_ne i j with rfl|h
  · rfl
  · exact ((E.meas x y).ortho h).trans ((E.meas x y).ortho h.symm).symm

lemma pair (xy : x ≠ y) (zw : z ≠ w) (no : ¬(x = w ∧ y = z)) (i j) :
    rk (cm (E.p x y i) (E.p z w j)) ≤ t.α := by
  rcases eq_or_ne x z with rfl|xz
  · rcases eq_or_ne y w with rfl|yw
    · rw [cm_zero (E.same ..), Lab.rk_zero]; exact t.hα.le
    · exact (E.tests xy yw zw).2.1 i j
  rcases eq_or_ne y w with rfl|yw
  · exact (E.tests xz.symm xy zw).2.2.1 i j
  rcases eq_or_ne x w with rfl|xw
  · rw [rk_cm_symm]
    exact (E.tests zw xy (fun he ↦ no ⟨rfl,he.symm⟩)).1 j i
  rcases eq_or_ne y z with rfl|yz
  · exact (E.tests xy zw xw).1 i j
  have d : Disjoint ({x,y} : Set ℕ) {z,w} := by
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact ⟨⟨xz,xw⟩,yz,yw⟩
  rw [cm_zero ((E.loc ..).comm (E.loc ..) d), Lab.rk_zero]
  exact t.hα.le

/-- Test two paths on a diamond, in an order ending at
the initial edge of the second path. -/
lemma square (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (xw : x ≠ w) (wz : w ≠ z) {i j a b}
    (bad : 2*g.δ < dist (E.k i * E.k j) (E.k a * E.k b)) :
    rk (E.p x y i * E.p y z j * E.p w z b * E.p x w a) ≤ t.β := by
  let term l := E.p x y i * E.p y z j * E.p x z l * E.p w z b * E.p x w a
  rw [show E.p x y i * E.p y z j * E.p w z b * E.p x w a = ∑ l, term l by
    simp only [term, ← Finset.sum_mul, ← Finset.mul_sum, (E.meas x z).complete, mul_one]]
  refine (rk_sum_le ..).trans ((size.sum_le ?_).trans t.square)
  intro l
  unfold term
  by_cases h : g.δ < dist (E.k i * E.k j) (E.k l)
  · refine (Lab.mul_le_l ..).trans ((Lab.mul_le_l ..).trans ?_)
    exact ((E.tests xy yz xz).2.2.2 i j l h).trans (by linarith only [t.hα])
  have h' : g.δ < dist (E.k a * E.k b) (E.k l) := by
    rw [dist_comm]
    linarith only [h,bad,dist_triangle (E.k i * E.k j) (E.k l) (E.k a * E.k b)]
  rw [mul_assoc _ (E.p x z l), mul_assoc]
  refine (Lab.mul_le_r ..).trans ((rk_reverse ..).trans ?_)
  have H := E.tests xw wz xz
  linarith only [H.2.2.2 a b l h', H.1 a b, H.2.1 a l, H.2.2.1 b l]

end Input
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
