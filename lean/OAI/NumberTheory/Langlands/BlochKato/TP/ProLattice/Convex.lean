module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Defs
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! # Convexifying at a large radius s -/

@[expose] public section

noncomputable section
open Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]

variable (A : ProLattice E X)

lemma C_ge : (2 : ℝ) ≤ A.C := by exact_mod_cast A.two_le

lemma mul_C {r : ℝ} (hr : 0 ≤ r) : r ≤ A.C * r := le_mul_of_one_le_left hr (by linarith [A.C_ge])

lemma add {x y : X} {r : ℝ} (hr : 1 ≤ r) (hx : x ∈ A.ball r) (hy : y ∈ A.ball r) :
    x+y ∈ A.ball (A.C*(2*r)) := by
  have := A.sum hr (by decide : 0 < 2) (x := ![x,y]) (by intro i; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using this

lemma nsmul {r : ℝ} {n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) {x} (hx : x ∈ A.ball r) :
    n • x ∈ A.ball (A.C*(n*r)) := by
  simpa using A.sum hr hn (x := fun _ => x) (fun _ => hx)

section

variable (s : ℝ)

def atom (r : ℝ) : Set X :=
  {x | ∃ k : ℕ, k * s ≤ r ∧ ∃ z : Fin k → X,
    (∀ i, z i ∈ A.ball s ∨ -z i ∈ A.ball s) ∧ x = ∑ i, z i}

lemma atom_mono {r t : ℝ} (h : r ≤ t) : A.atom s r ⊆ A.atom s t :=
  fun _ ⟨k, hk, rest⟩ => ⟨k, hk.trans h, rest⟩

lemma atom_zero : 0 ∈ A.atom s 0 :=
  ⟨0, by simp, Fin.elim0, fun i => i.elim0, by simp⟩

lemma atom_add {x y : X} {r t : ℝ} (hx : x ∈ A.atom s r) (hy : y ∈ A.atom s t) :
    x+y ∈ A.atom s (r+t) := by
  rcases hx with ⟨k, hk, z, hz, rfl⟩
  rcases hy with ⟨l, hl, w, hw, rfl⟩
  refine ⟨k+l, by push_cast; rw [add_mul]; exact add_le_add hk hl,
    Fin.append z w, Fin.addCases (by simpa using hz) (by simpa using hw), ?_⟩
  rw [Fin.sum_univ_add]
  simp

lemma atom_nsmul {x : X} {r : ℝ} (hx : x ∈ A.atom s r) (n : ℕ) :
    n • x ∈ A.atom s (n*r) := by
  induction n with
  | zero => simpa using A.atom_zero s
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact A.atom_add s ih hx

/-- Balanced rational hull at budget r, charging s for each generator
from the ball of radius s. -/
def convexify (r : ℝ) : Set X :=
  {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ A.atom s (n*r)}

lemma cv_mono {r t : ℝ} (h : r ≤ t) :
    A.convexify s r ⊆ A.convexify s t :=
  fun _ ⟨n,hn,hx⟩ => ⟨n, hn, A.atom_mono s (by gcongr) hx⟩

lemma cv_zero {r : ℝ} (hr : 0 ≤ r) : 0 ∈ A.convexify s r :=
  A.cv_mono s hr ⟨1, by decide, by simpa using A.atom_zero s⟩

lemma cv_add {x y : X} {r t : ℝ} (hx : x ∈ A.convexify s r) (hy : y ∈ A.convexify s t) :
    x+y ∈ A.convexify s (r+t) := by
  rcases hx with ⟨m,hm,hx⟩
  rcases hy with ⟨n,hn,hy⟩
  refine ⟨n*m, by positivity, ?_⟩
  rw [smul_add, mul_smul, mul_comm n, mul_smul, Nat.cast_mul, mul_add]
  convert A.atom_add s (A.atom_nsmul s hx n) (A.atom_nsmul s hy m) using 2
  ring

lemma cv_neg {x : X} {r : ℝ} (hx : x ∈ A.convexify s r) : -x ∈ A.convexify s r := by
  rcases hx with ⟨n, hn, k, hk, z, hz, e⟩
  exact ⟨n, hn, k, hk, fun i => -z i, fun i => by simpa using (hz i).symm,
    by simp [smul_neg,e]⟩

lemma cv_div {n : ℕ} (hn : 0 < n) {x : X} {r : ℝ}
    (hx : n • x ∈ A.convexify s (n*r)) : x ∈ A.convexify s r := by
  rcases hx with ⟨m, hm, hx⟩
  refine ⟨m*n, by positivity, ?_⟩
  rw [mul_smul, Nat.cast_mul, mul_assoc]
  exact hx

lemma cv_stable (hs : 1 ≤ s) (r : ℝ) :
    E.Stable (A.convexify s r) := by
  rintro m x ⟨n, hn, k, hk, z, hz, e⟩
  refine ⟨n, hn, k, hk, fun i => m • z i, fun i => ?_, ?_⟩
  · rcases hz i with h|h
    · exact Or.inl (A.stable hs m h)
    · exact Or.inr (by rw [← smul_neg]; exact A.stable hs m h)
  · rw [smul_comm, e, Finset.smul_sum]

lemma cv_subset (hs : 1 ≤ s) {r} (hr : 1 ≤ r) :
    A.convexify s r ⊆ A.ball ((A.C:ℝ)^3 * r) := by
  rintro x ⟨n, hn, k, hk, z, hz, e⟩
  have hC := A.C_ge
  rw [pow_succ', mul_assoc]
  have h1 : 1 ≤ (A.C:ℝ)^2 * r :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hr
  apply A.div h1 hn
  rw [e]
  rcases k.eq_zero_or_pos with rfl|hk'
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact A.zero_mem (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) h1)
  have hs' := hs.trans (A.mul_C (by linarith))
  have h2 : 1 ≤ (k:ℝ) * ((A.C:ℝ)*s) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk') hs'
  refine A.mono (h2.trans (A.mul_C (by linarith))) ?_ (A.sum hs' hk' ?_)
  · calc
      _ = (A.C:ℝ)^2 * (k*s) := by ring
      _ ≤ (A.C:ℝ)^2 * (n*r) := by gcongr
      _ = _ := by ring
  · intro i
    rcases hz i with h|h
    · exact A.mono hs (A.mul_C (by linarith)) h
    · simpa using A.neg hs h

lemma subset_cv {r} (hr : 1 ≤ r) (hs : A.C*r ≤ s) :
    A.ball r ⊆ A.convexify s ((A.C:ℝ)^2 * r) := by
  have hC := A.C_ge
  let a := s / (A.C*r)
  have ha : 1 ≤ a := (le_div_iff₀ (by positivity)).mpr (by simpa)
  let n := ⌊a⌋₊
  have hn : 0 < n := Nat.le_floor (by simpa using ha)
  intro x hx
  refine ⟨n,hn, 1, ?_, fun _ => n • x, fun _ => Or.inl ?_, by simp⟩
  · have h : a ≤ (n:ℝ) * A.C := by
      have := Nat.lt_floor_add_one a
      have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      nlinarith
    rw [Nat.cast_one, one_mul]
    convert (div_le_iff₀ (by positivity)).mp h using 1
    ring
  · have h : (n:ℝ) ≤ a := Nat.floor_le (by positivity)
    have h1 : 1 ≤ (n:ℝ)*r := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hr
    refine A.mono (h1.trans (A.mul_C (by linarith))) ?_ (A.nsmul hr hn hx)
    convert (le_div_iff₀ (by positivity)).mp h using 1
    ring

end

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
