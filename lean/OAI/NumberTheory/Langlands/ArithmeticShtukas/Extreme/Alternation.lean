module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Joint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Spectrum
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Alternation via splitting observable sequences

Paper 5 Lemma detec:alternation. Projecting the determinant vector
to any assignment gives row equal to the probability of that
assignment (here without the pair constant). We use `DetOrbit.row_move`
and uniqueness of the generalized eigenspace expansion after composing
the action with the row, rather than interpolation projectors.

In particular, each assignment indeed occurs, by positivity.
-/

public section

open Module Module.End

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

variable {n : ℕ} {Emb : Type} {d : Lists n Emb} {rt : Emb → Fin n → ℂˣ}
    (o : DetOrbit d rt)

lemma exists_piece :
    ∃ z : (d.High → ℂˣ) → o.V,
      (∀ a, z a ∈ joint o.move (char a)) ∧
      ∑ a ∈ pool d rt, z a = o.z := by
  have hz : o.z ∈ ⨆ a ∈ pool d rt, joint o.move (char a) := by
    suffices (⨆ e, joint o.move e) ≤ ⨆ a ∈ pool d rt, joint o.move (char a) from
      this (by rw [iSup_joint_eq_top (move_commute o)]; trivial)
    refine iSup_le fun e => ?_
    by_cases he : joint o.move e = ⊥
    · rw [he]; exact bot_le
    · obtain ⟨a, ha, rfl⟩ := spectrum o he
      exact le_iSup₂_of_le a ha le_rfl
  obtain ⟨z, hz⟩ := (Submodule.mem_iSup_finset_iff_exists_sum ..).mp hz
  exact ⟨_, fun a => (z a).property, hz⟩

/-- Spectral components of the determinant vector. -/
def piece : (d.High → ℂˣ) → o.V := (exists_piece o).choose

lemma piece_joint (a) : piece o a ∈ joint o.move (char a) :=
  (exists_piece o).choose_spec.1 a

lemma piece_sum : ∑ a ∈ pool d rt, piece o a = o.z :=
  (exists_piece o).choose_spec.2

/-- Alternation coefficient after spectral projection. -/
lemma row_piece {a} (ha : a ∈ pool d rt) :
    o.row (piece o a) = prob d rt a := by
  let obs : o.V →ₗ[ℂ] ((d.High → ℤ) → ℂ) :=
    LinearMap.pi fun k => o.row.comp (o.move k)
  have obs_eq v k : obs v k = o.row (o.move k v) := rfl
  let S (k : d.High → ℤ) : End ℂ ((d.High → ℤ) → ℂ) :=
    LinearMap.pi fun l => LinearMap.proj (l + k)
  have comm k l : Commute (S k) (S l) := by
    have : S k * S l = S l * S k := by
      apply LinearMap.ext; intro f
      funext m
      change f (m + k + l) = f (m + l + k)
      rw [add_right_comm]
    exact this
  let D b := obs (piece o b) - (prob d rt b : ℂ) • char b
  have hD b : D b ∈ joint S (char b) := by
    apply Submodule.sub_mem
    · refine map_mem_joint obs ?_ (piece_joint o b)
      intro k v; funext l
      change o.row _ = o.row (o.move (l + k) v)
      rw [o.move_add]; rfl
    · apply Submodule.smul_mem
      apply of_eigen_joint
      intro k; funext l
      change char b (l + k) = _ * _
      rw [char_add, mul_comm]
  have hsum : ∑ b ∈ pool d rt, D b = 0 := by
    unfold D
    rw [Finset.sum_sub_distrib, ← map_sum, piece_sum, sub_eq_zero]
    funext k
    rw [obs_eq, o.row_move, average_eq, Finset.sum_apply]
    rfl
  have := joint_independent comm char_injective (fun b _ => hD b) hsum ha
  simpa [D, obs_eq, o.move_zero, char_zero, sub_eq_zero] using congrFun this 0

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
