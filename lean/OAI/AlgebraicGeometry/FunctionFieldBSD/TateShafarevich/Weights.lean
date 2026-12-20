module

public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Transcendence.Arith.Local.Adic

/-! Weights for cyclic Henselian averages. -/

namespace OAI.NumberTheory.Transcendence.Hensel

open Polynomial IsLocalRing Arith.Local

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

private lemma trace_one {q d : ℕ} (hc : (q : Ω) = 0) (hd : 0 < d) :
    ∃ x : Ω, ∑ j ∈ Finset.range d, x ^ (q^j) = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let f : Ω[X] := (∑ j ∈ Finset.range d.succ, X ^ (q^j)) - 1
  have df : derivative f = 1 := by
    simp [f, Finset.sum_range_succ', derivative_X_pow, hc]
  obtain ⟨x,h⟩ := IsAlgClosed.exists_root f (fun e => by
    rw [eq_C_of_degree_le_zero e.le, derivative_C] at df
    exact zero_ne_one df)
  exact ⟨x, by simpa [f, IsRoot, eval_finsetSum, sub_eq_zero] using h⟩

public lemma cyclicWeights {R : Type} [CommRing R] [HenselianLocalRing R]
    (p : R →+* Ω) [IsLocalHom p] (hp : Function.Surjective p)
    {q d : ℕ} (hq : 0 < q) (hc : (q : Ω) = 0)
    (F : R →+* R) (hF : ∀ x, p (F x) = p x ^ q)
    (hd : 0 < d) :
    ∃ w : ℕ → R, (∑ j ∈ Finset.range d, w j) = 1 ∧
      (∀ j, F (w j) = w (j+1)) ∧ w d = w 0 := by
  have pf (x j) : p ((F ^ j) x) = p x ^ (q^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ, pow_mul, ← ih, ← hF]; rfl
  obtain ⟨x,hx⟩ := trace_one hc hd
  obtain ⟨z, hz⟩ := hp x
  let tr y := ∑ j ∈ Finset.range d, (F ^ j) y
  have ptr (y) (hy : p y = x) : p (tr y) = 1 := by
    simp only [tr, map_sum, pf, hy, hx]
  have cyc (y) : tr y + (F^d) y = F (tr y) + y := by
    unfold tr
    rw [← Finset.sum_range_succ, Finset.sum_range_succ', map_sum]
    simp_rw [pow_succ', pow_zero]; rfl
  have period : x ^ (q^d) = x := by
    simpa only [map_add, hF, ptr z hz, one_pow, pf, hz, add_right_inj] using
      congrArg p (cyc z)

  have ne : x ≠ 0 := by
    intro e
    simp [e, zero_pow (pow_ne_zero _ hq.ne')] at hx
  let n := q^d - 1
  have le : 1 ≤ q^d := pow_pos hq _
  have unit : IsUnit (n : R) := by
    rw [← isUnit_map_iff p, map_natCast, Nat.cast_sub le]
    simp [hc, hd.ne']
  obtain ⟨y, yn, yr⟩ := exists_root_of_unity_lift unit (residue R z)
    ((ResidueField.lift p).injective (by
      rw [map_pow, map_one, ResidueField.lift_residue_apply, hz]
      apply mul_right_cancel₀ ne
      rw [← pow_succ, Nat.sub_add_cancel le, period, one_mul]))
  have py : p y = x := by
    simpa only [ResidueField.lift_residue_apply, hz] using congrArg (ResidueField.lift p) yr
  have per : (F ^ d) y = y :=
    root_of_unity_ext unit (by rw [← map_pow, yn, map_one]) yn
      ((ResidueField.lift p).injective (by simp only [ResidueField.lift_residue_apply, pf, py, period]))
  have fix : F (tr y) = tr y := by
    simpa only [per, add_left_inj] using (cyc y).symm
  have u : IsUnit (tr y) := (isUnit_map_iff p _).mp (by rw [ptr y py]; exact isUnit_one)
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp u
  have fv : F v = v := u.mul_right_inj.mp (by
    rw [hv, ← fix, ← map_mul, hv, map_one])
  refine ⟨fun j => (F ^ j) y * v, ?_, fun j => ?_, ?_⟩
  · beta_reduce; rw [← Finset.sum_mul]; exact hv
  · beta_reduce; rw [map_mul, fv, pow_succ']; rfl
  · beta_reduce; rw [per, pow_zero]; rfl

end OAI.NumberTheory.Transcendence.Hensel
