module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Coprime places

The finite sum estimate on torsion objects (in the proof of P1 `amb:excess`).
To induct, take one place and replace the object by the kernel of its quotient
onto its reduction (untwisted). This can only increase reduction degrees at
the other places, since the quotient reduces to zero at them.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
variable {R : Arith} {v w : Place R} {X Y : R.C}

theorem IsLocal.exists_reduce_iso (h : v.IsLocal X) :
    ∃ a, Nonempty (IsoA X (v.reduce a 0 X)) := by
  obtain ⟨d, hd⟩ := h
  have h0 := neg_nonpos.mpr hd.1
  have hp := (v.killed_iff_trans hd.1 (neg_add_cancel d)).mp hd
  have hm := (v.proj_exact h0 X).monic_iff.mpr hp
  exact ⟨-d, ⟨(v.shiftUnit X).symm.trans (hm.isIso (v.proj_epic _ _ _)).iso⟩⟩

theorem Coprime.symm (h : v.Coprime w) : w.Coprime v :=
  fun a b c d => (h c d a b).of_iso (tBraid ..)

theorem Coprime.reduce (h : v.Coprime w) (hX : v.IsLocal X) (a b : ℝ) :
    IsZeroA (w.reduce a b X) := by
  obtain ⟨d, ⟨e⟩⟩ := hX.exists_reduce_iso
  exact ((tLeft X).map_isZero (h d 0 a b)).of_iso
    (((w.reduce a b).iso e).trans (tAssoc ..))

theorem Coprime.isZero (h : v.Coprime w) (hv : v.IsLocal X) (hw : w.IsLocal X) :
    IsZeroA X := by
  obtain ⟨d, ⟨e⟩⟩ := hw.exists_reduce_iso
  exact (h.reduce hv d 0).of_iso e

theorem Coprime.eq_zero (h : v.Coprime w) (hv : v.IsLocal X) (hw : w.IsLocal Y)
    (f : Mor X Y) : f = 0 := by
  have z := h.isZero (hv.of_epic f.factor_epic) (hw.of_monic f.range.incl_monic)
  exact f.factor_incl.symm.trans (by rw [z.eq_to f.factor, Mor.zero_seq])

/-- A local quotient with the degree of any given reduction
(untwist the target to have source `X`). -/
theorem exists_local_quotient (v : Place R) (X : R.C) (a b : ℝ) :
    ∃ (Y : R.C) (p : Mor X Y), p.Epic ∧ v.IsLocal Y ∧
      R.deg Y = R.deg (v.reduce a b X) := by
  let e := (v.shiftMul (add_neg_cancel b) X).trans (v.shiftUnit X)
  refine ⟨_, _, e.inv_epic.seq ((v.shift_exact _).map_epic (v.proj_epic a b X)),
    (v.isLocal_reduce a b X).shift _, by simp⟩

private theorem deg_le {f : Mor X Y} (hf : f.Epic) [IsTorsion X] : R.deg Y ≤ R.deg X := by
  rw [R.deg_exact ⟨f.ker.incl_monic, f.exact_ker, hf⟩]
  exact le_add_of_nonneg_left (R.deg_nonneg _)

theorem deg_reduce_le_deg (v : Place R) (a b : ℝ) (X : R.C) [IsTorsion X] :
    R.deg (v.reduce a b X) ≤ R.deg X := by
  obtain ⟨_, _, hp, _, e⟩ := v.exists_local_quotient X a b
  exact e ▸ deg_le hp

/-- Simultaneous estimate on reductions of a torsion object. -/
theorem sum_deg_reduce_le {ι : Type*} {v : ι → Place R}
    (h : Pairwise (fun i j => (v i).Coprime (v j)))
    (s : Finset ι) (a b : ι → ℝ) (X : R.C) [IsTorsion X] :
    ∑ i ∈ s, R.deg ((v i).reduce (a i) (b i) X) ≤ R.deg X := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [Finset.sum_empty]
    exact R.deg_nonneg X
  | @insert i s hi ih =>
    obtain ⟨Y, p, hp, hl, e⟩ := (v i).exists_local_quotient X (a i) (b i)
    rw [Finset.sum_insert hi, ← e, R.deg_exact ⟨p.ker.incl_monic, p.exact_ker, hp⟩, add_comm]
    refine add_le_add ((Finset.sum_le_sum ?_).trans (ih p.ker.obj)) le_rfl
    intro j hj
    have hij : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
    have z := (h hij).reduce hl (a j) (b j)
    have he := ((v j).reduce_rightExact (a j) (b j) p.exact_ker hp).1
    exact deg_le (he.epic_iff.mpr (z.eq_to _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
