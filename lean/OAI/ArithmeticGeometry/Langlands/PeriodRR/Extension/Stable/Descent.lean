module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Extension.Large
public import Mathlib.Data.Fintype.Basic

/-!
# Descent of existence along the large extension

An invariant subgroup of affine tuples, if nonzero, contains a
nonzero element over base. Given a tuple, make one more coordinate
descend by using the symmetries on the leading residue to replace
the tuple with one where that residue is over base. Subtracting an
approximation from the base we can repeat at lower pole order.
The final step uses that constants did not enlarge.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

namespace Extension.Stable

variable {K : Type} [Field K] {P : Pair K} {E : Extension P} {ι : Type}
variable {U : Set (ι → E.L)} (hu : E.Stable U) (ha : ∀ x ∈ U, ∀ j, x j ∈ E.Q.A)

include hu ha

/-- Achieve descent at one more coordinate. -/
theorem improve (j : ι) (n : ℕ) (x : ι → E.L) (hx : x ∈ U) (hn : x ≠ 0) (b : K)
    (hb : E.Q.t ^ n * (x j - E.base.fieldMap b) ∈ E.Q.O) :
    ∃ y ∈ U, y ≠ 0 ∧ E.Over (y j) ∧ (∀ k, E.Over (x k) → E.Over (y k)) := by
  induction n generalizing x b with
  | zero =>
    rw [pow_zero, one_mul] at hb
    exact ⟨x, hx, hn, over_approx (ha _ hx _) hb, fun _ => id⟩
  | succ n ih =>
    obtain ⟨a, hr⟩ := Pair.hasRes hb
    by_cases ha : E.Old a
    · obtain ⟨c, hc⟩ := ha.improve n hr
      rw [sub_sub, ← map_add] at hc
      exact ih x hx hn _ hc
    obtain ⟨i, m, hm, hi⟩ := E.move a ha 1
    have h := (hr.map (E.action i)).sub hr
    rw [hi, mul_one, add_sub_cancel_left, map_mul, map_pow, (E.action i).map_t,
      map_sub, E.fixed, ← mul_sub, sub_sub_sub_cancel_right] at h
    let z := E.act i x - x
    change E.Q.HasRes (_ * z j) _ at h
    have hz : z ≠ 0 := by
      intro hz
      exact h.ne (Nat.cast_ne_zero.mpr hm) (by rw [hz, Pi.zero_apply, mul_zero])
    have ho : E.Old m := ⟨m, map_natCast _ _⟩
    obtain ⟨c, hc⟩ := ho.improve n h
    obtain ⟨y, hy, hyn, hyj, hyk⟩ := ih z (hu.sub (hu.act i hx) hx) hz c hc
    refine ⟨y, hy, hyn, hyj, fun k hk => hyk k ?_⟩
    obtain ⟨d, -, hd⟩ := hk
    refine ⟨0, P.A.zero_mem, ?_⟩
    change E.base.fieldMap 0 = (E.action i).fieldMap (x k) - x k
    rw [← hd, E.fixed, sub_self, map_zero]

/-- Descent of nonzeroness. -/
theorem descend [Fintype ι] (hne : ∃ x ∈ U, x ≠ 0) :
    ∃ x ∈ U, x ≠ 0 ∧ ∀ j, E.Over (x j) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ x ∈ U, x ≠ 0 ∧ ∀ j ∈ s, E.Over (x j) by
    simpa only [Finset.mem_univ, forall_true_left] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx, hn⟩ := hne
    exact ⟨x, hx, hn, fun _ hj => (Finset.notMem_empty _ hj).elim⟩
  | @insert j s _ ih =>
    obtain ⟨x, hx, hn, ho⟩ := ih
    obtain ⟨n, hb⟩ := E.Q.clear (x j - E.base.fieldMap 0)
    obtain ⟨y, hy, hyn, hyj, hyk⟩ := hu.improve ha j n x hx hn 0 hb
    refine ⟨y, hy, hyn, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hyj
    · exact hyk k (ho k hk)

end Extension.Stable

end OAI.ArithmeticGeometry.Langlands.PeriodRR
