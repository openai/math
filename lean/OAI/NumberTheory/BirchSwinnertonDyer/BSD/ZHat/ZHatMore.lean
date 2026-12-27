module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat

/-!
# Torsion freeness and divisibility for profinite integers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat


lemma eval_eq_zero_iff (n : ℕ+) (x : ZHat) :
    eval n x = 0 ↔ (n.val : ZHat) ∣ x := by
  refine ⟨?_, by rintro ⟨y, rfl⟩; simp⟩
  induction x using denseRange_natCast.induction_on with
  | hp =>
    have h : IsClosed (Set.range ((n.val : ZHat) * ·)) :=
      (isCompact_range (continuous_const.mul continuous_id)).isClosed
    have h' : IsOpen {x | eval n x = 0} :=
      (isOpen_discrete {0}).preimage (continuous_eval n)
    convert h'.isClosed_compl.union h using 1
    ext x
    simp [imp_iff_not_or, dvd_def, eq_comm (a := x)]
  | ih k =>
    intro h
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
    exact Nat.cast_dvd_cast h

instance : IsAddTorsionFree ZHat where
  nsmul_right_injective := by
    intro n hn x y e
    have h : (n : ZHat) * (x - y) = 0 := by
      rw [← nsmul_eq_mul, smul_sub, sub_eq_zero]; exact e
    apply sub_eq_zero.mp
    refine ext fun m => ?_
    let k : ℕ+ := ⟨n * m.val, Nat.mul_pos (Nat.pos_of_ne_zero hn) m.property⟩
    let a := (eval k (x-y)).val
    have ha : eval k (x-y) = a := (ZMod.natCast_zmod_val _).symm
    have hd := congrArg (eval k) h
    rw [map_mul, map_natCast, ha, ← Nat.cast_mul, map_zero, ZMod.natCast_eq_zero_iff] at hd
    rw [← compat _ (show m.val ∣ k.val from dvd_mul_left _ _), ha,
      map_natCast, map_zero, ZMod.natCast_eq_zero_iff]
    exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hn)).mp hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat
