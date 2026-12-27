module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieElementary

/-!
# Reading the multiplicative logarithm
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open Filter Topology

variable {p : Nat.Primes} {n : ℕ}

section Algebra

variable {R : Type} [CommRing R]

theorem Gm.contact_val {m : ℕ} (h : m ≤ 2*n) (z : (Gm R).Lie) :
    ((Gm R).contact p n m h z).toMul.val =
      algebraMap R (TruncRing p m R) (1 + dlog R z * (p.val : R)^n) := by
  change evalPow p n m h z.val.toMul.val = _
  simp [evalPow, DualNumber.lift_apply_apply, Gm.lie_fst, Gm.dlog_apply]

theorem Gm.isFormalLog_iff (x : (Gm R).pts R) (z : (Gm R).Lie) :
    (Gm R).IsFormalLog p n x z ↔
      ∀ k : ℕ, (p.val : R) ^ (2*(n+k)-1) ∣
        x.toMul.val ^ (p.val ^ k) - (1 + dlog R z * (p.val : R) ^ (n+k)) := by
  apply forall_congr'
  intro k
  erw [← Additive.toMul.injective.eq_iff, ← Units.val_inj, contact_val]
  change algebraMap R (TruncRing p (2*(n+k)-1) R) ((Additive.toMul x : Rˣ) ^ (p.val ^ k)).val = _ ↔ _
  rw [Units.val_pow_eq_pow_val, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem Gm.reducePow_eq_zero (x : (Gm R).pts R) :
    (Gm R).reducePow p n x = 0 ↔ (p.val : R)^n ∣ x.toMul.val - 1 := by
  erw [← Additive.toMul.injective.eq_iff, ← Units.val_inj]
  change algebraMap R (TruncRing p n R) x.toMul.val = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (algebraMap R (TruncRing p n R)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

end Algebra

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]

theorem IsFormalLog.tendsto_Gm
    {x : (Gm (LocalInt F)).pts (LocalInt F)} {z : (Gm (LocalInt F)).Lie}
    (h : (Gm (LocalInt F)).IsFormalLog p n x z)
    (hp : ‖(p.val : F)‖ < 1) (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ => ((x.toMul.val : F) ^ (p.val ^ k) - 1) / (p.val : F) ^ k)
      atTop (𝓝 ((p.val : F)^n * (Gm.dlog (LocalInt F) z : F))) := by
  have hne : (p.val : F) ≠ 0 := by exact_mod_cast p.property.ne_zero
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp)
  intro k
  obtain ⟨a,ha⟩ := (Gm.isFormalLog_iff ..).mp h k
  replace ha := congrArg (fun b : LocalInt F => (b : F)) ha
  push_cast at ha
  rw [dist_eq_norm, div_sub' (by exact pow_ne_zero k hne), norm_div]
  rw [norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hne) k),
    ← pow_add, sub_sub, ← mul_assoc, mul_comm ((p.val : F) ^ k),
    ← pow_add, mul_comm ((p.val : F) ^ (n+k)), ha, norm_mul, norm_pow]
  refine (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) a.2).trans ?_
  exact pow_le_pow_of_le_one (norm_nonneg _) hp.le (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
