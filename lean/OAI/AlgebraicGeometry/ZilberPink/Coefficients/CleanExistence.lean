module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanSystem
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.TrivialQuotient
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignedMonodromy
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.RamificationAtInfinity

/-!
# Existence of clean coefficients
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

namespace Clean.Data

open Matrix Filter FlagGeneration.CurveDetection.CocycleAction

lemma Negative.unit {D : Data} {M r} (h : D.Negative M r) : IsUnit (M.val - 1) := by
  have inj : Function.Injective (LinearMap.mulLeft ℂ (M.val - 1)) := by
    refine (injective_iff_map_eq_zero _).mpr (fun x e => ?_)
    change (M.val - 1) * x = 0 at e
    rw [sub_mul, one_mul, sub_eq_zero] at e
    have u (k : ℕ) : M.val ^ k * x = x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, e, ih]
    refine proj_ext (fun i => ?_)
    rw [Matrix.mul_zero]
    ext _ _
    apply neg_eq_self.mp
    rw [← Matrix.neg_apply, ← Matrix.neg_mul, ← h.power, Matrix.mul_assoc, u]
  obtain ⟨x,e⟩ := LinearMap.injective_iff_surjective.mp inj 1
  change (M.val - 1) * x = 1 at e
  exact ⟨⟨_,x,e,mul_eq_one_comm.mp e⟩,rfl⟩

lemma satisfies (D : Data) : Spec D.V D.b where
  c_ne := D.c_neg.ne
  b_ne := D.b_pos.ne'
  ne := D.ne
  good := D.V_good
  weight := rfl
  grade := rfl
  rich := D.U.reindexZero_rich _ D.rich
  quotientAt := D.quotient
  finite a M x mer hx bad d e := by
    obtain ⟨m,h,r⟩ := D.U.reindexZero_meridian D.index mer
    obtain ⟨_,_,neg⟩ := D.finite_packet a m h _ bad
      ((hx.continuousAt.tendsto.comp (tendsto_q.mono_right nhdsWithin_le_nhds)).congr'
        (e.mono fun _ g => g.symm))
      ((disk_step x hx d).congr (by filter_upwards [e] with z g; rw [g]))
    rw [r]
    simpa only [map_sub,map_one] using neg.unit.map (reindexAlgEquiv ℂ ℂ D.index)
  infinity a M x mer hx hz d e := by
    obtain ⟨m,h,r⟩ := D.U.reindexZero_meridian D.index mer
    rw [r, ← map_pow, D.infinity_packet a m h x hx hz d e, map_neg, map_one]

end Clean.Data

public theorem exists_clean : CleanExistence := by
  intro E _ N h e
  let D : Clean.Data := { E := E, N := N, large := h, even := e }
  exact ⟨D.c,D.b,D.V,D.satisfies⟩

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
