module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Deforms
import OAI.NumberTheory.Langlands.Cyc.Contact
import OAI.NumberTheory.Langlands.Xi

/-!
Cyclotomic samples with any choice of compatible roots.
-/

public section
namespace OAI.NumberTheory.Langlands.Cyc

variable {p : ℕ} [Fact p.Prime]

lemma alt {ε : O p} (h : IsPrimitiveRoot (Tilt.sharp ε.val) p) (k : ℤ) :
    Good (step k (ε.val - 1)) ∧
    v (step k (ε.val - 1)) = v (base p k) ∧
    ∀ q, Contact q (step k (ε.val - 1)) (base p k) := by
  let z := ε.val - 1
  have ez : clip z = ε - 1 := by
    rw [clip, dite_eq_left (show z ∈ O p from (ε-1).property)]
    rfl
  have th : Ainf.theta p (Cp p) (geom z) = 0 := by
    simp only [geom, E, ez, add_sub_cancel, map_sum, map_pow, Ainf.theta_teichmuller]
    apply (unitBall (Cp p)).subtype_injective
    simp only [map_sum, map_pow, map_zero]
    exact h.geom_sum_eq_zero (Fact.out : p.Prime).one_lt
  have hz : Disk z := by
    have hr := (Ainf.norm_theta_lt_one_iff (geom z)).mp (by simp [th])
    rw [geom_coeff, ez, norm_pow_eq, pow_lt_one_iff_of_nonneg
      (norm_nonneg _) (nat_psub p).ne'] at hr
    exact hr
  have d : geom (base p k) ∣ geom (step k z) := by
    rw [geom_base, hz.geom_step]
    exact map_dvd _ (((Ainf.generator_xi p).theta_eq_zero _).mp th)
  have db : B (base p k) ∣ B (step k z) := by
    apply dvd_mul_of_dvd_left
    exact dvd_trans (by rw [← B_mul]; exact dvd_mul_right _ _) d
  obtain ⟨u, hu⟩ := db
  have g := good_base p k
  have c (q) : Contact q (step k z) (base p k) :=
    Contact.of_mod (u := u) (hz.step _) g.disk (by rw [hu, mul_comm, sub_self]; exact Ideal.zero_mem _)
  obtain ⟨q, hq⟩ := exists_gt (v (base p k))
  obtain ⟨hg, hv⟩ := (c q).symm.match g (hz.step _) hq
  exact ⟨hg, hv.symm, c⟩

end OAI.NumberTheory.Langlands.Cyc
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Cyc

variable [LMS.RevalueAPI.{0}] {B : Base}
  {s : Spindle B.R} {M : Marking B}
  {w : ℝ} {p : Nat.Primes} {e : (B.prime p).Eval} {m : SoloLeg}

lemma Deformation.sample_alt (d : Deformation s M w p e m)
    (hm : m.Fits p w) {ε : O p} (h : IsPrimitiveRoot (Tilt.sharp ε.val) p)
    (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    e.pt (A := (s.X w).row d.pos) (d.Y (step k (ε.val - 1)) t) =
      (m.ramp s p w k).pt e d.pos t := by
  obtain ⟨hg, -, c⟩ := alt h k
  obtain ⟨q,hq⟩ := exists_gt (t / (m.b * Real.exp m.x))
  rw [← d.sample k ht]
  exact d.agreement hg.disk (good_base p k).disk ht (c q)
    ((div_lt_iff₀' (mul_pos hm.pos (Real.exp_pos _))).mp hq)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
