module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Finial

/-!
# Edgings from weight packets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

open Esis Polar
open BSD.Modular hiding Cp
open GF
open scoped Matrix MatrixGroups
open UpperHalfPlane

structure Edging (Φ : Sea p ≃+* ℂ) (D : ℕ) [NeZero D]
    (f : Label D → ℍ → ℂ) (a : Label D → Rift p) : Prop where
  mists (M : Label D) : Mists Φ D (f M) (a M)
  roll {N : ℕ} (d : N ∣ D) {t : Sea p} (ht : t ^ N = Sea.S p) (g : Zephyr p) (M : Label D) :
    g • Rift.pour (neat d) ht (a M) = Rift.pour (neat d) ht (a (M * finial Φ d ht g))

variable {Φ : Sea p ≃+* ℂ} {D : ℕ} [NeZero D] {k : ℤ}

private lemma upper_eq (i : ℤ) : Auto.GQ.upper i = Auto.GQ.int (skew i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [skew]

private lemma den_skew (i : ℤ) : den (skew i) = 1 := by
  ext z
  simp [den_apply, skew]

private lemma weight_switch {f : Auto.GL2 (ZMod D) → Mer} (w : Weight D k f)
    (A) {s : ℂ⸨X⸩} (h : (f A).HasQ D s)
    (σ) (i : ℤ) :
    (f (A * (dmat D σ * GF.red D (skew i)))).HasQ D
      (scale (Units.mk0 (qp D ((i:ℚ):ℂ)) (qp_ne _)) (coeffMap σ s)) := by
  have r := (w.coeff h σ).upper (i:ℚ)
  rw [upper_eq, w.slash, den_skew, one_zpow, one_mul, mul_assoc] at r
  exact r

lemma edging_of_weight {f : Label D → Mer} (w : Weight D k (fun A => f A.gl))
    {a : Label D → Rift p} (h : ∀ M, Mists Φ D (f M) (a M)) :
    Edging Φ D (fun M => f M) a where
  mists := h
  roll {N} d {t} ht g M := by
    have hg : (g • t) ^ N = Sea.S p := by rw [← smul_pow', ht, g.smul_S]
    let u := gustTag Φ d ht g
    have hu : zeta Φ u ^ N = 1 := by
      apply (algebraMap _ (Sea p)).injective
      rw [gustTag_spec Φ d ht g, mul_pow, ht] at hg
      rw [map_pow,map_one]
      exact mul_left_eq_self₀.mp hg |>.resolve_right Sea.S_ne_zero
    rw [Rift.smul_pour _ _ g hg rfl]
    apply Rift.pour_rotate _ _ _ _ hu (gustTag_spec Φ d ht g).symm
    obtain ⟨A,rfl⟩ := Auto.GL2.gl.surjective M
    have r := weight_switch w A (h A.gl).hasQ (tempest Φ g) (u.val:ℤ)
    rw [map_mul] at r
    have q := (h (A.gl * finial Φ d ht g)).hasQ.unique r
    have e : qp D (((u.val:ℤ):ℚ):ℂ) = thru Φ (zeta Φ u) := by
      rw [thru_zeta, Rat.cast_intCast, ← root_int]
      simp
    intro i
    apply (thru Φ).injective
    rw [← shot_coeff, q, Rift.coeff_smul, map_mul, map_zpow₀, scale_coeff,
      coeffMap_coeff, shot_coeff, tempest_thru, Units.val_mk0, e, mul_comm]

end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
