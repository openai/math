module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Edging
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.Hol.Denominator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational

/-!
# Arithmetic Laurent coefficients
-/

noncomputable section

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

variable (Φ : Sea p ≃+* ℂ) {D : ℕ} [NeZero D]
open IntermediateField

private lemma small {F : Type*} [NormedField F] [IsUltrametricDist F] (u : F →+* ℂ)
    {x : F} (h : IsIntegral ℤ (u x)) : ‖x‖ ≤ 1 := by
  refine norm_le_of_integral (R:=ℤ) (fun n => ?_) ((isIntegral_algHom_iff u.toIntAlgHom u.injective).mp h)
  exact IsUltrametricDist.norm_intCast_le_one _ _

private lemma realize {s : ℂ⸨X⸩} (h : ∀ i, s.coeff i ∈ ℚ⟮qp D 1⟯)
    (b : ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * s.coeff i)) :
    ∃ a, shot Φ a = s := by
  obtain ⟨d,d0,b⟩ := b
  let ζ := zeta Φ (1 : ZMod D)
  let K := ℚ_[p]⟮ζ⟯
  have hz : IsIntegral ℚ_[p] ζ := IsIntegral.of_pow (NeZero.pos D) (by
    rw [zeta_power]; exact isIntegral_one)
  have : FiniteDimensional ℚ_[p] K := adjoin.finiteDimensional hz
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  let u := (thru Φ).comp K.val.toRingHom
  have e : ℚ⟮qp D 1⟯ ≤ (u.toRatAlgHom).fieldRange := by
    rw [adjoin_simple_le_iff]
    exact ⟨⟨ζ,mem_adjoin_simple_self ℚ_[p] ζ⟩, (thru_zeta Φ 1).trans (by simpa using root_nat D 1)⟩
  have hi (i) : ∃ c, u c = s.coeff i := e (h _)
  choose c hc using hi
  have t : RelTB (Set.range fun i => K.val (c i)) := by
    refine RelTB.of_totallyBounded (((isCompact_closedBall (0 : K) (1/‖(d:K)‖)).image
      (show Continuous K.val from continuous_subtype_val)).totallyBounded.subset ?_)
    rintro _ ⟨i,rfl⟩
    refine ⟨c i, ?_, rfl⟩
    have hd : (d:K) ≠ 0 := by exact_mod_cast d0
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (norm_pos_iff.mpr hd), mul_comm,
      ← norm_mul]
    apply small u
    rw [map_mul, hc, map_natCast]; exact b _
  obtain ⟨a,ha⟩ := Rift.exists_coeff _ t (by
    filter_upwards [eventually_lt_atBot s.order] with i hi
    have : c i = 0 := u.injective (by
      rw [hc,map_zero]; exact HahnSeries.coeff_eq_zero_of_lt_order hi)
    rw [this,map_zero])
  exact ⟨a, by ext i; rw [shot_coeff,ha]; exact hc i⟩

public lemma arch_of_bound {k : ℤ} {f : Auto.GL2 (ZMod D) → Mer}
    (w : Weight D k f) (A) {s : ℂ⸨X⸩} (q : (f A).HasQ D s)
    (b : ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * s.coeff i)) :
    ∃ a, Mists Φ D (f A) a := by
  obtain ⟨a,rfl⟩ := realize Φ (w.coeff_mem q) b
  exact ⟨_, q.reads⟩

public lemma arch_zero {f : Auto.GL2 (ZMod D) → Mer}
    (w : Weight D 0 f) (A) (hol : (f A).Hol) :
    ∃ a, Mists Φ D (f A) a := by
  obtain ⟨s,q⟩ := w.has A
  have h : (w.toF A).Hol := by
    unfold F.Hol; rwa [w.mer_toF]
  have hz : IsIntegral ℚ (qp D 1) := IsIntegral.of_pow (NeZero.pos D) (by
    rw [(qp_primitive D).pow_eq_one]; exact isIntegral_one)
  have m : ℚ⟮qp D 1⟯ ≤ algebraicClosure ℚ ℂ :=
    adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff.mpr hz.isAlgebraic)
  obtain ⟨c,hc,b⟩ := h.denominator (d:=D) (s:=s) (by rwa [w.mer_toF])
    (fun i => mem_algebraicClosure_iff.mp (m (w.coeff_mem q i)))
  exact arch_of_bound Φ w A q ⟨c,hc.ne',b⟩

end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
