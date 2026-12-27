module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Centralize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Module

namespace BSD

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]

namespace FPlace

lemma antitone_absUpper (v : FPlace K) : Antitone v.absUpper :=
  fun _ _ h ↦ Subgroup.map_mono (antitone_localUpper _ h)

lemma absUpper_le (v : FPlace K) (r : ℝ) : v.absUpper r ≤ v.inertia :=
  Subgroup.map_mono (localUpper_le_inertia _ _)

lemma absUpper_nonpos (v : FPlace K) {r : ℝ} (h : r ≤ 0) : v.absUpper r = v.inertia := by
  rw [absUpper, localUpper_nonpos _ h]
  rfl

lemma eventually_absUpper_le (v : FPlace K) (S : Subgroup (GalAbs K)) (h : IsOpen (S : Set (GalAbs K))) :
    ∀ᶠ r in atTop, v.absUpper r ≤ S := by
  simp only [absUpper, Subgroup.map_le_iff_le_comap]
  exact eventually_localUpper_le _ _ (h.preimage v.loc.continuous)

end FPlace

namespace Common.ArtinRep

variable (A : ArtinRep K) (v : FPlace K)

lemma antitone_codim : Antitone (A.codim v) := by
  intro r s h
  rw [codim, codim, sub_le_sub_iff_left, Nat.cast_le]
  apply Submodule.finrank_mono
  intro x hx g
  exact hx ⟨g, v.antitone_absUpper h g.2⟩

lemma eventually_codim_atTop : ∀ᶠ r in atTop, A.codim v r = 0 := by
  filter_upwards [v.eventually_absUpper_le _ A.openKer] with r hr
  exact A.codim_zero_of_ker v r hr

lemma integrableOn_codim' :
    IntegrableOn (A.codim v) (Set.Ioi (-1 : ℝ)) := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 (A.eventually_codim_atTop v)
  have h : IntegrableOn (A.codim v) (Set.Icc (-1 : ℝ) t) :=
    ((A.antitone_codim v).antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
  rintro r ⟨(hr : -1 < r), hr'⟩
  exact ht r (le_of_not_ge (fun h ↦ hr' ⟨hr.le,h⟩))

lemma eventually_codim' :
    ∀ᶠ w : FPlace K in cofinite, ∀ r, A.codim w r = 0 := by
  filter_upwards [FPlace.eventually_inertia_le A.openKer] with w hw r
  exact A.codim_zero_of_ker w r ((w.absUpper_le r).trans hw)

lemma hasSum_logConductor' :
    HasSum (fun w : FPlace K => Real.log w.q * A.conductorExp w) A.logConductor := by
  apply (summable_of_hasFiniteSupport _).hasSum
  change ∀ᶠ w : FPlace K in cofinite, _ = 0
  filter_upwards [A.eventually_codim'] with w hw
  simp [conductorExp, hw]

variable {A} {ι : Type} [Fintype ι] {B : ι → ArtinRep K} {c : ι → ℤ}

lemma Combo.conductorExp' (h : Combo A B c) (w : FPlace K) :
    A.conductorExp w = ∑ i, (c i : ℝ) * (B i).conductorExp w := by
  unfold conductorExp
  simp_rw [h.codim]
  rw [integral_finsetSum _ (fun i _ ↦ ((B i).integrableOn_codim' w).const_mul _)]
  simp only [integral_const_mul]

lemma Combo.logConductor' (h : Combo A B c) :
    A.logConductor = ∑ i, (c i : ℝ) * (B i).logConductor := by
  apply A.hasSum_logConductor'.unique
  simp_rw [h.conductorExp', Finset.mul_sum, mul_left_comm (Real.log _)]
  exact hasSum_sum fun i _ ↦ (B i).hasSum_logConductor'.mul_left _

lemma codim_one (h : A.dim = 1) (r : ℝ) [Decidable (v.absUpper r ≤ A.ρ.ker)] :
    A.codim v r = if v.absUpper r ≤ A.ρ.ker then 0 else 1 := by
  split_ifs with hx
  · exact A.codim_zero_of_ker v r hx
  rw [codim, h]
  let S := (A.ρ.pull (v.absUpper r).subtype).invariants
  have hne : S ≠ ⊤ := by
    intro he
    apply hx
    intro g hg
    exact LinearMap.ext fun x ↦ (show x ∈ S by simp [he]) ⟨g,hg⟩
  have hl := Submodule.finrank_lt hne
  change finrank ℂ S < A.dim at hl
  have he : finrank ℂ S = 0 := by omega
  rw [he]; simp

lemma logConductor_eq_of_ker_eq' {A' : ArtinRep K}
    (h : A.dim = 1) (h' : A'.dim = 1) (he : A.ρ.ker = A'.ρ.ker) :
    A.logConductor = A'.logConductor := by
  classical
  simp_rw [logConductor, conductorExp, codim_one _ h, codim_one _ h', he]

end Common.ArtinRep

namespace Common

variable {v : FPlace K}

namespace FiniteRep

variable (U : FiniteRep ℂ Gal(L/K)) (w : FPlace L)

lemma expect_frobDist (hw : w.below K = v) (n : ℤ) :
    (w.frobDist K n).expect U.character =
      (inertiaRep U.artin.ρ v.inertia).character (v.frob false ^ n) := by
  obtain ⟨a,rfl⟩ := v.exists_over hw
  rw [U.character_inertia_artin a, v.map_inertia, FPlace.coset_eq_frobDist K _ n]
  change GalAbs.quotient a ((v.arithFrob : GalAbs K) ^ n) ∈ _
  rw [map_zpow]
  have h := FPlace.mem_frobCoset_of_isArithFrobAt _ (v.quotient_arithFrob_spec a)
  simpa using FPlace.zpow_mem_frobCoset K _ h n

lemma codim_artin (hw : w.below K = v) (u : ℝ) :
    (U.artin.codim v u : ℂ) =
      U.dim - (w.ramDist K u).expect U.character := by
  obtain ⟨a,rfl⟩ := v.exists_over hw
  have h := U.character_inertia_artin a (v.absUpper u) 1
  rw [Representation.char_one, FPlace.map_absUpper, Subgroup.coe_one, map_one] at h
  rw [ArtinRep.codim, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  exact congrArg ((U.dim : ℂ) - ·) h

lemma character_conj (v : IPlace K) (w : IPlace L) (hw : w.below K = v) :
    U.artin.character v.conj = U.character (w.conjOver K) := by
  obtain ⟨a,rfl⟩ := v.exists_over hw
  rw [U.character_artin a, v.quotient_conj]

end FiniteRep

namespace Irr

variable (r : Irr Gal(L/K)) (w : FPlace L)

lemma expect_frobDist' (hw : w.below K = v) (n : ℤ) :
    (w.frobDist K n).expect r.char =
      (inertiaRep r.artin.ρ v.inertia).character (v.frob false ^ n) := by
  rw [← r.character_rep]
  exact (FiniteRep.of r.rep).expect_frobDist w hw n

lemma expect_ramDist' (hw : w.below K = v) (u : ℝ) :
    (w.ramDist K u).expect r.char = r.d - (r.artin.codim v u : ℂ) := by
  rw [← r.dim_artin, ← r.character_rep, artin, FiniteRep.codim_artin _ w hw]
  exact (sub_sub_cancel _ _).symm

lemma char_conjOver' [IsGalois ℚ L] (r : Irr Gal(L/ℚ)) (w : IPlace L) :
    r.char (w.conjOver ℚ) = (r.artin.dPlus : ℂ) - r.artin.dMinus := by
  rw [← r.character_rep, ← r.artin.character_qbarConj, ← IPlace.ratInf_conj]
  exact ((FiniteRep.of r.rep).character_conj _ w (Subsingleton.elim ..)).symm

end Irr

namespace FiniteRep

open Herbrand

variable (U : FiniteRep ℂ Gal(L/K)) (w : FPlace L)

lemma codim_artin_eq (hw : w.below K = v) (u : ℝ) :
    U.artin.codim v u =
      (U.dim : ℝ) - finrank ℂ (U.ρ.pull (w.upper K u).subtype).invariants := by
  let := Fintype.ofFinite (w.upper K u)
  apply Complex.ofReal_injective
  rw [U.codim_artin w hw, FPlace.ramDist, Law.expect_subgroup, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_natCast, ← Representation.character_invariants_dim,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rfl

theorem conductorExp_artin (hw : w.below K = v) :
    U.artin.conductorExp v =
      ∑' i, (Nat.card (w.lower K i) : ℝ) / Nat.card (w.lower K 0) *
        (U.dim - finrank ℂ (U.ρ.pull (w.lower K i).subtype).invariants) := by
  simp_rw [ArtinRep.conductorExp, U.codim_artin_eq w hw]
  refine (w.isLower K).integral (fun H ↦ (U.dim : ℝ) -
    finrank ℂ (U.ρ.pull H.subtype).invariants) ?_
  have : (U.ρ.pull (⊥ : Subgroup Gal(L/K)).subtype).invariants = ⊤ := by
    apply eq_top_iff.mpr
    intro x _ g
    change U.ρ g x = x
    rw [Subgroup.mem_bot.mp g.2, map_one]
    rfl
  rw [this, finrank_top, dim, sub_self]

theorem conductorExp_jump (hw : w.below K = v) :
    w.ramificationIdx K * (U.artin.conductorExp v : ℂ) =
      ∑ g, jump (w.lower K) g * (U.dim - U.character g) := by
  have hone : (U.dim : ℂ) - U.character 1 = 0 := sub_eq_zero.mpr U.ρ.char_one.symm
  have h (r : ℝ) : (U.artin.codim v r : ℂ) =
      (Law.subgroup (upper (w.lower K) r)).expect fun g ↦ U.dim - U.character g := by
    rw [U.codim_artin w hw]
    conv_lhs => lhs; rw [← Law.expect_const (w.ramDist K r) (U.dim : ℂ)]
    simp only [Law.expect, smul_sub, Finset.sum_sub_distrib]
    rfl
  rw [ArtinRep.conductorExp, ← integral_complex_ofReal]
  simp_rw [h]
  rw [(w.isLower K).isUpper.integral_expect _ hone, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : g = 1
  · simp [hg]
  rw [(w.isLower K).mass_eq hg, FPlace.lower_zero, FPlace.card_inertiaOver,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  have : (w.ramificationIdx K : ℂ) ≠ 0 := by exact_mod_cast (w.ramificationIdx_pos K).ne'
  field_simp

end FiniteRep
end Common
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
