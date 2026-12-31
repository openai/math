module

public import OAI.NumberTheory.Langlands.AdeleDecomposition
public import OAI.NumberTheory.Langlands.FinitePlace
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
import OAI.NumberTheory.Langlands.FinPlace.Valuation

/-!
# Fractional ideal associated to an idele
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open FractionalIdeal
open scoped nonZeroDivisors

local notation "FI" => (FractionalIdeal (𝓞 K)⁰ K)ˣ

/-- Local valuation on fractional ideals. -/
def FinPlace.countHom (v : FinPlace K) : FI →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (count K v I)
  map_one' := by simp [count_one]
  map_mul' I J := by simp [count_mul _ _ I.ne_zero J.ne_zero]

theorem FinPlace.countHom_apply (v : FinPlace K) (I : FI) :
    (v.countHom I).toAdd = count K v I := by rfl

theorem FinPlace.countHom_ext {I J : FI} (h : ∀ v : FinPlace K, v.countHom I = v.countHom J) :
    I = J := by
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K I.ne_zero,
    ← finprod_heightOneSpectrum_factorization' K J.ne_zero]
  apply finprod_congr
  intro v
  rw [← FinPlace.countHom_apply, h, FinPlace.countHom_apply]

/-- Prime as invertible fractional ideal. -/
def FinPlace.asFractionalIdeal (v : FinPlace K) : FI :=
  Units.mk0 _ (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] theorem FinPlace.asFractionalIdeal_val (v : FinPlace K) :
    v.asFractionalIdeal.val = ↑v.asIdeal := by rfl

@[simp] theorem FinPlace.countHom_self (v : FinPlace K) :
    v.countHom v.asFractionalIdeal = Multiplicative.ofAdd 1 :=
  Multiplicative.toAdd.injective (count_self K v)

@[simp] theorem FinPlace.countHom_other (v w : FinPlace K) (h : w ≠ v) :
    v.countHom w.asFractionalIdeal = 1 :=
  Multiplicative.toAdd.injective (count_maximal_coprime K v h)

namespace FiniteIdele

theorem eventually_ordHom (x : FiniteIdele K) : ∀ᶠ v in cofinite, ordHom _ (x v) = 1 :=
  (RestrictedProduct.units_eventually x).mono fun v => (v.mem_ringUnits_iff_ordHom _).mp

private theorem hfin (x : FiniteIdele K) : Function.HasFiniteMulSupport
    (fun v : FinPlace K => v.asFractionalIdeal ^ (ordHom _ (x v)).toAdd) := by
  apply eventually_cofinite.mp
  filter_upwards [eventually_ordHom x] with v hv
  simp [hv]

variable (K) in
/-- Fractional ideal of a finite idele. -/
def ideal : FiniteIdele K →* FI where
  toFun x := ∏ᶠ v : FinPlace K, v.asFractionalIdeal ^ (ordHom _ (x v)).toAdd
  map_one' := by simp
  map_mul' x y := by rw [← finprod_mul_distrib (hfin x) (hfin y)]; simp [zpow_add]

@[simp] theorem countHom_ideal (v : FinPlace K) (x : FiniteIdele K) :
    v.countHom (ideal K x) = ordHom _ (x v) := by
  dsimp only [ideal, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_finprod _ (hfin x), finprod_eq_single _ v]
  · apply Multiplicative.toAdd.injective
    simp
  · exact fun w hw => by simp [hw]

set_option backward.isDefEq.respectTransparency.types false in
variable (K) in
/-- Section via uniformizers. -/
def idealLift : FI →* FiniteIdele K where
  toFun I := RestrictedProduct.mkUnit (fun v => uniformizer _ ^ (v.countHom I).toAdd) (by
    filter_upwards [finite_factors I.val] with v hv
    rw [FinPlace.countHom_apply, hv, zpow_zero]
    exact one_mem _)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [zpow_add]

@[simp] theorem idealLift_apply (I : FI) (v : FinPlace K) :
    idealLift K I v = uniformizer _ ^ (v.countHom I).toAdd := by rfl

@[simp] theorem ideal_idealLift (I : FI) : ideal K (idealLift K I) = I := by
  apply FinPlace.countHom_ext
  intro v
  rw [countHom_ideal, idealLift_apply, map_zpow]
  apply Multiplicative.toAdd.injective
  simp [ordHom_apply]

theorem ideal_eq_one (x : FiniteIdele K) :
    ideal K x = 1 ↔ ∀ v : FinPlace K, x v ∈ v.toPlace.ringUnits := by
  simp only [FinPlace.mem_ringUnits_iff_ordHom, ← countHom_ideal]
  exact ⟨fun h v => by rw [h, map_one],
    fun h => FinPlace.countHom_ext fun v => by rw [h v, map_one]⟩

end FiniteIdele

namespace Idele

open Langlands

variable (K) in
/-- Fractional ideal. -/
def ideal : Idele K →* FI :=
  (FiniteIdele.ideal K).comp (finPart K).toMonoidHom

@[simp] theorem countHom_ideal (v : FinPlace K) (x : Idele K) :
    v.countHom (ideal K x) = ordHom _ (x v.toPlace) := by
  simp [ideal]

@[simp] theorem ideal_ofFinite (x : FiniteIdele K) :
    ideal K (ofFinite K x) = FiniteIdele.ideal K x := by
  simp [ideal]

@[simp] theorem ideal_ofArch (x : ArchIdele K) : ideal K (ofArch K x) = 1 := by
  simp [ideal]

variable (K) in
theorem ideal_surjective : Function.Surjective (ideal K) :=
  fun I => ⟨ofFinite K (FiniteIdele.idealLift K I), by simp⟩

theorem mem_ringUnits_infinite (v : InfinitePlace K) (x : v.Compˣ) :
    x ∈ v.toPlace.ringUnits := ⟨trivial, trivial⟩

theorem mem_level_empty (x : Idele K) :
    x ∈ level ∅ ↔ ∀ v : FinPlace K, x v.toPlace ∈ v.toPlace.ringUnits := by
  constructor
  · exact fun h v => h _ (by simp)
  · rintro h (v|v) -
    · exact h v
    · exact mem_ringUnits_infinite ..

theorem ideal_eq_one (x : Idele K) : ideal K x = 1 ↔ x ∈ level ∅ := by
  simp [ideal, FiniteIdele.ideal_eq_one, mem_level_empty]

variable (K) in
theorem isLocallyConstant_ideal : IsLocallyConstant (ideal K) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(· / x) ⁻¹' level (K := K) ∅, ?_, ?_, ?_⟩
  · exact (isOpen_level ∅).preimage (continuous_id.div' continuous_const)
  · simp
  · intro y h
    rwa [← div_eq_one, ← map_div, ideal_eq_one]

@[simp] theorem ideal_principal (x : Kˣ) :
    ideal K (principal K x) = toPrincipalIdeal (𝓞 K) K x := by
  have h (a : 𝓞 K) (y : Kˣ) (hy : y.val = algebraMap (𝓞 K) K a) :
      ideal K (principal K y) = toPrincipalIdeal (𝓞 K) K y := by
    have ha : a ≠ 0 := by rintro rfl; simp at hy
    apply FinPlace.countHom_ext
    intro v
    apply Multiplicative.toAdd.injective
    rw [countHom_ideal, ordHom_apply, toAdd_ofAdd, principal_apply_val, v.ordInt_alg,
      v.countHom_apply, coe_toPrincipalIdeal, hy, ← coeIdeal_span_singleton,
      v.valuation_of_algebraMap, v.intValuation_if_neg ha, count_coe]
    · simp
    · exact Submodule.span_singleton_eq_bot.mp.mt ha
  obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective (𝓞 K) x.val
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp (e.symm ▸ x.ne_zero)
  have he : x = Units.mk0 _ ha / Units.mk0 _ hb := Units.ext (by simpa using e.symm)
  rw [he, map_div, map_div, map_div, h a _ rfl, h b _ rfl]

theorem ideal_single (v : FinPlace K) (x : v.Compˣ) :
    ideal K (single v.toPlace x) = v.asFractionalIdeal ^ ordInt x.val := by
  apply FinPlace.countHom_ext
  intro w
  rw [countHom_ideal, map_zpow]
  rcases eq_or_ne v w with rfl|h
  · apply Multiplicative.toAdd.injective
    simp [ordHom_apply]
  · simp [single_of_ne (mt Place.finite.inj h.symm), h]

end Idele

theorem classGroup_mk_eq_one (I : FI) :
    ClassGroup.mk K I = 1 ↔ I ∈ (toPrincipalIdeal (𝓞 K) K).range := by
  rw [← (ClassGroup.equiv K).injective.eq_iff, ClassGroup.equiv_mk,
    canonicalEquiv_self, map_one]
  exact QuotientGroup.eq_one_iff _

namespace IdeleClass

variable (K) in
/-- Image of the associated fractional ideal. -/
def idealClass : IdeleClass K →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift _ ((ClassGroup.mk K).comp (Idele.ideal K)) (by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Idele.ideal_principal, classGroup_mk_eq_one]
    exact ⟨_, rfl⟩)

@[simp] theorem idealClass_mk (x : Idele K) :
    idealClass K (mk K x) = ClassGroup.mk K (Idele.ideal K x) := by rfl

theorem idealClass_eq_one (x : IdeleClass K) :
    idealClass K x = 1 ↔ x ∈ level ∅ := by
  constructor
  · obtain ⟨x, rfl⟩ := mk_surjective K x
    rw [idealClass_mk, classGroup_mk_eq_one]
    rintro ⟨a, ha⟩
    refine ⟨x / Idele.principal K a, ?_, by simp⟩
    rw [SetLike.mem_coe, ← Idele.ideal_eq_one, map_div, Idele.ideal_principal, ha, div_eq_one]
  · rintro ⟨x, hx, rfl⟩
    change idealClass K (mk K x) = 1
    rw [idealClass_mk, (Idele.ideal_eq_one x).mpr hx, map_one]

variable (K)

theorem idealClass_surjective : Function.Surjective (idealClass K) := by
  intro y
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective y
  obtain ⟨x, hx⟩ := Idele.ideal_surjective K (FractionalIdeal.mk0 K I)
  exact ⟨mk K x, by rw [idealClass_mk, hx, ClassGroup.mk_mk0]⟩

end IdeleClass

end OAI.NumberTheory.Langlands
