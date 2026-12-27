module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-!
# Hilbert formula for the different

The exponent at a prime equals the sum of jumps of nonidentity elements.
Proof directly for the global Dedekind different in number fields:
reduce to total ramification by changing base to the inertia fixed field.
In total ramification any uniformizer is monogenic at the prime. We express
this by finding a scalar not in the prime carrying integers into the
monogenic order. Hence the order's conductor is also a unit at the prime
and we can use `conductor_mul_differentIdeal`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open NumberField IsDedekindDomain Module Polynomial
open BSD.Common.Herbrand

namespace BSD.FPlace

variable (K : Type) [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
  (w : FPlace L)

local notation "P" => w.asIdeal
local notation "p" => asIdeal (w.below K)

section Total

variable (ht : w.ramificationIdx K = finrank K L)
include ht

lemma total_eq :
    (p).map (algebraMap (𝓞 K) (𝓞 L)) = P ^ finrank K L ∧ (w.below K).q = w.q := by
  have he : (p).ramificationIdx' P = finrank K L :=
    (Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.below K).toPrime.ne_bot).trans ht
  have hdvd : P ^ (finrank K L) ∣ (p).map (algebraMap (𝓞 K) (𝓞 L)) :=
    Ideal.dvd_iff_le.mpr (he ▸ Ideal.le_pow_ramificationIdx')
  obtain ⟨J,hJ⟩ := hdvd
  have hh := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_algebraMap, map_mul, map_pow,
    ← _root_.IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, ← q_eq, ← q_eq] at hh
  have hpos : 0 < (w.below K).q ^ finrank K L :=
    pow_pos ((w.below K).one_lt_q.trans' zero_lt_one) _
  have hq : (w.below K).q ^ finrank K L = w.q ^ finrank K L :=
    le_antisymm (Nat.pow_le_pow_left (w.q_below_le K) _) (Nat.le_of_dvd hpos ⟨_,hh⟩)
  rw [← hq] at hh
  have : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ hpos.ne' (hh.symm.trans (mul_one _).symm))
  exact ⟨by rw [hJ,this,← Ideal.one_eq_top,mul_one], (Nat.pow_left_inj Module.finrank_pos.ne').mp hq⟩

private lemma lift_residue (x : 𝓞 L) :
    ∃ a, x - algebraMap (𝓞 K) (𝓞 L) a ∈ P := by
  let := Fintype.ofFinite (𝓞 K ⧸ p)
  let := Fintype.ofFinite (𝓞 L ⧸ P)
  let := Ideal.Quotient.field p
  let f := algebraMap (𝓞 K ⧸ p) (𝓞 L ⧸ P)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    refine ⟨f.injective, ?_⟩
    have h := (w.total_eq K ht).2
    rw [q_eq, q_eq] at h
    exact h
  obtain ⟨a,ha⟩ := hf.2 (Ideal.Quotient.mk _ x)
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨b, Ideal.Quotient.eq.mp ha.symm⟩

open scoped Algebra

variable {π : 𝓞 L} (h₁ : π ∈ w.asIdeal) (h₂ : π ∉ w.asIdeal ^ 2)
include h₁ h₂

private lemma span_total (n : ℕ) (x : 𝓞 L) :
    ∃ y ∈ (𝓞 K)[π], x - y ∈ P ^ n := by
  induction n generalizing x with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := lift_residue K w ht x
    let J := Ideal.span {π}
    have h : P ^ 1 ∣ J := by rw [pow_one, Ideal.dvd_iff_le]; exact (Ideal.span_singleton_le_iff_mem _).mpr h₁
    have hn : ¬ P ^ (1+1) ∣ J :=
      (Ideal.dvd_iff_le.trans (Ideal.span_singleton_le_iff_mem _)).not.mpr h₂
    have hJ : P ^ (n+1) ⊔ J = P := by
      rw [Ideal.irreducible_pow_sup_of_ge _ w.toPrime.irreducible,
        multiplicity_eq_of_dvd_of_not_dvd h hn, pow_one]
      · rw [emultiplicity_eq_of_dvd_of_not_dvd h hn]; exact_mod_cast n.succ_pos
      · intro e; exact hn (by rw [e, Ideal.dvd_iff_le]; exact bot_le)
    obtain ⟨b,hb,c,hc,e⟩ := Submodule.mem_sup.mp (hJ.symm.le ha)
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hc
    obtain ⟨y,hy,he⟩ := ih z
    refine ⟨algebraMap (𝓞 K) _ a + π * y, add_mem (Subalgebra.algebraMap_mem _ _)
      (mul_mem (Algebra.self_mem_adjoin_singleton _ _) hy), ?_⟩
    rw [← sub_sub, ← e, add_sub_assoc, ← mul_sub]
    apply add_mem hb
    rw [pow_succ']
    exact Ideal.mul_mem_mul h₁ he

open scoped Pointwise in
lemma total_monogenic :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) a ∉ P ∧
      ∀ x : 𝓞 L, algebraMap (𝓞 K) (𝓞 L) a * x ∈ (𝓞 K)[π] := by
  have h : ⊤ ≤ (𝓞 K)[π].toSubmodule ⊔ p • ⊤ := by
    rw [Ideal.smul_top_eq_map, (w.total_eq K ht).1]
    intro x _
    obtain ⟨y,hy,he⟩ := span_total K w ht h₁ h₂ (finrank K L) x
    exact Submodule.mem_sup.mpr ⟨y,hy,_,he,add_sub_cancel _ _⟩
  obtain ⟨a,ha,he⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl h
  refine ⟨a, ?_, fun x ↦ ?_⟩
  · intro hx
    rw [asIdeal_below] at ha
    change algebraMap _ _ (a - 1) ∈ P at ha
    rw [map_sub, map_one] at ha
    exact Ideal.IsPrime.ne_top' (Ideal.eq_top_iff_one _ |>.mpr (by simpa using sub_mem hx ha))
  · rw [← Algebra.smul_def]
    exact he (Submodule.smul_mem_pointwise_smul _ _ _ trivial)

lemma mem_lower_total (σ : Gal(L/K)) (i : ℕ) :
    σ ∈ w.lower K i ↔ π - σ • π ∈ P ^ (i+1) := by
  constructor
  · intro h
    rw [← neg_sub (σ • π)]
    apply neg_mem
    exact h π
  intro h
  let q := Ideal.Quotient.mk (P ^ (i+1))
  have hs (a : 𝓞 K) : σ • algebraMap _ (𝓞 L) a = algebraMap _ _ a :=
    Subtype.ext (σ.commutes (a : K))
  have key (y) (hy : y ∈ (𝓞 K)[π]) : q (σ • y) = q y := by
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact (Ideal.Quotient.eq.mpr h).symm
    | algebraMap => rw [hs]
    | add x y _ _ a b => rw [smul_add, map_add, map_add, a, b]
    | mul x y _ _ a b => rw [smul_mul', map_mul, map_mul, a, b]
  obtain ⟨a,ha,he⟩ := w.total_monogenic K ht h₁ h₂
  intro x
  have hx := Ideal.Quotient.eq.mp (key _ (he x))
  rw [smul_mul', hs, ← mul_sub] at hx
  exact (Ideal.IsPrime.mul_mem_pow _ hx).resolve_left ha

lemma ne_total (σ : Gal(L/K)) (h : σ ≠ 1) : π - σ • π ≠ 0 := by
  obtain ⟨i,hi⟩ := (w.isLower K).eventually_bot.exists
  intro he
  have : σ ∈ w.lower K i := (w.mem_lower_total K ht h₁ h₂ σ i).mpr (by simp [he])
  exact h (Subgroup.mem_bot.mp (hi.le this))

variable [IsGalois K L]

lemma minpoly_total :
    K[(π : L)] = ⊤ ∧
      (minpoly K (π : L)).map (algebraMap K L) =
        ∏ σ : Gal(L/K), (X - C (σ (π : L))) := by
  let r (σ : Gal(L/K)) := σ (π : L)
  have hr : Function.Injective r := by
    intro σ τ h
    by_contra hne
    apply w.ne_total K ht h₁ h₂ (σ⁻¹ * τ) (mt inv_mul_eq_one.mp hne)
    apply sub_eq_zero.mpr
    exact Subtype.ext (σ.injective (by
      change σ π = σ (σ.symm (τ π))
      simpa only [AlgEquiv.apply_symm_apply] using h))
  let f := (minpoly K (π : L)).map (algebraMap K L)
  have hi : IsIntegral K (π : L) := Algebra.IsIntegral.isIntegral _
  have hm : f.Monic := (minpoly.monic hi).map _
  have hc : (Finset.univ.val.map r).card = finrank K L := by
    simp [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hd : f.roots.card ≤ (minpoly K (π : L)).natDegree :=
    (card_roots' f).trans natDegree_map_le
  have he : f.roots = Finset.univ.val.map r := by
    symm
    refine Multiset.eq_of_le_of_card_le ?_ ((hd.trans (minpoly.natDegree_le _)).trans_eq hc.symm)
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map hr)]
    intro x hx
    obtain ⟨σ,_,rfl⟩ := Multiset.mem_map.mp hx
    rw [mem_roots hm.ne_zero]
    rw [IsRoot.def]
    unfold f r
    rw [eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  constructor

  · rw [← IntermediateField.adjoin_toSubalgebra]
    have hh := IntermediateField.adjoin.finrank hi
    rw [he, hc] at hd
    apply Subalgebra.toSubmodule_injective
    apply Submodule.eq_top_of_finrank_eq
    exact hh.trans (le_antisymm (minpoly.natDegree_le _) hd)
  · have hs : f.Splits := IsGalois.splits K (π : L)
    calc f = _ := hs.eq_prod_roots_of_monic hm
         _ = _ := by rw [he, Multiset.map_map]; rfl

lemma derivative_total [DecidableEq Gal(L/K)] :
    aeval π (derivative (minpoly (𝓞 K) π)) =
      ∏ σ ∈ (Finset.univ : Finset Gal(L/K)).erase 1, (π - σ • π) := by
  have hh : (minpoly (𝓞 K) π).map (algebraMap (𝓞 K) L) =
      ∏ σ : Gal(L/K), (X - C (σ (π : L))) := by
    have hi : IsIntegral (𝓞 K) π := Algebra.IsIntegral.isIntegral _
    rw [IsScalarTower.algebraMap_eq _ K L, ← Polynomial.map_map,
      ← minpoly.isIntegrallyClosed_eq_field_fractions K L hi]
    exact (w.minpoly_total K ht h₁ h₂).2
  apply Subtype.ext
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), AlgEquiv.one_apply] at hh
  change (IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L) _ =
    algebraMap (𝓞 L) L _
  rw [← aeval_algHom_apply, ← eval_map_algebraMap, ← derivative_map, hh,
    derivative_mul]
  simp [eval_prod]
  rfl

lemma emult_total :
    emultiplicity P (differentIdeal (𝓞 K) (𝓞 L)) = (↑(∑ σ, jump (w.lower K) σ) : ℕ∞) := by
  classical
  have hp := Ideal.prime_of_isPrime w.toPrime.ne_bot inferInstance
  have hc : emultiplicity P (conductor (𝓞 K) π) = 0 := by
    obtain ⟨a,ha,he⟩ := w.total_monogenic K ht h₁ h₂
    rw [emultiplicity_eq_zero, Ideal.dvd_iff_le]
    exact fun h ↦ ha (h (mem_conductor_iff.mpr he))
  rw [← zero_add (emultiplicity _ _), ← hc, ← emultiplicity_mul hp,
    conductor_mul_differentIdeal _ K L _ (w.minpoly_total K ht h₁ h₂).1,
    w.derivative_total K ht h₁ h₂, ← Finset.sum_erase_add _ _ (Finset.mem_univ 1),
    jump_one, add_zero]
  generalize hs : Finset.univ.erase (1 : Gal(L/K)) = s
  have hs' : 1 ∉ s := by simp [← hs]
  clear hs
  induction s using Finset.induction_on with
  | empty => simpa using emultiplicity_eq_zero.mpr (mt isUnit_of_dvd_one hp.not_isUnit)
  | @insert σ s h ih =>
    simp only [Finset.mem_insert, not_or] at hs'
    rw [Finset.prod_insert h, ← Ideal.span_singleton_mul_span_singleton,
      emultiplicity_mul hp, Finset.sum_insert h, ih hs'.2, Nat.cast_add]
    congr 1
    apply emultiplicity_eq_of_dvd_of_not_dvd
    · cases hj : jump (w.lower K) σ with
      | zero => simp
      | succ j =>
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
          ← w.mem_lower_total K ht h₁ h₂, ← (w.isLower K).lt_jump (Ne.symm hs'.1), hj]
        exact j.lt_succ_self
    · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
        ← w.mem_lower_total K ht h₁ h₂, ← (w.isLower K).lt_jump (Ne.symm hs'.1)]
      exact lt_irrefl _

end Total

section Tower

variable (E : Type) [Field E] [NumberField E] [Places E]
  [Algebra K E] [Algebra E L] [IsScalarTower K E L]

omit [NumberField K] [Places K] [NumberField E] [Places E] in
lemma jump_restrict (σ : Gal(L/E)) :
    jump (w.lower K) (σ.restrictScalars K) = jump (w.lower E) σ :=
  rfl

omit [Places K] in
lemma emult_tower (he : (w.below E).ramificationIdx K = 1) :
    emultiplicity P (differentIdeal (𝓞 K) (𝓞 L)) =
      emultiplicity P (differentIdeal (𝓞 E) (𝓞 L)) := by
  have h :
      emultiplicity P ((differentIdeal (𝓞 K) (𝓞 E)).map (algebraMap (𝓞 E) (𝓞 L))) = 0 := by
    rw [emultiplicity_eq_zero, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    change ¬ _ ≤ (P).under _
    rw [← asIdeal_below, ← Ideal.dvd_iff_le, not_dvd_differentIdeal_iff,
      ← Ideal.ramificationIdx_eq_one_iff]
    exact he
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal _ (𝓞 E),
    emultiplicity_mul (Ideal.prime_of_isPrime w.toPrime.ne_bot inferInstance), h, add_zero]

end Tower

omit [NumberField K] [Places K] in
lemma jump_of_not_mem (σ) (h : σ ∉ w.inertiaOver K) : jump (w.lower K) σ = 0 :=
  jump_of_notMem (by rw [lower]; simp only [Nat.reduceAdd, pow_one]; exact h)

variable [IsGalois K L]

theorem hilbert :
    multiplicity P (differentIdeal (𝓞 K) (𝓞 L)) = ∑ σ, jump (w.lower K) σ := by
  classical
  let E := IntermediateField.fixedField (w.inertiaOver K)
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have he : E.fixingSubgroup = w.inertiaOver K := IntermediateField.fixingSubgroup_fixedField _
  let e := E.fixingSubgroupEquiv
  have ti : w.inertiaOver E = ⊤ := by
    apply eq_top_iff.mpr
    intro τ _
    exact he.le (e.symm τ).2
  have hn : w.ramificationIdx K = finrank E L := by
    rw [← card_inertiaOver, ← he, Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank]
  have ht : w.ramificationIdx E = finrank E L := by
    rw [← card_inertiaOver, ti, Subgroup.card_top, IsGalois.card_aut_eq_finrank]
  have hu : (w.below E).ramificationIdx K = 1 := by
    apply mul_right_cancel₀ (w.ramificationIdx_pos E).ne'
    rw [← ramificationIdx_tower, one_mul, ht, hn]
  obtain ⟨π,h₁,h₂⟩ := Ideal.exists_mem_pow_notMem_pow_succ _
    w.toPrime.ne_bot Ideal.IsPrime.ne_top' 1
  rw [pow_one] at h₁
  rw [multiplicity, w.emult_tower K E hu, w.emult_total E ht h₁ h₂]
  have hz : ∑ σ : {σ // σ ∉ E.fixingSubgroup}, jump (w.lower K) σ = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ w.jump_of_not_mem K _ (fun h ↦ σ.2 (he.ge h))
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ E.fixingSubgroup), hz, add_zero]
  exact Fintype.sum_equiv e.symm.toEquiv _ _ (fun _ ↦ rfl)

end BSD.FPlace

end OAI.NumberTheory.BirchSwinnertonDyer
