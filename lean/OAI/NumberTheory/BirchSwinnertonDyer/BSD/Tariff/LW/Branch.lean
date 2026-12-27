module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Residue
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusLift
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.FieldTheory.Finite.Basic

/-!
# Counting points through a number field
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW

open AlgebraicGeometry CategoryTheory Filter
open BSDSpec BSDSpec.Tariff BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

section
open Moon
open scoped NNReal

private theorem bounded {v : FinitePrime K} (w : Prolong v) (a : Plus (𝓞 K) K) :
    w.abs a.val ≤ 1 := by
  let V : Valuation (AlgebraicClosure K) ℝ≥0 := {
    toFun x := ⟨w.abs x, w.abs.nonneg x⟩
    map_zero' := Subtype.ext (map_zero _)
    map_one' := Subtype.ext (map_one _)
    map_mul' x y := Subtype.ext (map_mul _ _ _)
    map_add_le_max' := w.nonarch
  }
  have : IsIntegral ℤ a.val :=
    isIntegral_trans (A := 𝓞 K) _ a.property
  exact (Valuation.integer.integers V).mem_of_integral this.tower_top

private abbrev ac (v : FinitePrime K) := AlgebraicClosure (residue v)
private abbrev residueMap (v : FinitePrime K) : 𝓞 K →+* ac v :=
  (algebraMap (residue v) _).comp (Ideal.Quotient.mk _)

private theorem val_small {v : FinitePrime K} (w : Prolong v) {x : K}
    (h : w.abs (algebraMap K _ x) < 1) :
    (v.valuation K) x < 1 := by
  by_contra! g
  have e := (w.above (x⁻¹)).mpr (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ g)
  have : x ≠ 0 := by rintro rfl; simp at g
  exact lt_irrefl (1 : ℝ) (calc
    1 = w.abs (algebraMap K _ x⁻¹) * w.abs (algebraMap K _ x) := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ this, map_one, map_one]
    _ ≤ _ := mul_le_of_le_one_left (w.abs.nonneg _) e
    _ < 1 := h)

private theorem reduction (v : FinitePrime K) (w : Prolong v)
    (σ : Galois K) (h : w.Arithmetic σ) :
    ∃ u : Plus (𝓞 K) K →+* ac v, u.comp (algebraMap (𝓞 K) _) = residueMap v ∧
      ∀ a, u (Plus.act (𝓞 K) σ a) = u a ^ q v := by
  let I : Ideal (Plus (𝓞 K) K) := {
    carrier := {a | w.abs a.val < 1}
    zero_mem' := by simp
    add_mem' ha hb := (w.nonarch ..).trans_lt (max_lt ha hb)
    smul_mem' a b hb := by
      change w.abs (a.val * b.val) < 1
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.abs.nonneg _) (bounded w a)).trans_lt hb
  }
  have hi : I.comap (algebraMap (𝓞 K) _) ≤ RingHom.ker (residueMap v) := by
    intro a ha
    have : a ∈ v.asIdeal := (v.valuation_lt_one_iff_mem a).mp (val_small w ha)
    rw [RingHom.mem_ker, residueMap, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr this, map_zero]
  obtain ⟨u, hu, over⟩ := lift_ac_over _ _ hi
  refine ⟨u, over, fun a => ?_⟩
  rw [← map_pow, ← sub_eq_zero, ← map_sub]
  exact hu (h.2 _ (bounded w a))

private theorem survives (a b : Plus (𝓞 K) K) (h : a ≠ b) :
    ∀ᶠ v : FinitePrime K in cofinite, ∀ u : Plus (𝓞 K) K →+* ac v,
      u.comp (algebraMap (𝓞 K) _) = residueMap v → u a ≠ u b := by
  let I := Ideal.span {a - b}
  let J := I.under (𝓞 K)
  have hj : J ≠ ⊥ :=
    Ideal.under_ne_bot _ (by simpa [I, sub_eq_zero])
  have hf := finite_of_closed (PrimeSpectrum.isClosed_zeroLocus (R := 𝓞 K) J)
    (fun h => hj (le_bot_iff.mp h))
  filter_upwards [avoids hf] with v hv u over e
  apply hv
  have hu : I ≤ RingHom.ker u :=
    (Ideal.span_singleton_le_iff_mem _).mpr (by rw [RingHom.mem_ker, map_sub, e, sub_self])
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (algebraMap (residue v) (ac v)).injective
  rw [map_zero]
  change residueMap v x = 0
  rw [← over]
  exact hu hx

end

abbrev Emb (K L : Type) [Field K] [Field L] [Algebra K L] :=
  L →ₐ[K] AlgebraicClosure K

abbrev fixedEmb (L : Type) [Field L] [Algebra K L] (σ : Galois K) :=
  { ι : Emb K L // ∀ a, σ (ι a) = ι a }

abbrev forget (K L : Type) [Field K] [Field L] [Algebra K L] :
    base L ⟶ base K :=
  Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))

variable {L : Type} [Field L] [NumberField L] [Algebra K L]

section
open Moon

private def onInt (ι : Emb K L) : 𝓞 L →+* Plus (𝓞 K) K :=
  (ι.toRingHom.comp (algebraMap (𝓞 L) L)).codRestrict
    (integralClosure (𝓞 K) (AlgebraicClosure K)) fun a =>
      (show IsIntegral ℤ (ι a.val) from
        IsIntegral.map (ι.restrictScalars ℤ) a.property).tower_top

omit [NumberField K] [NumberField L] in
private theorem onInt_comm (ι : Emb K L) :
    (onInt ι).comp (algebraMap (𝓞 K) (𝓞 L)) = algebraMap (𝓞 K) _ :=
  RingHom.ext fun a => Subtype.ext (ι.commutes a)

omit [NumberField K] in
private theorem sepInt (ι κ : Emb K L) (hne : ι ≠ κ) :
    ∃ a, onInt ι a ≠ onInt κ a := by
  by_contra! h
  have : ι.toRingHom = κ.toRingHom :=
    IsFractionRing.ringHom_ext fun a => congrArg Subtype.val (h a)
  exact hne (AlgHom.ext fun a => DFunLike.congr_fun this a)

private theorem separates (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    ∀ᶠ v : FinitePrime K in cofinite, ∀ u : Plus (𝓞 K) K →+* ac v,
      u.comp (algebraMap (𝓞 K) _) = residueMap v →
        Function.Injective (fun ι : Emb K L => u.comp (onInt ι)) := by
  have step (ι κ : Emb K L) : ∀ᶠ v : FinitePrime K in cofinite,
      ∀ u : Plus (𝓞 K) K →+* ac v, u.comp (algebraMap (𝓞 K) _) = residueMap v →
        u.comp (onInt ι) = u.comp (onInt κ) → ι = κ := by
    by_cases h : ι = κ
    · exact .of_forall fun _ _ _ _ => h
    obtain ⟨a, ha⟩ := sepInt _ _ h
    filter_upwards [survives _ _ ha] with v hv u hu e
    exact False.elim (hv u hu (DFunLike.congr_fun e a))
  filter_upwards [eventually_all.mpr fun ι => eventually_all.mpr (step ι)]
    with v hv u hu ι κ e
  exact hv _ _ u hu e

private theorem fromInt {v : FinitePrime K} (u : Plus (𝓞 K) K →+* ac v)
    (hu : u.comp (algebraMap (𝓞 K) _) = residueMap v)
    (x : 𝓞 L →+* ac v)
    (hx : x.comp (algebraMap (𝓞 K) _) = residueMap v) :
    ∃ ι : Emb K L, u.comp (onInt ι) = x := by
  let i : Emb K L := IsAlgClosed.lift
  let := (onInt i).toAlgebra
  have : IsScalarTower (𝓞 K) (𝓞 L) (Plus (𝓞 K) K) :=
    IsScalarTower.of_algebraMap_eq' (onInt_comm i).symm
  have : Algebra.IsIntegral (𝓞 L) (Plus (𝓞 K) K) :=
    Algebra.IsIntegral.tower_top (𝓞 K)
  have hi : Function.Injective (algebraMap (𝓞 L) (Plus (𝓞 K) K)) :=
    fun _ _ e => Subtype.ext (i.injective (congrArg Subtype.val e))
  obtain ⟨y, rfl⟩ := lift_ac hi x
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] at hx
  obtain ⟨σ, rfl⟩ := Plus.transitive u y (hu.trans hx.symm)
  exact ⟨σ.toAlgHom.comp i, rfl⟩

open Polynomial FiniteField in
private theorem fixed_residue {v : FinitePrime K} (x : ac v) :
    x ^ q v = x ↔ ∃ y, algebraMap (residue v) _ y = x := by
  let := Fintype.ofFinite (residue v)
  rw [← card_residue, Nat.card_eq_fintype_card]
  constructor
  · intro eq
    have h : Splits (X ^ Fintype.card (residue v) - X : Polynomial (residue v)) := by
      rw [splits_iff_card_roots, roots_X_pow_card_sub_X, Finset.card_val, Finset.card_univ,
        X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]
    exact h.mem_range_of_isRoot (X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card)
      (by simp [IsRoot, eq])
  · rintro ⟨y, rfl⟩
    rw [← map_pow, pow_card]

private def target (L : Type) [Field L] [Algebra K L]
    (v : FinitePrime K) : Set (𝓞 L →+* ac v) :=
  { x | x.comp (algebraMap (𝓞 K) _) = residueMap v ∧ ∀ a, x a ^ q v = x a }

omit [NumberField L] in
private theorem card_samples (v : FinitePrime K) :
    Nat.card (samples (forget K L) v) = Nat.card (target L v) := by
  let j := algebraMap (residue v) (ac v)
  let f (x : samples (forget K L) v) := j.comp (Spec.preimage x.val).hom
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    rw [← Spec.map_preimage x.val, ← Spec.map_preimage y.val]
    congr 1
    ext a
    exact j.injective (DFunLike.congr_fun e a)
  suffices Set.range f = target L v by rw [← this, Nat.card_range_of_injective inj]
  ext x
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨x, rfl⟩ := Spec.map_surjective x
    dsimp only [f]
    rw [Spec.preimage_map]
    rw [forget, ← Spec.map_comp] at hx
    have e := congrArg CommRingCat.Hom.hom (Spec.map_injective hx)
    exact ⟨by rw [RingHom.comp_assoc]; exact congrArg j.comp e,
      fun a => (fixed_residue _).mpr ⟨_, rfl⟩⟩
  · rintro ⟨over, h⟩
    obtain ⟨y, rfl⟩ := through_ring x j j.injective fun a => (fixed_residue _).mp (h a)
    refine ⟨⟨Spec.map (CommRingCat.ofHom y), ?_⟩, ?_⟩
    · rw [forget, ← Spec.map_comp, special]
      congr 1
      ext a
      exact j.injective (DFunLike.congr_fun over a)
    · dsimp only [f]; rw [Spec.preimage_map]; rfl

/-- Away from finitely many primes, the number of residue branches fixed
by Frobenius (i.e. the number of rational points upstairs over this
prime) equals the number of embeddings fixed by Frobenius. -/
theorem forget_count (L : Type) [Field L] [NumberField L] [Algebra K L] (F : Frame K) :
    ∀ᶠ v in cofinite, Nat.card (samples (forget K L) (F.index v)) =
      Nat.card (fixedEmb L (F.frob v)⁻¹) := by
  filter_upwards [F.index.injective.tendsto_cofinite.eventually (separates K L)] with s sep
  let v := F.index s
  let σ := F.frob s
  obtain ⟨u, hu, huσ⟩ := reduction v _ σ (F.arithmetic s)
  let g (ι : Emb K L) := u.comp (onInt ι)
  have inj : Function.Injective g := sep u hu
  have equiv (ι : Emb K L) :
      (∀ a, g ι a ^ q v = g ι a) ↔ ∀ a, σ⁻¹ (ι a) = ι a := by
    have row a : g ι a ^ q v = g (σ.toAlgHom.comp ι) a := (huσ _).symm
    simp_rw [row, ← RingHom.ext_iff]
    rw [inj.eq_iff, AlgHom.ext_iff]
    exact forall_congr' fun a =>
      σ.toEquiv.eq_symm_apply.symm.trans eq_comm
  let f (ι : fixedEmb L σ⁻¹) := g ι.val
  have h : Set.range f = target L v := by
    ext x
    constructor
    · rintro ⟨ι, rfl⟩
      exact ⟨by dsimp only [f, g]; rw [RingHom.comp_assoc, onInt_comm, hu],
        (equiv _).mpr ι.property⟩
    · rintro ⟨hx, hf⟩
      obtain ⟨ι, rfl⟩ := fromInt _ hu _ hx
      exact ⟨⟨ι, (equiv _).mp hf⟩, rfl⟩
  rw [card_samples, ← h]
  exact Nat.card_range_of_injective (f := f) (inj.comp Subtype.val_injective)

end

open Topology


variable (K L)

theorem permutation :
    ∃ C : Rho (Galois K), C.Artin ∧ ∀ σ, C.char σ = Nat.card (fixedEmb L σ) := by
  let : MulAction (Galois K) (Emb K L) := {
    smul σ ι := σ.toAlgHom.comp ι
    one_smul _ := rfl
    mul_smul _ _ _ := rfl
  }
  let V := Representation.ofMulAction ℂ (Galois K) (Emb K L)
  refine ⟨Rho.of V, ?_, fun σ => ?_⟩
  · have h (ι : Emb K L) : ∀ᶠ σ : Galois K in 𝓝 1, σ • ι = ι := by
      have : FiniteDimensional K ι.fieldRange := Module.Finite.of_surjective
        (AlgHom.equivFieldRange ι).toLinearMap (AlgHom.equivFieldRange ι).surjective
      filter_upwards [ι.fieldRange.fixingSubgroup_isOpen.mem_nhds
        (ι.fieldRange.fixingSubgroup.one_mem)] with σ hσ
      exact AlgHom.ext fun a => hσ ⟨ι a, a, rfl⟩
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [eventually_all.mpr h] with σ hσ
    change V σ = 1
    ext
    simp [V, Representation.ofMulAction_single, hσ]
  · exact (Representation.trace_ofMulAction ℂ (Emb K L) σ).trans (by
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => AlgHom.ext_iff))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW
