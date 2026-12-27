module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRFormula
public import Mathlib.RingTheory.Trace.Basic

/-!
# Expanding geometric de Rham actions

A finite field of definition of a geometric map supplies coefficients
for a de Rham expansion, by trace-dual interpolation.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Module _root_.Matrix Matrix Common Hodge

section Trace

variable {K E L ι : Type*}
    [Field K] [Field E] [Algebra K E] [Field L] [Algebra K L] [IsAlgClosed L]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] [Fintype ι] [DecidableEq ι]

lemma traceDual_sum (b : Basis ι K E) (σ τ : E →ₐ[K] L) [Decidable (σ = τ)] :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  classical
  let X : Matrix (E →ₐ[K] L) ι L := .of fun ρ i => ρ (b i)
  let Y : Matrix ι (E →ₐ[K] L) L := .of fun i ρ => ρ (b.traceDual i)
  have e : X * Y = 1 := by
    rw [mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq
      ((AlgHom.card K E L).trans (finrank_eq_card_basis b)))]
    ext i j
    simp only [mul_apply, Y, X, of_apply, ← map_mul, ← trace_eq_sum_embeddings,
      Basis.trace_traceDual_mul, one_apply]
    by_cases h : i = j <;> simp [h,Ne.symm]
  change (X * Y) σ τ = _
  rw [e, one_apply]
  split_ifs <;> rfl

end Trace

variable {V W : Coeff} {p : Nat.Primes}
    (f : GeoMap V W)

local notation "Ω" => AlgebraicClosure ℚ
abbrev atConj (x : DR (base p) (V.localRep p).V) (g : GalAbs ℚ) :
    Periods p (W.localRep p).V :=
  Periods.map p (f.conjV p g) x.val

lemma conjV_mul (k : Gp p) (g : GalAbs ℚ) :
    ((W.localRep p).V.ρ k).comp (f.conjV p g) =
      (f.conjV p ((ratPlace p).loc k * g)).comp ((V.localRep p).V.ρ k) := by
  refine LinearMap.ext fun x => ?_
  let r := algebraMap ℤ_[p] ℚ_[p]
  let h := (ratPlace p).loc k
  change (W.act p h).map r *ᵥ (((f.conj g).castInt ℤ_[p]).map r *ᵥ x) =
    ((f.conj (h * g)).castInt ℤ_[p]).map r *ᵥ ((V.act p h).map r *ᵥ x)
  rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, f.spec_mul]

lemma gal_conj (x : DR (base p) (V.localRep p).V) (k : Gp p) (g : GalAbs ℚ) :
    Periods.gal (base p) (W.localRep p).V k (f.atConj x g) =
      f.atConj x ((ratPlace p).loc k * g) := by
  unfold atConj
  rw [Periods.gal_def, ← Periods.map_comp, conjV_mul, Periods.map_comp,
    ← Periods.map_smul_gal, ← Periods.gal_def, (mem_DR ..).mp x.property]

lemma smul_emb (k : Gp p) (a : Ω) :
    k • emb p a = emb p ((ratPlace p).loc k a) := by
  change k • algebraMap (PadicAlgCl p) (BDR p) ((ratPlace p).prolong a) =
    algebraMap (PadicAlgCl p) (BDR p) ((ratPlace p).prolong ((ratPlace p).loc k a))
  rw [BDR.smul_algebraMap]
  exact congrArg (algebraMap (PadicAlgCl p) (BDR p))
    (GalAbs.restrict_apply (ratPlace p).prolong k a).symm

section

variable {K : Type*} [Field K] [CharZero K] (i : K →ₐ[ℚ] Ω)

theorem lift_exists (τ : K →ₐ[ℚ] Ω) : ∃ g : GalAbs ℚ, ∀ a, g (i a) = τ a := by
  let := i.toAlgebra
  exact ⟨AlgEquiv.ofBijective (τ.liftNormal Ω) (AlgHom.normal_bijective _ _ _ _),
    τ.liftNormal_commutes Ω⟩

private def lift (τ : K →ₐ[ℚ] Ω) := (lift_exists i τ).choose

private lemma lift_apply (τ : K →ₐ[ℚ] Ω) (a : K) :
    lift i τ (i a) = τ a :=
  (lift_exists i τ).choose_spec a

def DefinedOver : Prop :=
  ∀ g h : GalAbs ℚ, (∀ a, g (i a) = h (i a)) → f.conj g = f.conj h

variable {f i}

lemma DefinedOver.atConj_eq (hf : f.DefinedOver i)
    (x : DR (base p) (V.localRep p).V) {g h : GalAbs ℚ}
    (e : ∀ a, g (i a) = h (i a)) :
    f.atConj x g = f.atConj x h := by
  unfold atConj conjV
  rw [hf g h e]

variable (f i)

private def cell (x : DR (base p) (V.localRep p).V) (a : K) (τ : K →ₐ[ℚ] Ω) :
    Periods p (W.localRep p).V :=
  emb p (τ a) • f.atConj x (lift i τ)

variable {f i} (hf : f.DefinedOver i)
include hf

private lemma cell_gal (x : DR (base p) (V.localRep p).V)
    (a : K) (τ : K →ₐ[ℚ] Ω) (k : Gp p) :
    Periods.gal (base p) (W.localRep p).V k (cell f i x a τ) =
      cell f i x a (((AlgEquiv.refl (R := ℚ) (A₁ := K)).arrowCongr ((ratPlace p).loc k)) τ) := by
  unfold cell
  rw [Periods.gal_smul, gal_conj, smul_emb]
  congr 1
  apply hf.atConj_eq
  intro
  rw [lift_apply, AlgEquiv.mul_apply, lift_apply]
  rfl

variable [FiniteDimensional ℚ K]
private lemma cell_mem (x : DR (base p) (V.localRep p).V) (a : K) :
    (∑ τ, cell f i x a τ) ∈ DR.space (base p) (W.localRep p).V := by
  refine (mem_DR ..).mpr fun k => ?_
  rw [map_sum]
  simp_rw [cell_gal hf]
  exact Equiv.sum_comp _ _

variable {ι : Type*} [Fintype ι]
    (x : DR (base p) (V.localRep p).V) (b : Basis ι ℚ K)

theorem DefinedOver.drFormula_basis_filtered :
    ∃ y, f.DRFormula x (fun j => i (b j)) y ∧
      ∀ j, x ∈ DR.fil (base p) _ j → ∀ n, y n ∈ DR.fil (base p) _ j := by
  classical
  have good (j) (hx : x ∈ DR.fil (base p) _ j) (a : K) :
      ∑ τ, cell f i x a τ ∈ Periods.fil p _ j := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    change algebraMap (PadicAlgCl p) (BDR p) _ • _ ∈ _
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ _ (Periods.map_mem_fil _ hx)
  refine ⟨fun n => ⟨_, cell_mem hf x (b.traceDual n)⟩, ?_, fun j hx n => good j hx _⟩
  rw [DRFormula_iff_periods]
  intro g
  let σ : K →ₐ[ℚ] Ω := g.toAlgHom.comp i
  change f.atConj x g =
    ∑ j, emb p (σ (b j)) • ∑ τ, cell f i x (b.traceDual j) τ
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [cell, smul_smul, ← map_mul, ← Finset.sum_smul, ← map_sum,
    traceDual_sum, apply_ite (emb p), map_one, map_zero, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq, _root_.ite_eq_left (Finset.mem_univ _)]
  exact hf.atConj_eq x fun a => (lift_apply i σ a).symm

theorem DefinedOver.drFormula_basis :
    ∃ y, f.DRFormula x (fun j => i (b j)) y :=
  let ⟨y,h,_⟩ := hf.drFormula_basis_filtered x b
  ⟨y,h⟩

end

lemma exists_definedOver :
    ∃ K : IntermediateField ℚ Ω, FiniteDimensional ℚ K ∧ f.DefinedOver K.val := by
  have t := (IsLocallyConstant.iff_isOpen_fiber_apply.mp f.shift_isLocallyConstant 1).mem_nhds
    (show 1 ∈ {g | f.shift g = f.shift 1} from rfl)
  obtain ⟨K,fin,hK⟩ := (krullTopology_mem_nhds_one_iff ℚ Ω _).mp t
  refine ⟨K, fin, fun g h e => ?_⟩
  have t : f.shift (h⁻¹ * g) = f.shift 1 := by
    apply hK
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    rw [AlgEquiv.mul_apply, show g a = h a from e ⟨a,ha⟩]
    exact h.symm_apply_apply _
  have : f.shift g = f.shift h := by
    rw [← mul_inv_cancel_left h g, shift_mul, t, shift_one]
  exact congrArg GeoMap.matrix this

theorem exists_drFormula_filtered (x : DR (base p) (V.localRep p).V) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → Ω), ∃ y, f.DRFormula x a y ∧
      ∀ j, x ∈ DR.fil (base p) _ j → ∀ n, y n ∈ DR.fil (base p) _ j := by
  obtain ⟨K,_,h⟩ := f.exists_definedOver
  exact ⟨_,_,_,h.drFormula_basis_filtered x (finBasis ℚ K)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
