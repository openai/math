module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import Mathlib.Topology.Algebra.Group.Units

/-!
# The local table and its coordinates

Multiplicative characters indexed by all embeddings can be realized on
the product of local multiplicative groups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]

variable {ℓ : Primes}

variable (K) in
/-- Places over the coefficient prime. -/
abbrev Focus (ℓ : Primes) := {v : FPlace K // v.below ℚ = ratPlace ℓ}

variable (K) in
abbrev Table (ℓ : Primes) := (w : Focus K ℓ) → w.1.Completion

lemma mem_focus (v : FPlace K) : v.below ℚ = ratPlace ℓ ↔ v.p = ℓ := by
  rw [v.below_rat]

def diag (ℓ : Primes) : K →+* Table K ℓ := algebraMap _ _

def diagU (ℓ : Primes) : Kˣ →* (Table K ℓ)ˣ :=
  Units.map (diag ℓ).toMonoidHom

lemma diag_apply (x : K) (w : Focus K ℓ) :
    diag ℓ x w = algebraMap K w.1.Completion x := rfl

lemma val_diagU (x : Kˣ) :
    ↑(diagU ℓ x) = diag ℓ (x : K) := rfl

lemma dense_diag (ℓ : Primes) : DenseRange (diag (K := K) ℓ) :=
  FPlace.denseRange_pi Subtype.val Subtype.val_injective

lemma table_algebra : ∃ _ : NormedAlgebra ℚ_[ℓ] (Table K ℓ),
    FiniteDimensional ℚ_[ℓ] (Table K ℓ) := by
  have h (v : FPlace K) (hv : v.p = ℓ) :
      ∃ _ : NormedAlgebra ℚ_[ℓ] v.Completion, FiniteDimensional ℚ_[ℓ] v.Completion := by
    subst ℓ; exact ⟨inferInstance, inferInstance⟩
  choose a d using fun w : Focus K ℓ => h w.1 ((mem_focus _).mp w.2)
  exact ⟨inferInstance, inferInstance⟩

lemma table_span [NormedAlgebra ℚ_[ℓ] (Table K ℓ)] {ι : Type*} [Finite ι]
    (b : ι → K) (hb : Submodule.span ℚ (Set.range b) = ⊤) :
    Submodule.span ℚ_[ℓ] (Set.range (diag ℓ ∘ b)) = ⊤ := by
  let S := Submodule.span ℚ_[ℓ] (Set.range (diag ℓ ∘ b))
  have : FiniteDimensional ℚ_[ℓ] S := Module.Finite.span_of_finite _ (Set.finite_range _)
  refine top_unique (fun x _ => ?_)
  refine (dense_diag ℓ).induction_on x S.closed_of_finiteDimensional ?_
  intro y
  have ha : ∀ z ∈ Submodule.span ℚ (Set.range b), diag ℓ z ∈ S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ hm => obtain ⟨i, rfl⟩ := hm; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul c z _ hz =>
      rw [map_rat_smul]
      exact (S.restrictScalars ℚ).smul_mem _ hz
  exact ha y (hb.symm ▸ trivial)

section Place

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

lemma focus_extension (ℓ : Primes) [NormedAlgebra ℚ_[ℓ] F] (i : K →+* F) :
    ∃ (w : Focus K ℓ) (j : w.1.Completion →+* F),
      Isometry j ∧ ∀ x : K, j (algebraMap K _ x) = i x := by
  let a : AbsoluteValue K ℝ := (NormedField.toAbsoluteValue F).comp i.injective
  have hna : IsNonarchimedean a := by
    intro x y
    change ‖i (x + y)‖ ≤ _
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  have ha : a (ℓ.val : K) = (ℓ.val : ℝ)⁻¹ := by
    change ‖i _‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[ℓ] F), norm_algebraMap', Padic.norm_p]
  obtain ⟨v, hv⟩ := FPlace.exists_abs a hna ℓ ha
  have hp : v.p = ℓ := by
    apply Subtype.ext
    symm
    rw [← ℓ.property.dvd_iff_eq v.p.property.ne_one, ← v.natCast_mem, ← v.abs_lt_one_iff_mem]
    rw [hv]
    change a (ℓ.val : K) < 1
    rw [ha, ← Padic.norm_p]
    exact Padic.norm_p_lt_one
  obtain ⟨j, hj, h⟩ := exists_extend_norm _ v.dense i (DFunLike.congr_fun hv.symm)
  exact ⟨⟨v, (mem_focus _).mpr hp⟩, j, AddMonoidHomClass.isometry_of_norm j hj, h⟩

end Place

variable (K) in
abbrev Tag := K →ₐ[ℚ] ℂ

variable (K) in
abbrev center : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ K ℂ

section
omit [Places K]

lemma card_tag : Fintype.card (Tag K) = Module.finrank ℚ K :=
  AlgHom.card _ _ _

lemma mem_center (σ : Tag K) (x : K) : σ x ∈ center K :=
  σ.fieldRange_le_normalClosure ⟨x, rfl⟩

def monomial (b : Tag K → ℤ) : Kˣ →* ℂˣ :=
  ∏ σ : Tag K, Units.map σ.toRingHom.toMonoidHom ^ b σ

lemma monomial_apply (b : Tag K → ℤ) (x : Kˣ) :
    (monomial b x : ℂ) = ∏ σ : Tag K, σ x ^ b σ := by
  simp [monomial]

lemma monomial_mem (b : Tag K → ℤ) (x : Kˣ) :
    (monomial b x : ℂ) ∈ center K := by
  rw [monomial_apply]
  exact (center K).prod_mem (fun σ _ => zpow_mem (mem_center σ x) _)

end

variable {F : Type} [NontriviallyNormedField F]
  [Algebra ℚ_[ℓ] ℂ] [NormedAlgebra ℚ_[ℓ] F]

variable (K) in
structure Labels (h : F →ₐ[ℚ_[ℓ]] ℂ) where
  tag : Tag K → (Table K ℓ)ˣ →* Fˣ
  continuous : ∀ σ, Continuous (tag σ)
  global : ∀ σ (x : Kˣ), h (tag σ (diagU ℓ x)) = σ x

namespace Labels
variable {h : F →ₐ[ℚ_[ℓ]] ℂ} (L : Labels K h)

def mark (b : Tag K → ℤ) : (Table K ℓ)ˣ →* Fˣ :=
  ∏ σ : Tag K, L.tag σ ^ b σ

lemma mark_apply (b : Tag K → ℤ) (x : (Table K ℓ)ˣ) :
    L.mark b x = ∏ σ : Tag K, L.tag σ x ^ b σ := by
  simp [mark]

lemma mark_zpow {b b' : Tag K → ℤ} {n : ℤ} (hb : ∀ σ, b σ * n = b' σ)
    (x : (Table K ℓ)ˣ) :
    L.mark b x ^ n = L.mark b' x := by
  simp_rw [mark_apply, ← Finset.prod_zpow, ← zpow_mul, hb]

lemma continuous_mark (b : Tag K → ℤ) : Continuous (L.mark b) := by
  change Continuous (fun x => L.mark b x)
  simp_rw [mark_apply]
  exact continuous_finsetProd _ (fun σ _ => (L.continuous σ).zpow _)

lemma global_mark (b : Tag K → ℤ) (x : Kˣ) :
    h (L.mark b (diagU ℓ x)) = (monomial b x : ℂ) := by
  simp_rw [mark_apply, monomial_apply, Units.coe_prod, map_prod, Units.val_zpow_eq_zpow_val,
    map_zpow₀, L.global]

lemma nonempty [LocalFld F] (hs : (center K : Set ℂ) ⊆ Set.range h) :
    Nonempty (Labels K h) := by
  suffices ∀ σ : Tag K, ∃ c : (Table K ℓ)ˣ →* Fˣ, Continuous c ∧
      ∀ x : Kˣ, h (c (diagU ℓ x)) = σ x by
    choose c c_cont c_global using this
    exact ⟨c, c_cont, c_global⟩
  intro σ
  choose i hi using fun x => hs (mem_center σ x)
  let k : K →+* F :=
    { toFun := i
      map_one' := h.injective (by simp [hi])
      map_zero' := h.injective (by simp [hi])
      map_add' := fun _ _ => h.injective (by simp [hi])
      map_mul' := fun _ _ => h.injective (by simp [hi]) }
  obtain ⟨w, j, jc, jx⟩ := focus_extension ℓ k
  let p : Table K ℓ →+* F := j.comp (Pi.evalRingHom _ w)
  refine ⟨Units.map p.toMonoidHom,
    Units.continuous_map (jc.continuous.comp (continuous_apply w)), ?_⟩
  intro x
  change h (j (algebraMap K _ (x : K))) = _
  rw [jx]
  exact hi _

end Labels

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
