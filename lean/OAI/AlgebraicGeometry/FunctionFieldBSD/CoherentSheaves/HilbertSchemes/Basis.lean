module
public import Mathlib.RingTheory.Nakayama

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutPush
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank

/-! # Nakayama for bases -/

@[expose] public section
noncomputable section

open Module Function

namespace OAI.NumberTheory.Transcendence

variable {R S M N ι : Type} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N] [Module.Finite R M]
  {σ : R →+* S}

lemma span_reduction (surj : Surjective σ) (jac : RingHom.ker σ ≤ Ideal.jacobson ⊥)
    (f : M →ₛₗ[σ] N) (ker : f.ker ≤ RingHom.ker σ • ⊤)
    {v : ι → M} (sp : Submodule.span S (Set.range fun i => f (v i)) = ⊤) :
    Submodule.span R (Set.range v) = ⊤ := by
  have : RingHomSurjective σ := ⟨surj⟩
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    jac (le_trans ?_ (sup_le_sup_left ker _)))
  rw [← Submodule.comap_map_eq, Submodule.map_span, ← Set.range_comp,
    Function.comp_def, sp, Submodule.comap_top]

lemma IsBC.basis_lift [Module.Free R M] [Nontrivial S] [_root_.Finite ι]
    {f : M → N} (h : IsBC σ f)
    (surj : Surjective σ) (jac : RingHom.ker σ ≤ Ideal.jacobson ⊥)
    (b : Basis ι S N) (v : ι → M) (e : ∀ i, f (v i) = b i) :
    ∃ b : Basis ι R M, ∀ i, b i = v i := by
  have := σ.domain_nontrivial
  let := Fintype.ofFinite ι
  have sp := span_reduction surj jac h.linearMap
    (fun x hx => (h.eq_zero_iff_of_surjective surj x).mp hx)
    (v := v) (by change Submodule.span S (Set.range fun i => f (v i)) = _
                 simp_rw [e]; exact b.span_eq)
  have card : Fintype.card ι = finrank R M :=
    (finrank_eq_card_basis b).symm.trans h.finrank_eq
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v sp.ge card, fun i => by
    rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩

end OAI.NumberTheory.Transcendence
