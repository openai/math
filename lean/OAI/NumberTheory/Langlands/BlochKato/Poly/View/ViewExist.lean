module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.View

import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality

/-! # Embedding existence -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace View

open ArithmeticGeometry.Langlands

variable {E : Type} [Field E] [NumberField E]
variable (p : ℕ) [Fact p.Prime]
open Cardinal Topology Filter

lemma qpBar_card : #(QpBar p) = 𝔠 := by
  have upper : #ℚ_[p] ≤ 𝔠 := by
    have h (x : ℚ_[p]) : ∃ a : ℕ → ℚ, Tendsto (fun n => (a n : ℚ_[p])) atTop (𝓝 x) := by
      obtain ⟨s, hs, hx⟩ := mem_closure_iff_seq_limit.mp (Padic.denseRange_ratCast p x)
      choose a ha using hs
      exact ⟨a, (funext ha).symm ▸ hx⟩
    choose a ha using h
    have hi : Function.Injective a := fun x y e =>
      tendsto_nhds_unique (ha x) (by rw [e]; exact ha y)
    refine (mk_le_of_injective hi).trans ?_
    rw [mk_arrow, mk_eq_aleph0, mk_eq_aleph0, lift_aleph0, aleph0_power_aleph0]
  exact le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
      (max_le upper aleph0_lt_continuum.le))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap ℚ_[p] _).injective))

open IsAlgClosed in
lemma match_embeddings {K B : Type} [Field K] [IsAlgClosed K] [Field B]
    (hk : #K = 𝔠) (hb : #B ≤ ℵ₀)
    (f : B →+* K) (g : B →+* ℂ) :
    ∃ e : K ≃+* ℂ, e.toRingHom.comp f = g := by
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨i⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (by
    rw [← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hb
          (hk.symm ▸ aleph0_lt_continuum),
        ← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hb
          (mk_complex.symm ▸ aleph0_lt_continuum),
        hk, mk_complex])
  have := isAlgClosure_of_transcendence_basis _ hs
  have := isAlgClosure_of_transcendence_basis _ ht
  let j := hs.1.aevalEquiv.symm.trans <| (MvPolynomial.renameEquiv B i).trans ht.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K ℂ j.toRingEquiv, RingHom.ext fun x =>
    (IsAlgClosure.equivOfEquiv_algebraMap K ℂ j.toRingEquiv (algebraMap B _ x)).trans ?_⟩
  exact congrArg Subtype.val (j.commutes x)

lemma embedding (v : FinPlace E) : Nonempty (PEmbedding v.p.val v.Comp) :=
  let f : v.Comp →ₐ[ℚ_[v.p.val]] QpBar v.p.val := IsAlgClosed.lift
  ⟨⟨f.toRingHom, isometry_of_isAlgebraic f⟩⟩

variable (E) in
lemma small : #E ≤ ℵ₀ := by
  simpa only [mk_eq_aleph0 ℚ, max_self] using Algebra.IsAlgebraic.cardinalMk_le_max ℚ E

variable {p}

lemma leg (v : FinPlace E) (τ : PEmbedding v.p.val v.Comp) (σ : E →+* ℂ) :
    ∃ ι, (View.mk v τ ι).foot = σ :=
  match_embeddings (qpBar_card _) (small E) (τ.val.comp (algebraMap E v.Comp)) σ

lemma through (v : FinPlace E) (σ : E →+* ℂ) :
    ∃ x : View E, x.v = v ∧ x.foot = σ := by
  obtain ⟨τ⟩ := embedding v
  obtain ⟨ι, h⟩ := leg v τ σ
  exact ⟨_, rfl, h⟩

end View

end OAI.NumberTheory.Langlands.BlochKato.Poly
