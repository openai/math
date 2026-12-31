module

public import OAI.NumberTheory.Langlands.FRep.Models
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox
import OAI.NumberTheory.Langlands.LocalClosureEmbeddings

/-!
# Export matrix models

Split over all embeddings of the companion field. Integrality criterion
by simultaneous approximation using global integers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open _root_.NumberField

variable {p : ℕ} [Fact p.Prime]
variable {S : Type} [Finite S]

private theorem approximate {E : Type} [Field E] [NumberField E]
    (σ : S → E →+* QpBar p) (v : S → FinPlace E)
    (τ : ∀ s, (v s).Comp →+* QpBar p) (hc : ∀ s, Continuous (τ s))
    (he : ∀ s x, τ s (algebraMap E _ x) = σ s x)
    (a : ∀ w : FinPlace E, w.Comp) (ha : ∀ w, ‖a w‖ ≤ 1) :
    (fun s => τ s (a (v s))) ∈ closure (Set.range (fun (x : 𝓞 E) s => σ s x)) := by
  let V := Set.range v
  have : Finite V := (Set.finite_range v).to_subtype
  let f : (∀ w : V, integers w.val.Comp) → (S → QpBar p) :=
    fun b s => τ s (b ⟨v s,s,rfl⟩)
  have cf : Continuous f := continuous_pi fun s =>
    (hc s).comp (continuous_subtype_val.comp (continuous_apply (⟨v s,s,rfl⟩ : V)))
  let b : ∀ w : V, integers w.val.Comp := fun w => ⟨a w, ha w⟩
  show f b ∈ _
  refine (FinPlace.denseRange_pi_int (fun w : V => w.val) Subtype.val_injective).induction_on b
    (isClosed_closure.preimage cf) (fun x => subset_closure ⟨x,?_⟩)
  exact funext fun s => (he s x).symm

variable [PeriodRings]
variable {X : FRep (QpBar p) (AbsGal ℚ)} {j : AlgClosure ℚ →+* QpBar p}
  {E : IntermediateField ℚ (AlgClosure ℚ)} [NumberField E]

theorem model_export (M : X.ModelFamily j E)
    (σ : S → E →+* QpBar p) (j' : S → AlgClosure ℚ →+* QpBar p)
    (e : ∀ s (x : E), σ s x = j' s x) :
    ∃ A : S → AbsGal ℚ →* Matrix (Fin X.dim) (Fin X.dim) (QpBar p),
      (∀ s, X.Companions j (.ofMatrix (A s)) (j' s)) ∧ (∀ s, Continuous (A s)) ∧
      ∀ g i d, (fun s => A s g i d) ∈ closure (Set.range (fun (x : 𝓞 E) s => σ s x)) := by
  choose v hv τ hτ he using fun s => FinPlace.exists_extend_bar (σ s)
  refine ⟨fun s => (τ s).mapMatrix.toMonoidHom.comp (M (v s)).matrices, ?_, ?_, ?_⟩
  · intro s
    exact (M _).compatible _ (hτ s).continuous _ (fun x => (he s x).trans (e s x))
  · intro s
    exact continuous_matrix fun i d =>
      (hτ s).continuous.comp ((M _).continuous.matrix_elem i d)
  · intro g i d
    exact approximate σ v τ (fun s => (hτ s).continuous) he
      (fun w => (M w).matrices g i d) (fun w => (M w).integral g i d)

end OAI.NumberTheory.Langlands.BlochKato.TP
