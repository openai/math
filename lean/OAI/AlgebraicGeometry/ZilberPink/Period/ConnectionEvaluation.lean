module

public import OAI.AlgebraicGeometry.ZilberPink.Period.FieldVelocity
import OAI.AlgebraicGeometry.ZilberPink.Period.Flatness

/-!
# Root readout
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard FormalFlags

lemma baseConnection_iff_concordant : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    {f : K →+* ★ ℂ} {X : InternalSystem} [Finite X.index.E] {x}, PlaceIn f X x →
      ∀ A, BaseConnection f X x A ↔ Concordant f A (X.connectionAt x) := by
  eventually M =>
  intro K _ _ f X _ x hx A
  constructor
  · intro h D E e
    obtain ⟨d,hd⟩ := ‡exists_direction X E x
    exact (h D d ((‡tempo_direction hx e d).mpr hd)).trans (‡connectionAt_matrix hd).symm
  · intro h D d hd
    obtain ⟨E,e⟩ := extend_der f D
    exact (h D E e).trans (‡connectionAt_matrix ((‡tempo_direction hx e d).mp hd))

lemma BaseConnection.unique : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    {f : K →+* ★ ℂ} {X : InternalSystem} [Finite X.index.E] {x}, PlaceIn f X x →
      ∀ {A B}, BaseConnection f X x A → BaseConnection f X x B → A = B := by
  eventually M =>
  intro K _ _ f X _ x hx A B h k
  exact ((‡baseConnection_iff_concordant hx A).mp h).unique ((‡baseConnection_iff_concordant hx B).mp k)

lemma BaseConnection.balanced : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    {f : K →+* ★ ℂ} {X : InternalSystem} [Finite X.rank.E], LimitedSize X → ☆(X.X.Good) →
      ∀ {x}, PlaceIn f X x → ☆(x ∈ X.X.base) →
        ∀ {A}, BaseConnection f X x A → Balanced A := by
  eventually M =>
  intro K _ _ f X _ l g x hx b A h
  have := ‡finite_index l
  exact (‡balanced_connectionAt l g b).descend ((‡baseConnection_iff_concordant hx A).mp h)

lemma entryMatrix_range : ∀ᵂ M, ∀ {K : Type} [Field K] {f : K →+* ★ ℂ} {X : InternalSystem},
    LimitedSize X → FormIn f X → ∀ {x}, PlaceIn f X x →
      ∀ a r c, X.entryMatrix x a r c ∈ Set.range f := by
  eventually M =>
  rintro K _ f X ⟨m,hm,s⟩ h x hx a r c
  let p : ReturnEstimates.MP X.index := ✧(X.X.ω a r c)
  have e : X.entryMatrix x a r c = p.eval ✧x := by
    simp only [InternalSystem.entryMatrix, of_apply]
    transfer +zeta; rfl
  rw [e]
  apply ‡ReturnEstimates.mv_eval_mem _ f.fieldRange
  · intro i
    exact ‡PlaceIn.range hx _ (by transfer; exact ⟨i,rfl⟩)
  · exact ‡psize_degree hm (by transfer +zeta [s]; exact s.form _ _ _)
  · intro i
    exact ‡FormIn.range h _ (by transfer +zeta; exact ⟨_,_,_,_,rfl⟩)
  · apply hm.of_le
    transfer [s]
    exact s.index

lemma exists_baseConnection : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K] {f : K →+* ★ ℂ} {X : InternalSystem},
    LimitedSize X → FormIn f X → ∀ {x}, PlaceIn f X x → ∃ A, BaseConnection f X x A := by
  eventually M =>
  intro K _ _ f X l h x hx
  have := ‡finite_index l
  have r : ∀ i, X.point x i ∈ Set.range f := by
    intro i
    apply ‡PlaceIn.range hx
    unfold InternalSystem.point
    transfer; exact ⟨i,rfl⟩
  obtain ⟨A,k⟩ := exists_concordant_withForm (f := f) r (‡entryMatrix_range l h hx)
  exact ⟨A, (‡baseConnection_iff_concordant hx A).mpr k⟩

end OAI.AlgebraicGeometry.ZilberPink.Period
