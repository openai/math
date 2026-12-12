module

public import OAI.AlgebraicGeometry.ZilberPink.Period.FieldVelocity
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
# Connection constants are algebraic
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

/-- Set of internal coefficients. -/
@[expose] def InternalSystem.formCoeffs [M : World] (X : InternalSystem) : Set (★ ℂ) :=
  {z | ☆(∃ a r c d, z = (X.X.ω a r c).coeff d)}

lemma formIn_iff : ∀ᵂ M, ∀ {K : Type} [Field K] {f : K →+* ★ ℂ} {X : InternalSystem},
    FormIn f X ↔ X.formCoeffs ⊆ Set.range f := by
  eventually M =>
  intro K _ f X
  refine ⟨fun h z hz => ‡FormIn.range h z hz, ?_⟩
  intro h a r c d
  apply h
  rw [InternalSystem.formCoeffs,Set.mem_ofPred]
  transfer; exact ⟨a,r,c,d,rfl⟩

lemma algebraic_formCoeffs : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ z ∈ X.formCoeffs, IsAlgebraic ℚ z := by
  eventually M =>
  rintro X ⟨m,hm,h⟩ z hz
  rw [InternalSystem.formCoeffs,Set.mem_ofPred] at hz
  obtain ⟨p,d,hp,rfl⟩ :
      ∃ (p : ReturnEstimates.MP X.index) (d : ReturnEstimates.Exponents X.index),
        ☆(PSize m p) ∧ z = ☆(p.coeff d) := by
    transfer [h, hz]
    obtain ⟨a,r,c,d,rfl⟩ := hz
    exact ⟨_,d,h.form a r c,rfl⟩
  have k := ‡psize_kill hm (p := p) (by transfer [hp]; exact hp) d
  rw [show ☆(p.coeff d) = p.coeff d by transfer; rfl]
  exact k

lemma formIn_of_isAlgClosed : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (f : K →+* ★ ℂ) {X : InternalSystem}, LimitedSize X → FormIn f X := by
  eventually M =>
  intro K _ _ _ f X h
  apply ((‡formIn_iff) (f := f) (X := X)).mpr
  let := f.toAlgebra
  intro z hz
  have a := ‡algebraic_formCoeffs h z hz
  have b := mem_algebraicClosure_iff.mpr (a.tower_top K)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K (★ ℂ))] at b
  exact b

/-- Internal coefficient range. -/
@[expose] def tones [M : World] {i : Ix} (p : ReturnEstimates.MP i) : Set (★ ℂ) :=
  {z | ☆(∃ d, p.coeff d = z)}

private def speaker {i : FI} (p : MvPolynomial i ℂ) : FI :=
  .of p.support

lemma finite_tones : ∀ᵂ M, ∀ {i : Ix} [Finite i.E],
    ∀ {p : ReturnEstimates.MP i}, ReturnEstimates.LimitedDegree p → (tones p).Finite := by
  eventually M =>
  intro i _ p hp
  have := ‡indexWorld
  -- The support size is limited (as in ReturnEstimates.MvInd).
  let J := Ix.E ☆(speaker p)
  have : Finite J := by
    apply Ix.finite
    apply (‡standard_pow (hp.add standard_one) i.standard).of_le
    transfer
    change Fintype.card p.support ≤ _
    rw [Fintype.card_coe]
    exact p.card_support_le
  refine ((Set.finite_range (fun d : J => ☆(p.coeff d.val))).insert 0).subset ?_
  intro z hz
  rw [tones, Set.mem_ofPred] at hz
  rw [Set.mem_insert_iff,Set.mem_range]
  transfer +zeta [hz]
  obtain ⟨d,rfl⟩ := hz
  exact or_iff_not_imp_left.mpr fun h => ⟨⟨d,MvPolynomial.mem_support_iff.mpr h⟩,rfl⟩

abbrev InternalSystem.entryPoly [M : World] (X : InternalSystem) (a : X.index.E) (r c : X.rank.E) : ReturnEstimates.MP X.index :=
  ☆(X.X.ω a r c)

lemma degree_entryPoly : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ a r c, ReturnEstimates.LimitedDegree (X.entryPoly a r c) := by
  eventually M =>
  rintro X ⟨m,hm,h⟩ a r c
  apply ‡psize_degree hm
  transfer [h]
  exact h.form ..

lemma finite_formCoeffs : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X → X.formCoeffs.Finite := by
  eventually M =>
  intro X h
  have := ‡finite_index h
  have := ‡finite_rank h
  have f : (⋃ a, ⋃ r, ⋃ c, tones (X.entryPoly a r c)).Finite :=
    Set.finite_iUnion fun a => Set.finite_iUnion fun r => Set.finite_iUnion fun c =>
      ‡finite_tones (‡degree_entryPoly h a r c)
  refine f.subset ?_
  intro z hz
  rw [InternalSystem.formCoeffs,Set.mem_ofPred] at hz
  simp only [Set.mem_iUnion, tones, Set.mem_ofPred]
  transfer [hz]
  obtain ⟨a,r,c,d,e⟩ := hz
  exact ⟨a,r,c,d,e.symm⟩

end OAI.AlgebraicGeometry.ZilberPink.Period
