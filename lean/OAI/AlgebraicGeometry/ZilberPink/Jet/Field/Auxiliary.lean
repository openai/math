module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Seeds
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Support
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-!
# Choose field
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField

section
variable [M : World] [Arith M]

/-- Field setup with s,t included, and linkage over finitely
many tiny integers. -/
structure AuxField {X : InternalSystem} (u : ★ ℝ)
    {i : Ix} (x : ReturnEstimates.Space i) (y : X.Place)
    {e} (s t : V X e) (F : CField)
    (z b : IxOf X e → F) : Prop where
  place : PlaceIn (inc F) X y
  form : FormIn (inc F) X
  seeds : Seeds X u x F
  finite : FiniteDimensional F (Derivation ℚ F F)
  write : inc F ∘ z = asVec ℂ _ s
  write' : inc F ∘ b = asVec ℂ _ t
  tied : ∃ C ⊆ ReturnEstimates.tinyInts u, C.Finite ∧ Linked F (ReturnEstimates.tinyField u) C

abbrev whole (F : CField) {ι : Type} {a : ι → ★ ℂ}
    (h : Set.range a ⊆ F) : ι → F :=
  fun j => ⟨a j,h (Set.mem_range_self _)⟩

end

lemma plant : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X → ☆(X.X.Good) →
    ∀ {u e G h i x π j r D y s t v w}, Test X u e G h i x π j r D y s t v w →
    ∃ F z b, AuxField u x y s t F z b := by
  eventually M =>
  intro X lim good u e G h i x π j r D y s t v w test
  have := ‡finite_index lim
  have := ‡finite_track lim good test.stock
  obtain ⟨m,p,mt⟩ := test.shear
  let R := asVec ℂ (IxOf X e) s
  let Y (j : X.index.E) : ★ ℂ := ☆(y j)
  let A := asMat ℤ (IxOf X e) (IxOf X e) m
  let B (p : IxOf X e × IxOf X e) := zComplex (A p.1 p.2)
  let S := X.formCoeffs ∪ Set.range Y ∪ Set.range R ∪ Set.range B
  have sf : S.Finite :=
    (((‡finite_formCoeffs lim).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  have ys (j) : Y j ∈ Set.range (ReturnEstimates.atIdx x) := by
    rw [Set.mem_range]
    transfer +zeta [test.projected]
    subst y
    exact ⟨_,rfl⟩
  have rs (j) : R j ∈ Set.range (ReturnEstimates.atIdx x) := by
    unfold R
    rw [Set.mem_range]
    lin_transfer [test.reads]
    rintro ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  have bs (q) : B q ∈ ReturnEstimates.tinyInts u := by
    refine ⟨A q.1 q.2,p.of_le ?_,?_⟩
    · unfold A
      lin_transfer
      exact norm_entry_le_entrywise_sup_norm m
    · exact coeZC _
  obtain ⟨C,l,cf,tied⟩ := select ℚ sf (ReturnEstimates.tinyInts u)
  let F := adjoin ℚ (S ∪ C)
  have sfld : S ⊆ F := (Set.subset_union_left.trans (subset_adjoin ..))
  have rf : Set.range R ⊆ F := fun _ z => sfld (.inl (.inr z))
  have tf : Set.range (asVec ℂ (IxOf X e) t) ⊆ F := by
    rw [show asVec ℂ (IxOf X e) t = A.map zComplex *ᵥ R by
      unfold A zComplex R
      lin_transfer [mt]
      intro mt
      simpa using! mt]
    rintro _ ⟨j,rfl⟩
    exact F.sum_mem fun a _ =>
      F.mul_mem (sfld (.inr ⟨(j,a),rfl⟩)) (rf ⟨a,rfl⟩)
  refine ⟨F,whole F rf,whole F tf,?_,?_,?_,finite_der _ (sf.union cf),rfl,rfl,
    C,l,cf,tied⟩
  · intro j
    suffices ☆(y j) ∈ F from ⟨⟨_,this⟩,rfl⟩
    obtain ⟨a,ha⟩ : ∃ a, Y a = ☆(y j) := by transfer +zeta; exact ⟨_,rfl⟩
    exact sfld (.inl (.inl (.inr ⟨a,ha⟩)))
  · apply (‡formIn_iff (X:=X)).mpr
    intro _ n
    exact ⟨⟨_,sfld (.inl (.inl (.inl n)))⟩,rfl⟩
  · refine ⟨_,sf.union cf,rfl,?_⟩
    rintro _ ((((n|⟨j,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩)|c)
    · exact .inl (.inl n)
    · exact .inr (ys j)
    · exact .inr (rs j)
    · exact .inl (.inr (bs j))
    · exact .inl (.inr (l c))

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
