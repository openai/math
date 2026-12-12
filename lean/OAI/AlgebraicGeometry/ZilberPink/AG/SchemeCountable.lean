module

public import OAI.AlgebraicGeometry.ZilberPink.Varieties
import OAI.NumberTheory.Transcendence.Geo.RET.Removal

/-!
# Countability for schemes over countable fields

Builds on `OAI.NumberTheory.Transcendence.Geo.RET.Removal` (first-countability).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open TopologicalSpace

variable {k : Type} [CommRing k] [Countable k]

-- Modified second_spec of Geo.RET.Removal.
lemma second_sp (R : CommRingCat.{0}) (f : Spec R ⟶ Sp k) [LocallyOfFiniteType f] :
    SecondCountableTopology (Spec R) :=
  have := Sp.countable_ring f
  PrimeSpectrum.isTopologicalBasis_basic_opens.secondCountableTopology (countable_range _)

lemma second_scheme {X : Scheme.{0}} [CompactSpace X] (f : X ⟶ Sp k)
    [LocallyOfFiniteType f] : SecondCountableTopology X := by
  let U := X.affineCover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i => range (U.f i)) (fun i => (U.f i).isOpenEmbedding.isOpen_range) U.iUnion_range.ge
  have (i : s) : SecondCountableTopology (range (U.f i)) := by
    have : SecondCountableTopology (U.X i) :=
      @second_sp _ _ _ _ (U.f i ≫ f) (inferInstanceAs (LocallyOfFiniteType (U.f i ≫ f)))
    exact (U.f i).isOpenEmbedding.isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (fun i : s => (U.f i).isOpenEmbedding.isOpen_range) ?_
  simpa [iUnion_subtype] using eq_univ_iff_forall.mpr (fun x => hs (mem_univ x))

variable (X : Type*) [TopologicalSpace X] [NoetherianSpace X] [SecondCountableTopology X]

lemma countable_isOpen : {s : Set X | IsOpen s}.Countable := by
  apply (countable_range (fun s : Finset (countableBasis X) => ⋃₀ (Subtype.val '' (s : Set (countableBasis X))))).mono
  intro U hU
  obtain ⟨s, rfl⟩ := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open
    _ (isBasis_countableBasis X) U (NoetherianSpace.isCompact _) hU
  exact ⟨s, rfl⟩

lemma countable_isConstructible : {s : Set X | IsConstructible s}.Countable := by
  let step (A : Set (Set X)) := A ∪ (compl '' A ∪ image2 (· ∪ ·) A A)
  let A : ℕ → Set (Set X) := Nat.rec {s | IsOpen s} (fun _ => step)
  have cA (n) : (A n).Countable := by
    induction n with
    | zero => exact countable_isOpen _
    | succ _ ih => exact ih.union ((ih.image _).union (ih.image2 ih _))
  have mA : Monotone A := monotone_nat_of_le_succ (fun _ _ h => Or.inl h)
  apply (countable_iUnion cA).mono
  intro s (hs : IsConstructible s)
  rw [mem_iUnion]
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact s hs => exact ⟨0, hs⟩
  | union s _ t _ ih jh =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := jh
    exact ⟨max n m + 1, Or.inr (Or.inr ⟨_,mA (le_max_left _ _) h, _,mA (le_max_right _ _) g, rfl⟩)⟩
  | compl s _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1, Or.inr (Or.inl ⟨_,h,rfl⟩)⟩

lemma countable_noetherian [T0Space X] : Countable X := by
  have := (countable_isOpen X).to_subtype
  exact Function.Injective.countable (f := fun x => (⟨_,isClosed_closure (s := {x}).isOpen_compl⟩ :
    {s : Set X | IsOpen s})) fun _ _ h =>
      (inseparable_iff_closure_eq.mpr (compl_injective (congrArg Subtype.val h))).eq

end OAI.AlgebraicGeometry.ZilberPink.AG
