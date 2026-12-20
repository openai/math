module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.EssentialFiniteness
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CommonMax
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FieldValues
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Orthogonality
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.OrbitTransfer
import OAI.AlgebraicGeometry.Resolution.Simultaneous.Costs
import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.OrbitFamily
import OAI.AlgebraicGeometry.Resolution.Simultaneous.SymbolHeight
import OAI.RingTheory.Dimension.FiniteType

/-!
# Simultaneous extension by iteration

`exists_refinement` obtains compatible refinements from local approximation.
In each round we adjoin finitely many motions, adjust their costs and pass to the
orbit valuation. Additional marks record the costs and the growth of symbol height.

Every refinement after the round is still a refinement of the original family.
Where no adapted Cartier frame has been found, the new marks strictly increase
the symbol height. This height is bounded by the transcendence degree of the
function field. Transferring the resulting frames back along the successive orbits
ensures that each denominator has the same value before and after refinement.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

universe u
namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

/-! ## Refinements with common maximum formulas

The marks and the contraction inequalities are preserved. Each refined value
has a common maximum formula in the valuation entries with motion costs as
parameters.
-/

@[expose] public section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Initial valuations with marked elements and contracting motions carrying
valuation-dependent costs. The refinement theorem assumes that the motion index
type `ι` is finite. -/
structure ExtensionData (A : Subalgebra k K) (ι X : Type u) where
  valuation : X → LogValuation K ValueField
  marks : Set K
  letters : ι → FormalMotion A
  cost : X → ι → ValueField
  trivial : ∀ x, (valuation x).Trivial k
  marks_finite : marks.Finite
  marks_sub : marks ⊆ (A : Set K)
  contracts : ∀ x i, (letters i).Contracts (valuation x) (cost x i)
  algebraic : ∀ i, (letters i).IsAlgebraic
  cutoff : ∀ i, (letters i).HasCutoff Set.univ valuation (fun x => cost x i) marks

namespace ExtensionData

variable {A : Subalgebra k K} {ι X : Type u}

/-- Allowed parameters for common-max formulas. -/
def costParameters (b : ExtensionData A ι X) : Set (X → ValueField) :=
  Set.range (fun i x => b.cost x i)

/-- The output family refines the input, with a formula for each entry. -/
structure Refines (b : ExtensionData A ι X) (g : X → LogValuation K ValueField) : Prop where
  leOn : ∀ x, (b.valuation x).LeOn A (g x)
  eqOn_marks : ∀ x, Set.EqOn (b.valuation x) (g x) b.marks
  contracts : ∀ x i, (b.letters i).Contracts (g x) (b.cost x i)
  commonMax : ∀ f, CommonMax Set.univ b.costParameters (entries A b.valuation) (entries A g) (entries A g f)

theorem refines_self (b : ExtensionData A ι X) : b.Refines b.valuation where
  leOn _ := .refl
  eqOn_marks _ := Set.eqOn_refl ..
  contracts := b.contracts
  commonMax := TropicalBounds.entry

theorem Refines.trivial {b : ExtensionData A ι X} {g} (h : b.Refines g) (x) : (g x).Trivial k :=
  (h.leOn x).trivial (b.trivial x)

end ExtensionData

end

open Set FormalMotion

variable {k K ι X : Type u} [Field k] [Field K] [Algebra k K]
  {A : Subalgebra k K}

/-! ## Tracking caps

Each cost depends on finitely many coordinate ring values. Adding these
elements to the marks preserves the costs under further refinements.
-/

/-- The cap is a piecewise linear expression in the values of elements of `L`. -/
private def DeterminedByMarks (L : Set K) (c : LogValuation K ValueField → ValueField) : Prop :=
  PiecewiseLinear univ ((fun f (v : LogValuation K ValueField) => v.value f) '' L) c

private lemma DeterminedByMarks.agree {L : Set K} {c} (h : DeterminedByMarks L c)
    {v w : LogValuation K ValueField}
    (he : EqOn v w L) : c v = c w := by
  induction h with
  | zero => rfl
  | param hp =>
    obtain ⟨f, hf, rfl⟩ := hp
    simp only [LogValuation.value, he hf]
  | add _ _ ha hb => exact congrArg₂ _ ha hb
  | max _ _ ha hb => exact congrArg₂ _ ha hb
  | smul _ q ha => exact congrArg (q • ·) ha
  | congr _ eq ha => exact (eq trivial).symm.trans (ha.trans (eq trivial))

private lemma exists_marks_determining_costs [IsFractionRing A K]
    {M : Set K} {S : Set (CappedMotion A M)} (hS : S.Finite)
    {H : Set K} (hH : H.Finite) (hA : H ⊆ (A : Set K)) :
    ∃ L : Set K, H ⊆ L ∧ L.Finite ∧ L ⊆ (A : Set K) ∧
      ∀ p ∈ S, DeterminedByMarks L p.cost := by
  let z := fun f (v : LogValuation K ValueField) => v.value f
  have hv (f : K) : PiecewiseLinear univ (∅ ∪ z '' (A : Set K)) (z f) :=
    piecewiseLinear_of_valueOn A (v := id) (fun _ hf => .param (.inr ⟨_, hf, rfl⟩)) f
  have hall : ∀ c ∈ CappedMotion.cost '' S, PiecewiseLinear univ (∅ ∪ z '' (A : Set K)) c := by
    rintro _ ⟨p, -, rfl⟩
    apply p.piecewiseLinear.rebase
    rintro _ ⟨f, rfl⟩
    exact hv f
  obtain ⟨N, hNA, hN, h⟩ := PiecewiseLinear.finiteDepend (hS.image _) hall
  rw [empty_union] at h
  exact ⟨H ∪ N, subset_union_left, hH.union hN, union_subset hA hNA, fun p hp =>
    (h _ ⟨p, hp, rfl⟩).mono_params (image_mono subset_union_right)⟩

private lemma DeterminedByMarks.cutoff {b : ExtensionData A ι X} {p : CappedMotion A b.marks} {L : Set K}
    (h : DeterminedByMarks L p.cost) :
    p.letter.HasCutoff univ b.valuation (fun x => p.cost (b.valuation x)) L := by
  intro n f hf
  obtain ⟨N, hN⟩ := p.cutoff f hf
  refine ⟨N, fun x _ v hle he j hj => ?_⟩
  simp only [h.agree he]
  exact hN v (hle.trivial (b.trivial x)) v .refl (fun _ _ => rfl) j hj

private lemma DeterminedByMarks.commonMax {L : Set K} {c} (h : DeterminedByMarks L c)
    (b : ExtensionData A ι X) (hA : L ⊆ (A : Set K)) {g : X → LogValuation K ValueField}
    (he : ∀ x, EqOn (b.valuation x) (g x) L) :
    CommonMax univ b.costParameters (entries A b.valuation) (entries A g) (fun x => c (b.valuation x)) := by
  apply PiecewiseLinear.pullback_commonMax (r := b.valuation) h (fun _ _ => trivial)
  rintro _ ⟨f, hf, rfl⟩
  refine (TropicalBounds.entry (⟨f, hA hf⟩ : A)).weaken_right fun x _ => ?_
  change (g x).value f ≤ (b.valuation x).value f
  simp only [LogValuation.value, he x hf, le_refl]

/-! ## A round of the algorithm -/

variable [IsFractionRing A K] [Algebra.FiniteType k A] [PerfectField k] [Fact (ringChar k).Prime]

/-- Assemble a new problem, preserving solvability and enabling progress. -/
private lemma refinement_step
    [Finite ι] (b : ExtensionData A ι X) :
    ∃ (κ : Type u) (_ : Finite κ) (q : ExtensionData A κ X) (Z : Set (CartierFrame A)),
      Z.Finite ∧ OrbitOn univ q.letters b.valuation q.cost q.valuation ∧
      ∀ g (hg : q.Refines g), b.Refines g ∧ ∀ x,
        symbolHeight k (g x) (hg.trivial x) b.marks + 1 ≤ symbolHeight k (g x) (hg.trivial x) q.marks ∨
        ∃ F ∈ Z, F.IsAdaptedPair (q.valuation x) (g x) := by
  -- Choose candidates, and mark for their costs as well as denominators.
  obtain ⟨S, Z, hS, hZ, detect⟩ :=
    CappedMotion.exists_finite_orthogonality_test A b.marks b.marks_finite
  obtain ⟨L, hsub, hL, hA, hr⟩ :=
    exists_marks_determining_costs hS (b.marks_finite.union (hZ.image CartierFrame.denominator))
      (union_subset b.marks_sub (image_subset_iff.mpr fun F _ => F.denominator_mem))
  have hM : b.marks ⊆ L := subset_union_left.trans hsub
  -- Keep the original costs and insert the maximal admissible new costs.
  let σ : ι ⊕ S → FormalMotion A := Sum.elim b.letters (fun p => p.val.letter)
  let c : X → ι ⊕ S → ValueField :=
    fun x => Sum.elim (b.cost x) (fun p => p.val.cost (b.valuation x))
  have hp : ∀ i, (σ i).IsAlgebraic
    | .inl i => b.algebraic i
    | .inr p => p.val.algebraic
  have hc : ∀ i, (σ i).HasCutoff univ b.valuation (fun x => c x i) L
    | .inl i => FormalMotion.HasCutoff.mono (b.cutoff i) (fun _ _ => .refl)
        (fun _ _ _ _ => rfl) (fun _ _ => le_rfl) hM
    | .inr p => (hr _ p.prop).cutoff
  let new : ι ⊕ S → Prop := Sum.elim (fun _ => False) (fun _ => True)
  have hold (x) : ∀ i, ¬ new i → (σ i).Contracts (b.valuation x) (c x i)
    | .inl i, _ => b.contracts x i
    | .inr _, h => (h trivial).elim
  have : Finite S := hS
  obtain ⟨d, μ, N, h⟩ := exists_adjustedCosts new σ b.valuation c L hL hA hold hp hc
  -- Our new problem.
  have hle (x) : (b.valuation x).LeOn A (μ x) := h.orbit.leOn trivial
  let q : ExtensionData A (ι ⊕ S) X :=
    { valuation := μ
      marks := N
      letters := σ
      cost := d
      trivial := fun x => (hle x).trivial (b.trivial x)
      marks_finite := h.marks_finite
      marks_sub := h.marks_subset
      contracts := fun x => (h.orbit.isOrbit (mem_univ x)).contracts
      algebraic := hp
      cutoff := fun i => FormalMotion.HasCutoff.mono (hc i) (fun x _ => hle x) (fun x _ => h.eqOn_marks x)
        (fun x _ => h.cost_le x i) h.marks_mono }
  refine ⟨_, inferInstance, q, Z, hZ, h.orbit, fun g hg => ?_⟩
  have eq (x) : EqOn (b.valuation x) (g x) L :=
    (h.eqOn_marks x).trans ((hg.eqOn_marks x).mono h.marks_mono)
  have con (x i) : (σ i).Contracts (g x) (d x i) := hg.contracts x i
  constructor
  · -- We still have a refinement. Rebase the common-max formulas.
    refine ⟨fun x => (hle x).trans (hg.leOn x), fun x => (eq x).mono hM, ?_, ?_⟩
    · intro x i
      have t : d x (.inl i) = b.cost x i := h.cost_eq x _ id
      exact t ▸ con x (.inl i)
    · intro f
      have commonMax (i) :
          CommonMax univ b.costParameters (entries A b.valuation) (entries A g) (fun x => c x i) := by
        cases i with
        | inl i => exact .param ⟨i, rfl⟩
        | inr p => exact (hr _ p.prop).commonMax b hA eq
      have cm' := h.commonMax g hg.eqOn_marks con _ commonMax
      refine (hg.commonMax f).rebase ?_ (h.orbit.tropicalBounds cm' fun _ _ => con _)
      rintro _ ⟨i, rfl⟩
      exact cm' i
  · intro x
    have locked (p : S) : c x (.inr p) = p.val.cost (g x) := (hr _ p.prop).agree (eq x)
    rcases h.progress x _ (hg.leOn x) (hg.eqOn_marks x) (con x) with heq | ⟨i, hi, lt, moves⟩
    · -- All candidates contract at cap, so we get a frame.
      have candCon (p) (hp : p ∈ S) : p.letter.Contracts (g x) (p.cost (g x)) := by
        have t := con x (.inr ⟨p, hp⟩)
        rw [heq, locked] at t
        exact t
      obtain ⟨F, hf, orthogonal⟩ := detect _ (hg.trivial x) candCon
      have hd : F.denominator ∈ L := hsub (.inr ⟨F, hf, rfl⟩)
      exact .inr ⟨F, hf, orthogonal, hg.eqOn_marks x (h.marks_mono hd)⟩
    · -- Height gain. At cap, the candidate stays bounded on the old marks;
      -- at the adjusted cost, it still acts on the new marks.
      cases i with
      | inl i => exact (show False from hi).elim
      | inr p =>
        refine .inl (symbolHeight_add_one_le _ (hM.trans h.marks_mono) (con _ _) lt ?_ moves)
        rw [locked]
        exact p.val.bound _ (hg.trivial x)

/-! ## Iteration -/

variable [CharP K (ringChar k)]

/-- After n rounds we either have a frame or there is room above the
original marks for n more dimensions, in symbols at the final valuation. -/
private lemma exists_refinement_or_height_gain
    (n : ℕ) [Finite ι] (b : ExtensionData A ι X) :
    ∃ g, ∃ h : b.Refines g, ∃ Z : Set (CartierFrame A), Z.Finite ∧ ∀ x,
      symbolHeight k (g x) (h.trivial x) b.marks + n ≤ enatTrdeg k K ∨
      ∃ F ∈ Z, F.IsAdaptedPair (b.valuation x) (g x) := by
  induction n generalizing ι with
  | zero =>
    refine ⟨_, b.refines_self, ∅, finite_empty, fun x => .inl ?_⟩
    rw [Nat.cast_zero, add_zero]
    exact symbolHeight_le ..
  | succ n ih =>
    obtain ⟨κ, _, q, Z, hZ, orb, gain⟩ := refinement_step b
    obtain ⟨g, hg, W, hW, res⟩ := ih q
    obtain ⟨h, inc⟩ := gain g hg
    let t := {x | ∃ F ∈ Z ∪ W, F.IsAdaptedPair (q.valuation x) (g x)}
    -- Transfer the adapted frames to the original pair of valuations.
    obtain ⟨U, hU, works⟩ :=
      CartierFrame.exists_finite_adaptedPairs_of_orbitOn (orb.mono (subset_univ t))
        (fun x _ => hg.leOn x) (fun x _ => hg.contracts x) ⟨_, hZ.union hW, fun _ hx => hx⟩
    refine ⟨g, h, U, hU, fun x => ?_⟩
    rcases res x with hb | ⟨F, hF, hFg⟩
    · rcases inc x with hi | ⟨F, hF, hFg⟩
      · left
        rw [Nat.cast_succ, add_comm _ 1, ← add_assoc]
        exact (add_le_add hi le_rfl).trans hb
      · exact .inr (works x ⟨F, .inl hF, hFg⟩)
    · exact .inr (works x ⟨F, .inr hF, hFg⟩)

/-- Simultaneously refine the valuations of `b`. Over a finite family of Cartier frames
each refined valuation has an orthogonal frame whose denominator retains its original
value. The refinement respects the marked elements, the motion costs and the
common maximum formulas. -/
public theorem exists_refinement [Algebra.EssFiniteType k K] [Finite ι]
    (b : ExtensionData A ι X) :
    ∃ g, b.Refines g ∧
      ∃ Z : Set (CartierFrame A), Z.Finite ∧ ∀ x, ∃ F ∈ Z, F.IsAdaptedPair (b.valuation x) (g x) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (enatTrdeg_lt_top k K).ne
  obtain ⟨g, h, Z, hZ, res⟩ := exists_refinement_or_height_gain (n + 1) b
  refine ⟨g, h, Z, hZ, fun x => (res x).resolve_left (not_le.mpr ?_)⟩
  rw [← hn]
  exact (Nat.cast_lt.mpr (Nat.lt_succ_self n)).trans_le le_add_self

end OAI.AlgebraicGeometry.Resolution.Simultaneous
