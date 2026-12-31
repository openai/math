module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal

/-!
# Compact convex body of states; candidate boundary

The boundary initially is the closure of the tensorizing locus.
We represent it as a separate type equipped with the Borel σ-algebra.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place)

open Set

def states : Set (R.C → ℝ) := {f | v.IsState f}

theorem convex_states : Convex ℝ v.states := by
  intro f hf g hg a b ha hb e
  change v.IsState f at hf
  change v.IsState g at hg
  change v.IsState (fun X => a * f X + b * g X)
  refine ⟨⟨fun X => add_nonneg (mul_nonneg ha (hf.nonneg X)) (mul_nonneg hb (hg.nonneg X)),
    fun h => by rw [hf.off h, hg.off h]; ring, ?_, ?_⟩, ?_⟩
  · intro X Y Z i p h s
    rw [hf.exact h s, hg.exact h s]; ring
  · intro A X h
    rw [hf.tensor A h, hg.tensor A h]; ring
  · intro t u
    rw [hf.window, hg.window, ← add_mul, e, one_mul]

theorem closure_states : closure v.states ⊆ v.states := by
  intro f hf
  have le (X : R.C) : 0 ≤ f X :=
    closure_minimal (s := v.states) (fun g hg => IsPreState.nonneg
        (IsState.toIsPreState hg) X) (isClosed_le continuous_const (continuous_apply X)) hf
  have aux {X} {y : (R.C → ℝ) → ℝ} (cy : Continuous y)
      (h : ∀ g, v.IsState g → g X = y g) :
      f X = y f :=
    closure_minimal h (isClosed_eq (continuous_apply X) cy) hf
  refine ⟨⟨le, fun h => aux continuous_const (fun _ hg => hg.off h), ?_, ?_⟩,
    fun a b => aux continuous_const (fun _ hg => hg.window a b)⟩
  · intro X Y Z i p h s
    exact aux ((continuous_apply X).add (continuous_apply Z)) fun _ hg => hg.exact h s
  · intro A X h
    exact aux (continuous_const.mul (continuous_apply X)) fun _ hg => hg.tensor A h

theorem compact_states : IsCompact v.states := by
  have bound (X : R.C) : ∃ b, ∀ f, v.IsState f → f X ≤ b := by
    by_cases hx : v.IsLocal X
    · obtain ⟨A,x,-,e⟩ := hx.exists_edge
      obtain ⟨_,t,-,ht⟩ := x.near_pair 0
      refine ⟨A.rank * t, fun f hf => ?_⟩
      rw [← hf.value_sub e, sub_le_iff_le_add', ← hf.value_shift]
      exact hf.value_mono ht
    · exact ⟨0, fun _ hf => (hf.off hx).le⟩
  choose b hb using bound
  refine (isCompact_pi_infinite (s := fun X => Icc 0 (b X)) (fun _ => isCompact_Icc)
    ).of_isClosed_subset (isClosed_of_closure_subset v.closure_states) ?_
  intro f hf
  change v.IsState f at hf
  exact fun X => ⟨hf.nonneg X, hb X f hf⟩

def tensorizing : Set (R.C → ℝ) :=
  {f | ∃ hf : v.IsState f, hf.Tensorizes}

theorem closure_tensorizing_subset : closure v.tensorizing ⊆ v.states :=
  closure_minimal (by rintro _ ⟨h,-⟩; exact h) v.compact_states.isClosed

/-- Candidate boundary. -/
def Boundary : Type := ↥(closure v.tensorizing)

namespace Boundary

instance : TopologicalSpace v.Boundary := inferInstanceAs (TopologicalSpace ↥(closure v.tensorizing))

instance : MeasurableSpace v.Boundary := borel v.Boundary

instance : BorelSpace v.Boundary := ⟨rfl⟩

instance : T2Space v.Boundary := inferInstanceAs (T2Space ↥(closure v.tensorizing))

instance : CompactSpace v.Boundary := isCompact_iff_compactSpace.mp
  (v.compact_states.of_isClosed_subset isClosed_closure v.closure_tensorizing_subset)

variable {v}

def len (p : v.Boundary) : R.C → ℝ := p.1

theorem isState (p : v.Boundary) : v.IsState p.len :=
  v.closure_tensorizing_subset p.2

theorem injective : Function.Injective (@len R v) :=
  Subtype.val_injective

theorem inducing : Topology.IsInducing (@len R v) :=
  Topology.IsInducing.subtypeVal

theorem range_len : range (@len R v) = closure v.tensorizing :=
  Subtype.range_coe

theorem dense : Dense {p : v.Boundary | p.isState.Tensorizes} := by
  intro p
  rw [inducing.closure_eq_preimage_closure_image]
  refine closure_mono ?_ p.property
  rintro f h
  obtain ⟨hf,ht⟩ := h
  exact ⟨⟨f,subset_closure (show f ∈ v.tensorizing from ⟨hf,ht⟩)⟩, ht, rfl⟩

def coord (v : R.Place) (X : R.C) : C(v.Boundary, ℝ) :=
  ⟨fun p => p.len X, (continuous_apply X).comp inducing.continuous⟩

end Boundary

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
