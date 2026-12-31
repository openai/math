module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorEinstein
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Maximal enlargements

Definition and interface for existence (proof in `Future.MaximalProof`). As in the
manuscript there is **no** causality hypothesis on an enlargement:
these are arbitrary smooth connected time-oriented vacuum spacetimes.
We maximize against smooth isometric embeddings preserving time orientation.
(Between smooth spacetimes, testing C² metric embeddings forgetting orientation
would give the same result: see `Lor.localIso_or_reverse` and `Lor.IsoEmb.upgrade`,
`Lor.Vacuum.reverse`, `Lor.Einstein.reverse` in `Lor.Space`.)
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set
open scoped ContDiff

/-- Maximality against smooth connected vacuum enlargement.
Used on a region `X` with `X.Vacuum ∞`; does not include that hypothesis. -/
def Region.IsMaximal (X : Region) : Prop :=
  ∀ Y : Region, Y.Vacuum ∞ → ∀ f, X.IsoEmb Y ∞ f → SurjOn f X.U Y.U

/-- Same with cosmological constant Λ. -/
def Region.IsMaximalΛ (X : Region) (Λ : ℝ) : Prop :=
  ∀ Y : Region, Y.Einstein Λ ∞ → IsConnected Y.U → ∀ f, X.IsoEmb Y ∞ f → SurjOn f X.U Y.U

namespace Future

class MaximalAPI : Prop where
  exists_maximalΛ (Λ : ℝ) (X : Region) :
    X.Einstein Λ ∞ → IsConnected X.U →
      ∃ Y : Region, Y.Einstein Λ ∞ ∧ IsConnected Y.U ∧ Y.IsMaximalΛ Λ ∧ ∃ f, X.IsoEmb Y ∞ f

theorem MaximalAPI.exists_maximal [MaximalAPI] (X : Region) (hX : X.Vacuum ∞) :
    ∃ Y : Region, Y.Vacuum ∞ ∧ Y.IsMaximal ∧ ∃ f, X.IsoEmb Y ∞ f := by
  obtain ⟨Y, hY, hc, hm, hf⟩ := MaximalAPI.exists_maximalΛ 0 X hX.einstein hX.connected
  exact ⟨Y, ⟨hY.ricciFlat, hc⟩, fun Z hZ => hm Z hZ.einstein hZ.connected, hf⟩

open Cardinal in
/-- Cardinal thinning, to apply after maximal enlargement with `R x y` meaning
"the spacetime at x conformally immerses in the spacetime at y".
Take a maximal subset `t` with no mutually related pair. By maximality, the
countable in-fibers over `t`, with centers added, cover `α`. -/
theorem thin {α : Type*} [Uncountable α] (R : α → α → Prop)
    (h : ∀ y, {x | R x y}.Countable) :
    ∃ e : α ↪ α, Pairwise fun x y => ¬ (R (e x) (e y) ∧ R (e y) (e x)) := by
  let S x y := ¬ R x y
  let t := maxChain S
  have ht : IsMaxChain S t := maxChain_spec
  let A (y : t) := insert (y : α) {x | R x y}
  have cover : (⋃ y, A y) = Set.univ := by
    refine eq_univ_of_forall fun x => ?_
    by_contra hx
    have hc := ht.1.insert (a := x) fun y hy _ => .inl fun hxy =>
      hx (mem_iUnion.mpr ⟨⟨y, hy⟩, .inr hxy⟩)
    have hx' : x ∈ t := by rw [ht.2 hc (subset_insert ..)]; exact .inl rfl
    exact hx (mem_iUnion.mpr ⟨⟨x, hx'⟩, .inl rfl⟩)
  have card : #α ≤ #t := by
    by_contra! hsmall
    have supA : (⨆ y, #(A y)) ≤ ℵ₀ := ciSup_le' fun y =>
      mk_le_aleph0_iff.mpr ((h y).insert (y : α))
    have hh := mk_iUnion_le A
    rw [cover, mk_univ] at hh
    exact (mul_lt_of_lt aleph0_lt_mk.le hsmall (supA.trans_lt aleph0_lt_mk)).not_ge hh
  obtain ⟨e⟩ := card
  refine ⟨e.trans (.subtype _), fun x y hxy he =>
    (ht.1 (e x).2 (e y).2 ?_).elim (· he.1) (· he.2)⟩
  exact fun h => hxy (e.injective (Subtype.ext h))

end Future

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
