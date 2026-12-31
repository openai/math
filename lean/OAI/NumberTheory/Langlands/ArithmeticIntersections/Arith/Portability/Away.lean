module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Room
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
import Mathlib.Analysis.Real.Cardinality

/-!
# Portable: fresh places in a limit

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability


open Filter Topology

variable {R S : Arith} {I : Type} {U : UFrame I} {V : Set R.Place}

/-- Prescribed places copied along the passage. -/
def copies (p : Passage U (fun _ => R) S) (V : Set R.Place) : Set S.Place :=
  {w | ∃ v ∈ V, Nonempty (PlaceBridge p (fun _ => v) w)}

/-- A sequence eventually coprime to each prescribed place. -/
def Escapes (V : Set R.Place) : Prop :=
  ∃ v : ℕ → R.Place, (Pairwise fun i j => (v i).Coprime (v j)) ∧
    (∀ i, (v i).weight = 1) ∧ ∀ w ∈ V, ∀ᶠ i in atTop, (v i).Coprime w

variable [PlaceBridgeAPI]

theorem exists_unique_copy (p : Passage U (fun _ => R) S) (v : R.Place) :
    ∃! w, Nonempty (PlaceBridge p (fun _ => v) w) := by
  obtain ⟨w,h⟩ := PlaceBridgeAPI.paired p _ v.weight_pos tendsto_const_nhds
  exact ⟨w,h,fun _ k => PlaceBridgeAPI.unique k.some h.some⟩

open TopologicalSpace

theorem Escapes.room [U.CI] (h : Escapes V)
    (p : Passage U (fun _ => R) S) : Room (copies p V) := by
  obtain ⟨v,c,r,esc⟩ := h
  obtain ⟨g,hg⟩ := UFrame.CI.exists_tendsto U
  choose x hx tx using fun a => mem_closure_iff_seq_limit.mp (denseRange_denseSeq ℝ a)
  choose k hk using hx
  let m (a : ℝ) (i : I) := Nat.pair (g i) (k a (g i))
  have mm (a) : Tendsto (m a) U.f atTop :=
    tendsto_atTop_mono (fun _ => Nat.left_le_pair ..) hg
  have lim (a) : Tendsto (fun i => (v (m a i)).weight) U.f (𝓝 1) := by
    simp [r]
  choose w hw using fun a => PlaceBridgeAPI.paired p _ zero_lt_one (lim a)
  refine ⟨ℝ,inferInstance,w,?_,fun a => tendsto_nhds_unique (hw a).some.weight (lim a),?_⟩
  · intro a b hab
    apply PlaceBridgeAPI.coprime (hw a).some (hw b).some
    apply (hg.eventually (((tx a).sub (tx b)).eventually_ne (sub_ne_zero.mpr hab))).mono
    intro i h
    apply c
    intro e
    exact h (by rw [← hk, ← hk, (Nat.pair_eq_pair.mp e).2, sub_self])
  · rintro a y ⟨z,hz,f⟩
    exact PlaceBridgeAPI.coprime (hw a).some f.some ((mm a).eventually (esc z hz))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
