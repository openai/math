module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PairCuts

/-!
# Rectangle shifts are monic modulo one seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

lemma monic_add {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric R D} {S : Set D} {a b : D} (h : F.Monic S a) (k : F.Monic S b) :
    F.Monic S (a + b) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, fun t x y e => ?_⟩
  have hle : t - (a + b) ≤ t - a := sub_le_sub_left (le_add_of_nonneg_right k.nonneg) _
  apply k.inj_of hle (by rw [← sub_sub, sub_add_cancel])
  apply h.inj t
  rw [F.up_up, F.up_up]
  exact e

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Type} [Ring R] {F : Fabric R (Paint K)} {i j : ℕ} {e : Seam K}
  {d d' : ℕ →₀ Pole K}

lemma rect_monic (h : F.BasicWeft) (ne : i ≠ j) (he : 0 ≤ e) (ce : HasCompactSupport e)
    (hd : 0 ≤ d) :
    F.Monic {seam i j e} (rect d) := by
  rw [← d.sum_single, Finsupp.sum, map_sum]
  simp only [rect_single]
  generalize d.support = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← (mark 0).map_zero]
    exact h.monic (.mark_seam ne le_rfl he ce)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact monic_add (h.monic (.mark_seam ne (hd a) he ce)) ih

lemma mem_rect_sub_seam_iff (h : F.BasicWeft) (ne : i ≠ j) (he : 0 ≤ e)
    (ce : HasCompactSupport e) (le : d ≤ d') {z} (hz : z ∈ F.W (rect d)) :
    z ∈ F.W (rect d - seam i j e) ↔ z ∈ F.W (rect d' - seam i j e) := by
  have l : rect d ≤ (rect d' : Paint K) := ⟨le, le_rfl⟩
  refine ⟨fun t => F.W_mono (sub_le_sub_right l _) t, fun t => ⟨?_, hz.2⟩⟩
  have m := rect_monic h ne he ce (sub_nonneg.mpr le)
  have g := m.hinge (seam_nonneg he) (rect d - seam i j e)
  rw [map_sub, sub_add_cancel, show rect d - seam i j e + (rect d' - rect d) =
    rect d' - seam i j e by abel] at g
  exact g ⟨t.1, hz.1⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
