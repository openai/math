module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.PolyRoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Jet
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Run
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.JetBalance
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamSize

/-! # Specialization to compact windows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

open Cello

def Clipped (L : ℝ) (k : ℕ) (M : ℝ) (w : Win) :=
  (∀ x, 0 < w x → |x| ≤ L) ∧ Jet k M w

structure Runs (C : Set (Seam K)) (L : ℝ) (k : ℕ) (M : ℝ) : Prop where
  zero : 0 ∈ C
  run {w} : Clipped L k M w → w.run K ∈ C
  sub {w v} : Clipped L k M w → Clipped L k M v → w.run K - v.run K ∈ C

variable {E : Point} {F : Fabric E.R (Paint K)} {b : ℕ → ℝ}

theorem PolyRoom.win (h : PolyRoom F b) (L : ℝ) (hL : 1 ≤ L) :
    ∃ (k : ℕ) (a : ℝ), 1 ≤ a ∧ ∀ M : ℝ, 1 ≤ M →
      ∃ C, Room F b C M (a*M^2) ∧ Runs C L k M := by
  obtain ⟨k,a,ha,r⟩ := h (coarse K) L hL
  obtain ⟨c,hc,j⟩ := jet_balance k L
  let p := 2*c+1
  have hp : 1 ≤ p := by unfold p; linarith
  refine ⟨k, a*p^2, one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hp), ?_⟩
  intro M hM
  have hm : M ≤ p*M := le_mul_of_one_le_left (by positivity) hp
  refine ⟨_, room_mono (r _ (hM.trans hm)) (Set.Subset.refl _) hm (le_of_eq (by ring)), ?_⟩
  have wgt (w : Win) (g : Clipped L k M w) : (w.run K).weight k ≤ c * M :=
    Seam.weight_le fun _ => j g.2 fun x hx => g.1 x
      (lt_of_le_of_ne (w.nonneg x) (Ne.symm hx))
  have box (w : Win) (g : Clipped L k M w) : (w.run K).InBox L :=
    fun _ ne => g.1 _ (lt_of_le_of_ne (w.nonneg _) (Ne.symm ne))
  constructor
  · exact ⟨by intro z ne; exact (ne rfl).elim, fun _ _ _ _ => rfl, by simp; positivity⟩
  · intro w g
    exact ⟨box _ g, fun _ _ _ _ => rfl, (wgt _ g).trans (by unfold p; nlinarith)⟩
  · intro w v g g'
    refine ⟨?_, fun _ _ _ _ => rfl,
      (Seam.weight_sub_le ..).trans
        ((add_le_add (wgt _ g) (wgt _ g')).trans (by unfold p; linarith))⟩
    intro z hz
    by_cases h : w.run K z = 0
    · apply box _ g'
      intro he; exact hz (by change w.run K z - v.run K z = 0; rw [h,he,sub_self])
    exact box _ g z h

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
