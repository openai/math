module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Silver
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Wind
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Bundle the batch hypotheses
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

open Envelope

variable [Silver]

theorem Packets.good_reps (P : Packets K) (b : ℕ → ℝ) (pos : ∀ i, 0 < b i)
    (batch : QBatch I) {d : HD I K} (hd : (P.hbar I b).High d) :
    (P.space b).Good (reps d) where
  finite := batch.finite
  high := ((draw d).high P b).mp hd
  axes := ⟨_, (draw d).axes⟩
  qp := Silver.total P b pos batch d

theorem Raw.OK.clear (h : U.OK) (hs : U.system.OK) (batch : QBatch I) : U.Clear I where
  ok := h
  system := hs
  batch := batch
  bar := P.hbar_ok (fun i ↦ (h.pos i).le)
  good := P.good_reps b h.pos batch
  uniform d := by
    obtain ⟨v,hv,-,hi,eq⟩ := Silver.uniform P b (fun i ↦ (h.pos i).le) batch d
    exact ⟨v,hi,hv,eq⟩
  up d e := by
    have step := Silver.uniform P b (fun i ↦ (h.pos i).le) batch
    obtain ⟨u,du,hu,-⟩ := step d
    obtain ⟨v,ev,hv,-⟩ := step e
    obtain ⟨w,le,-,hi,-⟩ := step (u + v)
    exact ⟨w,hi,du.trans ((le_add_of_nonneg_right hv).trans le),
      ev.trans ((le_add_of_nonneg_left hu).trans le)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
