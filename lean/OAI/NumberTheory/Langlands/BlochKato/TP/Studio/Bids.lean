module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Tab
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Gales

/-!
# Favorable bids for free seams

These apply to Stock at all sets of axes simultaneously. Sign of the
free seam needs to match polarity of the desired bound (to get the
negative bid).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open scoped Studio.RowGrowth
open Fabric
open HB (natScale invScale cubeFee)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {P : Packets K} {rug : ℕ → ℝ}
variable {hot : Bool} {U : Set ℕ} {x y : ℕ}

section

variable {I : ℕ → Type} {E : HS I K} {c : HT I} {r : ℝ} {h : HB I} {u v : HB I}

lemma Packets.HAllows.bid {a b : HB I} (h : P.HAllows E a b)
    (hu : a ≤ u + E.mass) (hv : b ≤ v + (turn E).mass) :
    Bid (P.hbed I rug) hot U x y (polarity hot E) u v := by
  refine ⟨a, b, h.nonneg, h.flip.nonneg, ?_, ?_, ?_⟩
  · intros
    have ht : P.HAllows (polarity hot E) a b := by
      cases hot
      · exact h.neg
      · exact h
    exact ⟨ht, ht.flip⟩
  · cases hot <;> simpa
  · cases hot <;> simpa

private lemma rebate {a b c : HB I} (h : 2 * a ≤ b) (h' : 2 * c ≤ b) :
    a ≤ -c + b := by
  ultra at h
  ultra at h'
  ultra
  filter_upwards [h,h'] with n hn hn' i
  specialize hn i
  specialize hn' i
  linarith

lemma HS.Stout.bid_right (he : E.Stout P c r h)
    (hu : h ≪ₚ u) (hv : 2 * v ≤ (turn E).mass) :
    Bid (P.hbed I rug) hot U x y (polarity hot E) u (-v) := by
  obtain ⟨a,b,hab,ha,hb⟩ := he.rebate_right
  exact hab.bid (le_add_of_le_of_nonneg (ha.trans_pico hu).le he.left_low.nonneg) (rebate hb hv)

lemma HS.Stout.bid_left (he : E.Stout P c r h)
    (hu : 2 * u ≤ E.mass) (hv : c.front * h ≪ₚ v) :
    Bid (P.hbed I rug) hot U x y (polarity hot E) (-u) v := by
  obtain ⟨a,b,hab,ha,hb⟩ := he.rebate_left
  exact hab.bid (rebate ha hu) (le_add_of_le_of_nonneg (hb.trans_pico hv).le he.right_low.nonneg)

end

variable {I : Batch} {E : HS I K}

lemma Pencil.bid {π : I.Blocks} (he : Pencil π P E) :
    Bid (P.hbed I rug) hot U x y (polarity hot E)
      (cubeFee ^ 2 * natScale) (-(natScale ^ 99)) := by
  obtain ⟨c,h,hs,hx,hy,_⟩ := he
  apply hs.bid_right
  · exact pico_via_mul fun _ => by row_growth [hs.dab.thick, hx]
  · have hh : 2 * natScale ^ 99 ≪ₚ c.front * h :=
      pico_via_mul fun _ => by row_growth [hs.dab.thick, hy]
    exact (hh.trans_nano hs.right_low).le

lemma Slim.bid {M : HB I} (he : Slim P E M) :
    Bid (P.hbed I rug) hot U x y (polarity hot E) (invScale ^ 4) (-M) := by
  obtain ⟨_,hs,hx,hy,_⟩ := he
  exact hs.bid_right (hx.trans_pico (pico_via_mul fun _ => by row_growth [])) hy

lemma NoiseStrong.bid (he : NoiseStrong P E) :
    Bid (P.hbed I rug) hot U x y (polarity hot E) (-(natScale ^ 29)) (invScale ^ 200) := by
  apply he.stout.bid_left _ (pico_via_mul fun _ => by row_growth [])
  have hh : 2 * natScale ^ 29 ≪ₚ (natScale ^ 30 : HB I) :=
    pico_via_mul fun _ => by row_growth []
  exact (hh.trans_nano he.stout.left_low).le

lemma Sample.bid (he : Sample P E) :
    Bid (P.hbed I rug) hot U x y (polarity hot E)
      (sampleHeight * natScale) (-(natScale ^ 99)) := by
  apply he.stout.bid_right (pico_via_mul fun _ => by row_growth [])
  have hh : 2 * natScale ^ 99 ≪ₚ sampleTime.front * (sampleHeight : HB I) :=
    pico_via_mul fun _ => by row_growth []
  exact (hh.trans_nano he.stout.right_low).le

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
