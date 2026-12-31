module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Plateau
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Hearth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding

/-!
# Auxiliary delivery window in TP END

Choose the final test edge with large mass at the leaf but root height
bound tiny. A reserve-power trick using negative widths in both
coordinates
lets us retain the crucial degree-one restriction monic at the same
time.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Studio Real

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


structure Air (s : Seam K) (l c C : ℝ) : Prop where
  nn : 0 ≤ s
  ray (z) : s z ≠ 0 → z.1.toAdd ∈ Ioo l (l + 1/25)
  bound (z) : s z ≤ c/4
  far : exp (l + 1/25) * (c/4) < C
  near : exp (-l) * C < 2 * c
  mass : s.flip.mass = 2

theorem exists_air (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {c C : ℝ}
    (hc : 0 < c) (hC : 1024 ≤ C) : ∃ (s : Seam K) (l : ℝ), Air s l c C := by
  have hp : 0 < C := by linarith
  let l := log (C/c)
  have he : exp l * c = C := by
    rw [show exp l = C/c from exp_log (by positivity), div_mul_cancel₀ _ hc.ne']
  have hn : exp (-l) * C = c := by
    nth_rw 1 [← he]
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  obtain ⟨s,hg,hm,hr,hb⟩ := Seam.plateau_coarse K (a := -(l+1/25))
    (b := -l) (H := C/4) (m := 2) (by linarith) (by norm_num) (by linarith)
  have ray (z) (hz : s.flip z ≠ 0) : z.1.toAdd ∈ Ioo l (l + 1/25) := by
    rw [Seam.flip_apply, mul_ne_zero_iff] at hz
    obtain ⟨i,j⟩ := hr _ hz.2
    simp at i j
    exact ⟨j,by simpa⟩
  refine ⟨s.flip,l,?_,ray,?_,?_,by rw [hn]; linarith,by simpa⟩
  · exact Seam.flip_nonneg.mpr hg.1
  · intro z
    by_cases hz : s.flip z = 0
    · rw [hz]; positivity
    obtain ⟨hz',-⟩ := ray z hz
    rw [Seam.flip_apply]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le
      _ ≤ exp (-l) * (C/4) := by gcongr
      _ = c/4 := by rw [← mul_div_assoc,hn]
  · have : exp (1/25) < 4 := by
      rw [← inv_inv (exp _), ← exp_neg, ← one_div]
      exact (div_lt_iff₀ (exp_pos _)).mpr (by linarith [Real.add_one_le_exp (-(1/25))])
    rw [exp_add, mul_comm (exp l), mul_assoc, ← mul_div_assoc (exp l), he]
    exact (mul_lt_mul_of_pos_right this (show 0 < C/4 by positivity)).trans_le (by linarith)


open Fabric

variable {s : Seam K} {l c C : ℝ}

/-- This firm's reserve bids are for a bed that may differ in its rug
data, e.g. for a modified coefficient. No rug requirement at the
root. -/
theorem Air.bid (h : Air s l c C) (P : Packets K)
    (t : Bed (Pole K) (Seam K) ℝ)
    (asks : ∀ w a b, P.Allows w a b → t.ask w (a,b))
    (mass : ∀ w, t.mass w = w.mass)
    (x y : ℕ) (hy : -1 ≤ icicle t y) :
    ∃ u, Bid t false univ x y (-s) u (icicle t y) := by
  obtain ⟨a,ha⟩ := P.allows (-s).flip (ε := 1) (by norm_num)
  have hb : P.Allows (-s) a 1 := by simpa using ha.flip
  refine ⟨a + t.mass (-s), a,1,hb.nonneg,zero_le_one,
    fun _ _ => ⟨asks _ _ _ hb, asks _ _ _ ha⟩, ?_, ?_⟩
  · simp
  · rw [map_neg,map_neg,mass,show (turn s).mass = 2 from h.mass]
    change 1 ≤ _ + -(-2)
    linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
