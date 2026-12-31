module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Board
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Width

/-!
# Volumes of passenger boxes

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Studio

variable {b : ℕ → ℝ} {x : ℕ} (hb : ∀ i, 0 < b i)

private def wt (hb : ∀ i, 0 < b i) (v : ℕ →₀ Pole K) : RR.Weight where
  b := b
  pos := hb
  w := boxWidth b v
  fin := by
    refine v.support.finite_toSet.subset ?_
    intro i (p : boxWidth b v i ≠ b i)
    refine Finsupp.mem_support_iff.mpr (fun h => p ?_)
    simp [boxWidth, h]
  c := 1
  nn := zero_le_one

include hb

private lemma wt_vol (v : ℕ →₀ Pole K) : boxVol b v = (wt hb v).vol := by
  simp [boxVol, wt, RR.Weight.vol, RR.Weight.coeff, RR.Weight.factors]

lemma capacity_nonneg (v : ℕ →₀ Pole K) : 0 ≤ boxVol b v := by
  rw [wt_vol hb]
  exact (wt hb v).coeff_nn _

lemma capacity_mod {v w : ℕ →₀ Pole K} (off : ∀ i, i ≠ x → w i = v i)
    (one : boxWidth b v x = 1) (nn : 0 ≤ boxWidth b w x) :
    boxVol b w = boxWidth b w x * boxVol b v := by
  have e : (wt hb w).coeff {x} = (wt hb v).coeff {x} := by
    refine RR.Weight.coeff_congr _ rfl rfl ?_
    intro i h
    simp [wt, boxWidth, off i (by simpa using h)]
  rw [wt_vol hb, wt_vol hb, RR.Weight.vol_one _ x, (wt hb v).vol_one x, e]
  simp [wt, one, nn]

variable {d : Desk K}

lemma sun_capacity (eb : d.b = b) {l : ℝ} (hl : 0 ≤ l) :
    boxVol b (d.sun x l) = l * boxVol b (d.sun x 1) := by
  rw [capacity_mod hb (x := x) (v := d.sun x 1), sun_width eb]
  · intro i ne
    simp [Desk.sun, Ne.symm ne]
  · exact sun_width eb
  · rwa [sun_width eb]

lemma tail_capacity (eb : d.b = b) (hd : d.Valid)
    {y : ℕ} (ne : x ≠ y) {h : ℝ} (hh : 0 ≤ h) (hw : 1 ≤ d.width y)
    {μ : ℝ} (m0 : 0 ≤ μ) (m1 : μ ≤ 1) :
    boxVol b (spur (seat d x y h) y μ) = (1-μ) * boxVol b (seat d x y h) := by
  have s := tail_split eb hd ne hh hw m0 m1
  rw [capacity_mod hb (x := y) (v := seat d x y h), ←s.width, trim_width]
  · intro i ne
    simp [spur, Ne.symm ne]
  · rw [←(seat_split eb hd ne hh hw).width, crown_width]
  · exact s.high y

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
