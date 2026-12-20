module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Base
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull

/-!
# Fees: relaxed costs on representatives

Independent of choosing a cone or bounding total ranks. Useful for Koszul.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First

open Filter Tape OAI.NumberTheory.HeckeWeil.AR
open scoped Topology ENNReal

variable {ι : Type} (U : Ultrafilter ι) (T : ι → First)
variable {d e : ∀ i, Dim (T i).M} {w u : ℝ}

/-- Relaxed cost evaluated on representatives. -/
def fee (x : ∀ i, (T i).L (d i) w) : ℝ≥0∞ :=
  ⨅ y : ∀ i, (T i).L (d i) w, ⨅ _ : Tendsto (fun i => dist (y i) (x i)) U (𝓝 0),
    liminf (fun i => ((T i).arith (d i) w).eht (y i)) U

variable {U T} {x y : ∀ i, (T i).L (d i) w}

theorem fee_le (h : Tendsto (fun i => dist (y i) (x i)) U (𝓝 0)) :
    fee U T x ≤ liminf (fun i => ((T i).arith (d i) w).eht (y i)) U :=
  iInf₂_le y h

theorem fee_le_liminf (x : ∀ i, (T i).L (d i) w) :
    fee U T x ≤ liminf (fun i => ((T i).arith (d i) w).eht (x i)) U :=
  fee_le (by simpa only [dist_self] using tendsto_const_nhds)

theorem le_fee {q : ℝ≥0∞} (h : ∀ y : ∀ i, (T i).L (d i) w, Tendsto (fun i => dist (y i) (x i)) U (𝓝 0) →
    q ≤ liminf (fun i => ((T i).arith (d i) w).eht (y i)) U) :
    q ≤ fee U T x :=
  le_iInf₂ h

theorem le_fee_add {q b : ℝ≥0∞} (h : ∀ y : ∀ i, (T i).L (d i) w, Tendsto (fun i => dist (y i) (x i)) U (𝓝 0) →
    q ≤ liminf (fun i => ((T i).arith (d i) w).eht (y i)) U + b) :
    q ≤ fee U T x + b := by
  simp_rw [fee, ENNReal.iInf_add]
  exact le_iInf₂ h

theorem fee_eq (h : Tendsto (fun i => dist (x i) (y i)) U (𝓝 0)) :
    fee U T x = fee U T y := by
  have aux (x y : ∀ i, (T i).L (d i) w)
      (h : Tendsto (fun i => dist (y i) (x i)) U (𝓝 0)) :
      fee U T x ≤ fee U T y := by
    refine le_fee fun z hz => fee_le ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle _ (y i) _)
      (by simpa only [add_zero] using hz.add h)
  exact le_antisymm (aux x y (by simpa only [dist_comm] using h)) (aux _ _ h)

theorem fee_congr (h : ∀ᶠ i in U, x i = y i) : fee U T x = fee U T y :=
  fee_eq (tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi]))

theorem tendsto_ultraliminf (f : ι → ℝ≥0∞) :
    Tendsto f U (𝓝 (liminf f U)) := by
  obtain ⟨x, _, h⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map f) univ_mem
  change Tendsto f U (𝓝 x) at h
  rwa [h.liminf_eq]

theorem fee_le_of_tendsto {q : ℝ≥0∞} {b : ι → ℝ≥0∞}
    (h : Tendsto b U (𝓝 q))
    (hle : ∀ᶠ i in U, ((T i).arith (d i) w).eht (x i) ≤ b i) :
    fee U T x ≤ q :=
  (fee_le_liminf x).trans (le_of_tendsto_of_tendsto (tendsto_ultraliminf _) h hle)

theorem fee_pay (U : Ultrafilter ι)
    (r : ∀ i, Paid ((T i).arith (d i) w).eht ((T i).arith (e i) u).eht)
    (x : ∀ i, (T i).L (d i) w) (y : ∀ i, (T i).L (e i) u) :
    fee U T (fun i => x i ⊓ (r i).comap (y i)) +
      fee U T (fun i => (r i).map (x i) ⊔ y i) ≤ fee U T x + fee U T y := by
  refine le_fee_add fun x' hx => ?_
  rw [add_comm _ (fee U T y)]
  refine le_fee_add fun y' hy => ?_
  rw [add_comm (liminf ..)]
  have hadd : Tendsto (fun i => dist (x' i) (x i) + dist (y' i) (y i)) U (𝓝 0) := by
    simpa only [add_zero] using hx.add hy
  refine (add_le_add
    (fee_le (y := fun i => x' i ⊓ (r i).comap (y' i)) ?_)
    (fee_le (y := fun i => (r i).map (x' i) ⊔ y' i) ?_)).trans ?_
  · refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hadd
    refine le_trans ?_ (add_le_add le_rfl ((r i).dist_comap_le ..))
    simp only [dist_eq_d1]
    exact d1_inf_le ..
  · refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hadd
    refine le_trans ?_ (add_le_add ((r i).dist_map_le ..) le_rfl)
    simp only [dist_eq_d1]
    exact d1_sup_le ..

  · exact le_of_tendsto_of_tendsto'
      ((tendsto_ultraliminf _).add (tendsto_ultraliminf _))
      ((tendsto_ultraliminf _).add (tendsto_ultraliminf _))
      (fun i => (r i).pay (x' i) (y' i))

end OAI.NumberTheory.BSD.RADCOM.First
