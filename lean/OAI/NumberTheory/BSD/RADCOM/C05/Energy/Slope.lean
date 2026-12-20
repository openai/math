module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope

/-!
# Scalar energy from slope law, including infinite energy

For full degrees, or even with only relative usc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] {d : Deg L ℝ}

lemma energy_eq_of_slope (h : d.EBase) (hd : d.Feasible)
    (hc : ∀ t, d.slope.call t = d.H t)
    (hp : ∀ t, d.slope.put t = d.put t) :
    d.energy = ↑(d.slope.moment2 / 2 : ℝ≥0∞) := by
  rw [h.energy_eq_lintegral hd, ← SLaw.tail_zero]
  simp_rw [SLaw.tail, hc, hp]

lemma small_iff_square_of_eq (h : d.energy = ↑(d.slope.moment2 / 2 : ℝ≥0∞)) :
    d.Small ↔ d.slope.Square := by
  rw [Small, h, ← SLaw.tail_zero, ← SLaw.tail_ne_top_iff (r := 0)]
  simp

lemma RelativeLaw.energy_eq (h : d.RelativeLaw) (hb : d.EBase) :
    d.energy = ↑(d.slope.moment2 / 2 : ℝ≥0∞) := by
  obtain ⟨hc, hp, _⟩ := h.slope_data hb.bot hb.deg_bot hb.top (fun _ _ => le_top)
  exact energy_eq_of_slope hb h.toFeasible hc hp

lemma RelativeLaw.small_iff_square (h : d.RelativeLaw) (hb : d.EBase) :
    d.Small ↔ d.slope.Square :=
  small_iff_square_of_eq (h.energy_eq hb)

lemma Full.energy_eq (h : d.Full) : d.energy = ↑(d.slope.moment2 / 2 : ℝ≥0∞) :=
  energy_eq_of_slope h.eBase h.feasible h.call h.put

lemma Full.small_iff_square (h : d.Full) : d.Small ↔ d.slope.Square :=
  small_iff_square_of_eq h.energy_eq

lemma Full.eGood_of_square (h : d.Full) (hs : d.slope.Square) : d.EGood :=
  h.eGood (h.small_iff_square.mpr hs)

lemma EFin.energy_eq (h : d.EFin) : d.energy = ↑(d.slope.moment2 / 2 : ℝ≥0∞) :=
  energy_eq_of_slope h.toEBase h.feasible h.slope_call h.slope_put

end OAI.NumberTheory.BSD.RADCOM.Deg
