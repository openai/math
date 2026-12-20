module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.EnergyAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Score.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Slope
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scores and energy
-/

noncomputable section
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Sheet Set Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
variable {α : Type} [MeasurableSpace α]
variable {L : Label X.End α} {D : Deg C.Cut ℝ} {s : α → ℝ}

local notation "d" => D.comap (Subtype.val : Iic X.full → _)

variable (h : L.Scored D s) (hd : D.Law)
include h hd

private lemma H_eq : (d).H = D.H :=
  funext fun _ => Deg.H_eq_of_scores (fun x hx => ⟨x.1, hx, rfl⟩)
    (fun y hy => ⟨⟨y,h.le' hd hy⟩, hy, rfl⟩)

private lemma μ_eq : (d).slope.μ = L.law.map s := by
  rw [Deg.slope_eq_of_H (h.H_eq hd), h.slope']

private lemma energy_moment : (d).energy = ↑((d).slope.moment2 / 2 : ENNReal) := by
  apply Deg.energy_eq_of_slope
  · exact ⟨hd.comap _ rfl (fun _ _ => rfl) (fun _ _ => rfl), h.full'⟩
  · obtain ⟨B,b⟩ := h.bdd'
    exact ⟨⟨⊤,h.full'⟩, ⟨B, fun _ hx => b hx⟩, ⊤, fun _ _ => le_top⟩
  · intro t
    rw [SLaw.call, h.μ_eq hd, integral_map h.measurable.aemeasurable (by fun_prop),
      h.H_eq hd, h.H']
    rfl
  · intro t
    rw [SLaw.put, h.μ_eq hd, integral_map h.measurable.aemeasurable (by fun_prop),
      Deg.put, Deg.score, ← sub_add, h.H_eq hd]
    exact (h.put' t).symm

private lemma energy' :
    (d).energy = ↑(∫⁻ x, ENNReal.ofReal (s x ^ 2 / 2) ∂L.law) := by
  rw [h.energy_moment hd, SLaw.moment2, h.μ_eq hd, lintegral_map (by fun_prop) h.measurable]
  simp_rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat,
    div_eq_mul_inv]
  rw [lintegral_mul_const _ ((h.measurable.pow_const 2).ennreal_ofReal)]

private lemma energy_of_memLp' (hs : MemLp s 2 L.law) :
    (d).energy = ↑(∫ x, s x ^ 2 / 2 ∂L.law : ℝ) := by
  rw [h.energy' hd, ← ofReal_integral_eq_lintegral_ofReal (hs.integrable_sq.div_const 2)
    (.of_forall fun _ => by positivity), EReal.coe_ennreal_ofReal, max_eq_left]
  exact integral_nonneg (fun _ => div_nonneg (sq_nonneg _) (by norm_num))

private lemma small' : (d).Small ↔ MemLp s 2 L.law := by
  rw [Deg.small_iff_square_of_eq (h.energy_moment hd), SLaw.Square, h.μ_eq hd,
    integrable_map_measure (by fun_prop) h.measurable.aemeasurable,
    memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable]
  rfl

omit h hd

public theorem energyService : EnergyAPI where
  energy h := h.energy'
  energy_of_memLp h := h.energy_of_memLp'
  small h := h.small'

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
