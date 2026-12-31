module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Desk.Ready.Round
import OAI.NumberTheory.Langlands.BlochKato.S7.CalcProof
import OAI.NumberTheory.Langlands.BlochKato.S7.Wage
import OAI.NumberTheory.Langlands.FlagChain.FuelTangent
import OAI.NumberTheory.Langlands.Concave.ConcaveSame

/-!
# Raw identification of regular grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set Filter Topology
open scoped ENNReal NNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Desk.Ready

variable {S : Desk L} (h : S.Ready)
variable [Degree.GridAPI.{0}]
include h

variable [Degree.EnergyAPI.{0}]

omit [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}] in
theorem ok {X} (hx : Test S.neat X) : Test S.ok X :=
  ⟨hx.step,fun t => h.neat_ok (hx.cuts t)⟩

private theorem to_slope (i) {X} (hx : Test S.ok X)
    {b} (hb : 0 ≤ b) (hr : Rise S.ok (S.d i) X b) :
    (S.val i).SlopeLe X b := by
  refine ⟨(h.upper i hx).1, hb, fun Y hy => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε he
  have hp : 0 < 1 + b := by positivity
  obtain ⟨Z,hz,hd,ge⟩ := h.close Y (ε / (1+b)) (by positivity)
  have e : ε/(1+b) + b * (ε/(1+b)) = ε := by field_simp
  have bound : b * dist Z X ≤ b * (ε/(1+b) + dist Y X) :=
    mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans (add_le_add hd.le le_rfl)) hb
  rw [dist_comm X Y]
  linarith [hr Z (h.ok hz), ge i hy, (h.upper i hx).2]

theorem slope (i) {X} (hx : Test S.neat X) {b} (hb : 0 ≤ b) :
    (S.val i).SlopeLe X b ↔ Rise S.ok (S.d i) X b := by
  refine ⟨fun hs Y hy => ?_, h.to_slope i (h.ok hx) hb⟩
  rw [dist_comm, h.pixel i hx]
  obtain ⟨m,g⟩ := h.upper i hy
  linarith [hs.le m]

omit [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}] in
theorem calc_raw (i) : Calculus S.ok (S.d i) := calculus (h.raw i)

variable {n : ℕ} (C : FlagChain L n)

theorem grid_eq (hc : ∀ k, S.ok (C.cut k)) {b : ℝ} (hb : 0 ≤ b) :
    C.chainFuel S.ok (S.d none) ≤ ENNReal.ofReal (b^2) ↔
    (S.D none).gridEnergy C ≤ ENNReal.ofReal (b^2) := by
  have sl := (S.D none).sf (h.l2 _)
  have pt := sl.point_iff C FlagChain.strictAnti_ramp hb
  rw [← (h.calc_raw _).slope _ hc FlagChain.strictAnti_ramp hb]
  refine ⟨fun hr => pt.mp (h.to_slope _ (test_point _ hc _) hb hr), fun e => ?_⟩
  have neat := (h.neat_grid _).mp (e.trans_lt ENNReal.ofReal_lt_top)
  exact (h.slope _ (test_point _ neat _) hb).mp (pt.mpr e)

omit h [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}] in
private theorem get {c : ℝ≥0∞} (hc : c < ⊤) :
    ∃ b : ℝ, 0 ≤ b ∧ c ≤ ENNReal.ofReal (b^2) := by
  refine ⟨√c.toReal, Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc.ne]

theorem grid_axes (i) (hc : ∀ k, S.neat (C.cut k)) :
    C.chainFuel S.ok (S.d i) < ⊤ := by
  obtain ⟨b,hb,he⟩ := get ((h.neat_grid _).mpr hc)
  have sl := (((S.D none).sf (h.l2 _)).point_iff C FlagChain.strictAnti_ramp hb).mpr he
  obtain ⟨r,hw⟩ := h.carry b i
  have s := hw _ sl
  have y := (h.slope i (test_point _ hc _) s.nonneg).mp s
  exact ((h.calc_raw _).slope C (fun k => h.neat_ok (hc k))
    FlagChain.strictAnti_ramp s.nonneg).mp y |>.trans_lt ENNReal.ofReal_lt_top

theorem grid (hc : ∀ k, S.ok (C.cut k)) :
    C.chainFuel S.ok (S.d none) < ⊤ ↔ ∀ k, S.neat (C.cut k) := by
  refine ⟨fun e => ?_, h.grid_axes C none⟩
  obtain ⟨b,hb,he⟩ := get e
  exact (h.neat_grid C).mp (((h.grid_eq C hc hb).mp he).trans_lt ENNReal.ofReal_lt_top)

theorem cuts {X b} (hx : S.φ.SlopeLe X b) (hc : C.Samples X) :
    (∀ k, S.neat (C.cut k)) ∧
    C.chainFuel S.ok (S.d none) ≤ ENNReal.ofReal (b^2) := by
  have e := h.grid_bound hx C hc
  have neat := (h.neat_grid _).mp (e.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨neat,(h.grid_eq _ (fun k => h.neat_ok (neat k)) hx.nonneg).mpr e⟩

theorem relaxation : S.Relaxation where
  raw := h.calc_raw
  neat_ok := h.neat_ok
  accurate := h.accurate
  neat_bot := h.neat_bot
  neat_top := h.neat_top
  completed := h.pf
  l2 := h.l2
  pixel := h.pixel
  upper := h.upper
  close := h.close
  dom := h.dom
  mix hx := (h.mix.symm.2 hx).trans (S.pair.mix_apply h.apos h.bpos _)
  grid := h.grid
  grid_axes i _ C := h.grid_axes C i
  slope := h.slope

end Desk.Ready

end OAI.NumberTheory.Langlands.BlochKato.S7
