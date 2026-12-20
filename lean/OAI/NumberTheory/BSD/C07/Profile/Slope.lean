module

public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C08.Induce.Stable

public section
noncomputable section

open MeasureTheory OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.Masks.Base
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr}
    {G : PhaseGroup} {M : Masks x G}
    {V : PlaceEnv A pr} {B : Box} {P : Profile G}
    [GenericAPI]
    (h : M.Base V)
include h

/-- Evaluation discrepancy vanishes under fullness. -/
theorem loss_tendsto (full : x.Full V)
    (hP : P ≤ B.profile G) (hg : M.SlotGood B P) :
    Tendsto (fun w => M.slotCost B w P + (x.tape w).price (M.tapeKer w P)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (full.fullness B)
    ((eventually_ge_atTop B.m).mono fun _ hw =>
      neg_le_iff_add_nonneg.mp (h.cost.neg_price_le_slotCost hw hP hg))
    ((eventually_ge_atTop B.m).mono fun _ hw => h.cost.loss_le hw hP hg)

variable [StableAPI] [A.TorsionComplete]

/-- Slot cost changes affinely at rate `rho` times frequency-weighted mass. -/
theorem slotCost_sub (a b : ℝ) (hP : P ≤ B.profile G) (hg : M.SlotGood B P) :
    M.slotCost B a P - M.slotCost B b P = (a - b) * (x.rho * M.law.comass P) := by
  let μ := ENNReal.ofReal x.rho • M.law.project P
  have : IsFiniteMeasure μ := by
    constructor
    simp only [μ, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (M.law.project P) _)
  have htop := h.stableLaw.stable_top B
  have hk := h.stableLaw.stable_slotKer hg
  have hmoment : M.moment B b ⊤ - M.moment B b (M.slotKer B b P)
      = x.rho * M.law.comass P := by
    rw [h.stableLaw.moment_sub (hk.preserves b) (htop.preserves b) μ]
    · unfold μ
      rw [integral_smul_measure, ENNReal.toReal_ofReal x.rho_nonneg]
      rfl
    intro F hF
    rw [top_inf_eq, h.slot.colen_slotKer_part b hP hF]
    simp [μ, Measure.real, x.rho_nonneg]
  have eq (w : ℝ) : (x.slot B w).mass = (x.slot B w).price ⊤ := by
    have e := h.cost.slotCost_zero B w
    rw [slotCost, h.slot.slotKer_zero] at e
    exact sub_eq_zero.mp e
  rw [slotCost, slotCost, eq a, eq b,
    h.stableLaw.affine htop b a, h.stableLaw.affine hk b a, ← hmoment]
  ring

theorem slotCost_affine (w : ℝ) (hP : P ≤ B.profile G) (hg : M.SlotGood B P) :
    M.slotCost B w P = M.slotCost B 0 P + w * (x.rho * M.law.comass P) := by
  rw [← sub_eq_iff_eq_add', h.slotCost_sub _ _ hP hg, sub_zero]

theorem slotCost_limit (full : x.Full V) (hP : P ≤ B.profile G) (hg : M.SlotGood B P) :
    Tendsto (fun w => - (x.tape w).price (M.tapeKer w P) - w * (x.rho * M.law.comass P))
      atTop (𝓝 (M.slotCost B 0 P)) := by
  rw [← sub_zero (M.slotCost B 0 P)]
  refine (tendsto_const_nhds.sub (h.loss_tendsto full hP hg)).congr (fun w => ?_)
  rw [h.slotCost_affine w hP hg]
  ring

/-- Enclosing-box independence. -/
theorem slotCost_eq (full : x.Full V) (w : ℝ) {C : Box}
    (hb : P ≤ B.profile G) (hc : P ≤ C.profile G) (hg : M.SlotGood B P) :
    M.slotCost B w P = M.slotCost C w P := by
  have hg' := h.cost.slotGood_all hb hg C
  rw [h.slotCost_affine _ hb hg, h.slotCost_affine _ hc hg',
    tendsto_nhds_unique (h.slotCost_limit full hb hg) (h.slotCost_limit full hc hg')]

end OAI.NumberTheory.BSD.Masks.Base
