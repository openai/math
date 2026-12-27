module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Unite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Links
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargePatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm

/-!
# Net and wake

The charged separation sequence for a slot. Then the age score
on the slot and its basic cost estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSD.SharedCat P2 P2.H
open scoped SimpleScore

namespace Cubby

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
    {K₀ K K' : Level} {p : Nat.Primes} {h : K₀ ≤ K} {h' : K ≤ K'}
    {V M : A.C} {Q : Pins K p → SimpleScore (Cut V)}

variable (Q) (c : Cubby s h) (T : Tape A)

/-- Leg of the net. -/
abbrev node (σ : Branch h) : A.C := c.branch T σ ⊗ (s.cell Q σ : A.C)

def untie (σ : Branch h) : c.node Q T σ ⟶ c.branch T σ ⊗ V :=
  _ ◁ (s.cell Q σ).arrow

/-- Net: a separation sequence with prescribed component arrows. -/
structure Net extends Unite (c.slot Q T : A.C) (c.node Q T) (c.total T ⊗ V) where
  legs (σ) : toUnite.leg σ ≫ c.untie Q T σ = (c.slot Q T).arrow ≫ c.proj T σ ▷ V
  vents (σ) : toUnite.vent σ =
    ((c.part T).ι σ ≫ c.vent T) ⊗ₘ (s.cell Q σ).arrow

variable {Q} [T.Base]

instance (σ : Branch h) : Mono (c.untie Q T σ) := by unfold untie; infer_instance

omit [Shifts A] in
def bare (V : A.C) [Bundle V] :
    Unite (c.S T ⊗ V) (fun σ => c.branch T σ ⊗ V) (c.total T ⊗ V) where
  S := c.sep T ⊗ V
  p := (c.part T).right V
  i := c.diag T ▷ V
  q := c.vent T ▷ V
  zero := by rw [← comp_whiskerRight, diag_vent]; simp
  short := (c.shortExact T).map_of_exact (tensorRight V)

variable [Bundle V]

omit [Shifts A] in
lemma leg_bare (σ) : (c.bare T V).leg σ = c.proj T σ ▷ V := by
  simp [Unite.leg, bare, Parts.right_π, ← comp_whiskerRight, diag_π]

variable (Q) in
lemma slot_pull :
    c.slot Q T = ((c.bare T V).p.stack (fun σ => imageSubobject (c.untie Q T σ))).pull
      (c.bare T V).i := by
  apply eq_of_forall_le_iff
  intro
  rw [le_slot, Parts.le_pull_stack]
  refine forall_congr' fun σ => ?_
  rw [← Unite.leg, leg_bare, ← Subobject.push_le_iff_le_pull, untie, top_tensor_image]

lemma net (links : c.Links T h') (hu : K.Unram p) (hQ : s.InkOK Q) :
    Nonempty (c.Net Q T) := by
  obtain ⟨W, hl, hv⟩ := (c.bare T V).tighten (c.untie Q T) _ (c.slot_pull Q T)
    (links.kill_total.tensor_right V)
    (s.postDepth_coprm_shiftP hu (5*s.P^(1.5:ℝ))).symm (by
      intro σ
      rw [untie, ← top_tensor_image, ← Depth.onSub_top, ← Subobject.tensor_top_top,
        ← Depth.tensor_onSub, Depth.onSub_top]
      exact Subobject.tensor_mono le_rfl (hQ.down_le_cell σ))
  refine ⟨W, fun σ => ?_, fun σ => ?_⟩
  · rw [hl, leg_bare]
  · rw [hv]
    simp [untie, Unite.vent, bare, Parts.right_ι, tensorHom_def']

variable [Bundle M]

lemma slotLift (hQ : s.InkOK Q) (u : Gate V M) (hu : ∀ v, u.Fixes (Q v)) :
    ∃ g, Gate.Hom (c.slot Q T).arrow g (u.before (c.S T)) :=
  (c.bare T V).tightenGate (c.untie Q T) (c.slot_pull Q T) _ (fun _ => u.before _)
    (fun σ => (hQ.gate σ u hu).before _)
    (fun σ => by rw [leg_bare]; exact u.hom_before _)
    (fun σ => (hQ.hom_gate σ u hu).before _)

variable {c T}

lemma Net.hom_leg (W : c.Net Q T) (hQ : s.InkOK Q)
    (u : Gate V M) (hu : ∀ v, u.Fixes (Q v)) {g}
    (hg : Gate.Hom (c.slot Q T).arrow g (u.before (c.S T))) (σ) :
    Gate.Hom (W.leg σ) g ((hQ.gate σ u hu).before (c.branch T σ)) := by
  have hi : Gate.Hom (c.untie Q T σ) _ _ := (hQ.hom_gate σ u hu).before _
  have he := hg.comp (u.hom_before (c.proj T σ))
  rw [← W.legs σ] at he
  unfold Gate.Hom at *
  rw [← cancel_mono (c.untie Q T σ ▷ M), Category.assoc, Category.assoc,
    hi, ← comp_whiskerRight, he, comp_whiskerRight, Category.assoc]

end Cubby
end BSD.FullSha

namespace BSD.FullSha

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open BSD.SharedCat P2 P2.H
open scoped SimpleScore

open Classical

namespace Cubby
variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
    {K₀ K K' : Level} {p : Nat.Primes} {h : K₀ ≤ K} {h' : K ≤ K'}
    {V M : A.C} {Q : Pins K p → SimpleScore (Cut V)}


variable [Neutral V] {c : Cubby s h} {T : Tape A}
    (W : c.Net Q T) (hQ : s.InkOK Q) (hV : mass V = 1)

include hV

lemma mass_cell (σ : Branch h) : mass (s.cell Q σ : A.C) = 1 := by
  rw [← size_liftCut, s.liftCut_cell, size_cut_top, hV]

include hQ

lemma degree_cell (σ : Branch h) :
    deg (s.cell Q σ : A.C) = 2 + s.α * ∑ v : Pins K p, v.mass * (Q v).trace := by
  change subdeg (s.cell Q σ) = _
  rw [Stage.cell,
    Region.subdeg_modify _ (fun v => hQ.rational_ink (σ.target v))
      (fun v => hQ.nonpos (σ.target v)), Neutral.deg_zero, zero_add]
  simp_rw [Region.weight_pins]
  rw [show ∑ v, v.mass * (s.ink (Q (σ.target v))).trace =
    ∑ v : Pins K p, v.mass * (s.ink (Q v)).trace from
      Fiber.sum_mass_move _ (fun v => (s.ink (Q v)).trace)]
  simp only [Stage.ink, SimpleScore.trace_shift, SimpleScore.trace_scale _ s.α_pos.le,
    size_cut_top, hV, mul_one, mul_add, mul_left_comm _ s.α]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Fiber.sum_mass, ← Finset.mul_sum]
  ring

include W in
lemma Net.degree_slot [T.Base] :
    deg (c.slot Q T : A.C) =
    deg (c.S T) + c.μ * (2 + s.α * ∑ v : Pins K p, v.mass * (Q v).trace) := by
  have g := (c.bare T V).degree
  rw [W.toUnite.degree]
  simp only [node, deg_tensor, mass_branch, hV, Neutral.deg_zero, mul_zero, zero_add,
    mass_cell (Q := Q) hV, degree_cell hQ hV, mul_one] at g ⊢
  rw [g, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← c.m_mul_card, Nat.card_eq_fintype_card]
  ring

include W in
lemma Net.under [T.Good] (hr : TapePrice.Ready s T K₀) : c.Under Q T := by
  unfold Under subdeg
  rw [W.degree_slot hQ hV]
  apply le_trans (add_le_add (c.deg_S_le T hr) le_rfl)
  exact le_of_eq (by ring)

omit hQ hV

namespace Net

section base
variable [T.Base]

/-- Age score on the slot. -/
def wake : SimpleScore (Cut (c.slot Q T : A.C)) :=
  W.unite fun σ => (c.dawnB T σ).cylL _

omit [Neutral V] in
lemma rational_wake : W.wake.Rational :=
  W.rational_unite _ (fun σ => (c.rational_dawnB T σ).cylL _)

omit [Neutral V] in
lemma bounds_wake : 0 ≤ W.wake ∧ W.wake ≤ SimpleScore.const (1/s.P) := by
  apply W.bounds
  intro σ
  simpa using And.intro
    (SimpleScore.cylL_mono (Y := (s.cell Q σ : A.C)) (c.dawnB_nonneg T σ))
    (SimpleScore.cylL_mono (Y := (s.cell Q σ : A.C)) (c.dawnB_le T σ))

omit [Neutral V] in
lemma level_wake (t) :
    W.wake.level t = W.meet (fun σ => c.ageB T σ (s.dawnRatio t) ⊗ₖ ⊤) := rfl

omit [Neutral V] in
lemma pull_untie (σ : Branch h) (u : Cut (c.branch T σ)) :
    pullCut (c.untie Q T σ) (u ⊗ₖ ⊤) = u ⊗ₖ ⊤ := by
  rw [untie, ← id_tensorHom, pullCut_tensor, pullCut_id, pullCut_top, id_tensorHom,
    pullCut_bot_of_mono, bot_sup_eq]

omit [Shifts A] in
lemma bare_age (i : unitInterval) :
    (c.bare T V).meet (fun σ => c.ageB T σ i ⊗ₖ ⊤) = c.age T i ⊗ₖ ⊤ := by
  simp only [Unite.meet, bare]
  rw [← Parts.tensorCut_stack, ← c.diag_age, pullCut_whiskerRight, pullCut_pushCut_of_mono]

lemma wake_pull (t) :
    W.wake.level t = pullCut (c.slot Q T).arrow (c.age T (s.dawnRatio t) ⊗ₖ ⊤) := by
  rw [level_wake, ← bare_age]
  apply eq_of_forall_le_iff
  intro x
  rw [W.le_meet, ← Subobject.push_le_iff_le_pull, ← pushCut, (c.bare T V).le_meet]
  refine forall_congr' fun σ => ?_
  rw [leg_bare, ← pushCut_comp, ← W.legs σ, pushCut_comp]
  symm
  rw [Subobject.push_le_iff_le_pull, ← pullCut, pull_untie]

include hV in
lemma size_wake (t) :
    size (W.wake.level t) = (1 - (s.dawnRatio t).val)*c.μ := by
  rw [level_wake, W.size_meet]
  simp_rw [size_tensorCut, size_ageB, size_cut_top, mass_cell hV, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← c.m_mul_card, Nat.card_eq_fintype_card]
  ring

include hQ hV in
lemma wake_loss (t) : deg (c.slot Q T : A.C) - cutDeg (W.wake.level t) ≤
    deg (c.S T) - cutDeg (c.age T (s.dawnRatio t)) := by
  have hr := c.rational_age T (s.dawnRatio t)
  have g := (rational_top _).exchange (hr.tensor (rational_top V)) (c.slot Q T).arrow
  rw [pushCut_arrow_top, hQ.liftCut_slot, top_sup_eq, top_inf_eq, ← W.wake_pull,
    hr.cutDeg_tensor (rational_top V), cutDeg_top, cutDeg_top, cutDeg_top, deg_tensor,
    size_cut_top, hV, Neutral.deg_zero (X := V)] at g
  linarith only [g]

end base

variable [T.Good]
include hQ hV

lemma slot_floor :
    -(c.μ*(5*s.P^(1.5:ℝ))) ≤ deg (c.slot Q T : A.C) := by
  change _ ≤ subdeg _
  apply le_trans _ (subdeg_le (hQ.down_le_slot c T) (by rw [Depth.liftCut_down, hQ.liftCut_slot]))
  rw [Depth.subdeg_down, mass_tensor, deg_tensor, hV, Neutral.deg_zero (X := V), c.mass_S,
    Shift.cost_apply _ (by positivity), Arith.shiftP, A.weight_shiftBase]
  linarith only [c.deg_S_nonneg T]

lemma cost_wake (hr : TapePrice.Ready s T K₀) : W.wake.cost ≤ c.μ*(16*s.P^(0.5:ℝ)) := by
  have hμ := c.μ_pos
  rw [show 16*s.P^(0.5:ℝ) = (1/s.P-0)*(16*s.P^(1.5:ℝ)) by
    rw [show (1.5:ℝ) = 1 + 0.5 by norm_num, Real.rpow_add s.P_pos, Real.rpow_one, sub_zero]
    field_simp]
  rw [mul_left_comm]
  refine SimpleScore.cost_le (by positivity) W.bounds_wake.1 W.bounds_wake.2 fun t _ => ?_
  rw [SimpleScore.cutCost, hQ.mass_slot c T hV, W.size_wake hV,
    mul_left_comm, div_mul_cancel₀ _ hμ.ne']
  have g := (W.wake_loss hQ hV t).trans (c.deg_sub_cutDeg_age_le T _ hr)
  rw [c.w_div_t] at g
  have lo := slot_floor (c := c) (T := T) hQ hV
  obtain ⟨hi,hi'⟩ := (s.dawnRatio t).property
  linarith only [g, mul_le_mul_of_nonneg_left lo hi,
    mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ c.μ*(5*s.P^(1.5:ℝ))),
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num : (0.55:ℝ) ≤ 1.5)) hμ.le]

end Net
end Cubby
end BSD.FullSha

end OAI.NumberTheory.BirchSwinnertonDyer
