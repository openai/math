module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Transcript

/-! # Reading instantaneous pose prices

One timeline accommodates a whole scrub (or both communications).
For pressure on a marked plot we need a microscopic physical patch
slightly larger than every **marked** column length; this lets us handle
everything outside that patch simply by low-rate regularity. At the same
time the patch has to stay within reach measured back in the fixed chart.
These properties depend on the geometry of the particular operations.

`select` below budgets the pose — the ordered triple of stretches, fast
axis/diffusion scale and an upper bound `σ` on marked stretches. Most
cases fit the same 'narrow' condition: marked columns are in the plane of the
first two axes. Exception: broad shear (where even y marking is allowed);
there even the largest column is cheap, and going back to the chart the
patch cannot wander far in the crucial y direction.

-/

open OAI.Analysis.AsymptoticField OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.PM

open LocalizedVorticity LocalizedVorticity.Lens

/-- Permit also y marking (`wide`), otherwise x only.
On scrub this may change at the start of the last heat. -/
def permits (o : Op) (wide : Prop) (a z t : ℝ) :=
  wide → o.amp = false ∧ (o = .scrub → twoThirds a z ≤ t)

/-- Budget for the mismatch between actual and frozen geometry. -/
def fade (p : TierBudgets) (o : Op) :=
  if o.amp then p.E⁻¹ else p.V ^ (-0.001 : ℝ)

/-- Budget for geometry and marked stretches at one instant. Here `h * σ`
is the bound in physical units (before allowing geometry costs). -/
structure Slot (p : TierBudgets) (o : Op) (wide : Prop) (h : ℝ) (q : Depth) (σ : ℝ)
    : Prop extends q.Ordered where
  cap : bleach p h q ≤ p.κ ^ (-0.981999 : ℝ)
  mist : bleach p h q ≤ o.radius p / p.tierBudget 157000
  span : h * q.m ≤ p.tierBudget 170000
  span' : o.amp = false → h * q.m ≤ p.V ^ (-0.02 : ℝ)
  swept : bleach p h q * h * q.m ≤ p.E ^ (-1.1 : ℝ)
  short : h * σ ≤ p.V ^ (-0.24 : ℝ)
  shape :
    -- Narrow
    (σ = q.e ∧ (aim q.axes 2 = unitVec 2 ∨ (¬wide ∧ aim q.axes 2 = unitVec 1))) ∨
    -- Or broad
    σ = q.m
  reach : σ / q.d ≤ p.V ^ (0.63 : ℝ)
  y : o = .talk ∨ σ / q.d ≤ p.V ^ (0.06 : ℝ) ∨ aim q.axes 2 = unitVec 1

variable {p : TierBudgets} {o : Op}

@[scoped trop_rule]
lemma fade_bounds : Tropical.Trop.Trigger (fade p o)
    (p.V ^ (-0.001 : ℝ) ≤ fade p o ∧ fade p o ≤ p.E⁻¹) := by
  unfold Tropical.Trop.Trigger fade; split <;> constructor <;> payfund []

@[scoped trop_rule]
lemma radius_bounds : Tropical.Trop.Trigger (o.radius p)
    (p.E⁻¹ ≤ o.radius p ∧ o.radius p ≤ p.mist) := by
  unfold Tropical.Trop.Trigger Op.radius; split <;> constructor <;> payfund []

attribute [scoped trop_rule] bleach.eq_1

variable {s : Setting p} {S : Screen} {F : Motion} {wide : Prop}
variable {a z t : ℝ}

private lemma heat (hs : PitchOK p s.h)
    {O : Axes} {K} (H : S.Heat p s.h O K F a z) (ht : t ∈ Icc a z)
    (hK : p.scrubB ≤ K) (ho : o.radius p = p.mist)
    (hw : aim O 2 = unitVec 2 ∨ (¬wide ∧ aim O 2 = unitVec 1)) :
    ∃ q σ, S.View p s.h F t q ∧ Slot p o wide s.h q σ := by
  obtain ⟨q, v, rfl, hb, hm, he⟩ := H.view t ht
  have hc : bleach p s.h q ≤ p.κ ^ (-0.981999 : ℝ) := by
    payfund [hb, hK, hs.hmin, v.ordered.pos]
  exact ⟨q, q.e, v, {
    toOrdered := v.ordered
    cap := hc
    mist := by rw [ho]; payfund [hc]
    span := by payfund [hm]
    span' := fun _ => by payfund [hm]
    swept := by payfund [hc, hm, hs.hmin, v.ordered.one_le, v.ordered.pos]
    short := by payfund [hs.hmax, v.ordered.le_one, hs.hmin]
    shape := .inl ⟨rfl, hw⟩
    reach := by payfund [he]
    y := .inr (.inl (by payfund [he]))
  }⟩

private lemma talk (hs : PitchOK p s.h)
    {b : Bool} (H : S.Comm s (axisTalk b) F a z)
    (ht : t ∈ Icc a z) :
    ∃ q σ, S.View p s.h F t q ∧ Slot p .talk wide s.h q σ := by
  obtain ⟨q, v, hq, hb, hm, he, _⟩ := H.view t ht
  exact ⟨q, q.e, v, {
    toOrdered := v.ordered
    cap := by payfund [hb]
    mist := by rw [Op.radius]; payfund [hb]
    span := by payfund [hm]
    span' := fun _ => by payfund [hm]
    swept := by payfund [hb, hm, hs.hmin, v.ordered.one_le, v.ordered.pos]
    short := by payfund [hs.hmax, v.ordered.le_one, hs.hmin]
    shape := .inl ⟨rfl, .inl (by rw [hq, aim_talk_two])⟩
    reach := by payfund [he]
    y := .inl rfl
  }⟩

private lemma shear_axis (p : TierBudgets) (g : Shear) :
    ((Op.shear g).amp = false ∧ p.V ^ (0.25 : ℝ) ≤ g.pitch p ∧ aim g.axis 2 = unitVec 1) ∨
    ((Op.shear g).amp = true ∧ g.pitch p = p.ampFreq⁻¹ ∧
      (aim g.axis 2 = unitVec 2 ∨ aim g.axis 2 = unitVec 1)) := by
  have h : p.V ^ (0.25 : ℝ) ≤ p.stripe := Nat.le_ceil _
  cases g
  case amplify b =>
    right; cases b
    · exact ⟨rfl, rfl, .inl rfl⟩
    · exact ⟨rfl, rfl, .inr aim_tilt2⟩
  all_goals exact .inl ⟨rfl, h, aim_tilt2⟩

private lemma shear (hs : PitchOK p s.h) {g : Shear}
    (H : S.Limb p s.h g.axis (g.pitch p) F a z)
    (ht : t ∈ Icc a z) (hw : permits (.shear g) wide a z t) :
    ∃ q σ, S.View p s.h F t q ∧ Slot p (.shear g) wide s.h q σ := by
  obtain ⟨q, v, hq, he, hm⟩ := H t ht
  have ho := v.ordered
  have hp : p.ampFreq⁻¹ ≤ g.pitch p := by
    rcases shear_axis p g with h | h
    · payfund [h.2.1]
    · exact h.2.1.ge
  have hspan : s.h * q.m ≤ p.tierBudget 170000 := by payfund [hp, hm, hs.hmin, ho.one_le]
  have hb : bleach p s.h q ≤ p.E ^ (-1.4 : ℝ) := by
    payfund [hs.hmin, ho.det, he, hspan, ho.one_le, ho.pos]
  have hc : bleach p s.h q ≤ p.κ ^ (-0.981999 : ℝ) := by payfund [hb]
  have hi : bleach p s.h q ≤ (Op.shear g).radius p / p.tierBudget 157000 := by payfund [hb]
  have hu : bleach p s.h q * s.h * q.m ≤ p.E ^ (-1.1 : ℝ) := by
    payfund [hb, hspan, hs.hmin, ho.one_le, ho.pos]
  rcases shear_axis p g with ⟨_, hpitch, ha⟩ | ⟨hf, _, ha⟩
  · have hmn : s.h * q.m ≤ p.V ^ (-0.249 : ℝ) := by payfund [hpitch, hm, hs.hmin, ho.one_le]
    refine ⟨q, q.m, v, ho, hc, hi, hspan, fun _ => by payfund [hmn], hu, by payfund [hmn],
      .inr rfl, ?_, .inr (.inr (hq.symm ▸ ha))⟩
    payfund [hs.hmin, hmn, he, ho.det, ho.pos, ho.one_le]
  · have hratio : q.e / q.d ≤ 1 := by payfund [he, ho.pos]
    have hn : ¬wide := fun w => Bool.false_ne_true ((hw w).1.symm.trans hf)
    exact ⟨q, q.e, v, ho, hc, hi, hspan, by simp [hf], hu,
      by payfund [hs.hmin, hs.hmax, ho.le_one],
      .inl ⟨rfl, hq.symm ▸ ha.imp_right (fun h => ⟨hn, h⟩)⟩,
      by payfund [hratio], .inr (.inl (by payfund [hratio]))⟩

/-- We can afford the pose at every time with the permitted marks. -/
theorem select (hs : PitchOK p s.h)
    (H : o.Shows s S F a z) (ht : t ∈ Icc a z) (hw : permits o wide a z t) :
    ∃ q σ, S.View p s.h F t q ∧ Slot p o wide s.h q σ := by
  have hy := aim_y_two
  cases o with
  | shear g => exact shear hs H ht hw
  | heat | finish => exact heat hs H ht le_rfl rfl (.inl hy)
  | talk =>
    rcases le_total t ((a + z) / 2) with h | h
    · exact talk hs H.1 ⟨ht.1, h⟩
    · exact talk hs H.2 ⟨h, ht.2⟩
  | scrub =>
    rcases lt_or_ge t (twoThirds a z) with h | h
    · rcases le_total t (oneThird a z) with g | g
      · exact heat hs H.1 ⟨ht.1, g⟩ le_rfl rfl
          (.inr ⟨fun w => h.not_ge ((hw w).2 rfl), aim_z 2⟩)
      · exact heat hs H.2.1 ⟨g, h.le⟩ (by payfund []) rfl (.inl rfl)
    · exact heat hs H.2.2 ⟨h, ht.2⟩ le_rfl rfl (.inl hy)

open Screen

/-- Price of offsets between gauge centers needed in pressure or error terms.
The iteration with many clips can afford these repeatedly. -/
def Jump (p : TierBudgets) (o : Op) (v : R3) :=
  ‖v‖ ≤ p.V ^ (0.64 : ℝ) ∧ (o ≠ .talk → |v 1| ≤ p.V ^ (0.09 : ℝ))

lemma jump_small {v : R3} (hv : ‖v‖ ≤ 200) : Jump p o v :=
  ⟨by payfund [hv], fun _ => by payfund [hv, PiLp.norm_apply_le v 1]⟩

namespace Slot

variable {h : ℝ} {q : Depth} {σ} (j : Slot p o wide h q σ)
include j

lemma σ_lo : q.d ≤ σ := by
  rcases j.shape with ⟨rfl, _⟩ | rfl
  · exact j.le_e
  · exact j.le_e.trans j.toOrdered.e_le_m

lemma σ_hi : σ ≤ q.m := by
  rcases j.shape with ⟨rfl, _⟩ | rfl
  · exact j.toOrdered.e_le_m
  · exact le_rfl

lemma σ_pos : 0 < σ := j.pos.trans_le j.σ_lo

variable (hh : 0 < h)
include hh

lemma mark {v : R3} (hv : v 2 = 0) (hv' : ¬wide → v 1 = 0) :
    ‖lower h q v‖ ≤ h * σ * ‖v‖ := by
  rcases j.shape with ⟨rfl, ha⟩ | rfl
  · have hz : q.axes.symm v 2 = 0 := by
      rw [← dot_aim]
      rcases ha with ha | ⟨hn, ha⟩
      · rwa [ha, dot_unitVec_right]
      · rw [ha, dot_unitVec_right, hv' hn]
    rw [lower, smul_apply, norm_smul, Real.norm_of_nonneg hh.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (j.toOrdered.normalize_lateral _ hz) hh.le
  · exact ((lower h q).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (norm_lower hh j.toOrdered) (norm_nonneg _))

lemma mark_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E →L[ℝ] R3}
    (hL : ∀ v, L v 2 = 0) (hL' : ∀ v, ¬wide → L v 1 = 0) :
    ‖(lower h q).comp L‖ ≤ h * σ * ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by payfund [hh, j.σ_pos]) fun v =>
    (j.mark hh (hL v) (hL' v)).trans (by payfund [hh, j.σ_pos])

lemma swept_fade : bleach p h q * (h * q.m) ≤ fade p o := by
  rw [fade]
  split
  · payfund [j.swept, hh, j.one_le, j.pos]
  · rename_i ho
    payfund [j.span' (by simpa using ho), j.cap, hh, j.one_le, j.pos]

lemma radius_fade : h * q.m * o.radius p ≤ p.tierBudget 170000 * fade p o := by
  rw [fade]
  split
  · rename_i ho
    have hr : o.radius p = p.E⁻¹ := by cases o <;> first | rfl | simp [Op.amp] at ho
    payfund [j.span, hr]
  · rename_i ho
    payfund [j.span' (by simpa using ho), hh, j.one_le]

lemma offset {v : R3} (hv : o.offset v) : ‖lower h q v‖ ≤ fade p o := by
  rcases hv with ⟨hv, h⟩
  rw [fade]
  split
  · rename_i ho
    exact (j.mark hh (h ho).2 (fun _ => (h ho).1)).trans
      (by payfund [j.short, hv, hh, j.σ_pos])
  · rename_i ho
    payfund [norm_lower hh j.toOrdered, hv, j.span' (by simpa using ho), hh, j.one_le]

/-- In the patch used for pressure, the expanded y direction (broad shear)
costs less. -/
lemma y_broad (ha : aim q.axes 2 = unitVec 1) (w : R3) :
    |lift h q w 1| ≤ (h * q.m)⁻¹ * ‖w‖ := by
  rw [← dot_unitVec_right, ← ha, dot_aim, lift, smul_apply, map_smul, q.stretch_apply,
    q.axes.symm_apply_apply, PiLp.smul_apply, smul_eq_mul,
    matDiag_apply, q.scale_two]
  payfund [PiLp.norm_apply_le w 2, hh, j.one_le]

lemma patch_jump {w : R3} (hw : ‖w‖ ≤ p.tierBudget 229000 * (h * σ)) :
    Jump p o (lift h q w) := by
  have hn : ‖lift h q w‖ ≤ p.tierBudget 229000 * (σ / q.d) := by
    payfund [hw, norm_lift hh j.toOrdered, hh, j.pos, j.σ_pos]
  constructor
  · payfund [hn, j.reach, j.pos, j.σ_pos]
  intro hnt
  rcases j.y.resolve_left hnt with hy | ha
  · payfund [PiLp.norm_apply_le (lift h q w) 1, hn, hy, j.pos, j.σ_pos]
  · exact (j.y_broad hh ha w).trans (by payfund [hw, hh, j.σ_hi, j.σ_pos, j.one_le])

end Slot

end VorticityPreparation.LayerGeneration.Purify.PM

end

end OAI.MathematicalPhysics.NavierStokes
