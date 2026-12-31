module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Stages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Window settings and domain bounds

Elementary geometry common to the incident and layer stages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open Ultra.Extensions
open scoped DecArith RealArith
open Set Filter
open Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Grades -/

variable {k j : ℕ}

lemma grade_mono (smooth : Bool) (hk : k ≤ j) : grade smooth k ≤ grade smooth j := by
  unfold grade; split
  · exact le_rfl
  · exact_mod_cast hk

lemma grade_le (smooth : Bool) (k : ℕ) : grade smooth k ≤ ∞ := by
  unfold grade; split
  · exact le_rfl
  · exact WithTop.coe_le_coe.mpr le_top

lemma le_grade (smooth : Bool) (hk : k ≤ j) : (k : ℕ∞ω) ≤ grade smooth j := by
  unfold grade; split
  · exact WithTop.coe_le_coe.mpr le_top
  · exact_mod_cast hk

namespace Window.Ok
variable {w : Window} (h : w.Ok k)
include h

lemma of_le (hj : j ≤ k) : w.Ok j :=
  { h with news_cd := fun θ hθ u hu =>
      (h.news_cd θ hθ u hu).of_le (by exact_mod_cast hj) }

lemma bound : ∃ B : ℝ, ∀ θ : V 3, rad θ = 1 → w.hi θ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_rad_eq 1).bddAbove_image
    (fun θ hθ => (h.cd θ hθ).continuousAt.continuousWithinAt)
  exact ⟨B, fun θ hθ => hB (mem_image_of_mem _ hθ)⟩

end Window.Ok

lemma exists_angle : ∃ θ : V 3, rad θ = 1 :=
  ⟨Pi.single 0 1, rad_eq_one.mpr (by rw [dotProduct_single_one, Pi.single_eq_same])⟩

/-! ## Plan choices -/

lemma Window.Ok.exists_plan {w : Window} (h : w.Ok k) :
    ∃ L : Plan, L.w = w ∧ L.Ok k := by
  obtain ⟨B, hB⟩ := h.bound
  obtain ⟨θ, hθ⟩ := exists_angle
  have he := (h.before θ hθ).trans (hB θ hθ)
  let C := 10 * (B - w.early + w.gap + 201)
  have hC : 1 < C := by unfold C; rarith [he, h.pos]
  let b₀ := w.early - 101 - 2 * C ^ 2 * 0.35
  let D := B + w.gap + 101 - b₀
  have hD : 0 < D := by
    unfold D b₀
    darith [he, h.pos, sq_nonneg C]
  let δ := min (w.gap / 101) (1 / 2)
  have hδ : 0 < δ := lt_min (by rarith [h.pos]) (by rarith)
  refine ⟨⟨w, C, b₀, δ, δ / D, D⟩, rfl, h, hC, ?_, ?_, hδ,
    (min_le_right _ _).trans_lt (by rarith), ?_, ?_, div_pos hδ hD,
    (div_mul_cancel₀ _ hD.ne').le⟩
  · change b₀ + 2 * C ^ 2 * 0.35 < w.early - 100
    unfold b₀; rw [sub_add_cancel]
    rarith

  · intro z hz
    change w.hi z + w.gap + 100 < b₀ + 2 * C ^ 2 * 0.45
    have hsq : C < C ^ 2 := by rarith [hC, hC * hC]
    unfold b₀
    have hdef : C = 10 * (B - w.early + w.gap + 201) := rfl
    darith [hB z hz, hC, hsq, hdef]
  · change 100 * δ < w.gap
    rarith [show δ ≤ w.gap / 101 from min_le_left _ _, hδ]
  · intro z hz
    change w.hi z + w.gap + 100 < b₀ + 3 + D
    unfold D; rarith [hB z hz]

lemma radius_of_nonneg {t : V 4} (hd : 0 ≤ depth t) : 0 < radius t := by
  rw [← one_add_depth]; exact add_pos_of_pos_of_nonneg zero_lt_one hd

namespace Plan
variable {L : Plan} {θ : V 3} {x y s r : ℝ} {t : V 4}

/-- Level set function of reflecting top. -/
def tiltTop (L : Plan) (s : ℝ) (t : V 4) :=
  t 0 + L.η * L.lateTime t - L.high s (angle t)

/-- Level set function of incident top. -/
def cap (L : Plan) (s : ℝ) (t : V 4) :=
  t 0 - L.upper s t

lemma last_T (L : Plan) (t : V 4) : L.last.T t = L.lateTime t := by
  change 1 * (t 0 - L.a) - 1 * _ = _
  rw [one_mul, one_mul]; rfl

lemma last_L (L : Plan) (t : V 4) : L.last.L t = -depth t := by
  rw [Rig.L, last_T]
  change t 0 - L.a - _ - 1⁻¹ * (t 0 - L.a) = _
  rw [inv_one, one_mul, sub_right_comm, sub_self, zero_sub]

lemma low_iff : L.low s t ↔ L.tiltTop s t ≤ 0 := sub_nonpos.symm

lemma continuous_lateTime (L : Plan) : Continuous L.lateTime :=
  (((continuous_apply _).sub continuous_const).sub continuous_depth)

lemma continuous_b (L : Plan) : Continuous L.b :=
  continuous_const.add (continuous_const.mul continuous_id)

namespace Ok
variable (h : L.Ok k)
include h

lemma of_le (hj : j ≤ k) : L.Ok j := { h with window := h.window.of_le hj }

lemma C_pos : 0 < L.C := zero_lt_one.trans h.C

lemma mono_b : StrictMono L.b :=
  fun _ _ hxy => add_lt_add_right
    (mul_lt_mul_of_pos_left hxy (mul_pos zero_lt_two (pow_pos h.C_pos _))) _

lemma bottom_le (hx : 0 ≤ x) : L.b₀ ≤ L.b x :=
  (show L.b₀ = L.b 0 by rw [b, mul_zero, add_zero]).le.trans (h.mono_b.monotone hx)

lemma a_early : L.a < L.w.early - 97 := by
  unfold a
  rarith [h.early, h.bottom_le (x := 0.35) (by darith)]

lemma length : 197 < L.D := by
  obtain ⟨θ, hθ⟩ := exists_angle
  rarith [h.long θ hθ, h.a_early, h.window.before θ hθ, h.window.pos]

lemma D_pos : 0 < L.D := by rarith [h.length]

lemma tilt_lt : L.η < L.δ := by rarith [h.slack, h.length * h.tilt, h.tilt]

lemma first_T (t : V 4) :
    L.first.T t = (2 * L.C)⁻¹ * (t 0 - L.b (depth t)) := by
  change (2 * L.C)⁻¹ * (t 0 - L.b₀) - L.C * depth t = _
  rw [b, ← sub_sub, mul_sub _ (t 0 - _), sq, ← mul_assoc 2, mul_assoc (2 * L.C),
    inv_mul_cancel_left₀ (mul_pos zero_lt_two h.C_pos).ne']

lemma first_nonneg : 0 ≤ L.first.T t ↔ L.b (depth t) ≤ t 0 := by
  rw [h.first_T, mul_nonneg_iff_of_pos_left (inv_pos.mpr (mul_pos zero_lt_two h.C_pos)),
    sub_nonneg]

lemma first_zero : L.first.T t = 0 ↔ t 0 = L.b (depth t) := by
  rw [h.first_T, mul_eq_zero, or_iff_right
    (inv_ne_zero (mul_pos zero_lt_two h.C_pos).ne'), sub_eq_zero]

lemma high_mono (hs : s ≤ r) : L.high s θ ≤ L.high r θ :=
  add_le_add_right (mul_le_mul_of_nonneg_right hs h.pos.le) _

lemma high_lt (hs : s < r) : L.high s θ < L.high r θ :=
  add_lt_add_right (mul_lt_mul_of_pos_right hs h.pos) _

lemma high_gap (hs : s ≤ 100) : L.high s θ < L.w.hi θ + L.w.gap :=
  (h.high_mono hs).trans_lt (add_lt_add_right h.gap _)

lemma high_end (hθ : rad θ = 1) (hs : s ≤ 100) :
    L.high s θ < L.a + L.D - 100 := by
  rarith [h.high_gap (θ := θ) hs, h.long θ hθ]

lemma early_high (hθ : rad θ = 1) (hs : 0 ≤ s) : L.w.early ≤ L.high s θ :=
  (h.window.before θ hθ).trans (le_add_of_nonneg_right (mul_nonneg hs h.pos.le))

lemma upper_mono (hs : s ≤ r) : L.upper s t ≤ L.upper r t :=
  add_le_add_left (h.high_mono hs) _

lemma upper_lt (hs : s < r) : L.upper s t < L.upper r t :=
  add_lt_add_left (h.high_lt hs) _

lemma high_upper (hd : 0 ≤ depth t) :
    L.high s (angle t) ≤ L.upper s t :=
  le_add_of_nonneg_right (mul_nonneg h.pos.le hd)

lemma upper_high (hd : depth t < 1) (hs : s + 1 ≤ r) :
    L.upper s t < L.high r (angle t) := by
  unfold upper high
  rarith [h.pos * hd, h.pos * hs]

lemma low_mono (hs : s ≤ r) (hl : L.low s t) : L.low r t :=
  le_trans hl (h.high_mono hs)

lemma low_high (hl : L.low s t) (ht : -1 ≤ L.lateTime t) (hs : s + 1 ≤ r) :
    t 0 < L.high r (angle t) := by
  unfold low high at hl
  unfold high
  rarith [hl, ht * h.tilt, h.tilt_lt, h.pos * hs]

lemma high_low (hd : 0 ≤ depth t)
    (hu : t 0 ≤ L.high s (angle t)) (hs : s ≤ 100) (hr : s + 1 ≤ r) :
    L.low r t := by
  have ht : L.lateTime t < L.D := by
    unfold lateTime
    rarith [hd, hu, h.high_end (rad_angle (radius_of_nonneg hd)) hs]
  unfold high at hu
  unfold low high
  rarith [hu, ht * h.tilt, h.slack, hr * h.pos]

lemma cd_high (hθ : rad θ = 1) : ContDiffAt ℝ 12 (L.high s) θ :=
  (h.window.cd _ hθ).add contDiffAt_const

lemma cd_upper (ht : 0 < radius t) : ContDiffAt ℝ 12 (L.upper s) t :=
  ((h.cd_high (rad_angle ht)).comp _ (cd_angle ht)).add
    (contDiffAt_const.mul (cd_depth ht))

lemma cd_cap (ht : 0 < radius t) : ContDiffAt ℝ 12 (L.cap s) t :=
  cd_zero.contDiffAt.sub (h.cd_upper ht)

lemma cd_tiltTop (ht : 0 < radius t) : ContDiffAt ℝ 12 (L.tiltTop s) t :=
  (cd_zero.contDiffAt.add (contDiffAt_const.mul
    ((cd_zero.contDiffAt.sub contDiffAt_const).sub (cd_depth ht)))).sub
      ((h.cd_high (rad_angle ht)).comp _ (cd_angle ht))

end Ok
end Plan

/-! ## Compact rectangles -/

/-- Rectangle specified by bounds on U and depth. -/
def rect (a b c d : ℝ) : Set (V 4) :=
  {t | t 0 ∈ Icc a b ∧ depth t ∈ Icc c d}

lemma compact_rect {a b c d : ℝ} : IsCompact (rect a b c d) := by
  refine ((isCompact_Icc (a := a) (b := b)).prod (isCompact_rad_le (n := 3) (1 + d)) |>.image
    (txCLE 3).continuous).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage (continuous_apply _)).inter
      (isClosed_Icc.preimage continuous_depth)
  · intro t ht
    refine ⟨(t 0, sp t), ⟨ht.1, ?_⟩, tx_sp t⟩
    change radius t ≤ 1 + d
    rw [← one_add_depth]
    exact add_le_add_right ht.2.2 _

/-! ## Domain bounds -/

namespace Plan

/-- An ambient fixed compact set for tags in any of our finite-height solves. -/
def block (L : Plan) : Set (V 4) :=
  rect (L.b₀ - 1) (L.a + L.D) 0 L.D

lemma compact_block (L : Plan) : IsCompact L.block := compact_rect

variable {L : Plan} {t : V 4} {s : ℝ}

/-- Consequences of domain bounds, incident stage. -/
structure FirstBounds (L : Plan) (t : V 4) : Prop where
  mem : t ∈ L.block
  shallow : depth t < 0.45
  high : t 0 < L.high 85 (angle t)

/-- Reflecting stage. -/
structure LastBounds (L : Plan) (t : V 4) : Prop where
  mem : t ∈ L.block
  high : t 0 < L.high 33 (angle t)

namespace Ok
variable (h : L.Ok k)
include h

lemma first_bounds (hd : 0 ≤ depth t) (hd' : depth t < 1)
    (hb : L.b (depth t) ≤ t 0 + 1)
    (ht : t 0 ≤ L.upper s t) (hs : s ≤ 84) : L.FirstBounds t := by
  have hθ := rad_angle (radius_of_nonneg hd)
  have hu : t 0 < L.high 85 (angle t) := ht.trans_lt (h.upper_high hd' (by rarith [hs]))
  refine ⟨⟨⟨?_, ?_⟩, hd, hd'.le.trans (by rarith [h.length])⟩, ?_, hu⟩
  · rarith [hb, h.bottom_le hd]
  · rarith [hu, h.high_end hθ (s := 85) (by rarith)]
  · apply h.mono_b.lt_iff_lt.mp
    rarith [hu, h.high_gap (θ := angle t) (s := 85) (by rarith),
      h.late _ hθ, hb]

lemma ledge_bounds (ht : t ∈ L.ledge) : L.FirstBounds t :=
  h.first_bounds ht.1.1 (ht.1.2.trans_lt (by darith))
    (by rarith [(abs_le.mp ht.2.1).1]) ht.2.2 (by rarith)

lemma rise_bounds [Request] [Design] [Moment] (ht : t ∈ L.rise) : L.FirstBounds t :=
  h.first_bounds ht.1.1 (ht.1.2.trans_lt (by darith))
    (by rarith [ht.2.1]) ht.2.2.1 (by rarith)

lemma last_bounds (hd : 0 ≤ depth t) (ht : -1 ≤ L.lateTime t)
    (hl : L.low s t) (hs : s ≤ 32) : L.LastBounds t := by
  have hθ := rad_angle (radius_of_nonneg hd)
  have hu : t 0 < L.high 33 (angle t) := h.low_high hl ht (by rarith [hs])
  have hend := hu.trans (h.high_end hθ (by rarith))
  unfold lateTime at ht
  refine ⟨⟨⟨?_, by rarith [hend]⟩, hd, by rarith [hend, ht]⟩, hu⟩
  unfold a at ht
  rarith [hd, ht]

lemma chamber_bounds (ht : t ∈ L.chamber) : L.LastBounds t :=
  h.last_bounds ht.1 (by rarith [ht.2.1]) ht.2.2 (by rarith)

lemma sill_bounds (ht : t ∈ L.sill) : L.LastBounds t :=
  h.last_bounds ht.1 (by rarith [(abs_le.mp ht.2.1).1]) ht.2.2 le_rfl

lemma closed_upper {s : ℝ} {u : Set (V 4)} (hc : IsClosed u)
    (hp : ∀ t ∈ u, 0 < radius t) :
    IsClosed {t | t ∈ u ∧ t 0 ≤ L.upper s t} :=
  hc.isClosed_le (continuous_apply _).continuousOn
    (fun t ht => (h.cd_upper (hp t ht)).continuousAt.continuousWithinAt)

lemma closed_low {s : ℝ} {u : Set (V 4)} (hc : IsClosed u)
    (hp : ∀ t ∈ u, 0 < radius t) :
    IsClosed {t | t ∈ u ∧ L.low s t} := by
  simp only [low_iff]
  exact hc.isClosed_le
    (fun t ht => (h.cd_tiltTop (hp t ht)).continuousAt.continuousWithinAt)
    continuousOn_const

lemma compact_ledge : IsCompact L.ledge := by
  refine L.compact_block.of_isClosed_subset ?_ (fun _ ht => (h.ledge_bounds ht).mem)
  unfold ledge
  simp only [← and_assoc]
  exact h.closed_upper ((isClosed_Icc.preimage continuous_depth).inter
    (isClosed_le ((continuous_apply _).sub (L.continuous_b.comp continuous_depth)).abs
      continuous_const)) (fun _ ht => radius_of_nonneg ht.1.1)

lemma compact_chamber : IsCompact L.chamber := by
  refine L.compact_block.of_isClosed_subset ?_ (fun _ ht => (h.chamber_bounds ht).mem)
  unfold chamber
  simp only [← and_assoc]
  exact h.closed_low ((isClosed_le continuous_const continuous_depth).inter
    (isClosed_le continuous_const L.continuous_lateTime)) (fun _ ht => radius_of_nonneg ht.1)

lemma compact_sill : IsCompact L.sill := by
  refine L.compact_block.of_isClosed_subset ?_ (fun _ ht => (h.sill_bounds ht).mem)
  unfold sill
  simp only [← and_assoc]
  exact h.closed_low ((isClosed_le continuous_const continuous_depth).inter
    (isClosed_le L.continuous_lateTime.abs continuous_const)) (fun _ ht => radius_of_nonneg ht.1)

lemma compact_rise [Request] [Design] [Moment] : IsCompact L.rise := by
  refine L.compact_block.of_isClosed_subset ?_ (fun _ ht => (h.rise_bounds ht).mem)
  unfold rise
  simp only [← and_assoc]
  exact (h.closed_upper ((isClosed_Icc.preimage continuous_depth).inter
    (isClosed_le (L.continuous_b.comp continuous_depth) (continuous_apply _)))
    (fun _ ht => radius_of_nonneg ht.1.1)).inter
      (isClosed_le (continuous_const.mul
        (((continuous_apply _).sub continuous_const).sub continuous_const)) continuous_depth)

lemma ledge_tag {z : Hy (V 4)} (hz : Ev (z ∈ L.ledge)) :
    ∃ t, IncidentTag z t := by
  obtain ⟨t, -, ht⟩ := h.compact_ledge.exists_near hz
  exact ⟨t, ⟨ht, hz.mono (fun hz => hz.1.1)⟩,
    hz.mono (fun hz => hz.1.2.trans (by darith))⟩

lemma chamber_tag {z : Hy (V 4)} (hz : Ev (z ∈ L.chamber)) :
    ∃ t, ExteriorTag z t := by
  obtain ⟨t, -, ht⟩ := h.compact_chamber.exists_near hz
  exact ⟨t, ht, hz.mono (fun hz => hz.1)⟩

lemma sill_tag {z : Hy (V 4)} (hz : Ev (z ∈ L.sill)) :
    ∃ t, ExteriorTag z t := by
  obtain ⟨t, -, ht⟩ := h.compact_sill.exists_near hz
  exact ⟨t, ht, hz.mono (fun hz => hz.1)⟩

lemma rise_tag [Request] [Design] [Scene] {z : Hy (V 4)} (hz : Ev (z ∈ L.rise)) :
    ∃ t, IncidentTag z t := by
  obtain ⟨t, -, ht⟩ := L.compact_block.exists_near (x := z)
    (hz.mono (fun hz => (h.rise_bounds hz).mem))
  exact ⟨t, ⟨ht, hz.mono (fun hz => hz.1.1)⟩,
    hz.mono (fun hz => hz.1.2.trans (by darith))⟩

end Ok
end Plan

/-! ## Limiting spacelikeness -/

/-- Strict increase in the two radial null directions for a limiting
PEC differential (the angular part has shrunk away).
Equivalently its value is dot product with (u, d • angle t), where
-u < d < u. In particular it is timelike.
-/
def Rig.Steep (A : Rig) (f : V 4 → ℝ) (t : V 4) : Prop :=
  ∃ u d : ℝ, 0 < u + d ∧ 0 < u - d ∧
    ∀ v, fderiv ℝ f t (A.push 0 t v) = u * v 0 + d * (angle t ⬝ᵥ sp v)

lemma Rig.Steep.axial {A : Rig} {f : V 4 → ℝ} {t : V 4}
    (h : A.Steep f t) (ht : 0 < radius t) :
    0 < fderiv ℝ f t (A.push 0 t (tx 1 (angle t))) ∧
    0 < fderiv ℝ f t (A.push 0 t (tx 1 (-angle t))) := by
  obtain ⟨u, d, h₁, h₂, e⟩ := h
  simpa only [e, tx_zero, sp_tx, dotProduct_neg, rad_eq_one.mp (rad_angle ht),
    mul_one, mul_neg, ← sub_eq_add_neg] using And.intro h₁ h₂

namespace Rig
variable (A : Rig) {t : V 4}

lemma push_time (t v : V 4) :
    A.push 0 t v 0 = A.dU (angle t) ⬝ᵥ v := rfl

lemma push_depth (ht : 0 < radius t) (v : V 4) :
    angle t ⬝ᵥ sp (A.push 0 t v) = A.dD (angle t) ⬝ᵥ v := by
  rw [push_zero, sp_tx, dotProduct_smul, rad_eq_one.mp (rad_angle ht), smul_eq_mul, mul_one]

lemma push_screen (ht : 0 < radius t) (v : V 4) :
    screen (angle t) (A.push 0 t v) = 0 := by
  rw [screen, push_depth A ht, push_zero, sp_tx, sub_self]

lemma push_angle (ht : 0 < radius t) (v : V 4) :
    fderiv ℝ angle t (A.push 0 t v) = 0 := by
  rw [fderiv_angle ht, push_screen A ht, smul_zero]

lemma steep_T (hC : A.C ≠ 0) (ht : 0 < radius t) : A.Steep A.T t := by
  refine ⟨1, 0, by rarith, by rarith, fun v => ?_⟩
  rw [A.fderiv_T ht, push_time, push_depth A ht, dU_dot, dD_dot]
  rarith [mul_inv_cancel₀ hC * (v 0)]

end Rig

namespace Plan.Ok
variable {L : Plan} (h : L.Ok k) {t : V 4}
include h

lemma diff_high (s : ℝ) (ht : 0 < radius t) :
    DifferentiableAt ℝ (L.high s ∘ angle) t :=
  ((h.cd_high (rad_angle ht)).comp _ (cd_angle ht)).differentiableAt (by decide)

lemma push_high (A : Rig) (s : ℝ) (ht : 0 < radius t) (v : V 4) :
    fderiv ℝ (L.high s ∘ angle) t (A.push 0 t v) = 0 := by
  rw [fderiv_comp _ ((h.cd_high (rad_angle ht)).differentiableAt (by decide))
    ((cd_angle ht).differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, A.push_angle ht, map_zero]

lemma push_upper (A : Rig) (s : ℝ) (ht : 0 < radius t) (v : V 4) :
    fderiv ℝ (L.upper s) t (A.push 0 t v) =
      L.δ * (A.dD (angle t) ⬝ᵥ v) := by
  change fderiv ℝ (fun y => (L.high s ∘ angle) y + L.δ * depth y) t _ = _
  have hd := (cd_depth ht).differentiableAt one_ne_zero
  rw [fderiv_fun_add (h.diff_high s ht) (hd.const_mul _), fderiv_const_mul hd,
    add_apply, smul_apply, fderiv_depth ht, A.push_depth ht, h.push_high A s ht,
    zero_add, smul_eq_mul]

lemma steep_cap (s : ℝ) (ht : 0 < radius t) : L.first.Steep (L.cap s) t := by
  have ht' : 0 < L.first.t := inv_pos.mpr (mul_pos zero_lt_two h.C_pos)
  have hc : L.first.C⁻¹ = 2 * L.first.t :=
    (mul_inv_cancel_left₀ (by rarith : (2:ℝ) ≠ 0) L.C⁻¹).symm.trans
      (by rw [← mul_inv]; rfl)
  have hc' : 0 < L.first.C := h.C_pos
  refine ⟨L.first.C + L.δ * L.first.t, -L.first.C + L.δ * L.first.t,
    by rarith [h.pos * ht'], by rarith [hc'], fun v => ?_⟩
  have hu := (cd_zero.contDiffAt (x := t)).differentiableAt one_ne_zero
  unfold cap
  rw [fderiv_fun_sub hu ((h.cd_upper ht).differentiableAt (by decide)), sub_apply,
    fderiv_zero_slot, Rig.push_time, h.push_upper L.first s ht, Rig.dU_dot,
    Rig.dD_dot, hc]
  rarith

lemma steep_tiltTop (s : ℝ) (ht : 0 < radius t) :
    L.last.Steep (L.tiltTop s) t := by
  refine ⟨1 + L.η, -1, by rarith [h.tilt], by rarith [h.tilt], fun v => ?_⟩
  have hu := (cd_zero.contDiffAt (x := t)).differentiableAt one_ne_zero
  have hd := (L.last.cd_T ht).differentiableAt one_ne_zero
  change fderiv ℝ (fun y => y 0 + L.η * L.lateTime y - (L.high s ∘ angle) y) t _ = _
  rw [← show L.last.T = L.lateTime from funext (L.last_T),
    fderiv_fun_sub (hu.fun_add (hd.const_mul _)) (h.diff_high s ht),
    fderiv_fun_add hu (hd.const_mul _), fderiv_const_mul hd,
    sub_apply, h.push_high L.last s ht, sub_zero, add_apply, smul_apply,
    fderiv_zero_slot, L.last.fderiv_T ht, Rig.push_time, L.last.push_depth ht,
    Rig.dU_dot, Rig.dD_dot, show L.last.t = 1 from rfl,
    show L.last.C = 1 from rfl, inv_one, smul_eq_mul]
  rarith

end Plan.Ok

/-! ## Limited tags -/

namespace ExteriorTag
variable {t : Hy (V 4)} {z : V 4} (ht : ExteriorTag t z)
include ht

lemma pos : Ev (0 < radius t) :=
  ht.nonneg.mono (fun hd => radius_of_nonneg hd)

lemma near_depth : Near (𝓝 (depth z)) (depth t) :=
  ht.near.map continuous_depth.continuousAt

lemma depth₀ : 0 ≤ depth z :=
  ge_of_tendsto ht.near_depth.tendsto ht.nonneg

lemma pos₀ : 0 < radius z := radius_of_nonneg ht.depth₀

lemma near_angle : Near (𝓝 (angle z)) (angle t) :=
  ht.near.map (cd_angle (k := 0) ht.pos₀).continuousAt

lemma near_time : Near (𝓝 (z 0)) (t 0) :=
  ht.near.map (continuous_apply _).continuousAt

lemma unit : Ev (rad (angle t) = 1) :=
  ht.pos.mono (fun h => rad_angle h)

lemma unit₀ : rad (angle z) = 1 := rad_angle ht.pos₀

lemma near_high {L : Plan} (h : L.Ok k) (s : ℝ) :
    Near (𝓝 (L.high s (angle z))) (L.high s (angle t)) :=
  ht.near_angle.map (h.cd_high ht.unit₀).continuousAt

lemma high₀ {L : Plan} (h : L.Ok k) {s : ℝ} (hu : Ev (t 0 ≤ L.high s (angle t))) :
    z 0 ≤ L.high s (angle z) :=
  le_of_tendsto_of_tendsto ht.near_time.tendsto (ht.near_high h s).tendsto hu

end ExteriorTag

lemma exteriorTag {t : Hy (V 4)} (hu : t 0 ≲ 1) (hd : depth t ≲ 1)
    (hp : Ev (0 ≤ depth t)) :
    ∃ z, ExteriorTag t z := by
  obtain ⟨A, hA⟩ := bound_one_iff.mp hu
  obtain ⟨B, hB⟩ := bound_one_iff.mp hd
  have hr : Ev (t ∈ rect (-A) A (-B) B) := by
    filter_upwards [hA, hB] with i hA hB using ⟨abs_le.mp hA, abs_le.mp hB⟩
  obtain ⟨z, -, hz⟩ := compact_rect.exists_near hr
  exact ⟨z, hz, hp⟩

lemma incidentTag {t : Hy (V 4)} (hu : t 0 ≲ 1)
    (hd : Ev (depth t ∈ Icc 0 0.506)) :
    ∃ z, IncidentTag t z := by
  have hb : depth t ≲ 1 := bound_one_iff.mpr ⟨0.506, hd.mono (fun h => by
    rw [abs_of_nonneg h.1]; exact h.2)⟩
  obtain ⟨z, hz⟩ := exteriorTag hu hb (hd.mono (fun h => h.1))
  exact ⟨z, hz, hd.mono (fun h => h.2)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
