module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalKernelAndAmbientConstants

/-!
# Rates, scales and expansion

A backwards-counting master schedule: parameter bands, expansion factors
and hole scales along the bands, area debt accounting. Select a suffix
(`Run`) for a target total expansion.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Geo

open Analysis.AsymptoticField Meridian Pricing Long Set
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

/-!
## Parameter bands

Work on a thickening of the integer nodes, as this lets us pass joint
regularity through descent. Time goes **backwards**, terminal node zero.
-/

namespace Rack

def nodes := Iio (1 / 2) ∪ Ioo (1 / 2) clogN
def steps := Ioo (1 / 2) clogN ∩ (fun t => t - 1) ⁻¹' nodes

/-- Node parameter. Below 1/2 is terminal. -/
abbrev Node (t) := t ∈ nodes

/-- Step parameter (step from t to t-1). -/
abbrev Leg (t) := t ∈ steps

instance : Band nodes := ⟨(OpenRep.Iio _).union (.Ioo _ _)⟩

instance : Band steps :=
  ⟨(OpenRep.Ioo _ _).inter_preimage (by fun_prop) Band.good⟩

variable {t : 𝓡}

lemma zero_node : Node 0 := Or.inl one_half_pos

lemma Leg.live (h : Leg t) : ¬ t < 1 / 2 := h.1.1.asymm
lemma Leg.node (h : Leg t) : Node t := Or.inr h.1
lemma Leg.prev (h : Leg t) : Node (t - 1) := h.2

lemma branch {f g : 𝓡 → 𝓡} (hf : Tempo nodes f) (hg : Tempo nodes g) :
    Tempo nodes (fun t => if t < 1 / 2 then f t else g t) :=
  ((hf.mono subset_union_left).congr (fun _ h => ite_eq_left h)).union
    ((hg.mono subset_union_right).congr (fun _ h => ite_eq_right h.1.asymm))
    (.Iio _) (.Ioo _ _)

lemma prev_tempo : Tempo steps (fun t => t - 1) :=
  RegularOn.id.sub (.const _)

lemma leg_node : steps ⊆ nodes := fun _ => Leg.node

lemma leg_prev : MapsTo (fun t => t - 1) steps nodes := fun _ => Leg.prev

/-!
## Uniform scales
-/

/-- Expansion per step. -/
abbrev B := L ^ 10
/-- Bump radii: outer (at origin) and inner (three others). -/
abbrev outer := (L ^ 4)⁻¹
abbrev inner := (L ^ 30)⁻¹

lemma B_power : CatSize B := L_cat.pow _
lemma B_pos : 0 < B := B_power.pos
lemma B_one : 1 ≤ B := one_le_pow₀ L_one
lemma B_upper : B ≤ clogN ^ 10 := pow_le_pow_left₀ L_pos.le L_le _
lemma outer_pos : 0 < outer := inv_pos.mpr (pow_pos L_pos _)
lemma inner_pos : 0 < inner := inv_pos.mpr (pow_pos L_pos _)

/-- Use the bounds on the common scale L. -/
scoped macro &"scales" " [" h:term,* "]" : tactic =>
  `(tactic| ctrop [L_pos, L_le, L_big, $h,*])

lemma outer_radius : Radius outer :=
  ⟨(L_cat.pow _).inv, by scales []⟩
lemma inner_radius : Radius inner :=
  ⟨(L_cat.pow _).inv, by scales []⟩

lemma inner_le : inner ≤ outer := by scales []

end Rack

/-!
## Paying the DA area debt

At each step remove a small amount of area from the common density and
concentrate it on each hole, in the expansion map. To realize the step in area
coordinates, the two placements must account for this difference: assign each
node a cumulative debt, counting steps still to perform. Inner holes receive
the corresponding surplus in the placement; outer debt directly reduces
the overall area, as the outer hole reaches the boundary.
-/

namespace Rack
open Settings

variable [Settings]

/-- Cumulative debt coefficient (in units of B). -/
def stack (t : 𝓡) := if t < 1 / 2 then 0 else L ^ 4 / K ^ 5 + t * K ^ 12
def alpha (t) := stack t * B

/-- Per-step boost. -/
def A (t) := stack t - stack (t - 1)

/-- Squared placement radius. -/
def R (t) := 1 - alpha t * mass outer
/-- Placement Jacobian (up to fixed constant), on safe region. -/
def lam (t) := R t - 3 * (alpha t * mass inner)

lemma stack_tempo : Tempo nodes stack :=
  branch (.const _) ((RegularOn.const _).add (RegularOn.id.mul (.const _)))
lemma A_tempo : Tempo steps A :=
  (stack_tempo.mono leg_node).sub (stack_tempo.comp prev_tempo leg_prev)
lemma alpha_tempo : Tempo nodes alpha := stack_tempo.mul (.const _)

variable {t : 𝓡}

lemma Node.stack_bound (h : Node t) : stack t ∈ Icc 0 (L ^ 4 / K ^ 4) := by
  have hl := L_pos
  have hk := K_pos
  rcases h with h | ⟨ht, hu⟩
  · rw [stack, ite_eq_left (mem_Iio.mp h)]; exact left_mem_Icc.mpr (by positivity)
  rw [stack, ite_eq_right ht.asymm]
  have := one_half_pos.trans ht
  refine ⟨by positivity, ?_⟩
  rw [← add_halves (L ^ 4 / K ^ 4)]
  exact add_le_add (by kst [hl]) (by ctrop [this, hu, hl, L_big, large, K_finite])

lemma Leg.A_last (h : Leg t) (hl : t - 1 < 1 / 2) : L ^ 4 / K ^ 5 ≤ A t := by
  rw [A, stack, stack, ite_eq_right h.live, ite_eq_left hl, sub_zero]
  exact le_add_of_nonneg_right (by kst [one_half_pos.trans h.1.1])

lemma Leg.A_lower (h : Leg t) : K ^ 12 ≤ A t := by
  by_cases hl : t - 1 < 1 / 2
  · ctrop [h.A_last hl, large, K_finite, L_big, L_pos]
  rw [A, stack, stack, ite_eq_right h.live, ite_eq_right hl]
  exact le_of_eq (by ring)

lemma Leg.A_pos (h : Leg t) : 0 < A t := (pow_pos K_pos _).trans_le h.A_lower
lemma Leg.A_upper (h : Leg t) : A t ≤ L ^ 4 / K ^ 4 :=
  (sub_le_self _ h.prev.stack_bound.1).trans h.node.stack_bound.2

lemma alpha_step (t) : alpha t = alpha (t - 1) + A t * B := by unfold alpha A; ring
lemma Node.alpha_nonneg (h : Node t) : 0 ≤ alpha t := mul_nonneg h.stack_bound.1 B_pos.le
lemma Node.alpha_size (h : Node t) : alpha t ≼ₐ L ^ 14 := by
  unfold alpha B; ctrop [large, h.stack_bound.1, h.stack_bound.2]

lemma Node.R_lower (h : Node t) : 3 / 4 ≤ R t := by
  have : alpha t * mass outer ≤ 1 / 4 := by
    rw [alpha, B, mass, width, outer]
    kst [L_pos, two4, h.stack_bound.1, h.stack_bound.2]
  rw [R]; linear_combination this

lemma Node.R_upper (h : Node t) : R t ≤ 1 :=
  sub_le_self _ (mul_nonneg h.alpha_nonneg outer_radius.mass_pos.le)

lemma Node.lam_lower (h : Node t) : 1 / 2 ≤ lam t := by
  have : alpha t * mass inner ≤ 1 / 12 := by
    rw [mass, width]; scales [h.alpha_size]
  rw [lam]
  linear_combination h.R_lower + 3 * this

lemma Node.lam_R (h : Node t) : lam t ≤ R t :=
  sub_le_self _ (mul_nonneg (by norm_num) (mul_nonneg h.alpha_nonneg inner_radius.mass_pos.le))

lemma Node.lam_upper (h : Node t) : lam t ≤ 1 := h.lam_R.trans h.R_upper

lemma R_tempo : Tempo nodes R :=
  (RegularOn.const _).sub (alpha_tempo.mul (.const _))

lemma lam_tempo : Tempo nodes lam :=
  R_tempo.sub ((RegularOn.const _).mul (alpha_tempo.mul (.const _)))

lemma Node.R_pos (h : Node t) : 0 < R t := by ctrop [h.R_lower]
lemma Node.lam_pos (h : Node t) : 0 < lam t := by ctrop [h.lam_lower]

@[simp] lemma alpha_zero : alpha 0 = 0 := by rw [alpha, stack, ite_eq_left one_half_pos, zero_mul]
@[simp] lemma R_zero : R 0 = 1 := by simp [R]

lemma lam_step (t) :
    lam t = lam (t - 1) - A t * B * (mass outer + 3 * mass inner) := by
  unfold lam R
  rw [alpha_step t]
  ring

lemma Leg.lam_le (h : Leg t) : lam t ≤ lam (t - 1) := by
  rw [lam_step]
  have := h.A_pos
  have := B_pos
  have := inner_radius.mass_pos
  have := outer_radius.mass_pos
  exact sub_le_self _ (by positivity)

/-- Step contraction in area (safe region of the torus). -/
def c (t) := lam t / lam (t - 1)

lemma Leg.c_lower (h : Leg t) : 1 / 2 ≤ c t := by
  rw [c, le_div_iff₀ h.prev.lam_pos]
  linear_combination h.node.lam_lower + h.prev.lam_upper / 2

lemma Leg.c_upper (h : Leg t) : c t ≤ 1 :=
  (div_le_one h.prev.lam_pos).mpr h.lam_le

end Rack

/-!
## Selecting a suffix

The master schedule is longer than ever needed. Given a target total expansion
norm D>1, select the suffix starting at n. This will allow us to choose
uniform polynomial exponents over the master *before* D is given.
-/

namespace Rack
open Settings

/-- Duration in cat time. -/
def dt := B_power.choose
lemma dt_spec : dt ≼ₐ clogN ∧ dt ∈ cInt ∧ advance dt = B := B_power.choose_spec
lemma clog_B : clog B = clog base * dt := by
  rw [← dt_spec.2.2]; exact clog_advance dt_spec.1

lemma dt_pos : 0 < dt :=
  pos_of_mul_pos_right (clog_B ▸ clog_pos (by scales [])) log_base_pos.le

lemma dt_high : clog clogN ≼ₐ dt := by
  have : clog clogN ≤ clog B := clog_le_clog clogN_pos (by scales [])
  ctrop [this, clog_B, clog_pos one_lt_clogN, log_base_lim]

lemma dt_low : dt ≼ₐ clog clogN := by
  have := clog_le_clog B_pos B_upper
  rw [clog_pow clogN_pos.ne', clog_B] at this
  ctrop [this, log_base_lb, dt_pos]

lemma loglog_low : clog clogN ≺ₐ clogN := by
  simpa [abs_of_pos clogN_pos] using clog_clogN_archLT (show (0 : ℝ) < 1 by norm_num)

def time (j) := j * dt
lemma time_zero : time 0 = 0 := zero_mul _
lemma time_step (j) : time (j + 1) - time j = dt := by rw [time, time]; ring
lemma time_int {j} (h : j ∈ cInt) : time j ∈ cInt := mul_mem h dt_spec.2.1
lemma time_ni {s} : NearlyInternalOn time s := NearlyInternalOn.id.mul (by fun_prop)

/-- Expansion of j steps. -/
def q (j) := advance (time j)
lemma q_zero : q 0 = 1 := by rw [q, time_zero, advance_zero]

/-- A suitable step count n (take the last n steps of the master schedule). -/
structure Run (n : 𝓡) : Prop where
  pos : 0 < n
  int : n ∈ cInt
  low : n * clog clogN ≼ₐ clogN
  high : clogN ≼ₐ n * clog clogN

lemma norm_advance_eq {s t} (hs : s ≼ₐ clogN) (ht : t ≼ₐ clogN)
    (h : t - s ≺ₐ clogN) : ‖advance s‖ = ‖advance t‖ := by
  rw [norm_eq_iff_clog (advance_pos hs) (advance_pos ht), clog_advance ht, clog_advance hs,
    ← mul_sub]
  ctrop [h, log_base_lim]

lemma exists_run (D : ℝ) (hD : 1 < D) :
    ∃ n, Run n ∧ ‖q n‖ = D := by
  obtain ⟨t, ht, -, he⟩ := exists_norm_advance (zero_lt_one.trans hD)
  have hpos : 0 < t := by
    by_contra! h
    have := advance_mono (by ctrop) h
    rw [advance_zero] at this
    ctrop (mode := fine) [advance_pos ht, this, he, hD]
  have hhigh : clogN ≼ₐ t := by
    by_contra h
    have := norm_advance_eq (s := 0) (by ctrop) ht (by ctrop [h])
    rw [he, advance_zero, norm_one] at this
    exact hD.ne this
  let n := cfloor (t / dt)
  have hl : n * dt ≤ t := (le_div_iff₀ dt_pos).mp (cfloor_le _)
  have hu : t < (n + 1) * dt := (div_lt_iff₀ dt_pos).mp (lt_cfloor_add_one _)
  have he' : t - n * dt ≺ₐ clogN := by
    have hb : t - n * dt < dt := by linear_combination hu
    ctrop [hb, sub_nonneg.mpr hl, dt_low, loglog_low]
  have hn : 0 < n := by
    have hb : t - n * dt < t := by ctrop [he', hhigh, hpos]
    exact pos_of_mul_pos_left (by linear_combination hb) dt_pos.le
  refine ⟨n, ⟨hn, cfloor_mem _, ?_, ?_⟩, ?_⟩
  · ctrop [ht, he', dt_high]
  · ctrop [hhigh, he', dt_low]
  · exact (norm_advance_eq (by ctrop [ht, he']) ht he').trans he

variable {n j : 𝓡}

lemma Run.range (h : Run n) : n ∈ Ioo (1 / 2) clogN := by
  constructor
  · ctrop [h.pos, h.high, loglog_low]
  · ctrop [h.low, one_archLT_clog_clogN]

lemma Run.start (h : Run n) : Node n := Or.inr h.range

lemma int_node {x} (hi : x ∈ cInt) (hu : x < clogN) : Node x := by
  rcases le_or_gt x 0 with hx|hx
  · exact Or.inl (hx.trans_lt one_half_pos)
  have := (cInt_succ_le_iff (zero_mem _) hi).mpr hx
  rw [zero_add] at this
  exact Or.inr ⟨one_half_lt_one.trans_le this, hu⟩

lemma Run.node (h : Run n) (hj : j ∈ irange 0 n) : Node (n - j) :=
  int_node (sub_mem h.int hj.1) ((sub_le_self _ hj.2.1).trans_lt h.range.2)

lemma Run.leg (h : Run n) (hj : j ∈ irange 0 (n - 1)) : Leg (n - j) := by
  have hu := (sub_le_self _ hj.2.1).trans_lt h.range.2
  exact ⟨⟨one_half_lt_one.trans_le (le_sub_comm.mp hj.2.2), hu⟩,
    int_node (sub_mem (sub_mem h.int hj.1) (one_mem _))
      ((sub_le_self _ zero_le_one).trans_lt hu)⟩

lemma Run.time_size (h : Run n) (hj : j ∈ irange 0 n) : time j ≼ₐ clogN := by
  rw [time]
  ctrop [hj.2.1, hj.2.2, dt_low, h.low]

namespace Run

lemma q_lb (h : Run n) (hj : j ∈ irange 0 n) : 1 ≤ q j := by
  simpa [q] using advance_mono (h.time_size hj) (mul_nonneg hj.2.1 dt_pos.le)

lemma q_step (h : Run n) (hj : j ∈ irange 0 (n - 1)) :
    q (j + 1) / q j = B := by
  have h₁ : j ∈ irange 0 n := ⟨hj.1, hj.2.1, hj.2.2.trans (sub_le_self _ zero_le_one)⟩
  have h₂ : j + 1 ∈ irange 0 n :=
    ⟨add_mem hj.1 (one_mem _), add_nonneg hj.2.1 zero_le_one, le_sub_iff_add_le.mp hj.2.2⟩
  rw [q, q, ← advance_sub (h.time_size h₂) (h.time_size h₁), time_step, dt_spec.2.2]

lemma q_ni (h : Run n) : NearlyInternalOn q (irange 0 n) :=
  ni_advance time_ni (fun _ => h.time_size)

end Run

end Rack

end HarmonicTransfer.FoldingLayer.Geo

end

end OAI.MathematicalPhysics.NavierStokes
