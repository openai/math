module

public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import OAI.NumberTheory.HeckeWeil.AR.Area

/-!
# Price metric and escape at infinity

A WBT needn't be tight: e.g. an ultralimit can remember L² sizes
even if rank is identically zero in the limit. Extract the
call price from derivative of squared distance to a moving ideal;
compute the defect at infinity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [WBT X] {x y z : X}

/-- L² analogue of gap, oriented here like call (`gap y x`). -/
def excess (x y : X) := dist (y ⊓ x) y

lemma excess_nonneg (x y : X) : 0 ≤ excess x y := dist_nonneg

lemma excess_sup (x y : X) : excess x y = dist x (x ⊔ y) := by
  rw [excess, inf_comm, dist_inf_eq_sup']

lemma excess_shift_right (x y : X) (s : ℝ) :
    excess x (shift y s) = excess (shift x (-s)) y := by
  rw [excess, ← dist_shift _ _ (-s), shift_inf, shift_shift, add_neg_cancel, shift_zero, excess]

lemma excesses (x y : X) : excess x y ^ 2 + excess y x ^ 2 = dist x y ^ 2 := by
  rw [add_comm, excess_sup x, excess]
  exact (dist_sq_rectangle x y).symm

lemma excess_le_of_le (y : X) (h : z ≤ x) :
    excess x y ≤ dist z y := by
  apply le_of_sq_le_sq _ dist_nonneg
  have g := (projects_inf y x).sq_le h
  rw [dist_comm y z, dist_comm y (y ⊓ x)] at g
  unfold excess
  linarith [sq_nonneg (dist (y ⊓ x) z)]

lemma excess_le (x y : X) : excess x y ≤ dist x y := excess_le_of_le y le_rfl

lemma excess_of_le (h : y ≤ x) : excess x y = 0 := by rw [excess, inf_eq_left.mpr h, dist_self]

lemma excess_triangle (x y z : X) : excess x z ≤ excess x y + excess y z :=
  calc
    _ ≤ dist (z ⊓ (y ⊓ x)) z := excess_le_of_le z (inf_le_right.trans inf_le_right)
    _ ≤ _ := (dist_triangle _ (z ⊓ y) z).trans (add_le_add (dist_inf_left_le ..) le_rfl)

/-- One-sided derivative estimate: test with a translate of the minimizer. -/
lemma excess_upper (x y : X) (s : ℝ) :
    excess (shift x s) y ^ 2 ≤ excess x y ^ 2 - 2 * s * gap y x + rate X * s ^ 2 := by
  calc
    _ ≤ dist (shift (y ⊓ x) s) y ^ 2 := pow_le_pow_left₀ (excess_nonneg ..)
      (excess_le_of_le _ (shift_mono s inf_le_right)) _
    _ = _ := by rw [dist_sq_shift, gap_eq, excess]; ring

/-- Other side by reversal (sum of the two oriented squares is squared distance,
varying by the axial formula). -/
lemma excess_lower (x y : X) (s : ℝ) :
    excess x y ^ 2 - 2 * s * gap y x ≤ excess (shift x s) y ^ 2 := by
  have e := excesses (shift x s) y
  rw [dist_sq_shift, excess_shift_right, ← excesses, ← gap_sub_rev] at e
  linarith [excess_upper y x (-s)]

lemma deriv_excess (x y : X) (s : ℝ) :
    HasDerivAt (fun t => -(excess (shift x t) y ^ 2) / 2) (call x y s) s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hm : Tendsto (fun h => rate X * |h|) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).abs.const_mul (rate X)
  filter_upwards [hm.eventually_lt_const (show 0 < 2 * c by positivity)] with h hh
  have e := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  rw [mul_assoc, ← sq, sq_abs] at e
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, shift_add, call]
  constructor
  · linarith [excess_upper (shift x s) y h]
  · exact le_trans (by linarith [excess_lower (shift x s) y h])
      (mul_nonneg hc.le (abs_nonneg h))

lemma call_decay (x y : X) (s : ℝ) :
    2 * s * call x y s ≤ excess x y ^ 2 := by
  have e := excess_lower (shift x s) y (-s)
  rw [shift_shift, add_neg_cancel, shift_zero] at e
  unfold call
  linarith [sq_nonneg (excess (shift x s) y)]

lemma tendsto_call_tail (x y : X) : Tendsto (call x y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := excess x y ^ 2 / 2) tendsto_id)
    (.of_forall (call_nonneg x y)) ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (le_div_iff₀ hs).mpr (by linarith [call_decay x y s])

/-- Escaping part of excess. -/
def runaway (x y : X) := ⨅ s, excess (shift x s) y

lemma tendsto_runaway (x y : X) :
    Tendsto (fun s => excess (shift x s) y) atTop (𝓝 (runaway x y)) := by
  apply tendsto_atTop_ciInf
  · intro s t h
    exact excess_le_of_le y (inf_le_right.trans (monotone_shift x h))
  · exact ⟨0, forall_mem_range.mpr fun _ => excess_nonneg ..⟩

lemma runaway_nonneg (x y : X) : 0 ≤ runaway x y :=
  le_ciInf fun _ => excess_nonneg ..

lemma runaway_le (x y : X) (s : ℝ) : runaway x y ≤ excess (shift x s) y :=
  ciInf_le (f := fun s => excess (shift x s) y)
    ⟨0, forall_mem_range.mpr fun _ => excess_nonneg ..⟩ s

lemma runaway_dist (x y : X) : runaway x y ≤ dist x y := by
  simpa using (runaway_le x y 0).trans (excess_le ..)

lemma runaway_triangle (x y z : X) : runaway x z ≤ runaway x y + runaway y z := by
  apply ge_of_tendsto' ((tendsto_runaway x y).add (tendsto_runaway y z))
  intro s
  refine (runaway_le x z (s + s)).trans ?_
  have e := excess_triangle (shift x (s + s)) (shift y s) z
  rwa [excess_shift_right, shift_shift, add_assoc, add_neg_cancel, add_zero] at e

lemma runaway_of_capped (hx : Capped x) (hy : Capped y) : runaway x y = 0 := by
  obtain ⟨_, _, h, k⟩ := hx.common hy
  exact le_antisymm ((runaway_le x y _).trans_eq (excess_of_le (k.le_shift h)))
    (runaway_nonneg ..)

lemma runaway_of_tight (hx : Tight x) (hy : Tight y) : runaway x y = 0 := by
  apply le_antisymm _ (runaway_nonneg ..)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp hx _ (half_pos he)
  obtain ⟨b, hb, hyb⟩ := Metric.mem_closure_iff.mp hy _ (half_pos he)
  rw [dist_comm] at hyb
  linarith [runaway_triangle x a y, runaway_triangle a b y,
    runaway_of_capped ha hb, runaway_dist x a, runaway_dist b y]

/-- Vanishing runaways give approximation between shifts of `x`; thus tightness of `y`. -/
lemma tight_of_runaway (hx : Tight x) (hy : runaway x y = 0) (hz : runaway y x = 0) :
    Tight y := by
  let f (t : ℝ) := (y ⊓ shift x t) ⊔ shift x (-t)
  refine isClosed_tight.mem_of_tendsto (f := f) (b := atTop) ?_ ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    have hm := (tendsto_runaway x y).add (tendsto_runaway y x)
    rw [hy, hz, add_zero] at hm
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) hm
    refine (dist_triangle _ (y ⊔ shift x (-t)) _).trans (add_le_add
      (dist_sup_right_le ..) ?_)
    rw [dist_comm, ← excess_sup, excess_shift_right, neg_neg]
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hx.shift _).of_between (hx.shift t) le_sup_right
      (sup_le inf_le_right (monotone_shift x (by linarith)))

lemma integrableCall (x y : X) (s : ℝ) : IntegrableOn (call x y) (Ioi s) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => deriv_excess x y t)
    (fun _ _ => call_nonneg ..) (((tendsto_runaway x y).pow 2).neg.div_const 2)

lemma cost_runaway (x y : X) :
    callCost x y = excess x y ^ 2 - runaway x y ^ 2 := by
  rw [callCost, integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => deriv_excess x y t)
    (fun _ _ => call_nonneg ..) (((tendsto_runaway x y).pow 2).neg.div_const 2), shift_zero]
  ring

lemma area_cost (x y : X) :
    area x y = callCost x y + callCost y x := by
  rw [area, integral_add (integrableCall ..) (integrableCall ..), mul_add, callCost, callCost]

/-- Exact accounting for the loss in the area formula. -/
lemma area_runaway (x y : X) :
    area x y = dist x y ^ 2 - (runaway x y ^ 2 + runaway y x ^ 2) := by
  rw [area_cost, cost_runaway, cost_runaway, ← excesses]
  ring

lemma area_bound (x y : X) : area x y ≤ dist x y ^ 2 := by
  rw [area_runaway]
  exact sub_le_self _ (by positivity)

lemma area_exact_iff (hx : Tight x) : area x y = dist x y ^ 2 ↔ Tight y := by
  rw [area_runaway, sub_eq_self, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff]
  exact ⟨fun h => tight_of_runaway hx h.1 h.2,
    fun h => ⟨runaway_of_tight hx h, runaway_of_tight h hx⟩⟩

lemma BT.areaMetric (X : Type*) [BT X] : AreaMetric X where
  integrable x y := integrableCall ..
  dist_sq x y := by
    rw [mul_add, ← callCost, ← callCost, ← area_cost]
    exact ((area_exact_iff (bt_tight x)).mpr (bt_tight y)).symm

end OAI.NumberTheory.HeckeWeil.AR
