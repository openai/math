module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Season.Change

/-!
# Positive boxes at small aspect

At fixed aspect the coordinates are a linear equivalence. No need to calculate
its Jacobian since we only compare sums of masses at the same aspect.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


namespace Season

open ArithmeticIntersections.Measurements MeasureTheory Set Filter Topology


namespace Zoom

variable {ι : Type}

def box (w : Band ι) : Set (ι → ℝ) :=
  univ.pi fun i => Ioo (-(w i).2) (w i).1

def set (q : Rect ι) : Set (ℝ × (ι → ℝ)) :=
  Ioo q.lo q.hi ×ˢ box q.box

def chart (e : Aspect) : (ℝ × (ι → ℝ)) ≃ₗ[ℝ] Mom ι where
  toFun z := WithLp.toLp 2 (fun
    | none => z.1
    | some i => z.1 - e * z.2 i)
  invFun ξ := (ξ none, fun i => (ξ none - ξ (some i)) / e)
  map_add' x y := by
    ext (_|_)
    · rfl
    · simp; ring
  map_smul' a z := by
    ext (_|_)
    · rfl
    · simp; ring
  left_inv z := by
    ext
    · rfl
    · simp [e.pos.ne']
  right_inv ξ := by
    ext (_|_)
    · rfl
    · simp [mul_div_cancel₀ _ e.pos.ne']

theorem side_eval (e : Aspect) (i : ι) (z : ℝ × (ι → ℝ)) :
    (side e (i,true)).val (chart e z) = z.2 i :=
  congrArg (fun w => w.2 i) ((chart e).symm_apply_apply z)

variable [Fintype ι]

theorem preimage (e : Aspect) (q : Rect ι) :
    chart e ⁻¹' (block e (walls q)).inside = set q := by
  ext z
  have hr : rad (chart e z) = z.1 := rfl
  have hm (i : ι) :
      (side e (i,false)).val (chart e z) = -(z.2 i) := by
    change (-side e (i,true)).val _ = _
    rw [Ray.val_op, side_eval]
  rw [mem_preimage, inside_block]
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa [walls, edges, normal, hr] using h (none,false)
    · simpa [walls, edges, normal, hr] using h (none,true)
    · intro i _
      constructor
      · have h' := h (some i,false)
        simp only [normal, hm, walls, edges, edge_minus] at h'
        linarith only [h']
      · simpa [normal, walls, edges, side_eval] using h (some i,true)
  · rintro ⟨⟨hl,hu⟩,hb⟩ ⟨_|i,_|_⟩
    · simpa [walls, edges, normal, hr]
    · simpa [walls, edges, normal, hr]
    · simpa [walls, edges, normal, hm] using neg_lt_neg (hb i trivial).1
    · simpa [walls, edges, normal, side_eval] using (hb i trivial).2

theorem measurableSet (q : Rect ι) : MeasurableSet (set q) :=
  measurableSet_Ioo.prod (.univ_pi fun _ => measurableSet_Ioo)

theorem finite (q : Rect ι) : (volume.prod volume) (set q) < ⊤ := by
  rw [set, box, Measure.prod_prod, volume_pi_pi]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.prod_lt_top (by simp))

def weight (d : ℕ) (x : ℝ) := (x^(d+1))⁻¹

theorem integral_weight {l h : ℝ} (hl : 0 < l) (lh : l ≤ h)
    (d : ℕ) (hd : 0 < d) :
    ∫ x in Ioo l h, weight d x = ((l^d)⁻¹ - (h^d)⁻¹) / d := by
  have hw : weight d = fun x => x ^ (-(↑(d+1):ℤ)) := by
    funext x; rw [weight, zpow_neg, zpow_natCast]
  have hz : 0 ∉ uIcc l h := by
    rw [uIcc_of_le lh]
    exact fun hx => hl.not_ge hx.1
  rw [hw, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le lh,
    integral_zpow (.inr ⟨by omega,hz⟩), show (-(↑(d+1):ℤ))+1 = -(d:ℤ) by omega]
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    show (↑(-(↑(d+1):ℤ)):ℝ)+1 = -(d:ℝ) by push_cast; ring]
  rw [div_neg, ← neg_div, neg_sub]

theorem mass [Nonempty ι] (q : Rect ι) :
    (∫ z in set q, weight (Fintype.card ι) z.1 ∂(volume.prod volume)) = q.mass := by
  have hf : (fun z : ℝ × (ι → ℝ) => weight (Fintype.card ι) z.1) =
      fun z => weight (Fintype.card ι) z.1 * 1 := by simp
  rw [hf]
  rw [set, setIntegral_prod_mul _ (fun _ => 1), integral_weight q.pos q.le _ Fintype.card_pos,
    setIntegral_const, smul_eq_mul, mul_one, Rect.mass, measureReal_def, box, volume_pi_pi,
    ENNReal.toReal_prod]
  simp [Real.volume_Ioo, ENNReal.toReal_ofReal']

def axis (ι : Type) : Mom ι := WithLp.toLp 2 (fun _ => 1)

theorem axis_pos : 0 < ‖axis ι‖ := by
  have : ‖(1:ℝ)‖ ≤ ‖axis ι‖ := PiLp.norm_apply_le (axis ι) none
  exact lt_of_lt_of_le (by norm_num) this

def degree (ι : Type) [Fintype ι] := Fintype.card ι + 1 + 1

theorem degree_eq : Module.finrank ℝ (Mom ι) + 1 = degree ι := by
  simp [Mom, degree]

def kernel (e : Aspect) (z : ℝ × (ι → ℝ)) :=
  ‖axis ι‖ ^ degree ι * (z.1 / ‖chart e z‖ ^ degree ι)

variable (e : ℕ → Aspect)

omit [Fintype ι] in
theorem chart_limit (he : Tendsto (fun n => (e n).val) atTop (𝓝 0)) (z : ℝ × (ι → ℝ)) :
    Tendsto (fun n => chart (e n) z) atTop (𝓝 (z.1 • axis ι)) := by
  suffices h : Tendsto (fun n => (chart (e n) z).ofLp) atTop
      (𝓝 (z.1 • axis ι).ofLp) from
    ((PiLp.continuous_toLp 2 _).tendsto _).comp h
  apply tendsto_pi_nhds.mpr
  rintro (_|i)
  · change Tendsto (fun _ => z.1) _ (𝓝 (z.1*1))
    simpa only [mul_one] using tendsto_const_nhds
  · change Tendsto (fun n => z.1 - (e n).val * z.2 i) _ (𝓝 (z.1*1))
    simpa using tendsto_const_nhds (x := z.1) |>.sub (he.mul_const (z.2 i))

theorem kernel_limit (he : Tendsto (fun n => (e n).val) atTop (𝓝 0))
    (z : ℝ × (ι → ℝ)) (hz : 0 < z.1) :
    Tendsto (fun n => kernel (e n) z) atTop
      (𝓝 (weight (Fintype.card ι) z.1)) := by
  have hp := axis_pos (ι := ι)
  have hn : Tendsto (fun n => ‖chart (e n) z‖ ^ degree ι) atTop
      (𝓝 ((z.1 * ‖axis ι‖) ^ degree ι)) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hz] using
      (chart_limit e he z).norm.pow (degree ι)
  rw [show weight (Fintype.card ι) z.1 =
      ‖axis ι‖ ^ degree ι * (z.1 / ((z.1 * ‖axis ι‖) ^ degree ι)) by
    rw [weight, mul_pow, degree, pow_succ z.1 (Fintype.card ι + 1)]
    field_simp]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.div hn (by positivity))

theorem integral_limit [Nonempty ι]
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 0)) (q : Rect ι) :
    Tendsto (fun n => ∫ z in set q, kernel (e n) z ∂(volume.prod volume))
      atTop (𝓝 q.mass) := by
  rw [← mass]
  apply tendsto_integral_of_dominated_convergence
    (fun _ => ‖axis ι‖ ^ degree ι * (q.hi / q.lo ^ degree ι))
  · intro n
    have hc : Continuous (chart (ι := ι) (e n)) :=
      (chart (e n)).toContinuousLinearEquiv.continuous
    exact (measurable_const.mul (measurable_fst.div
      (hc.norm.measurable.pow_const _))).aestronglyMeasurable
  · exact integrableOn_const (finite q).ne
  · intro n
    apply ae_restrict_of_forall_mem (measurableSet q)
    intro z hz
    have hz' := q.pos.trans hz.1.1
    have := q.pos
    rw [Real.norm_eq_abs, kernel, abs_of_nonneg (by positivity)]
    have h : z.1 ≤ ‖chart (e n) z‖ :=
      (Real.le_norm_self z.1).trans (PiLp.norm_apply_le (chart (e n) z) none)
    have := q.pos.trans_le q.le
    gcongr
    · exact hz.1.2.le
    · exact hz.1.1.le.trans h
  · exact ae_restrict_of_forall_mem (measurableSet q) fun z hz =>
      kernel_limit e he z (q.pos.trans hz.1.1)

theorem calibrate (e : Aspect) :
    ∃ m > (0:ℝ), ∀ q : Rect ι,
      packetMass (Λ (Mom ι)) e q / m =
        ∫ z in set q, kernel e z ∂(volume.prod volume) := by
  obtain ⟨a,ha,h⟩ := Season.chart (volume.prod volume) (chart (ι := ι) e)
  have haX := axis_pos (ι := ι)
  refine ⟨a / ‖axis ι‖ ^ degree ι, by positivity, fun q => ?_⟩
  have hr (z : ℝ × (ι → ℝ)) : rad (chart e z) = z.1 := rfl
  unfold kernel
  rw [packetMass, Plot.mass, packet_region q.pos.le, h _ rad, preimage,
    degree_eq, integral_const_mul]
  simp_rw [hr]
  field_simp

end Zoom

theorem zoom {ι : Type} [Fintype ι] [Nonempty ι] :
    ∃ (e : ℕ → Aspect) (m : ℕ → ℝ), Tendsto (fun n => (e n).val) atTop (𝓝 0) ∧
      (∀ n, 0 < m n) ∧
      ∀ q : Rect ι, Tendsto (fun n => packetMass (Λ (Mom ι)) (e n) q / m n) atTop (𝓝 q.mass) := by
  let e : ℕ → Aspect := fun n => ⟨1/((n:ℝ)+1), by positivity⟩
  have he : Tendsto (fun n => (e n).val) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose m hm h using fun n => Zoom.calibrate (ι := ι) (e n)
  refine ⟨e,m,he,hm,fun q => ?_⟩
  simp_rw [h]
  exact Zoom.integral_limit e he q

end Season
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
