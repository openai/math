module
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Tariff

/-!
# Move to slope coordinates; rotational symmetry

The two-point formula gives the same slope marginal in directions of equal
length. Since its one-dimensional marginals determine the distribution, the
slope distribution is rotation invariant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open MeasureTheory _root_.Filter Filter Real
open scoped RealInnerProductSpace Topology

variable {A D : Finset Point}

def valAt (p : Point) (z : ℂ) := ⟪p.1,z⟫ + p.2

def payoff (h : A.Nonempty) (z : ℂ) := A.sup' h (fun p => valAt p z)

@[fun_prop] theorem continuous_payoff (h : A.Nonempty) :
    Continuous (payoff h) :=
  Continuous.finset_sup'_apply h (by unfold valAt; intros; fun_prop)

structure Weather where
  P : Measure ℂ
  [finite : IsFiniteMeasure P]
  integ {A : Finset Point} (h : A.Nonempty) : Integrable (payoff h) P
  pair (p q : Point) (h : ({p,q} : Finset Point).Nonempty) :
    ∫ z, payoff h z ∂P = logistic p q

attribute [instance] Weather.finite

private def wt (k : Sky) := k.val (0,1)

@[fun_prop] private theorem continuous_wt : Continuous wt := by unfold wt; fun_prop

private def slope (k : Sky) : ℂ :=
  ⟨k.val (1,0)/wt k,k.val (Complex.I,0)/wt k⟩

@[fun_prop] private theorem measurable_slope : Measurable slope := by
  unfold slope
  simp only [ Complex.mk_eq_add_mul_I]
  fun_prop

theorem dot (w z : ℂ) : ⟪w,z⟫ = w.re*z.re + w.im*z.im := by
  simp [Complex.inner]; ring

private theorem slope_val (k : Sky) (hk : 0 < wt k) (p : Point) :
    wt k * valAt p (slope k) = k.val p := by
  simp only [valAt,slope,dot]
  have decomp : p = p.1.re • ((1,0) : Point) + p.1.im • ((Complex.I,0) : Point)
      + p.2 • ((0,1) : Point) := by ext <;> simp
  conv => rhs; rw [decomp,map_add,map_add,map_smul,map_smul,map_smul,← wt]
  simp only [smul_eq_mul]
  field_simp

private theorem rateEq (k : Sky) (hk : 0 < wt k) (ha : A.Nonempty) :
    (wt k).toNNReal • payoff ha (slope k) = roof ha k := by
  rw [NNReal.smul_def,coe_toNNReal _ hk.le,smul_eq_mul]
  unfold payoff
  apply le_antisymm
  · obtain ⟨a,ha',e⟩ := Finset.exists_mem_eq_sup' ha (fun a => valAt a (slope k))
    rw [e,slope_val _ hk]
    exact roof_ge _ _ ha'
  · obtain ⟨a,ha',e⟩ := roof_max ha k
    rw [e,← slope_val _ hk]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun a => valAt a _) ha') hk.le

private theorem gone (p : Point) :
    Tendsto (fun t : ℝ => logistic 0 (p - t • ((0,1) : Point))) atTop (𝓝 0) := by
  simp only [logistic, Prod.fst_zero, Prod.snd_zero, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_zero, sub_zero,
    smul_eq_mul,mul_one,zero_div,exp_zero,dist_zero_left]
  by_cases h : 0 < ‖p.1‖
  · simp only [_root_.ite_eq_left h]
    have neg : Tendsto (fun t => p.2 - t) atTop atBot := by
      apply tendsto_atBot.2
      intro b
      filter_upwards [eventually_ge_atTop (p.2-b)] with t ht
      linarith
    have a := tendsto_exp_atBot.comp (neg.atBot_div_const h)
    simpa using tendsto_const_nhds (x:=‖p.1‖) |>.mul
      (((tendsto_const_nhds (x:=1)).add a).log (by simp))
  · simp only [_root_.ite_eq_right h]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop p.2] with t ht
      exact (max_eq_left (sub_nonpos.mpr ht)).symm)

variable {μ : Measure Sky} [IsFiniteMeasure μ]

private theorem roof_integrable (ha : A.Nonempty) : Integrable (roof ha) μ :=
  (roof ha).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem wt_pos
    (rep : ∀ p (h : ({0,p} : Finset Point).Nonempty),
      ∫ k, roof h k ∂μ = logistic 0 p) :
    ∀ᵐ k ∂μ, 0 < wt k := by
  let S := {k | wt k ≤ 0}
  have mS : MeasurableSet S := measurableSet_le continuous_wt.measurable measurable_const
  have u (p : Point) : ∀ᵐ k ∂μ, k ∈ S → k.val p ≤ 0 := by
    let f (k : Sky) := max (k.val p) 0
    have hf : Continuous f := by unfold f; fun_prop
    have i := (hf.integrable_of_hasCompactSupport (μ:=μ)
      (HasCompactSupport.of_compactSpace _)).indicator mS
    have nn : 0 ≤ S.indicator f := fun k => Set.indicator_nonneg (fun k _ => le_max_right ..) k
    have b : ∫ k, S.indicator f k ∂μ ≤ 0 := by
      apply ge_of_tendsto (gone p)
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [← rep _ (by simp)]
      apply integral_mono i (roof_integrable _)
      intro k
      have nz := roof_ge (A:={0,p-t • ((0,1):Point)}) (by simp) k (Finset.mem_insert_self ..)
      rw [map_zero] at nz
      by_cases hk : k ∈ S
      · rw [Set.indicator_of_mem hk]
        refine max_le (le_trans ?_ (roof_ge _ _ (by simp : p-t • ((0,1):Point) ∈ _))) nz
        rw [map_sub,map_smul]
        exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hk))
      · simpa only [Set.indicator_of_notMem hk] using nz
    filter_upwards [(integral_eq_zero_iff_of_nonneg nn i).mp
      (b.antisymm (integral_nonneg nn))] with k e
    intro hk
    rw [Set.indicator_of_mem hk] at e
    exact le_trans (le_max_left ..) e.le
  obtain ⟨A,ha,h⟩ := roof_cover 1
  filter_upwards [(eventually_all_finset A).mpr (fun p _ => u p)] with k hk
  by_contra! bad
  obtain ⟨p,hp,e⟩ := roof_max ha k
  exact not_le_of_gt zero_lt_one ((h k).trans (e.le.trans (hk p hp bad)))

theorem Arena.sky (T : Arena) (hd : D.Nonempty) :
    ∃ W : Weather, ∫ z, payoff hd z ∂W.P = T.phi D := by
  obtain ⟨μ,hm,d,r⟩ := T.representation hd
  have pair (p q) (h : ({p,q} : Finset Point).Nonempty) :=
    (r h (T.exact_pair p q)).trans (T.phi_pair p q)
  let f k := (wt k).toNNReal
  have m : Measurable f := by unfold f; fun_prop
  let P := (μ.withDensity (fun k => ↑(f k))).map slope
  have pay {A : Finset Point} (ha : A.Nonempty) :
      Integrable (payoff ha) P ∧ ∫ z, payoff ha z ∂P = ∫ k, roof ha k ∂μ := by
    have e := (wt_pos (pair 0)).mono (fun k hk => rateEq k hk ha)
    have mp := (continuous_payoff ha).aestronglyMeasurable (μ:=P)
    have ms : AEMeasurable slope (μ.withDensity fun k => ↑(f k)) :=
      measurable_slope.aemeasurable
    unfold P
    rw [integrable_map_measure mp ms,integral_map ms mp,
      integrable_withDensity_iff_integrable_smul m,integral_withDensity_eq_integral_smul m]
    exact ⟨(roof_integrable ha).congr (e.mono fun _ hk => hk.symm),integral_congr_ae e⟩
  have fin : IsFiniteMeasure P := by
    have i := (pay (Finset.singleton_nonempty ((0,1) : Point))).1
    unfold payoff at i
    simpa [valAt,integrable_const_iff] using i
  exact ⟨{ P := P
           integ := fun h => (pay h).1
           pair := fun p q h => (pay h).2.trans (pair p q h) },
    (pay hd).2.trans d⟩

namespace Weather
variable (W : Weather)

theorem pair_pay (p q)
    (h : ({p,q} : Finset Point).Nonempty) (z) :
    payoff h z = max (valAt p z) (valAt q z) := by
  simp [payoff]

def call (w : ℂ) (s : ℝ) (z : ℂ) := max (⟪z,w⟫ - s) 0

theorem call_pay (w : ℂ) (s : ℝ)
    (h : ({(w,-s),0} : Finset Point).Nonempty) :
    call w s = payoff h := by
  funext z
  simp [call,pair_pay,valAt,real_inner_comm w z,sub_eq_add_neg]

theorem call_integ (w s) : Integrable (call w s) W.P := by
  rw [call_pay _ _ (by simp)]
  exact W.integ _

theorem call_rule (w s) : ∫ z, call w s z ∂W.P = logistic (w,-s) 0 := by
  rw [call_pay _ _ (by simp)]
  exact W.pair ..

private theorem slice (w : ℂ) (s : ℝ) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (lim : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => (logistic (w,-(s-d n)) 0 - logistic (w,-s) 0)/d n)
      atTop (𝓝 (W.P.real {z | s ≤ ⟪z,w⟫})) := by
  let S := {z | s ≤ ⟪z,w⟫}
  have m : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  let F n z := (call w (s-d n) z - call w s z) / d n
  have eq (n) : ∫ z, F n z ∂W.P = (logistic (w,-(s-d n)) 0 - logistic (w,-s) 0)/d n := by
    unfold F
    rw [integral_div,integral_sub (W.call_integ ..) (W.call_integ ..),call_rule,call_rule]
  have i : ∫ z, S.indicator (fun _ => (1:ℝ)) z ∂W.P = W.P.real S := by
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one]
  rw [← i]
  simp only [← eq]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (by unfold F call; intros; fun_prop) (integrable_const _)
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs]
    unfold F call
    rw [abs_div,abs_of_pos (hd n),div_le_iff₀ (hd n),one_mul,abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith [hd n]
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    by_cases h : s ≤ ⟪z,w⟫
    · filter_upwards with n
      rw [Set.indicator_of_mem (s:=S) h]
      unfold F call
      rw [max_eq_left (by linarith [hd n]),max_eq_left (by linarith),
        eq_div_iff (hd n).ne']
      ring
    · filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr (lt_of_not_ge h)))] with n hn
      change d n < _ at hn
      rw [Set.indicator_of_notMem (s:=S) h]
      unfold F call
      rw [max_eq_right (by linarith),max_eq_right (by linarith),sub_self,zero_div]

theorem marginal {v w : ℂ} (e : ‖v‖ = ‖w‖) :
    W.P.map (fun z => ⟪z,v⟫) = W.P.map (fun z => ⟪z,w⟫) := by
  apply Measure.ext_of_Ici
  intro s
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici,
      Measure.map_apply (by fun_prop) measurableSet_Ici]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have u := W.slice v s _ (by intros; positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  have k := W.slice w s _ (by intros; positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [logistic, Prod.fst_zero, dist_zero_right,e] at u k
  exact tendsto_nhds_unique u k

open scoped ComplexConjugate

theorem isotropic (r : ℂ) (hr : ‖r‖ = 1) :
    W.P.map (fun z => r*z) = W.P := by
  apply Measure.ext_of_charFun
  funext w
  let v := conj r * w
  have e : ‖v‖ = ‖w‖ := by simp [v,hr]
  have dot_eq (z) : ⟪r*z,w⟫ = ⟪z,v⟫ := by simp [v]; ring
  let f (t : ℝ) := Complex.exp (t*Complex.I)
  have u (x : ℂ) : ∫ z, f ⟪z,x⟫ ∂W.P = ∫ t, f t ∂(W.P.map (fun z => ⟪z,x⟫)) :=
    (integral_map (by fun_prop) (by unfold f; fun_prop)).symm
  unfold charFun
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [dot_eq]
  change ∫ z, f ⟪z,v⟫ ∂W.P = ∫ z, f ⟪z,w⟫ ∂W.P
  rw [u,u,W.marginal e]

end Weather
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
