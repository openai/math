module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SymbolAlgebra.A.OperatorCalculusOnBox
public import OAI.Analysis.AsymptoticField.GaugeSpace.SingleLayerEquation

/-!
# Window and amplitude bounds

We propagate estimates uniform in the angles (`A.amp`) as well as split
estimates (`Window.gauge`) allowing an extra weight for the oscillation in
one angle. In particular the special ring gauge `probe i r` reduces the
allowed size of the oscillation, applying log scale `r ≤ 0`.

All derivative costs remain valid because the weights are constant locally
(to the scale of the bandwidth boxes), so amplitude control includes the
full symbol bound. Time operations require also the causality condition:
the weight is nondecreasing away from the start.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open SymbolAlgebra Analysis.AsymptoticField Set Metric Real

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {D : Dom I}
variable {i : I} {a b : A D} {p : Pt I} {B q s r : ℝ}
variable {w u : 𝓡 → AsymptoticVector3 → ℝ} {W : A.Window}

/-! ## Elementary estimates -/

omit [DecidableEq I] in
theorem SymbolAlgebra.Dom.scaled_et_mem (D : Dom I) :
    cpowN (-D.bt) • et ∈ D.dirs := by
  simp [D.mem_dirs, et, (exp_pos _).le]

omit [DecidableEq I] in
theorem SymbolAlgebra.Dom.scaled_ex_mem (D : Dom I) (i) :
    cpowN (-D.b) • ex i ∈ D.dirs := by
  simp [D.mem_dirs, ex, Pi.norm_single, Prod.norm_def, norm_smul, asymptoticUnitVec, (exp_pos _).le]

theorem SymbolAlgebra.Dom.scaled_ea_mem (D : Dom I) (i) :
    cpowN (-D.b) • ea i ∈ D.dirs := by
  simp [D.mem_dirs, ea, Pi.norm_single, Prod.norm_def, norm_smul, (exp_pos _).le]

namespace SymbolAlgebra.A

omit [Fintype I] [DecidableEq I] in
theorem goodWeight_const (D : Dom I) (r : ℝ) : GoodWeight D (fun _ _ => r) :=
  ⟨⟨_, fun _ _ _ _ => le_rfl⟩, fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem norm_prim_le (hp : p ∈ D.S) (h : ∀ t ∈ uIcc 0 p.1, ‖a (t, p.2)‖ ≤ B) :
    ‖prim a p‖ ≤ B := by
  rw [prim_apply _ hp]
  refine (norm_intervalIntegral_le ((ni_time _ hp).mono (D.uIcc D.U₀ hp.1)) h).trans ?_
  rw [sub_zero]
  exact mul_le_of_le_one_left ((norm_nonneg _).trans (h _ left_mem_uIcc)) (D.time_norm _ hp.1)

theorem norm_sawtooth_le {t : 𝓡} (ht : t ∈ uIcc 0 1) : ‖t - 1/2‖ ≤ 1 := by
  rw [uIcc_of_le zero_le_one, mem_Icc] at ht
  exact (norm_le_norm_of_abs_le_abs (b := 1) (by
    rw [abs_one, abs_le]; constructor <;> linarith only [ht.1, ht.2])).trans norm_one.le

theorem norm_avg_le (hp : p ∈ D.S) (h : ∀ t : 𝓡, ‖a (p + t • ea i)‖ ≤ B) :
    ‖avg i a p‖ ≤ B := by
  rw [avg_apply _ _ hp]
  exact (norm_intervalIntegral_le (ni_arc i a hp) (fun _ _ => h _)).trans (by simp)

theorem norm_anti_le (hp : p ∈ D.S) (h : ∀ t : 𝓡, ‖a (p + t • ea i)‖ ≤ B) :
    ‖anti i a p‖ ≤ ‖D.per i‖ * B := by
  rw [anti_apply _ _ hp, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_intervalIntegral_le (ni_saw_arc i a hp) (A := B) ?_).trans (by simp)
  intro _ ht
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_sawtooth_le ht)).trans (h _)

/-! ## Packaging as gauges -/

theorem amp_const_iff : (amp (fun _ _ => s)).B a q ↔ ‖a‖ ≤ exp (q + s) :=
  norm_le_iff.symm

theorem window_iff :
    (W.gauge i).B a q ↔ (amp W.mean).B (avg i a) q ∧ (amp W.osc).B (osc i a) q :=
  ⟨fun h => ⟨fun _ hp => (h _ hp).1, fun _ hp => (h _ hp).2⟩,
    fun h _ hp => ⟨h.1 _ hp, h.2 _ hp⟩⟩

theorem probe_iff :
    (probe i r).B a q ↔ ‖avg i a‖ ≤ exp q ∧ ‖osc i a‖ ≤ exp (q + r) := by
  rw [probe, window_iff, Window.constOsc, amp_const_iff, amp_const_iff, add_zero]

theorem Indep.probe_iff (ha : Indep i a) :
    (probe i r).B a q ↔ ‖a‖ ≤ exp q := by
  rw [A.probe_iff, osc_eq, ha, sub_self, norm_zero, and_iff_left (exp_pos _).le]

end SymbolAlgebra.A

namespace Gauge.B

open SymbolAlgebra.A

theorem amp_change (ha : (amp w).B a q)
    (h : ∀ t ∈ D.U, ∀ x ∈ D.W, q + w t x ≤ s + u t x) : (amp u).B a s :=
  fun _ hp => (ha _ hp).trans (exp_le_exp.mpr (h _ hp.1 _ hp.2.1))

theorem amp_mul (ha : (amp w).B a q) (hb : (amp u).B b s) :
    (amp (fun t x => w t x + u t x)).B (a * b) (q + s) := by
  intro p hp
  rw [mul_apply, norm_mul, add_add_add_comm, exp_add]
  exact mul_le_mul (ha p hp) (hb p hp) (norm_nonneg _) (exp_pos _).le

theorem amp_mul_left (hb : (amp w).B b s) (ha : ‖a‖ ≤ exp q) :
    (amp w).B (a * b) (q + s) := by
  intro p hp
  rw [mul_apply, norm_mul, add_assoc, exp_add]
  exact mul_le_mul ((norm_apply_le ..).trans ha) (hb p hp) (norm_nonneg _) (exp_pos _).le

theorem amp_avg (ha : (amp w).B a q) (i) : (amp w).B (avg i a) q :=
  fun _ hp => norm_avg_le hp fun _ => by simpa [ea] using ha _ (D.add_ea_mem hp i _)

theorem amp_osc (ha : (amp w).B a q) (i) : (amp w).B (osc i a) q :=
  ha.sub (B.amp_avg ha i)

theorem amp_anti (ha : (amp w).B a q) (hi : ‖D.per i‖ ≤ exp s) :
    (amp w).B (anti i a) (q + s) := by
  intro p hp
  rw [add_comm q, add_assoc, exp_add]
  refine (norm_anti_le hp ?_).trans (mul_le_mul_of_nonneg_right hi (exp_pos _).le)
  intro t
  simpa [ea] using ha _ (D.add_ea_mem hp i t)

private theorem amp_prior (ha : (amp w).B a q) (hw : GoodWeight D w)
    (hp : p ∈ D.S) (t) (ht : t ∈ uIcc 0 p.1) :
    ‖a (t, p.2)‖ ≤ exp (q + w p.1 p.2.1) :=
  (ha _ (time_mem hp (D.uIcc D.U₀ hp.1 ht))).trans (exp_le_exp.mpr
    (add_le_add le_rfl (hw.causal _ hp.1 _ hp.2.1 t ht)))

theorem amp_prim (ha : (amp w).B a q) (hw : GoodWeight D w) : (amp w).B (prim a) q :=
  fun _ hp => norm_prim_le hp (B.amp_prior ha hw hp)

theorem amp_start (ha : (amp w).B a q) (hw : GoodWeight D w) : (amp w).B (start a) q :=
  fun _ hp => by rw [start_apply _ hp]; exact B.amp_prior ha hw hp _ left_mem_uIcc

theorem amp_jet (ha : (amp w).B a q) (hw : GoodWeight D w) (hp : p ∈ D.S) :
    JetBound D.dirs a p (exp (q + w p.1 p.2.1)) := by
  refine a.jet_box hp (fun _ hz => ?_)
  rw [← hw.stable _ hp.1 _ hp.2.1 _ hz.1 _ (D.box_spatial hz)]
  exact ha _ (D.box_subset hp hz)

theorem amp_deriv (ha : (amp w).B a q) (hw : GoodWeight D w) {v} (hv : v ∈ D.dirs) :
    (amp w).B (A.deriv v a) q := by
  intro p hp
  rw [deriv_apply _ _ hp]
  exact (B.amp_jet ha hw hp).bound [v] (by simpa)

theorem amp_deriv_scaled (ha : (amp w).B a q) (hw : GoodWeight D w)
    {v : Pt I} (hv : cpowN (-s) • v ∈ D.dirs) :
    (amp w).B (A.deriv v a) (q + s) := by
  intro p hp
  have h := B.amp_deriv ha hw hv p hp
  rw [deriv_smul_dir, A.smul_apply, norm_mul, norm_cpowN] at h
  refine le_of_mul_le_mul_left ?_ (exp_pos (-s))
  rw [add_comm q, add_assoc, ← exp_add, neg_add_cancel_left]
  exact h

theorem amp_dt (ha : (amp w).B a q) (hw : GoodWeight D w) : (amp w).B (dt a) (q + D.bt) :=
  B.amp_deriv_scaled ha hw D.scaled_et_mem

theorem amp_dx (ha : (amp w).B a q) (hw : GoodWeight D w) (j) :
    (amp w).B (dx j a) (q + D.b) :=
  B.amp_deriv_scaled ha hw (D.scaled_ex_mem _)

theorem amp_da (ha : (amp w).B a q) (hw : GoodWeight D w) (i) :
    (amp w).B (da i a) (q + D.b) :=
  B.amp_deriv_scaled ha hw (D.scaled_ea_mem _)

/-! ## Transfer of amplitude estimates to window estimates -/

theorem window_op {F : Type*} [FunLike F (A D) (A D)] [AddMonoidHomClass F (A D) (A D)]
    (ha : (W.gauge i).B a q) (f : F) (h : ∀ x, f (avg i x) = avg i (f x))
    (hm : ∀ ⦃x⦄, (amp W.mean).B x q → (amp W.mean).B (f x) s)
    (ho : ∀ ⦃x⦄, (amp W.osc).B x q → (amp W.osc).B (f x) s) :
    (W.gauge i).B (f a) s := by
  rw [window_iff, osc_eq, ← h, ← map_sub]
  exact ⟨hm (window_iff.mp ha).1, ho (window_iff.mp ha).2⟩

theorem window_avg (ha : (W.gauge i).B a q) (j) : (W.gauge i).B (avg j a) q :=
  B.window_op ha _ (avg_comm _ _) (fun _ h => B.amp_avg h j) (fun _ h => B.amp_avg h j)

theorem window_anti (ha : (W.gauge i).B a q) {j} (hj : ‖D.per j‖ ≤ exp s) :
    (W.gauge i).B (anti j a) (q + s) :=
  B.window_op ha _ (anti_avg _ _) (fun _ h => B.amp_anti h hj) (fun _ h => B.amp_anti h hj)

theorem window_prim (ha : (W.gauge i).B a q) (hw : W.Good D r) :
    (W.gauge i).B (prim a) q :=
  B.window_op ha _ (prim_avg _) (fun _ h => B.amp_prim h hw.mean) (fun _ h => B.amp_prim h hw.osc)

theorem window_start (ha : (W.gauge i).B a q) (hw : W.Good D r) :
    (W.gauge i).B (start a) q :=
  B.window_op ha _ (start_avg _) (fun _ h => B.amp_start h hw.mean) (fun _ h => B.amp_start h hw.osc)

theorem window_dt (ha : (W.gauge i).B a q) (hw : W.Good D r) :
    (W.gauge i).B (dt a) (q + D.bt) :=
  B.window_op ha _ (dt_avg _) (fun _ h => B.amp_dt h hw.mean) (fun _ h => B.amp_dt h hw.osc)

theorem window_dx (ha : (W.gauge i).B a q) (hw : W.Good D r) (j) :
    (W.gauge i).B (dx j a) (q + D.b) :=
  B.window_op ha _ (dx_avg j _) (fun _ h => B.amp_dx h hw.mean j) (fun _ h => B.amp_dx h hw.osc j)

theorem window_da (ha : (W.gauge i).B a q) (hw : W.Good D r) (j) :
    (W.gauge i).B (da j a) (q + D.b) :=
  B.window_op ha _ (da_avg j _) (fun _ h => B.amp_da h hw.mean j) (fun _ h => B.amp_da h hw.osc j)

theorem window_mul_left (hb : (W.gauge i).B b s) (ha : Indep i a) (hn : ‖a‖ ≤ exp q) :
    (W.gauge i).B (a * b) (q + s) := by
  rw [window_iff, ha.avg_mul, ha.osc_mul]
  exact ⟨B.amp_mul_left (window_iff.mp hb).1 hn, B.amp_mul_left (window_iff.mp hb).2 hn⟩

theorem window_of_amp (hm : (amp W.mean).B a q) (ho : (amp W.osc).B a q) :
    (W.gauge i).B a q :=
  window_iff.mpr ⟨B.amp_avg hm i, B.amp_osc ho i⟩

end Gauge.B

namespace SymbolAlgebra.A

section

omit [Fintype I] [DecidableEq I]

theorem Window.Good.nonpos (hw : W.Good D r) : r ≤ 0 := by
  obtain ⟨x, hx⟩ := D.W_ne
  linarith only [hw.toOsc _ D.U₀ x hx, hw.toMean _ D.U₀ x hx]

theorem Window.good_constOsc (hr : r ≤ 0) : (Window.constOsc r).Good D r :=
  ⟨goodWeight_const .., goodWeight_const ..,
    fun _ _ _ _ => (add_zero _).le, fun _ _ _ _ => add_nonpos hr hr⟩

theorem GoodWeight.window (hw : GoodWeight D w) (hr : r ≤ 0) : (Window.mk w w).Good D r :=
  ⟨hw, hw, fun _ _ _ _ => add_le_of_nonpos_left hr, fun _ _ _ _ => add_le_of_nonpos_left hr⟩

end

omit [Scale] in
private theorem gauge_ext {X : Type} [AddCommGroup X] {g h : Gauge X}
    (he : ∀ x q, g.B x q ↔ h.B x q) : g = h := by
  have e : g.B = h.B := funext₂ fun x q => propext (he x q)
  cases g; cases h; cases e; rfl

theorem amp_eq_gauge (w) (i : I) : amp (D := D) w = (Window.mk w w).gauge i := by
  apply gauge_ext
  intro x q
  exact ⟨fun h => Gauge.B.window_of_amp h h, fun h => by
    rw [← avg_add_osc i x]
    exact (window_iff.mp h).1.add (window_iff.mp h).2⟩

theorem amp_zero : (amp (D := D) 0) = Gauge.norm (A D) :=
  gauge_ext fun _ _ => (amp_const_iff (s := 0)).trans (by rw [add_zero]; rfl)

theorem probe_zero (i : I) : probe (D := D) i 0 = Gauge.norm (A D) :=
  (amp_eq_gauge 0 i).symm.trans amp_zero

end SymbolAlgebra.A

namespace Gauge.B

open SymbolAlgebra.A

/-! ## Probe multiplier law -/

private theorem amp_cross (ha : ‖a‖ ≤ exp (q + r)) (hb : (amp w).B b s)
    (h : ∀ t ∈ D.U, ∀ x ∈ D.W, r + w t x ≤ u t x) : (amp u).B (a * b) (q + s) := by
  apply B.amp_change (B.amp_mul_left hb ha)
  intro t ht x hx
  rw [add_right_comm q r, add_assoc]
  exact add_le_add le_rfl (h t ht x hx)

theorem window_mul (ha : (probe i r).B a q) (hb : (W.gauge i).B b s)
    (hw : W.Good D r) : (W.gauge i).B (a * b) (q + s) := by
  obtain ⟨am, ao⟩ := probe_iff.mp ha
  obtain ⟨bm, bo⟩ := window_iff.mp hb
  rw [← avg_add_osc i a, add_mul]
  refine (B.window_mul_left hb (indep_avg ..) am).add ?_
  rw [← avg_add_osc i b, mul_add]
  exact (window_of_amp
      (amp_cross ao bm (fun _ _ _ _ => add_le_of_nonpos_left hw.nonpos))
      (amp_cross ao bm hw.toOsc)).add
    (window_of_amp (amp_cross ao bo hw.toMean)
      (amp_cross ao bo (fun _ _ _ _ => add_le_of_nonpos_left hw.nonpos)))

theorem probe_mul (ha : (probe i r).B a q) (hb : (probe i r).B b s)
    (hr : r ≤ 0) : (probe i r).B (a * b) (q + s) :=
  B.window_mul ha hb (Window.good_constOsc hr)

theorem amp_to_norm (ha : (amp w).B a q)
    (h : ∀ t ∈ D.U, ∀ x ∈ D.W, q + w t x ≤ s) :
    ‖a‖ ≤ exp s :=
  norm_le_iff.mpr fun _ hp => (ha _ hp).trans (exp_le_exp.mpr (h _ hp.1 _ hp.2.1))

theorem window_to_norm (ha : (W.gauge i).B a q)
    (hm : ∀ t ∈ D.U, ∀ x ∈ D.W, q + W.mean t x ≤ s)
    (ho : ∀ t ∈ D.U, ∀ x ∈ D.W, q + W.osc t x ≤ s) :
    ‖a‖ ≤ exp s := by
  rw [← avg_add_osc i a]
  exact um_add (B.amp_to_norm (window_iff.mp ha).1 hm) (B.amp_to_norm (window_iff.mp ha).2 ho)

theorem probe_norm (ha : (probe i r).B a q) (hr : r ≤ 0) : ‖a‖ ≤ exp q :=
  B.window_to_norm ha (fun _ _ _ _ => (add_zero _).le) (fun _ _ _ _ => add_le_of_nonpos_right hr)

end Gauge.B

namespace SymbolAlgebra.A

theorem amp_of_norm (ha : ‖a‖ ≤ exp q)
    (h : ∀ t ∈ D.U, ∀ x ∈ D.W, q ≤ s + w t x) :
    (amp w).B a s :=
  fun _ hp => ((norm_apply_le ..).trans ha).trans (exp_le_exp.mpr (h _ hp.1 _ hp.2.1))

theorem probe_of_norm (ha : ‖a‖ ≤ exp (q + r)) (hr : r ≤ 0) : (probe i r).B a q :=
  Gauge.B.window_of_amp (amp_of_norm ha (fun _ _ _ _ => add_le_add le_rfl hr))
    (amp_of_norm ha (fun _ _ _ _ => le_rfl))

theorem Window.Good.equiv (hw : W.Good D r) (i) :
    ∃ C, (Gauge.norm (A D)).Cost (W.gauge i) id C ∧
      (W.gauge i).Cost (Gauge.norm (A D)) id C := by
  obtain ⟨m, hm⟩ := hw.mean.bound
  obtain ⟨o, ho⟩ := hw.osc.bound
  refine ⟨max m o, ?_, ?_⟩
  · intro a q ha
    refine Gauge.B.window_of_amp (amp_of_norm ha ?_) (amp_of_norm ha ?_)
    · intro t ht x hx
      rw [add_assoc]
      exact le_add_of_nonneg_right (neg_le_iff_add_nonneg'.mp
        (abs_le.mp ((hm t ht x hx).trans (le_max_left ..))).1)
    · intro t ht x hx
      rw [add_assoc]
      exact le_add_of_nonneg_right (neg_le_iff_add_nonneg'.mp
        (abs_le.mp ((ho t ht x hx).trans (le_max_right ..))).1)
  · intro a q ha
    exact Gauge.B.window_to_norm ha
      (fun t h x g => add_le_add le_rfl ((abs_le.mp (hm t h x g)).2.trans (le_max_left ..)))
      (fun t h x g => add_le_add le_rfl ((abs_le.mp (ho t h x g)).2.trans (le_max_right ..)))

theorem probe_const (i : I) (r : ℝ) {x : 𝓡} (hx : ‖x‖ ≤ exp q) :
    (probe i r).B (const x : A D) q := by
  rw [(indep_const ..).probe_iff, norm_const]; exact hx

theorem probe_ringGauge (i : I) (hr : r ≤ 0) : DifferentialLayer.RingGauge (probe (D := D) i r) where
  mul _ _ _ _ ha hb := Gauge.B.probe_mul ha hb hr
  equiv := (Window.good_constOsc hr).equiv i
  rat x := by
    change (probe i r).B (const (algebraMap ℚ 𝓡 x) : A D) 0
    apply probe_const
    rw [exp_zero, eq_ratCast, ← map_ratCast (fixedHom (𝕜 := ℝ))]
    exact norm_fixed_le _

/-! ## Operator norms -/

theorem norm_avg (i : I) (a : A D) : ‖avg i a‖ ≤ ‖a‖ :=
  norm_le_iff.mpr fun _ hp => norm_avg_le hp (fun _ => norm_apply_le ..)

theorem norm_osc (i : I) (a : A D) : ‖osc i a‖ ≤ ‖a‖ :=
  um_sub le_rfl (norm_avg ..)

theorem norm_anti (i : I) (a : A D) : ‖anti i a‖ ≤ ‖D.per i‖ * ‖a‖ :=
  norm_le_iff.mpr fun _ hp => norm_anti_le hp (fun _ => norm_apply_le ..)

theorem norm_start (a : A D) : ‖start a‖ ≤ ‖a‖ :=
  norm_le_iff.mpr fun _ hp => by rw [start_apply _ hp]; exact norm_apply_le ..

theorem norm_prim (a : A D) : ‖prim a‖ ≤ ‖a‖ :=
  norm_le_iff.mpr fun _ hp => norm_prim_le hp (fun _ _ => norm_apply_le ..)

theorem norm_deriv {v} (hv : v ∈ D.dirs) (a : A D) : ‖deriv v a‖ ≤ ‖a‖ :=
  norm_le_iff.mpr fun _ hp => by
    rw [deriv_apply _ _ hp]
    exact (a.jet hp).bound [v] (by simpa)

theorem norm_deriv_scaled {v : Pt I} (hv : cpowN (-s) • v ∈ D.dirs) (a : A D) :
    ‖deriv v a‖ ≤ exp s * ‖a‖ := by
  have h := norm_deriv hv a
  rw [deriv_smul_dir, norm_smul, norm_cpowN, exp_neg] at h
  exact (inv_mul_le_iff₀ (exp_pos _)).mp h

theorem norm_dt (a : A D) : ‖dt a‖ ≤ exp D.bt * ‖a‖ :=
  norm_deriv_scaled D.scaled_et_mem a

theorem norm_dx (i) (a : A D) : ‖dx i a‖ ≤ exp D.b * ‖a‖ :=
  norm_deriv_scaled (D.scaled_ex_mem _) a

theorem norm_da (i) (a : A D) : ‖da i a‖ ≤ exp D.b * ‖a‖ :=
  norm_deriv_scaled (D.scaled_ea_mem _) a

open AddMonoidHomClass

@[fun_prop] theorem continuous_deriv (v) : Continuous (deriv (D := D) v) := by
  obtain ⟨_, h⟩ := exists_scale_mem D v
  exact continuous_of_bound _ _ (norm_deriv_scaled h)

@[fun_prop] theorem continuous_dt : Continuous (dt (D := D)) := continuous_deriv _

@[fun_prop] theorem continuous_dx (j) : Continuous (dx (D := D) j) := continuous_deriv _

@[fun_prop] theorem continuous_da (i) : Continuous (da (D := D) i) := continuous_deriv _

@[fun_prop] theorem continuous_anti (i) : Continuous (anti (D := D) i) :=
  continuous_of_bound _ _ (norm_anti _)

@[fun_prop] theorem continuous_avg (i) : Continuous (avg (D := D) i) :=
  continuous_of_bound _ 1 fun a => (norm_avg i a).trans_eq (one_mul _).symm

@[fun_prop] theorem continuous_osc (i) : Continuous (osc (D := D) i) :=
  continuous_of_bound _ 1 fun a => (norm_osc i a).trans_eq (one_mul _).symm

@[fun_prop] theorem continuous_prim : Continuous (prim (D := D)) :=
  continuous_of_bound _ 1 fun a => (norm_prim a).trans_eq (one_mul _).symm

@[fun_prop] theorem continuous_start : Continuous (start (D := D)) :=
  continuous_of_bound _ 1 fun a => (norm_start a).trans_eq (one_mul _).symm

theorem isClosed_indep (i : I) : IsClosed {a : A D | Indep i a} :=
  isClosed_eq (continuous_avg i) continuous_id

end SymbolAlgebra.A

end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
