module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Major
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement.Half

/-!
# Numerical contact prices near a center
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

open _root_.MeasureTheory MeasureTheory Filter Topology Set Function Displacement
open scoped Pointwise

variable {F : Level} {p q : Profile} {x : F.Time} {ρ : Measure F.Time}

/-- Away from second increment, with it continuous at almost all translates. -/
structure Center (q : Profile) (x : F.Time) : Prop where
  reg : q.Regular F
  quiet : q.down F =ᶠ[𝓝 x] 0
  cont : ∀ᵐ y ∂(gammaTotal F), ContinuousAt (q.down F) (x*y)

lemma Test.center (t : Test F) : Center t.p (1 : F.Time) :=
  ⟨t.reg,t.quiet,.of_forall fun _ => t.cont.continuousAt⟩

lemma sep_case (hd : p ⊓ q = 0) (z) :
    p z = 0 ∨ q z = 0 := by
  have m : min (p z) (q z) = 0 := congrArg (fun t : Profile => t z) hd
  exact (min_choice _ _).imp (fun h => h.symm.trans m) (fun h => h.symm.trans m)

lemma sep_ae (hd : p ⊓ q = 0) : ∀ᵐ z, p z * q z = 0 :=
  .of_forall fun z => mul_eq_zero.mpr (sep_case hd z)

lemma ae_center (hp : p.Regular F) (hq : q.Regular F) (hd : p ⊓ q = 0) :
    ∀ᵐ x, 0 < p.down F x → Center q x := by
  filter_upwards [Measure.ae_ae_of_ae_prod
    ((quasiMeasurePreserving_mul_right_prod (μ := gammaTotal F)).ae
      (hq.bv.ae_continuousAt_down F))] with x hx hp'
  refine ⟨hq, ?_, hx⟩
  have s : LowerSemicontinuous (p.down F) := hp.lsc.lsc.comp F.continuous_liftTime
  filter_upwards [s x 0 hp'] with y hy
  exact (sep_case hd _).resolve_left hy.ne'

lemma Center.sep (h : Center q x) :
    ∀ᶠ d in 𝓝[>] 0, ∀ p, Thin p x d → p ⊓ q = 0 := by
  filter_upwards [tube_le_nhds h.quiet] with d hd p th
  refine le_antisymm (fun z => ?_) (le_inf th.cap.reg.nonneg h.reg.nonneg)
  rw [Profile.inf_apply, Profile.zero_apply,
    ← th.cap.reg.atLevel.down_resTime, ← h.reg.atLevel.down_resTime]
  by_cases hz : p.down F (F.resTime z) = 0
  · exact (min_le_left ..).trans hz.le
  exact (min_le_right ..).trans (hd (th.region hz)).le

lemma Test.sep (t : Test F) : ∀ᶠ d in 𝓝[>] 0, pip F d ⊓ t.p = 0 := by
  filter_upwards [t.center.sep, eventually_pos] with d hd pos
  exact hd _ (pip_thin pos)

lemma view_nonneg (hq : q.Regular F) (x : F.Time) : 0 ≤ view q x :=
  fun _ => mul_nonneg (hq.nonneg _) x.R_pos.le

lemma view_meas (q : Profile) (x : F.Time) : Measurable (view q x) :=
  ((q.measurable_down F).comp (by fun_prop : Measurable (x * ·))).mul_const _

lemma Center.control (h : Center q x) :
    ∃ J : Set F.Time, Good J ∧ ∃ b : ℝ, ∀ᶠ z in 𝓝 x,
      support (view q z) ⊆ J ∧ ∀ y, view q z y ≤ b := by
  have c := h.reg.compact.hasCompactSupport_down F
  obtain ⟨K,cp,int,sub⟩ := exists_compact_subset c.isClosed.isOpen_compl
    (notMem_tsupport_iff_eventuallyEq.mpr h.quiet)
  have g : Good (K⁻¹ * tsupport (q.down F)) :=
    ⟨cp.inv.mul c, fun w => (one_mem_inv_mul_iff.mp w)
      (disjoint_left.mpr fun _ hx hy => sub hy hx)⟩
  obtain ⟨r,hr⟩ := cp.bddAbove_image TimeType.continuous_R.continuousOn
  obtain ⟨b,hb⟩ := q.bounded
  refine ⟨_,g,b*r,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp int] with z hz
  refine ⟨fun y hy => ⟨z⁻¹,inv_mem_inv.mpr hz,z*y, subset_closure
    (left_ne_zero_of_mul hy), inv_mul_cancel_left ..⟩,
    fun _ => mul_le_mul ((le_abs_self _).trans (hb _)) (hr ⟨_,hz,rfl⟩)
      z.R_pos.le ((abs_nonneg _).trans (hb 1))⟩

lemma Center.high (h : Center q x) : High (view q x) := by
  obtain ⟨J,g,b,w⟩ := h.control
  refine ⟨view_nonneg h.reg x, view_meas q x, g.tsupp w.self_of_nhds.1,
    ⟨_,w.self_of_nhds.2⟩,?_⟩
  filter_upwards [h.cont] with y c
  have s : ContinuousAt (fun z => q.down F (x*z)) y :=
    c.comp (continuousAt_const.mul continuousAt_id)
  exact (s.mul continuousAt_const).upperSemicontinuousAt

/-- Potential against a part of the total displacement measure. -/
def pred (ρ : Measure F.Time) (q : Profile) (x : F.Time) :=
  ∫ y, view q x y ∂ρ

lemma pred_nn (hq : q.Regular F) (x : F.Time) : 0 ≤ pred ρ q x :=
  integral_nonneg (view_nonneg hq x)

lemma Center.pred_cont (h : Center q x) (le : ρ ≤ gammaTotal F) :
    ContinuousAt (pred ρ q) x := by
  obtain ⟨J,g,b,w⟩ := h.control
  have i := ((integrable_indicator_iff g.meas).mpr (integrableOn_const
    (C := b) g.finite)).mono_measure le
  refine continuousAt_of_dominated
    (.of_forall fun z => (view_meas q z).aestronglyMeasurable) ?_ i ?_
  · filter_upwards [w] with z hz
    refine .of_forall fun y => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ _ from view_nonneg h.reg z y)]
    by_cases m : y ∈ J
    · rw [indicator_of_mem m]; exact hz.2 y
    · rw [indicator_of_notMem m]
      exact le_of_eq (not_not.mp fun ne => m (hz.1 ne))
  · filter_upwards [h.cont.filter_mono (ae_mono le)] with y c
    have s : ContinuousAt (fun z => q.down F (z*y)) x :=
      ContinuousAt.comp (f := fun z => z*y) c (continuousAt_id.mul continuousAt_const)
    exact s.mul TimeType.continuous_R.continuousAt

/-- Predicted contact length against a part of the displacement measure. -/
def bill (ρ : Measure F.Time) (p q : Profile) :=
  ∫ x, p.down F x * pred ρ q x

lemma slot_kernel (hp : p.Regular F) (hq : q.Regular F) (hd : p ⊓ q = 0)
    (le : ρ ≤ gammaTotal F) :
    Integrable (kernel F p q) (volume.prod ρ) := by
  have := Measure.sigmaFinite_of_le _ le
  exact (hp.phase.off_diagonal hq.phase (sep_ae hd)).1.mono_measure
    (Measure.prod_mono le_rfl le)

lemma slot_integral (ρ : Measure F.Time) (p q : Profile) :
    (fun x => p.down F x * pred ρ q x) =
      (fun x => ∫ y, kernel F p q (x,y) ∂ρ) := by
  ext
  rw [pred, ← integral_const_mul]
  congr 1
  ext
  simp only [view,kernel]
  ring

lemma pred_slot (hp : p.Regular F) (hq : q.Regular F) (hd : p ⊓ q = 0)
    (le : ρ ≤ gammaTotal F) : Integrable (fun x => p.down F x * pred ρ q x) := by
  have := Measure.sigmaFinite_of_le _ le
  rw [slot_integral]
  exact (slot_kernel hp hq hd le).integral_prod_left

lemma bill_slot (hp : p.Regular F) (hq : q.Regular F) (hd : p ⊓ q = 0)
    (le : ρ ≤ gammaTotal F) : bill ρ p q = ∫ z, kernel F p q z ∂volume.prod ρ := by
  have := Measure.sigmaFinite_of_le _ le
  rw [bill, slot_integral, integral_prod _ (slot_kernel hp hq hd le)]

lemma bill_total (hp : p.Regular F) (hq : q.Regular F) (hd : p ⊓ q = 0) :
    bill (gammaTotal F) p q = p.contact q :=
  (bill_slot hp hq hd le_rfl).trans
    (hp.phase.off_diagonal hq.phase (sep_ae hd)).2.symm

lemma Center.price (h : Center q x) (le : ρ ≤ gammaTotal F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] 0, ∀ p, Thin p x d →
      |bill ρ p q - p.mu * pred ρ q x| ≤ p.mu * ε := by
  have near : {y | |pred ρ q y - pred ρ q x| ≤ ε} ∈ 𝓝 x :=
    (h.pred_cont le) (Metric.closedBall_mem_nhds _ he)
  filter_upwards [tube_le_nhds near, h.sep] with d low sep p th
  rw [bill, th.cap.reg.atLevel.mu_eq, ← integral_mul_const, ← integral_mul_const,
    ← integral_sub (pred_slot th.cap.reg h.reg (sep p th) le)
      ((p.integrable_down F).mul_const _), ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((p.integrable_down F).mul_const _)
  refine .of_forall fun z => ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (th.cap.down_nn z)]
  by_cases n : p.down F z = 0
  · simp [n]
  exact mul_le_mul_of_nonneg_left (low (th.region n)) (th.cap.down_nn z)

lemma Center.price_total (h : Center q x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] 0, ∀ p, Thin p x d →
      |p.contact q - p.mu * pred (gammaTotal F) q x| ≤ p.mu * ε := by
  filter_upwards [h.sep, h.price le_rfl he] with d hd hp p th
  rw [← bill_total th.cap.reg h.reg (hd p th)]
  exact hp p th

lemma Test.lim_price (t : Test F) (le : ρ ≤ gammaTotal F) :
    Tendsto (fun d => bill ρ (pip F d) t.p / (pip F d).mu)
      (𝓝[>] 0) (𝓝 (∫ y, t.f y ∂ρ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_pos, t.center.price le (half_pos he)] with d hd h
  specialize h _ (pip_thin hd)
  rw [pred,view_one] at h
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [Real.dist_eq, div_sub' (pip_pos hd).ne', abs_div, abs_of_pos (pip_pos hd),
    div_le_iff₀' (pip_pos hd)]
  exact h

lemma Test.price (t : Test F) :
    Tendsto (fun d => (pip F d).contact t.p / (pip F d).mu)
      (𝓝[>] 0) (𝓝 (∫ y, t.f y ∂(gammaTotal F))) := by
  refine (t.lim_price le_rfl).congr' ?_
  filter_upwards [eventually_pos, t.sep] with d hd sep
  rw [bill_total (pip_cap hd).reg t.reg sep]


/-! ### Inversion by event prices -/

open scoped ENNReal

def reverse (ρ : Measure F.Time) :=
  (ρ.withDensity (fun x => ENNReal.ofReal x⁻¹.R)).map (·⁻¹)

lemma reverse_integral (ρ : Measure F.Time) {f : F.Time → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂reverse ρ = ∫⁻ x, ENNReal.ofReal x⁻¹.R * f x⁻¹ ∂ρ := by
  rw [reverse, lintegral_map hf measurable_inv]
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hf.comp measurable_inv)

lemma reverse_le (h : ρ ≤ gammaTotal F) : reverse ρ ≤ gammaTotal F := by
  apply Measure.le_iff.mpr
  intro s hs
  let f : F.Time → ℝ≥0∞ := s.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hs
  suffices ∫⁻ x, f x ∂reverse ρ ≤ ∫⁻ x, f x ∂(gammaTotal F) by
    simpa [f,lintegral_indicator hs]
  rw [reverse_integral _ hf]
  refine (lintegral_mono' h le_rfl).trans_eq ?_
  rw [lintegral_gammaTotal,lintegral_gammaTotal]
  simp only [lintegral_gamma_inv F _ hf]

private lemma bill_wave (hp : p.Regular F) (hq : q.Regular F) (hd : p ⊓ q = 0)
    (le : ρ ≤ gammaTotal F) :
    ENNReal.ofReal (bill ρ p q) = ∫⁻ y, ENNReal.ofReal (wave F p q y) ∂ρ := by
  have := Measure.sigmaFinite_of_le _ le
  have i := slot_kernel hp hq hd le
  rw [bill_slot hp hq hd le, integral_prod_symm _ i,
    ofReal_integral_eq_lintegral_ofReal i.integral_prod_right
      (.of_forall fun _ => integral_nonneg (fun _ => kernel_nonneg hp.nonneg hq.nonneg _))]
  rfl

lemma bill_nn (hp : p.Regular F) (hq : q.Regular F) : 0 ≤ bill ρ p q :=
  integral_nonneg (fun _ => mul_nonneg (hp.nonneg _) (pred_nn hq _))

lemma bill_reverse (hp : p.Regular F) (hq : q.Regular F) (hd : p ⊓ q = 0)
    (le : ρ ≤ gammaTotal F) :
    bill (reverse ρ) p q = bill ρ q p := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (bill_nn hp hq) (bill_nn hq hp),
    bill_wave hp hq hd (reverse_le le), bill_wave hq hp (by rwa [inf_comm]) le,
    reverse_integral _ Off.measurable_wave.ennreal_ofReal]
  exact lintegral_congr fun x => by
    rw [← ENNReal.ofReal_mul x⁻¹.R_pos.le, Off.wave_inv, TimeType.inv_R,
      inv_mul_cancel_left₀ x.R_pos.ne']

lemma lim_integral {f : F.Time → ℝ} (h : High f) {t : ℕ → Test F}
    (lim : Tendsto (fun n => (t n).cls) atTop (𝓝 h.cls))
    (le : ρ ≤ gammaTotal F) :
    Tendsto (fun n => ∫ y, (t n).f y ∂ρ) atTop (𝓝 (∫ y, f y ∂ρ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at lim ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim
  rw [dist_eq_norm, ← integral_sub' ((t n).high.integrable.mono_measure le)
    (h.integrable.mono_measure le), Test.cls,High.cls,High.cls,distL]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs,Pi.sub_apply]
  exact integral_mono_measure le (.of_forall fun _ => abs_nonneg _)
    ((t n).high.integrable.sub h.integrable).abs

lemma ext_bill {σ : Measure F.Time} (h : ρ ≤ gammaTotal F) (k : σ ≤ gammaTotal F)
    (eq : ∀ p q, Profile.Regular F p → Profile.Regular F q → p ⊓ q = 0 →
      bill ρ p q = bill σ p q) :
    ρ = σ := by
  have test (t : Test F) : (∫ y, t.f y ∂ρ) = ∫ y, t.f y ∂σ := by
    refine tendsto_nhds_unique ((t.lim_price h).congr' ?_) (t.lim_price k)
    filter_upwards [eventually_pos,t.sep] with d hd sep
    rw [eq _ _ (pip_cap hd).reg t.reg sep]
  have both {f : F.Time → ℝ} (g : High f) : (∫ y, f y ∂ρ) = ∫ y, f y ∂σ := by
    obtain ⟨t,_,lim⟩ := g.approx
    exact tendsto_nhds_unique ((lim_integral g lim h).congr fun n => test _) (lim_integral g lim k)
  have := Measure.sigmaFinite_of_le _ h
  have := Measure.sigmaFinite_of_le _ k
  ext s hs
  rw [← measure_sdiff_null (Measure.absolutelyContinuous_of_le h (gammaTotal_one F)),
    ← measure_sdiff_null (Measure.absolutelyContinuous_of_le k (gammaTotal_one F))]
  have m := hs.diff (measurableSet_singleton 1)
  rw [m.measure_eq_iSup_isCompact ρ,m.measure_eq_iSup_isCompact σ]
  refine iSup_congr fun J => iSup_congr fun sub => iSup_congr fun cp => ?_
  have good : Good J := ⟨cp,fun j => (sub j).2 rfl⟩
  have fin := lt_top_iff_ne_top.mpr good.finite
  rw [← ENNReal.toReal_eq_toReal_iff' ((h J).trans_lt fin).ne ((k J).trans_lt fin).ne]
  simpa [integral_indicator good.meas, Measure.real] using both (good.high zero_le_one)

lemma inversion (le : ρ ≤ gammaTotal F)
    (sym : ∀ p q, Profile.Regular F p → Profile.Regular F q → p ⊓ q = 0 →
      bill ρ p q = bill ρ q p) :
    reverse ρ = ρ :=
  ext_bill (reverse_le le) le fun p q hp hq hd =>
    (bill_reverse hp hq hd le).trans (sym p q hp hq hd).symm

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
