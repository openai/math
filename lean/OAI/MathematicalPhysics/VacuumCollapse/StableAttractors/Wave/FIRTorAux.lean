module

public import Mathlib.MeasureTheory.Integral.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRTorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea

/-!
# Delayed feedback on the torus

Solving with feedback by Picard iteration with finite termination (see Nilpotence).
All estimates uniform given uniform bounds on the free evolution, coefficients
of the channels, number of channels and time interval length. In particular
the strict delays need **not** be uniform.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology ComplexConjugate

variable {ι : Type} [Fintype ι]

namespace FIR

theorem fcr_bd {d : ℕ} {f : X d → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ cube d, ‖f x‖ ≤ C) :
    (tor d).Bd 0 (fcr f) C := by
  have hm := memLp_μ hf 2
  apply (has_fcr hm).bd.mono
  rw [norm_fcr hm]
  refine Real.sqrt_le_iff.mpr ⟨hC, ?_⟩
  have hp : ∀ᵐ x ∂μ d, f x ^ 2 ≤ C ^ 2 :=
    (ae_cube d).mono fun x hx => sq_le_sq' (abs_le.mp (hb x hx)).1 (abs_le.mp (hb x hx)).2
  simpa using integral_mono_ae (integrable_μ (hf.pow 2)) (integrable_const _) hp

theorem fcr_sub {d : ℕ} {f g : X d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    fcr (fun x => f x - g x) = fcr f - fcr g := by
  unfold fcr
  simp only [Complex.ofReal_sub]
  exact fc_sub (integrable_μ (Complex.continuous_ofReal.comp hf))
    (integrable_μ (Complex.continuous_ofReal.comp hg))

section
variable {E : Type} [NormedAddCommGroup E] {f : X 4 → E} {t u r : ℝ}

theorem slice_cont (hf : ContinuousOn f {x | x 0 ∈ Icc t u}) (hr : r ∈ Icc t u) :
    Continuous (slice f r) :=
  hf.comp_continuous (X.continuous_cons.comp (continuous_const.prodMk continuous_id))
    (fun _ => by simpa)

theorem slice_ev (hf : ContinuousOn f {x | x 0 ∈ Icc t u}) (hr : r ∈ Icc t u)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[Icc t u] r, ∀ x ∈ cube 3, ‖slice f p x - slice f r x‖ ≤ ε := by
  have hc := hf.comp (X.continuous_cons (d := 3)).continuousOn
    (s := Icc t u ×ˢ closure (cube 3)) (fun x hx => by simpa using hx.1)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isBounded_cube 3).isCompact_closure).uniformContinuousOn_of_continuous hc)
    ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r hδ)]
    with p hp hpδ x hx
  rw [← dist_eq_norm]
  exact (h (p, x) ⟨hp, subset_closure hx⟩ (r, x) ⟨hr, subset_closure hx⟩
    (by simpa [Prod.dist_eq] using Metric.mem_ball.mp hpδ)).le
end

/-! ## Single-slice sensor functional -/

abbrev Sensor (ι : Type) := X 3 → Option (Fin 4) → ι → ℝ

/-- A slice integrand in `LF.reading` (as in `sense`, but on the single slice). -/
def test (q : Sensor ι) (x : State ι) : ℂ :=
  (cvol 3)⁻¹ • ∑ j, ∑ i, pair (x.jet j i) (fcr fun y => q y j i)

variable {p q : Sensor ι} {x y : State ι} {s r C t u : ℝ}

omit [Fintype ι] in
theorem coord_cont (hq : Continuous q) (j) (i) : Continuous fun y => q y j i :=
  (continuous_apply i).comp ((continuous_apply j).comp hq)

theorem compat_jet (hq : Continuous q) (hs : 1 ≤ s) (hx : (Y ι).Has s x) (j) (i) :
    Compat (x.jet j i) (fcr fun y => q y j i) :=
  ((Y.op_jet s j i).has hx).compat (has_fcr (memLp_μ (coord_cont hq j i) 2)) (by linarith only [hs])

theorem test_add (hq : Continuous q) (hs : 1 ≤ s) (hx : (Y ι).Has s x)
    (hy : (Y ι).Has s y) : test q (x + y) = test q x + test q y := by
  have he (j) (i) : (x + y).jet j i = x.jet j i + y.jet j i := (Y.op_jet s j i).add hx hy
  simp only [test, he, Torus.add_pair (compat_jet hq hs hx _ _) (compat_jet hq hs hy _ _),
    Finset.sum_add_distrib, smul_add]

theorem test_smul (q : Sensor ι) (hx : (Y ι).Has s x) (z : ℂ) :
    test q (z • x) = z • test q x := by
  have he (j) (i) : (z • x).jet j i = z • x.jet j i := (Y.op_jet s j i).smul z hx
  simp only [test, he, Torus.smul_pair, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem sub_test (hp : Continuous p) (hq : Continuous q) (hs : 1 ≤ s)
    (hx : (Y ι).Has s x) : test (p - q) x = test p x - test q x := by
  simp only [test, Pi.sub_apply, fcr_sub (coord_cont hp _ _) (coord_cont hq _ _),
    Torus.pair_sub (compat_jet hp hs hx _ _) (compat_jet hq hs hx _ _),
    Finset.sum_sub_distrib, smul_sub]

theorem zero_test (x : State ι) : test 0 x = 0 := by
  simp [test, fcr, fc_zero, Torus.pair_zero]

theorem conj_test (q : Sensor ι) (x : State ι) :
    conj (test q x) = test q ((Y ι).bar x) := by
  have he (j) (i) : conjD (x.jet j i) = ((Y ι).bar x).jet j i := by
    cases j with
    | none => rfl
    | some j =>
      induction j using Fin.cases with
      | zero => rfl
      | succ k =>
        simp only [State.jet, Fin.cases_succ, conjD_dp]
        rfl
  simp [test, Complex.real_smul, conj_pair, conjD_fcr, he]

def sensorCost (ι : Type) [Fintype ι] : ℝ :=
  (cvol 3)⁻¹ * Fintype.card (Option (Fin 4)) * Fintype.card ι

theorem sensorCost_nn : 0 ≤ sensorCost ι := by
  have := cvol_pos 3
  unfold sensorCost
  positivity

theorem test_le (hq : Continuous q) (hs : 1 ≤ s) (hx : (Y ι).Bd s x r)
    (hb : ∀ y ∈ cube 3, ‖q y‖ ≤ C) :
    ‖test q x‖ ≤ sensorCost ι * C * r := by
  have hv := (inv_pos.mpr (cvol_pos 3)).le
  have hC := (norm_nonneg _).trans (hb 0 (mem_cube_of_lt (by simp [Real.pi_pos])))
  have ht (j) (i) : ‖pair (x.jet j i) (fcr fun y => q y j i)‖ ≤ r * C :=
    (hx.jet j i).tor_pair_le ((fcr_bd (coord_cont hq j i) hC (fun y hy =>
      (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (hb y hy)))).lower (by linarith only [hs]))
  unfold test
  rw [norm_smul, Real.norm_of_nonneg hv]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (fun j _ =>
    norm_sum_le_of_le _ fun i _ => ht j i)) hv).trans ?_
  simp only [sensorCost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The slice integrand as a functional on the Hilbert space. -/
def listen (s : ℝ) (q : Sensor ι) : (Y ι).Space s →L[ℂ] ℂ :=
  Classical.epsilon fun f => ∀ x, f x = test q x.val

theorem listen_apply (hq : Continuous q) (hs : 1 ≤ s) (x) :
    listen s q x = test q x.val := by
  let f : (Y ι).Space s →ₗ[ℂ] ℂ :=
    { toFun := fun x => test q x.val
      map_add' := fun x y => test_add hq hs x.property y.property
      map_smul' := fun z x => test_smul _ x.property z }
  obtain ⟨C, hC⟩ := (isBounded_cube 3).isCompact_closure.exists_bound_of_continuousOn
    hq.continuousOn
  let g := f.mkContinuous (sensorCost ι * C) fun y =>
    test_le hq hs y.property.bd (fun _ h => hC _ (subset_closure h))
  have ex : ∃ g : (Y ι).Space s →L[ℂ] ℂ, ∀ x, g x = test q x.val := ⟨g, fun _ => rfl⟩
  exact Classical.epsilon_spec ex x

theorem dist_listen (hp : Continuous p) (hq : Continuous q) (hs : 1 ≤ s)
    (hC : 0 ≤ C) (hb : ∀ y ∈ cube 3, ‖p y - q y‖ ≤ C) :
    dist (listen s p) (listen s q) ≤ sensorCost ι * C := by
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg sensorCost_nn hC) fun x => ?_
  rw [sub_apply, listen_apply hp hs, listen_apply hq hs,
    ← sub_test hp hq hs x.property]
  exact test_le (hp.sub hq) hs x.property.bd hb

end FIR
open FIR

namespace LF.TorValid

variable {s r C t u : ℝ} {f : LF ι} {g h : ℝ → State ι}
variable (hf : f.TorValid t u s)
include hf

theorem cont_listen (hs : 1 ≤ s) :
    ContinuousOn (fun r => listen s (slice f.sensor r)) (Icc t u) := by
  intro r hr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (sensorCost ι)
  filter_upwards [self_mem_nhdsWithin, slice_ev hf.sensorCont hr hδ] with p hp he
  exact (dist_listen (slice_cont hf.sensorCont hp) (slice_cont hf.sensorCont hr)
    hs hδ.le he).trans_lt h

theorem integrable_sense (hs : 1 ≤ s) (hh : (Y ι).ContOn s h (Icc t u)) :
    IntegrableOn (fun r => sense f.sensor r (h r)) (Icc t u) := by
  refine ContinuousOn.integrableOn_Icc (((hf.cont_listen hs).clm_apply hh.pack).congr ?_)
  intro r hr
  beta_reduce
  rw [listen_apply (slice_cont hf.sensorCont hr) hs, (hh.has hr).pack_val]
  rfl

theorem reading_le (hs : 1 ≤ s) (htu : t ≤ u) (hd : u - t ≤ C)
    (hb : ∀ x : X 4, x 0 ∈ Icc t u → ‖f.sensor x‖ ≤ C)
    (hh : ∀ p ∈ Icc t u, (Y ι).Bd s (h p) r) :
    ‖f.reading t u h‖ ≤ ((sensorCost ι * C) * C) * r := by
  have cn := (sub_nonneg.mpr htu).trans hd
  have hr := (hh t (left_mem_Icc.mpr htu)).nonneg
  have hsense p (hp : p ∈ Icc t u) : ‖sense f.sensor p (h p)‖ ≤ sensorCost ι * C * r :=
    test_le (slice_cont hf.sensorCont hp) hs (hh p hp) (fun _ _ => hb _ (by simpa))
  unfold LF.reading
  apply (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hsense).trans
  rw [Real.volume_real_Icc_of_le htu, mul_right_comm (sensorCost ι * C)]
  gcongr
  exact mul_nonneg sensorCost_nn cn

theorem reading_add (hs : 1 ≤ s) (hh : (Y ι).ContOn s h (Icc t u))
    (hg : (Y ι).ContOn s g (Icc t u)) :
    f.reading t u (h + g) = f.reading t u h + f.reading t u g := by
  unfold LF.reading
  rw [← integral_add (hf.integrable_sense hs hh) (hf.integrable_sense hs hg)]
  exact setIntegral_congr_fun measurableSet_Icc fun r hr =>
    test_add (slice_cont hf.sensorCont hr) hs (hh.has hr) (hg.has hr)

end LF.TorValid

namespace LF
variable {s r t u : ℝ} {g h : ℝ → State ι}

theorem reading_smul (f : LF ι) (hh : (Y ι).ContOn s h (Icc t u)) (z : ℂ) :
    f.reading t u (z • h) = z • f.reading t u h := by
  unfold reading
  rw [← integral_smul]
  exact setIntegral_congr_fun measurableSet_Icc fun r hr =>
    test_smul (slice f.sensor r) (hh.has hr) z

theorem conj_reading (f : LF ι) (t u : ℝ) (h : ℝ → State ι) :
    conj (f.reading t u h) = f.reading t u (fun r => (Y ι).bar (h r)) := by
  unfold reading
  rw [← integral_conj]
  exact setIntegral_congr_fun measurableSet_Icc fun r _ => conj_test (slice f.sensor r) _

theorem reading_congr (f : LF ι)
    (hh : ∀ r ∈ Icc t u, slice f.sensor r ≠ 0 → h r = g r) :
    f.reading t u h = f.reading t u g := by
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  change test (slice f.sensor r) (h r) = test _ (g r)
  by_cases e : slice f.sensor r = 0
  · rw [e, zero_test, zero_test]
  · rw [hh r hr e]
end LF

/-! ## Conversely, loading a source -/
namespace FIR

def loadV (v : X 3 → ι → ℝ) : State ι :=
  (0, fun i => fcr fun y => v y i)

variable {v w : X 3 → ι → ℝ} {s r : ℝ}

theorem bd_loadV (h : Torus.Bd (s - 1) v r) :
    (Y ι).Bd s (loadV v) (2 * Fintype.card ι * r) := by
  refine Y.bd (fun _ => ((tor 3).bd_zero _).mono h.nonneg) fun i => ?_
  let p : (ι → ℝ) →L[ℝ] ℝ := .proj i
  have hp : ‖p‖ ≤ 1 := p.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact norm_le_pi_norm x i
  exact (h.proj p).mono (mul_le_of_le_one_left h.nonneg hp)

theorem bd_loadV_low (h : Continuous v) (hr : 0 ≤ r) (hb : ∀ y ∈ cube 3, ‖v y‖ ≤ r) :
    (Y ι).Bd 1 (loadV v) (2 * Fintype.card ι * r) := by
  refine Y.bd (fun _ => ((tor 3).bd_zero _).mono hr) fun i => ?_
  rw [sub_self]
  exact fcr_bd ((continuous_apply i).comp h) hr fun y hy => (norm_le_pi_norm _ i).trans (hb y hy)

omit [Fintype ι] in
theorem loadV_zero : loadV (ι := ι) 0 = 0 := by
  exact Prod.ext rfl (funext fun i => by simp [loadV, fcr, fc_zero])

omit [Fintype ι] in
theorem loadV_sub (hv : Continuous v) (hw : Continuous w) :
    loadV (v - w) = loadV v - loadV w :=
  Prod.ext (sub_self _).symm (funext fun i =>
    fcr_sub ((continuous_apply i).comp hv) ((continuous_apply i).comp hw))

theorem bar_loadV (v : X 3 → ι → ℝ) : (Y ι).bar (loadV v) = loadV v :=
  Prod.ext (funext fun _ => (tor 3).bar_zero) (funext fun _ => conjD_fcr _)

variable {p : X 4 → ι → ℝ} {t u : ℝ}

theorem cont_load (hp : ContinuousOn p {x | x 0 ∈ Icc t u}) :
    (Y ι).ContOn 1 (LF.load p) (Icc t u) := by
  have hs r (hr : r ∈ Icc t u) : (Y ι).Has 1 (LF.load p r) := by
    refine Y.has_iff.mpr ⟨fun _ => (tor 3).has_zero _, fun i => ?_⟩
    rw [sub_self]
    exact has_fcr (memLp_μ ((continuous_apply i).comp (slice_cont hp hr)) 2)
  intro r hr
  refine ⟨hs r hr, eventually_mem_nhdsWithin.mono (fun q hq => hs q hq), ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (2 * Fintype.card ι)
  filter_upwards [self_mem_nhdsWithin, slice_ev hp hr hδ] with q hq he
  rw [dist_zero_right, Real.norm_of_nonneg ((Y ι).norm_nonneg ..)]
  change (Y ι).norm 1 (loadV (slice p q) - loadV (slice p r)) < ε
  rw [← loadV_sub (slice_cont hp hq) (slice_cont hp hr)]
  exact (bd_loadV_low ((slice_cont hp hq).sub (slice_cont hp hr)) hδ.le he).norm_le.trans_lt h

theorem mass_of_cont_low {p : ℝ → State ι} (htu : t ≤ u)
    (hp : (Y ι).ContOn 1 p (Icc t u)) (hb : ∀ q ∈ Icc t u, (Y ι).Bd s (p q) r) :
    (Y ι).Mass s p (volume.restrict (Icc t u)) ((u - t) * r) := by
  have hm : (Y ι).Mble s p (volume.restrict (Icc t u)) :=
    ⟨(ae_restrict_mem measurableSet_Icc).mono fun _ h => (hb _ h).has,
      (hp.mble measurableSet_Icc).meas⟩
  simpa [Real.volume_real_Icc_of_le htu] using hm.mass (integrable_const r)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ h => (hb _ h).norm_le)

theorem mass_load (htu : t ≤ u) (hp : ContinuousOn p {x | x 0 ∈ Icc t u})
    (hb : ∀ q ∈ Icc t u, Torus.Bd (s - 1) (slice p q) r) :
    (Y ι).Mass s (LF.load p) (volume.restrict (Icc t u))
      ((u - t) * (2 * Fintype.card ι * r)) :=
  mass_of_cont_low htu (cont_load hp) fun q hq => bd_loadV (hb q hq)

theorem sum_list {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
  rfl

end FIR

variable {t u s r : ℝ}

theorem LF.TorValid.intble_load {f : LF ι} (hf : f.TorValid t u s) (htu : t ≤ u) :
    (Y ι).Intble s (load f.act) (volume.restrict (Icc t u)) := by
  obtain ⟨_, hb⟩ := hf.actSlices
  exact (mass_load htu hf.actCont hb).intble

namespace LinearBlock

abbrev Index (b : LinearBlock ι) := Fin b.channels.length
def chan (b : LinearBlock ι) (i : b.Index) := b.channels.get i

omit [Fintype ι] in
theorem chan_mem (b : LinearBlock ι) (i : b.Index) : b.chan i ∈ b.channels :=
  List.get_mem _ _

variable {b : LinearBlock ι} {g h : ℝ → State ι}

theorem feed_sum :
    b.feed t u h = ∑ i, (b.chan i).reading t u h • LF.load (b.chan i).act :=
  sum_list _ _

theorem feed_apply :
    b.feed t u h r = ∑ i, (b.chan i).reading t u h • LF.load (b.chan i).act r := by
  rw [feed_sum, Finset.sum_apply]
  rfl

theorem feed_smul (b : LinearBlock ι) (hh : (Y ι).ContOn s h (Icc t u)) (z : ℂ) :
    b.feed t u (z • h) = z • b.feed t u h := by
  simp only [feed_sum, LF.reading_smul _ hh z, smul_assoc, Finset.smul_sum]

theorem bar_feed :
    (Y ι).bar (b.feed t u h r) = b.feed t u (fun r => (Y ι).bar (h r)) r := by
  rw [feed_apply, feed_apply, HScale.bar_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HScale.bar_smul, LF.conj_reading,
    show (Y ι).bar (LF.load _ r) = LF.load _ r from bar_loadV _]

theorem feed_congr (hb : EqOn h g (Icc t u)) : b.feed t u h = b.feed t u g := by
  rw [feed_sum, feed_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(b.chan i).reading_congr (fun _ hr _ => hb hr)]

namespace TorValid

variable (hb : b.TorValid t u s)
include hb

theorem chan (i : b.Index) : (b.chan i).TorValid t u s :=
  hb.channels _ (b.chan_mem i)

theorem feed_int (h : ℝ → State ι) :
    (Y ι).Intble s (b.feed t u h) (volume.restrict (Icc t u)) := by
  rw [feed_sum]
  refine Finset.sum_induction _ (fun g => (Y ι).Intble s g (volume.restrict (Icc t u)))
    (fun _ _ hx hy => hx.add hy) ((Y ι).intble_zero _ _) ?_
  exact fun i _ => ((hb.chan i).intble_load hb.le).smul _

theorem feed_cont (h : ℝ → State ι) :
    (Y ι).ContOn 1 (b.feed t u h) (Icc t u) := by
  rw [feed_sum]
  refine Finset.sum_induction _ (fun g => (Y ι).ContOn 1 g (Icc t u))
    (fun _ _ hx hy => hx.add hy) (fun _ _ => ((Y ι).has_zero _).lim_const) ?_
  exact fun i _ => (cont_load (hb.chan i).actCont).smul continuousOn_const

theorem feed_add (hh : (Y ι).ContOn s h (Icc t u)) (hg : (Y ι).ContOn s g (Icc t u)) :
    b.feed t u (h + g) = b.feed t u h + b.feed t u g := by
  simp only [feed_sum, (hb.chan _).reading_add hb.level hh hg, add_smul, Finset.sum_add_distrib]

theorem delay (i : b.Index) {p q : ℝ} (hp : p ∈ Icc t u)
    (hs : slice (b.chan i).sensor p ≠ 0)
    (hq : q ∈ Icc t u) (ha : LF.load (b.chan i).act q ≠ 0) : p < q := by
  have hac : slice (b.chan i).act q ≠ 0 := by
    intro h
    apply ha
    change loadV (slice _ q) = _
    rw [h, loadV_zero]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hac
  simpa using (hb.chan i).delay (X.cons p x) (X.cons q y) (by simpa) hx (by simpa) hy

end TorValid

/-! ## Nilpotence

The output at time `r` can only depend (via feedback) on the input at
times of strictly smaller rank, measured by number of channels that
may have acted up to the given time.
-/

def step (b : LinearBlock ι) (t u : ℝ) (x : State ι) (f h : ℝ → State ι) :=
  b.eqn.run .raw t x (f + b.feed t u h)

open Classical in
private def acted (b : LinearBlock ι) (t r : ℝ) : Finset b.Index :=
  Finset.univ.filter fun i => ∃ q ∈ Icc t r, LF.load (b.chan i).act q ≠ 0

variable {x y : State ι} {f : ℝ → State ι}

namespace TorValid
variable (hb : b.TorValid t u s)
include hb

private theorem finite_dependence (x : State ι) (f g h : ℝ → State ι) (n : ℕ)
    (hr : r ∈ Icc t u) (hn : (acted b t r).card < n) :
    (b.step t u x f)^[n] g r = (b.step t u x f)^[n] h r := by
  classical
  induction n generalizing r with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply LinearEq.run_congr
    rw [uIcc_of_le hr.1]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    rw [Pi.add_apply, Pi.add_apply, feed_apply, feed_apply, add_right_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hz : LF.load (b.chan i).act q = 0
    · rw [hz, smul_zero, smul_zero]
    refine congrArg (fun z : ℂ => z • LF.load (b.chan i).act q) ?_
    apply LF.reading_congr
    -- At an active sensor time p, all that can matter is the previous
    -- iterate at p. Channel i has acted by r but *not* by p.
    intro p hp hs
    apply ih hp
    have pq := hb.delay i hp hs (Icc_subset_Icc_right hr.2 hq) hz
    suffices acted b t p ⊂ acted b t r from
      (Finset.card_lt_card this).trans_le (Nat.le_of_lt_succ hn)
    constructor
    · intro j hj
      obtain ⟨hu, a, ha, hne⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr
        ⟨hu, a, Icc_subset_Icc_right (pq.le.trans hq.2) ha, hne⟩
    · intro hi
      have hir : i ∈ acted b t r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hz⟩
      obtain ⟨_, a, ha, hne⟩ := Finset.mem_filter.mp (hi hir)
      exact (hb.delay i hp hs (Icc_subset_Icc_right hp.2 ha) hne).not_ge ha.2

theorem eq_run (x : State ι) (f g : ℝ → State ι) :
    EqOn ((b.step t u x f)^[b.channels.length + 1] g) (b.run t u x f) (Icc t u) := by
  intro r hr
  apply hb.finite_dependence x f g 0 _ hr
  exact Nat.lt_succ_of_le (by simpa [Index] using Finset.card_le_univ (acted b t r))

theorem fixed (x : State ι) (f : ℝ → State ι) :
    EqOn (b.run t u x f) (b.step t u x f (b.run t u x f)) (Icc t u) := by
  have e := hb.eq_run x f (b.step t u x f 0)
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at e
  exact e.symm

theorem fixed_unique (he : EqOn h (b.step t u x f h) (Icc t u)) :
    EqOn h (b.run t u x f) (Icc t u) := by
  have e n : EqOn h ((b.step t u x f)^[n] h) (Icc t u) := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simpa only [step, ← feed_congr ih] using he
  exact (e _).trans (hb.eq_run x f h)

theorem left : t ∈ Icc t u := left_mem_Icc.mpr hb.le
theorem right : u ∈ Icc t u := right_mem_Icc.mpr hb.le

section
variable (hx : (Y ι).Has s x) (hf : (Y ι).Intble s f (volume.restrict (Icc t u)))
include hx hf

theorem cont :
    (Y ι).ContOn s (b.run t u x f) (Icc t u) :=
  (hb.eqn.cont_run hb.left hx (hf.add (hb.feed_int _))).congr (hb.fixed x f)

theorem solves : b.Solves t u (b.run t u x f) f := by
  refine HScale.Prim.congr (hb.eqn.solves_run hb.left hx (hf.add (hb.feed_int _)))
    ordConnected_Icc (hb.fixed x f) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  exact congrArg (fun y => b.eqn.gen .raw p y + _) (hb.fixed x f hp)

theorem add (hy : (Y ι).Has s y) (hg : (Y ι).Intble s g (volume.restrict (Icc t u))) :
    EqOn (b.run t u (x + y) (f + g)) (b.run t u x f + b.run t u y g) (Icc t u) := by
  refine (hb.fixed_unique ?_).symm
  intro p hp
  rw [Pi.add_apply]
  refine (congrArg₂ _ (hb.fixed x f hp) (hb.fixed y g hp)).trans ?_
  unfold step
  rw [hb.feed_add (hb.cont hx hf) (hb.cont hy hg), add_add_add_comm f g]
  exact (hb.eqn.run_add hb.left hp hx hy
    (hf.add (hb.feed_int _)) (hg.add (hb.feed_int _))).symm

theorem smul (z : ℂ) :
    EqOn (b.run t u (z • x) (z • f)) (z • b.run t u x f) (Icc t u) := by
  refine (hb.fixed_unique ?_).symm
  intro p hp
  refine (congrArg (z • ·) (hb.fixed x f hp)).trans ?_
  unfold step
  rw [feed_smul b (hb.cont hx hf), ← smul_add]
  exact (hb.eqn.run_smul hb.left hp z hx (hf.add (hb.feed_int _))).symm

theorem bar :
    EqOn (fun p => (Y ι).bar (b.run t u x f p))
      (b.run t u ((Y ι).bar x) (fun p => (Y ι).bar (f p))) (Icc t u) := by
  apply hb.fixed_unique
  intro p hp
  refine (congrArg (Y ι).bar (hb.fixed x f hp)).trans ?_
  unfold step
  rw [hb.eqn.bar_run hb.left hp hx (f := f + b.feed t u (b.run t u x f)) (hf.add (hb.feed_int _))]
  refine congrArg (fun g => b.eqn.run .raw t ((Y ι).bar x) g p) ?_
  funext
  simp only [Pi.add_apply, HScale.bar_add, bar_feed]

end
end TorValid

/-! ## Bounds -/

/-- Data for uniform estimates. -/
structure TorBounds (b : LinearBlock ι) (t u s C : ℝ) : Prop extends b.TorValid t u s where
  dur : u - t ≤ C
  op : ∀ r ∈ Icc t u, ∀ p ∈ Icc t r, (Y ι).Op s (Y ι) s (b.eqn.U .raw r p) C
  length : (b.channels.length : ℝ) ≤ C
  sensor : ∀ f ∈ b.channels, ∀ x : X 4, x 0 ∈ Icc t u → ‖f.sensor x‖ ≤ C
  act : ∀ f ∈ b.channels, ∀ r ∈ Icc t u, Torus.hnorm (s - 1) (slice f.act r) ≤ C

namespace TorBounds

variable {C : ℝ} (hb : b.TorBounds t u s C)

section
variable (ι)
def feedCost (C : ℝ) : ℝ :=
  C * (C * ((sensorCost ι * C * C) * (2 * Fintype.card ι * C)))

def iterCost (C : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => C * (1 + feedCost ι C * iterCost C n)

def cost (C : ℝ) := max 1 (iterCost ι C (⌈C⌉₊ + 1))

theorem cost_pos (C : ℝ) : 0 < cost ι C := lt_of_lt_of_le one_pos (le_max_left _ _)

end

include hb
theorem nn : 0 ≤ C := (sub_nonneg.mpr hb.le).trans hb.dur

theorem act_bd (i : b.Index) (hr : r ∈ Icc t u) :
    Torus.Bd (s - 1) (slice (b.chan i).act r) C := by
  obtain ⟨_, h⟩ := (hb.toTorValid.chan i).actSlices
  exact (h r hr).has.bd.mono (hb.act _ (b.chan_mem i) r hr)

theorem feed {R : ℝ} (hh : ∀ p ∈ Icc t u, (Y ι).Bd s (h p) R) :
    (Y ι).Mass s (b.feed t u h) (volume.restrict (Icc t u)) (feedCost ι C * R) := by
  let S := sensorCost ι * C * C
  let A := 2 * Fintype.card ι * C
  have C0 := hb.nn
  have sc := sensorCost_nn (ι := ι)
  have R0 := (hh t hb.toTorValid.left).nonneg
  have A0 : 0 ≤ A := by unfold A; positivity
  have S0 : 0 ≤ S := by unfold S; positivity
  have term_nn := mul_nonneg (mul_nonneg S0 R0) A0
  have he i := (hb.toTorValid.chan i).reading_le hb.level hb.le hb.dur
    (hb.sensor _ (b.chan_mem i)) hh
  have bd p (hp : p ∈ Icc t u) : (Y ι).Bd s (b.feed t u h p) (C * ((S * R) * A)) := by
    rw [feed_apply]
    refine (HScale.bd_sum (g := fun _ => (S * R) * A) fun i _ =>
      ((bd_loadV (hb.act_bd i hp)).smul _).mono (mul_le_mul_of_nonneg_right (he i) A0)).mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb.length term_nn
  apply (mass_of_cont_low hb.le (hb.toTorValid.feed_cont h) bd).mono
  change _ ≤ (C * (C * (S * A))) * R
  rw [mul_assoc C (C * (S * A)), mul_assoc C (S * A), mul_right_comm S A]
  exact mul_le_mul_of_nonneg_right hb.dur (mul_nonneg C0 term_nn)

theorem iterate {R F : ℝ} (hx : (Y ι).Bd s x R)
    (hf : (Y ι).Mass s f (volume.restrict (Icc t u)) F) (n : ℕ) :
    ∀ r ∈ Icc t u, (Y ι).Bd s ((b.step t u x f)^[n] 0 r) (iterCost ι C n * (R + F)) := by
  induction n with
  | zero => intro r hr; rw [iterCost, zero_mul]; exact (Y ι).bd_zero _
  | succ n ih =>
    intro r hr
    rw [Function.iterate_succ_apply', iterCost]
    refine (hb.eqn.bd_run hb.toTorValid.left hr (C := C) ?_ hx
      ((hf.add (hb.feed ih)).subset ?_)).mono ?_
    · rw [uIcc_of_le hr.1]; exact hb.op r hr
    · rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    · exact le_of_eq (by ring)

theorem run {R F : ℝ} (hx : (Y ι).Bd s x R)
    (hf : (Y ι).Mass s f (volume.restrict (Icc t u)) F) (hr : r ∈ Icc t u) :
    (Y ι).Bd s (b.run t u x f r) (cost ι C * (R + F)) := by
  have hl : b.channels.length ≤ ⌈C⌉₊ := by
    exact_mod_cast hb.length.trans (Nat.le_ceil C)
  -- Iterates stabilize from length + 1. So here too we may use the
  -- (possibly longer) uniform iteration count.
  have h : (b.step t u x f)^[⌈C⌉₊ + 1] 0 r = b.run t u x f r := by
    obtain ⟨m, he⟩ := Nat.exists_eq_add_of_le
      (show b.channels.length + 1 ≤ ⌈C⌉₊ + 1 from Nat.succ_le_succ hl)
    rw [he, Function.iterate_add_apply]
    exact hb.toTorValid.eq_run _ _ _ hr
  rw [← h]
  exact (hb.iterate hx hf _ r hr).mono (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (add_nonneg hx.nonneg hf.nonneg))

theorem op_run (hr : r ∈ Icc t u) :
    (Y ι).Op s (Y ι) s (fun x => b.run t u x 0 r) (cost ι C) := by
  have zi := (Y ι).intble_zero s (volume.restrict (Icc t u))
  constructor
  · intro x y hx hy
    simpa only [add_zero, Pi.add_apply] using hb.toTorValid.add hx zi hy zi hr
  · intro z x hx
    simpa only [smul_zero, Pi.smul_apply] using hb.toTorValid.smul hx zi z hr
  · intro x R hx
    have zm : (Y ι).Mass s 0 (volume.restrict (Icc t u)) 0 :=
      ⟨zi, by simp [HScale.lOne, HScale.norm_zero]⟩
    simpa only [add_zero] using hb.run hx zm hr

end TorBounds

theorem TorValid.eventually_bounds (hb : b.TorValid t u s) :
    ∀ᶠ C in atTop, b.TorBounds t u s C := by
  have sensor : ∀ᶠ C in atTop, ∀ f ∈ b.channels, ∀ x : X 4, x 0 ∈ Icc t u →
      ‖f.sensor x‖ ≤ C := by
    refine (eventually_all_finite b.channels.finite_toSet).mpr fun f hf => ?_
    have hv := hb.channels f hf
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := t) (b := u)).prod
      (isBounded_cube 3).isCompact_closure).exists_bound_of_continuousOn
      (hv.sensorCont.comp X.continuous_cons.continuousOn (fun x hx => by simpa using hx.1))
    filter_upwards [eventually_ge_atTop B, eventually_ge_atTop 0] with C hC hn x hx
    by_cases hz : f.sensor x = 0
    · simpa [hz]
    have := hB (x 0, x.tail) ⟨hx, subset_closure (interior_subset (hv.sensorSupp x hx hz))⟩
    exact le_trans (by simpa using this) hC
  have act : ∀ᶠ C in atTop, ∀ f ∈ b.channels, ∀ r ∈ Icc t u,
      Torus.hnorm (s - 1) (slice f.act r) ≤ C := by
    refine (eventually_all_finite b.channels.finite_toSet).mpr fun f hf => ?_
    obtain ⟨B, hB⟩ := (hb.channels f hf).actSlices
    exact (eventually_ge_atTop B).mono fun C hC r hr => (hB r hr).le.trans hC
  obtain ⟨B, hB⟩ := hb.eqn.op_U
  filter_upwards [sensor, act, eventually_ge_atTop B, eventually_ge_atTop (u - t),
    eventually_ge_atTop (b.channels.length : ℝ)] with C hs ha hc hd hl
  exact ⟨hb, hd, fun r hr p hp => (hB r hr p (Icc_subset_Icc_right hr.2 hp)).mono hc, hl, hs, ha⟩

end LinearBlock

/-! ## Classical reading -/

namespace FIR

variable {p v : X 4 → ι → ℝ}

theorem state_jet
    (hp : COn 1 p {x | x 0 ∈ Icc t u}) (hr : r ∈ Icc t u)
    (hper : Per (slice p r)) (j) (i) :
    (ofRealFields (slice p r) (slice v r)).jet j i =
      fcr (fun y => slice (jet p v) r y j i) := by
  cases j with
  | none => rfl
  | some j =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      unfold slice
      simp only [State.jet, jet, Fin.cases_succ]
      exact (fcr_slice_probe hper (fun y => hp (X.cons r y) hr) j (.proj i)).symm

abbrev Jet (ι : Type) := Option (Fin 4) → ι → ℝ
def dot (σ j : Jet ι) := ∑ k, ∑ i, σ k i * j k i

theorem jet_cont {D : Set (X 4)} (hp : COn 1 p D) (hv : ContinuousOn v D) :
    ContinuousOn (jet p v) D := by
  refine continuousOn_pi.mpr ?_
  intro j
  cases j with
  | none => exact hp.continuousOn
  | some j =>
    induction j using Fin.cases with
    | zero => exact hv
    | succ k =>
      simp only [jet, Fin.cases_succ]
      exact (hp.pd _ (l := 0) (by simp)).continuousOn

theorem dot_cont {D : Set (X 4)} {σ j : X 4 → Jet ι}
    (hs : ContinuousOn σ D) (hj : ContinuousOn j D) :
    ContinuousOn (fun x => dot (σ x) (j x)) D := by
  unfold dot
  fun_prop

theorem dot_zero (j : Jet ι) : dot 0 j = 0 := by simp [dot]

theorem integrable_dot {D : Set (X 4)} {σ j : X 4 → Jet ι}
    (hs : ContinuousOn σ D) (hj : ContinuousOn j D)
    (hc : HasCompactSupport σ) (hsupp : tsupport σ ⊆ D) :
    Integrable (fun x => dot (σ x) (j x)) := by
  have supp : Function.support (fun x => dot (σ x) (j x)) ⊆ tsupport σ :=
    fun x hx => subset_tsupport _ fun h => hx (by simp [h, dot_zero])
  exact (integrableOn_iff_integrable_of_support_subset supp).mp
    (((dot_cont hs hj).mono hsupp).integrableOn_compact hc)

theorem test_eq {x : State ι} {p q : Sensor ι} (hp : Continuous p) (hq : Continuous q)
    (he : ∀ j i, x.jet j i = fcr (fun y => p y j i)) :
    test q x = ∫ y in cube 3, (dot (q y) (p y) : ℂ) := by
  let W j i y := (q y j i : ℂ) * p y j i
  have wi j i : Integrable (W j i) (μ 3) :=
    integrable_μ ((Complex.continuous_ofReal.comp (coord_cont hq j i)).mul
      (Complex.continuous_ofReal.comp (coord_cont hp j i)))
  have wp j i : pair (x.jet j i) (fcr fun y => q y j i) = ∫ y, W j i y ∂μ 3 := by
    rw [he, Torus.pair_comm]
    exact pair_fc_fc
      (memLp_μ (Complex.continuous_ofReal.comp (coord_cont hq j i)) 2)
      (memLp_μ (Complex.continuous_ofReal.comp (coord_cont hp j i)) 2)
  have h : ∫ y, (dot (q y) (p y) : ℂ) ∂μ 3 =
      ∑ j, ∑ i, pair (x.jet j i) (fcr fun y => q y j i) := by
    simp only [dot, Complex.ofReal_sum, Complex.ofReal_mul, wp]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => wi j i)]
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i _ => wi j i
  rw [test, ← h, integral_μ, inv_smul_smul₀ (cvol_pos 3).ne']

/-- Identification with the classical spacetime reading. -/
theorem reading_eq {f : LF ι}
    (hs : Continuous f.sensor) (hc : HasCompactSupport f.sensor)
    (hsupp : tsupport f.sensor ⊆ cyl (interior (cube 3)) t u)
    (hp : COn 1 p {x | x 0 ∈ Icc t u})
    (hv : ContinuousOn v {x | x 0 ∈ Icc t u})
    (hper : ∀ r ∈ Icc t u, Per (slice p r)) :
    f.reading t u (fun r => ofRealFields (slice p r) (slice v r)) = f.read p v := by
  let d (x : X 4) : ℂ := dot (f.sensor x) (jet p v x)
  have hd : ((f.read p v : ℝ) : ℂ) = ∫ x, d x := integral_complex_ofReal.symm
  have hj := jet_cont hp hv
  have hi : Integrable d := (integrable_dot hs.continuousOn hj hc
    (fun _ h => (hsupp h).1)).ofReal
  have dz (r : ℝ) (y : X 3) (hr : ¬ (r ∈ Icc t u ∧ y ∈ cube 3)) :
      d (X.cons r y) = 0 := by
    have : f.sensor (X.cons r y) = 0 := by
      by_contra h
      obtain ⟨h1, h2⟩ : r ∈ Icc t u ∧ y ∈ interior (cube 3) := by
        simpa [cyl] using hsupp (subset_tsupport _ h)
      exact hr ⟨h1, interior_subset h2⟩
    simp [d, this, dot_zero]
  rw [hd, integral_cons hi]
  have hz r (hr : r ∉ Icc t u) : ∫ y, d (X.cons r y) = 0 := by
    simp [fun y => dz r y (fun h => hr h.1)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  exact (test_eq (slice_cont hj hr) (slice_cont hs.continuousOn hr)
    (state_jet hp hr (hper r hr))).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => dz r y (fun h => hy h.2)))

end FIR

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
