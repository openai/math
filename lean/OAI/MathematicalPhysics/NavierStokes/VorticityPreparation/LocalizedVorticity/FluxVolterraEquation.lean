module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ChamberVorticitySolutions
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PassiveMotionAndEstimates
public import OAI.Analysis.Calculus.JetBounds.Holder
import OAI.Analysis.HeatKernel.BoundedUniformContinuity
import OAI.Analysis.VectorCalculus.Solenoidal
import OAI.Analysis.IncompressibleFlow.Vorticity.ParabolicHol
import OAI.Analysis.Volterra.Picard
import OAI.Analysis.IncompressibleFlow.Vorticity.TransportEstimates
import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.HeatKernel OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter _root_.MeasureTheory
open scoped Topology

namespace VorticityPreparation.LocalizedVorticity
open scoped FastVector FastNormed

namespace Flux

@[expose] public section

/-- Viscosities considered here. -/
abbrev parabolic (ν : ℝ → ℂ) : Prop :=
  Chamber.Visc ν univ

/-- Pointwise holomorphy and bounds on coefficients to the evolution.
`H` is the *external* part (`H` alone or `H + biotSavart w` is used as velocity). -/
structure HolInputs (L : ℝ) (ν : ℂ → ℝ → ℂ) (H : ℂ → ℝ → VF)
    (I : Set ℝ) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  visc : ∃ η ε, ∀ z ∈ U, Chamber.Near (ν z) univ η ε
  reg : ∀ z ∈ U, MeasPer 0 L (H z) I
  bdd_H : ∃ M, ∀ z ∈ U, ∀ t ∈ I, SupLe (H z t) M
  hol_ν : ∀ t, DifferentiableOn ℂ (fun z => ν z t) U
  hol_H : ∀ t ∈ I, ∀ x, DifferentiableOn ℂ (fun z => H z t x) U

namespace Solution

variable {L : ℝ} {ν : ℝ → ℂ} {v : ℝ → VF}
variable {I J : Set ℝ} {v' w : ℝ → VF} (hw : Solution L ν v w I)
include hw

theorem reg : CxPer 0 L w I :=
  ⟨(cxOn_zero_iff (by intro t; by_cases h : t ∈ I <;> simp [h])).mpr hw.cont, hw.per⟩

theorem slice (t : ℝ) (ht : t ∈ I) : SpatiallyPeriodic 0 L (w t) :=
  hw.reg.slice t ht

theorem mono (h : J ⊆ I) : Solution L ν v w J :=
  ⟨hw.cont.mono (prod_mono h Subset.rfl), fun _ hs => hw.per _ (h hs),
    fun _ hs => hw.div _ (h hs), fun _ hs _ ht => hw.eqn _ (h hs) _ (h ht)⟩

theorem congr (hI : I.OrdConnected) (hv : EqOn v' v I) :
    Solution L ν v' w I :=
  { hw with
    eqn := by
      intro s hs t ht hst x
      dsimp only
      obtain ⟨e, h⟩ := hw.eqn s hs t ht hst x
      constructor
      · rw [e, add_right_inj]
        exact intervalIntegral.integral_congr (fun r hr => by
          simp only [hv (hI.uIcc_subset hs ht hr)])
      · exact IntervalIntegrable.congr (fun r hr => by
          simp only [hv (hI.uIcc_subset hs ht (uIoc_subset_uIcc hr))]) h }

end Solution

end

open Chamber Analysis.Volterra
open scoped FastVorticity

/-! ## Volterra problem -/
section

abbrev X := BUC 0 R3 (V 3 ℂ)

/-- Free evolution. -/
def free (ν : ℝ → ℂ) (a : ℝ) (x : X) (t : ℝ) : X := prop ν 0 0 t a x

def curlOp : BUC 1 R3 (V 3 ℂ) →L[ℂ] X := BUCLin.curl.lift 0

/-- Heat followed by curl. -/
def kernel (ν : ℝ → ℂ) (t s : ℝ) : X →L[ℝ] X :=
  (curlOp.restrictScalars ℝ).comp (Chamber.kernel ν 0 1 t s)

def crossOp : X →L[ℂ] X →L[ℂ] X := BUCBil.cross.lift 0

/-- Quadratic nonlinearity, where `B` adds the self-induced velocity
(`B = 0` for passive transport). -/
def source (B : X →L[ℂ] X) (H : ℝ → X) (t : ℝ) (x : X) : X :=
  crossOp (H t + B x) x

variable {ν : ℝ → ℂ} {a b : ℝ} {H : ℝ → X}

lemma source_poly (B : X →L[ℂ] X) (H : ℝ → X) :
    source B H = poly (-crossOp) (fun _ => B) H (fun _ => 0) := by
  funext t x; simp [source, poly]

theorem ball (B : X →L[ℂ] X) (R C : ℝ) :
    ∃ L, ∀ H : ℝ → X, HistOn H (Icc a b) → Bound a b C H →
      NonlinBall a b R L (source B H) := by
  obtain ⟨L, h⟩ := poly_ball (a := a) (b := b) (-crossOp) ‖B‖ C 0 R
  refine ⟨L, fun H hh hb => ?_⟩
  rw [source_poly]
  exact h (.const _) hh (.const _) (fun _ _ => le_rfl) hb (fun _ _ => (norm_zero).le)

theorem nonlinOn (B : X →L[ℂ] X) (hh : HistOn H (Icc a b)) :
    NonlinOn a b (source B H) := by
  obtain ⟨C, h⟩ := hh.bdd
  exact fun R _ => (ball B R C).imp fun _ h' => h' H hh h

theorem kernelOn (hab : a ≤ b) (hν : Visc ν (Icc a b)) :
    ∃ M, KernelOn a b M (-(1 / 2)) (kernel ν) := by
  obtain ⟨K, hk⟩ := hν.diffusive.exists_lower
  obtain ⟨C, h⟩ := exists_propBounds ℂ 3 (V 3 ℂ) 0
  have g := h.kernelOn hν.diffusive hab (.inr rfl) hk (le_max_left ..) (le_max_right ..)
  exact ⟨_, kernelOn_post g (curlOp.restrictScalars ℝ)⟩

theorem coe_kernel (hab : a < b) (hν : Visc ν (Icc a b)) (x : X) :
    ⇑(kernel ν b a x) = curl (heat (elapsed ν b a) x) := by
  change curl ⇑(prop ν 0 1 b a x) = _
  rw [hν.diffusive.coe_prop_lt hab]

theorem source_hist (B : X →L[ℂ] X) {u : ℝ → X}
    (hh : HistOn H (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    HistOn (fun t => source B H t (u t)) (Icc a b) := by
  have h := HistOn.of_continuousOn hu isCompact_Icc
  exact (hh.add (h.map B)).bilin h crossOp

theorem integrable {t : ℝ} (ht : t ∈ Icc a b) (hν : Visc ν (Icc a b))
    (B : X →L[ℂ] X) {u : ℝ → X}
    (hh : HistOn H (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntervalIntegrable (fun s => kernel ν t s (source B H s (u s))) volume a t := by
  obtain ⟨_, hk⟩ := kernelOn (ht.1.trans ht.2) hν
  obtain ⟨hm, _, hb⟩ := source_hist B hh hu
  exact hk.integrable hm hb ht

/-! ### Comparison to the pointwise integral formulation

For the active/passive pair we set `p` accordingly; write `v` for
the prescribed field (not necessarily solenoidal) and `w` for vorticity.
`velocity` gives the drift after including the Biot–Savart term if active.
`N` is our Volterra source with that drift.

`pic_eval`: in this setting the BUC-valued integrand is integrable,
so evaluation commutes with integration, giving the match.
`holds` and `solution` thus allow moving in either direction; the
equation from any starting time is included in both hypotheses here.
-/

def lift (v : ℝ → VF) (t : ℝ) : X := toBUC 0 (v t)

variable [KernelTheory] {L : ℝ} {v w : ℝ → VF} {u : ℝ → X}

def B (hL : 0 < L) : Mode → X →L[ℂ] X
  | .active => BUC.bsCLM hL
  | .passive => 0

def N (p : Mode) (hL : 0 < L) (v : ℝ → VF) :=
  source (B hL p) (lift v)

theorem coe_N (p : Mode) (hL : 0 < L) {t : ℝ}
    (hv : SpatiallyPeriodic 0 L (v t)) (y : X) (he : ⇑y = w t) :
    ⇑(N p hL v t y) = fun x => cross (velocity p L v w t x) (w t x) := by
  change (fun x => cross (toBUC 0 (v t) x + B hL p y x) (y x)) = _
  rw [hv.coe_toBUC hL]
  cases p <;> simp [B, velocity, induced, he]

theorem pic_eval (p : Mode) (hL : 0 < L) (hν : Visc ν (Icc a b))
    (hv : MeasPer 0 L v (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (he : ∀ s ∈ Icc a b, ⇑(u s) = w s) {t : ℝ} (ht : t ∈ Icc a b) (x : R3) :
    let g s := curl (heat (elapsed ν t s)
      (fun y => cross (velocity p L v w s y) (w s y))) x
    pic a (kernel ν) (N p hL v) (free ν a (u a)) u t x =
        heat (elapsed ν t a) (w a) x + (∫ s in a..t, g s) ∧
    IntervalIntegrable g volume a t := by
  intro g
  let ev : X →L[ℝ] V 3 ℂ := BUC.evalCLM ℝ x
  let f s := kernel ν t s (N p hL v s (u s))
  have hi : IntervalIntegrable f volume a t :=
    integrable ht hν _ (hv.histOn_toBUC hL measurableSet_Icc) hu
  have hae : (fun s => ev (f s)) =ᵐ[volume.restrict (Ioc a t)] g := by
    filter_upwards [ae_restrict_Ioo a t] with s hs
    have hm : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    change kernel ν t s _ x = g s
    rw [coe_kernel hs.2 (hν.restrict hm.1 ht.2), coe_N p hL (hv.slice _ hm) _ (he _ hm)]
  constructor
  · change prop ν 0 0 t a (u a) x + ev (∫ s in a..t, f s) = _
    rw [(hν.diffusive.restrict le_rfl ht.2).coe_prop ht.1 le_rfl, he a ⟨le_rfl, ht.1.trans ht.2⟩,
      ← ev.intervalIntegral_comp_comm hi, add_right_inj,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae hae
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact (ev.integrable_comp hi.1).congr hae

abbrev Holds (p : Mode) (hL : 0 < L) (ν : ℝ → ℂ) (v : ℝ → VF) (u : ℝ → X) (a b : ℝ) : Prop :=
  Solves a b (kernel ν) (N p hL v) (free ν a (u a)) u

section
omit [KernelTheory]
variable {I : Set ℝ}

theorem cont_lift (hw : Solution L ν v w I) (hL : 0 < L) :
    ContinuousOn (lift w) I :=
  hw.reg.continuousOn_toBUC hL

theorem coe_lift (hw : Solution L ν v w I) (hL : 0 < L) (t : ℝ) (ht : t ∈ I) :
    ⇑(lift w t) = w t :=
  (hw.slice t ht).coe_toBUC hL

end

theorem holds (p : Mode) (hL : 0 < L) (hν : Visc ν (Icc a b))
    (hv : MeasPer 0 L v (Icc a b)) (hw : Solution L ν (velocity p L v w) w (Icc a b))
    {s : ℝ} (hs : s ∈ Icc a b) :
    Holds p hL ν v (lift w) s b := by
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have hc := (cont_lift hw hL).mono sub
  refine ⟨.of_continuousOn hc, fun t ht => BUC.ext fun x => ?_⟩
  rw [(pic_eval p hL (hν.mono sub) (hv.mono sub) hc
    (fun _ h => coe_lift hw hL _ (sub h)) ht x).1, coe_lift hw hL _ (sub ht)]
  exact (hw.eqn s hs t (sub ht) ht.1 x).1

theorem solution (p : Mode) (hL : 0 < L) (hν : Visc ν (Icc a b)) (hv : MeasPer 0 L v (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (he : ∀ t ∈ Icc a b, ⇑(u t) = w t)
    (hp : ∀ t ∈ Icc a b, IsPer L (w t)) (hd : ∀ t ∈ Icc a b, Solenoidal (w t))
    (hh : ∀ s ∈ Icc a b, Holds p hL ν v u s b) :
    Solution L ν (velocity p L v w) w (Icc a b) := by
  have hc : CxPer 0 L w (Icc a b) :=
    (CxPer.of_buc hu (fun t ht => he t ht ▸ hp t ht)).congr fun t ht => (he t ht).symm
  refine ⟨hc.continuousOn, hp, hd, ?_⟩
  intro s hs t ht hst x
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have ht' : t ∈ Icc s b := ⟨hst, ht.2⟩
  dsimp only
  conv => lhs; lhs; rw [← he t ht, (hh s hs).eqn ht']
  exact pic_eval p hL (hν.mono sub) (hv.mono sub) (hu.mono sub)
    (fun _ h => he _ (sub h)) ht' x

theorem N_ok (p : Mode) (hL : 0 < L) (hv : MeasPer 0 L v (Icc a b)) :
    NonlinOn a b (N p hL v) :=
  nonlinOn _ (hv.histOn_toBUC hL measurableSet_Icc)

public theorem unique (p : Mode) {z : ℝ → VF} (hL : 0 < L) (hab : a ≤ b) (hν : parabolic ν)
    (hv : MeasPer 0 L v (Icc a b))
    (hw : Solution L ν (velocity p L v w) w (Icc a b))
    (hz : Solution L ν (velocity p L v z) z (Icc a b))
    (ha : w a = z a) :
    EqOn w z (Icc a b) := by
  have h : Visc ν (Icc a b) := hν.mono (subset_univ _)
  obtain ⟨_, hk⟩ := kernelOn hab h
  have hh := holds p hL h hv hw (left_mem_Icc.mpr hab)
  have he : lift w a = lift z a := congrArg (toBUC 0) ha
  unfold Holds at hh
  rw [he] at hh
  have eq := hh.unique hk (N_ok p hL hv) (holds p hL h hv hz (left_mem_Icc.mpr hab))
  intro t ht
  rw [← coe_lift hw hL t ht, ← coe_lift hz hL t ht, eq ht]

/-! ### Passive linearity -/

theorem N_passive (hL : 0 < L) (v : ℝ → VF) (s : ℝ) :
    N .passive hL v s = crossOp (lift v s) := by
  funext x
  simp [N, source, B]

omit [KernelTheory] in
theorem kernel_smul (c : ℂ) (x : X) :
    kernel ν b a (c • x) = c • kernel ν b a x :=
  (curlOp.comp (prop ν 0 1 b a)).map_smul c x

theorem combine {z : ℝ → VF} (hw : Solution L ν v w (Icc a b))
    (hz : Solution L ν v z (Icc a b)) (c : ℂ) (hL : 0 < L) (hν : Visc ν (Icc a b))
    (hv : MeasPer 0 L v (Icc a b)) :
    Solution L ν v (c • w + z) (Icc a b) := by
  have cw := cont_lift hw hL
  have cz := cont_lift hz hL
  have hc : ContinuousOn (c • lift w + lift z) (Icc a b) := (cw.const_smul c).add cz
  refine solution .passive hL hν hv hc
    (fun _ ht => congrArg₂ (c • · + ·) (coe_lift hw hL _ ht) (coe_lift hz hL _ ht))
    (fun _ ht => ((IsPer.const c).smul (hw.per _ ht)).add (hz.per _ ht))
    (fun _ ht => ((hw.div _ ht).smul c).add (hz.div _ ht)) fun s hs => ?_
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  refine ⟨.of_continuousOn (hc.mono sub), fun t ht => ?_⟩
  rw [Pi.add_apply, Pi.smul_apply, (holds .passive hL hν hv hw hs).eqn ht,
    (holds .passive hL hν hv hz hs).eqn ht]
  have hi {u : ℝ → X} (h : ContinuousOn u (Icc a b)) :
      IntervalIntegrable (fun r => kernel ν t r (N .passive hL v r (u r))) volume s t :=
    integrable ht (hν.mono sub) _ ((hv.mono sub).histOn_toBUC hL measurableSet_Icc)
      (h.mono sub)
  unfold pic free duhamel
  rw [smul_add, add_add_add_comm, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add ?_ (hi cz)]
  · simp only [Pi.add_apply, Pi.smul_apply, N_passive, map_add, map_smul, kernel_smul]
  · exact (hi cw).smul c

public theorem Solution.zero (hL : 0 < L) (hν : parabolic ν) (hv : MeasPer 0 L v (Icc a b)) :
    Solution L ν v 0 (Icc a b) :=
  solution .passive hL (hν.mono (subset_univ _)) hv (u := fun _ => 0)
    continuousOn_const (fun _ _ => rfl)
    (fun _ _ => .const _) (fun _ _ => .zero)
    fun _ _ => ⟨.of_continuousOn continuousOn_const, by simp [EqOn, pic, N_passive, free, duhamel]⟩

public theorem Solution.sum {ι : Type*} {s : Finset ι} {w : ι → ℝ → VF}
    (hL : 0 < L) (hν : parabolic ν) (hv : MeasPer 0 L v (Icc a b)) (c : ι → ℂ)
    (hw : ∀ i ∈ s, Solution L ν v (w i) (Icc a b)) :
    Solution L ν v (∑ i ∈ s, c i • w i) (Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Solution.zero hL hν hv
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs]
    exact combine (hw i (Finset.mem_insert_self ..))
      (ih fun _ hj => hw _ (Finset.mem_insert_of_mem hj)) _ hL (hν.mono (subset_univ _)) hv

/-! ### Norm and convergence in the state space -/

section
omit [KernelTheory]

theorem norm_le {x : X} {C : ℝ} (h : SupLe x C) : ‖x‖ ≤ C := by
  refine BUC.norm_le_iff.mpr (fun y _ => ?_)
  exact ⟨(x.jetAt y).smooth, by simpa using h y⟩

theorem toBUC_le (hL : 0 < L) {f : VF} {C : ℝ} (hf : SpatiallyPeriodic 0 L f) (h : SupLe f C) :
    ‖toBUC 0 f‖ ≤ C := norm_le (by rwa [hf.coe_toBUC hL])

theorem tendsto_iff {ι : Type*} {l : Filter ι} {x : ι → X} {y : X} :
    Tendsto x l (𝓝 y) ↔ TendstoUniformly (fun n => ⇑(x n)) y l := by
  rw [Metric.tendstoUniformly_iff, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with n hn z
    exact (y.dist_apply_le _ _).trans_lt (dist_comm (x n) y ▸ hn)
  · intro h ε hε
    filter_upwards [h _ (half_pos hε)] with n hn
    rw [dist_comm, dist_eq_norm]
    refine (norm_le ?_).trans_lt (half_lt_self hε)
    exact fun z => (dist_eq_norm _ _).symm.trans_le (hn z).le

theorem tendsto_toBUC {f : ℕ → VF} {g : VF} (hL : 0 < L) (hf : ∀ n, SpatiallyPeriodic 0 L (f n))
    (hg : SpatiallyPeriodic 0 L g) (h : TendstoUniformly f g atTop) :
    Tendsto (fun n => toBUC 0 (f n)) atTop (𝓝 (toBUC 0 g)) := by
  simpa only [tendsto_iff, (hf _).coe_toBUC hL, hg.coe_toBUC hL]

end

/-! ### For the BS term -/

public theorem bs_tendsto {f : ℕ → VF} {g : VF} (hL : 0 < L) (hf : ∀ n, SpatiallyPeriodic 0 L (f n))
    (hg : SpatiallyPeriodic 0 L g) (h : TendstoUniformly f g atTop) :
    TendstoUniformly (fun n => biotSavart L (f n)) (biotSavart L g) atTop := by
  simpa only [Function.comp_def, tendsto_iff, BUC.coe_bsCLM,
    (hf _).coe_toBUC hL, hg.coe_toBUC hL] using
    ((BUC.bsCLM hL).continuous.tendsto _).comp (tendsto_toBUC hL hf hg h)

public theorem Solution.induced_meas (hw : Solution L ν (induced L v w) w (Icc a b))
    (hL : 0 < L) (hv : MeasPer 0 L v (Icc a b)) :
    MeasPer 0 L (induced L v w) (Icc a b) :=
  hv.induced (hw.reg.measPer hL isCompact_Icc) hL measurableSet_Icc

theorem bs_sol (hL : 0 < L) (f : X) : Solenoidal (biotSavart L f) := by
  let B : X →L[ℂ] X := BUC.bsCLM hL
  have ht := (B.continuous.tendsto _).comp (heat_small (𝕜 := ℂ) f)
  refine solenoidal_of_tendstoLocallyUniformly (B f).continuous.locallyIntegrable ?_
    (tendsto_iff.mp ht).tendstoLocallyUniformly
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 0 < (r : ℂ).re := hr
  have hf : ContDiff ℝ 1 ⇑(heatBUC 0 0 (r : ℂ) f) := by
    rw [coe_heatBUC 0 h, ← coe_heatBUC 1 h]
    exact (heatBUC 0 1 (r : ℂ) f).bc.contDiff
  exact (solenoidal_iff_coordDivergence (contDiff_biotSavart hf (.inl hL))).mpr
    (coordDivergence_biotSavart hf (.inl hL))

public theorem solenoidal_bs {f : VF} (hL : 0 < L) (hf : SpatiallyPeriodic 0 L f) :
    Solenoidal (biotSavart L f) :=
  bs_sol hL (hf.buc hL)

end

section
/-! ## Continuous and holomorphic dependence for the flux equation

For solution closure we use Volterra
persistence under perturbations small in L¹. The convolved errors
thus give small residuals uniformly in time.

Next we verify holomorphy even with parameter-dependent viscosity, again
by the abstract Volterra result.
-/

variable {ν : ℝ → ℂ} {a b : ℝ}

section
variable {H u : ℕ → ℝ → X} {G : ℝ → X} {C R : ℝ}

theorem tendsto_error (hab : a ≤ b) (B : X →L[ℂ] X)
    (hG : HistOn G (Icc a b)) (hH : ∀ n, HistOn (H n) (Icc a b))
    (hbH : ∀ n, Bound a b C (H n))
    (hu : ∀ n, ContinuousOn (u n) (Icc a b)) (hbu : ∀ n, Bound a b R (u n))
    (hlim : ∀ᵐ t ∂volume.restrict (Icc a b), Tendsto (H · t) atTop (𝓝 (G t))) :
    Tendsto (fun n => ∫ t in a..b,
      ‖source B G t (u n t) - source B (H n) t (u n t)‖) atTop (𝓝 0) := by
  have hR := (hbu 0).nonneg hab
  have hm n t (ht : t ∈ Icc a b) :
      ‖source B G t (u n t) - source B (H n) t (u n t)‖ ≤
        ‖G t - H n t‖ * R := by
    refine norm_le fun x => ?_
    change ‖cross (G t x + _) _ - cross (H n t x + _) _‖ ≤ _
    rw [← cross_sub_left, add_sub_add_right_eq_sub]
    exact (norm_cross_le ..).trans (mul_le_mul ((G t - H n t).norm_apply_le x)
      (((u n t).norm_apply_le x).trans (hbu n ht)) (norm_nonneg _) (norm_nonneg _))
  obtain ⟨D, hb⟩ := hG.bdd
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [← integral_zero (α := ℝ) (μ := volume.restrict (Icc a b)) ℝ]
  refine tendsto_integral_of_dominated_convergence (fun _ => (D + C) * R) ?_
    (integrable_const _) ?_ ?_
  · exact fun n => ((source_hist _ hG (hu n)).meas.sub
      (source_hist _ (hH n) (hu n)).meas).norm
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_norm]
    refine (hm n t ht).trans ?_
    gcongr
    exact (norm_sub_le ..).trans (add_le_add (hb t ht) (hbH n ht))
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hlim] with t ht hl
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hm n t ht) ?_
    simpa using ((tendsto_const_nhds (x := G t)).sub hl).norm.mul_const R

theorem eventually_free (hν : Visc ν (Icc a b)) {x : ℕ → X} {y : X}
    (hx : Tendsto x atTop (𝓝 y)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Bound a b δ (free ν a y - free ν a (x n)) := by
  obtain ⟨D, h⟩ := exists_propBounds ℂ 3 (V 3 ℂ) 0
  have hl : Tendsto (fun n => D * ‖y - x n‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := y)).sub hx).norm.const_mul D
  filter_upwards [hl.eventually (ge_mem_nhds hδ)] with n hn t ht
  change ‖prop ν 0 0 t a y - prop ν 0 0 t a (x n)‖ ≤ δ
  rw [← map_sub]
  exact ((prop (d := 3) (E := V 3 ℂ) ν 0 0 t a).le_of_opNorm_le
    (h.flat (hν.diffusive.restrict le_rfl ht.2) ht.1 0) (y - x n)).trans hn

/-- Closure of the Volterra problem. -/
theorem volterra_closed (hab : a ≤ b) (hν : Visc ν (Icc a b)) (B : X →L[ℂ] X)
    (hG : HistOn G (Icc a b)) (hH : ∀ n, HistOn (H n) (Icc a b))
    (hbH : ∀ n, Bound a b C (H n))
    (hh : ∀ n, Solves a b (kernel ν) (source B (H n)) (free ν a (u n a)) (u n))
    (hbu : ∀ n, Bound a b R (u n))
    (hlim : ∀ᵐ t ∂volume.restrict (Icc a b), Tendsto (H · t) atTop (𝓝 (G t)))
    {x : X} (ha : Tendsto (u · a) atTop (𝓝 x)) :
    ∃ y, Solves a b (kernel ν) (source B G) (free ν a x) y ∧
      TendstoUniformlyOn u y atTop (Icc a b) := by
  obtain ⟨_, hk⟩ := kernelOn hab hν
  have hu n := (hh n).continuousOn hk (nonlinOn _ (hH n)) (hν.diffusive.continuousOn_free hab _)
  have herr := tendsto_error hab B hG hH hbH hu hbu hlim
  have hn := nonlinOn B hG
  have near {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ y,
      Solves a b (kernel ν) (source B G) (free ν a x) y ∧ Bound a b ε (y - u n) := by
    obtain ⟨L, h⟩ := ball (a := a) (b := b) B (R + ε) C
    obtain ⟨L', h'⟩ := hn _ (add_nonneg ((hbu 0).nonneg hab) hε.le)
    obtain ⟨δ, hδ, hd⟩ := hk.persistence hab (by norm_num) hε R L L'
    filter_upwards [eventually_free hν ha hδ, herr.eventually (ge_mem_nhds hδ)]
      with n hn he
    exact hd (hh n) (hbu n) (h _ (hH n) (hbH n)) h'
      (.of_continuousOn (hν.diffusive.continuousOn_free hab x)) hn he
  obtain ⟨_, y, hy, _⟩ := (near zero_lt_one).exists
  refine ⟨y, hy, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [near (half_pos hε)] with n h t ht
  obtain ⟨z, hz, hb⟩ := h
  rw [hy.unique hk hn hz ht, dist_eq_norm]
  exact (hb ht).trans_lt (half_lt_self hε)

end

variable {L : ℝ}

theorem per_lim {f : ℕ → VF} {g : VF} (hf : ∀ n, SpatiallyPeriodic 0 L (f n))
    (h : TendstoUniformly f g atTop) : SpatiallyPeriodic 0 L g where
  smooth := contDiff_zero.mpr (h.continuous
    (Frequently.of_forall fun n => (hf n).smooth.continuous))
  per i x := tendsto_nhds_unique_of_eventuallyEq (h.tendsto_at _) (h.tendsto_at _)
    (Eventually.of_forall fun n => (hf n).per i x)

variable [KernelTheory]

/-- Closure, stated simultaneously for active and passive transport.
`select` stands for the corresponding selector (`evolve` or `travel`). -/
public theorem closed (p : Mode) {H w : ℕ → ℝ → VF} {v : ℝ → VF} {f : VF}
    (hL : 0 < L) (hab : a ≤ b) (hν : parabolic ν)
    (hv : MeasPer 0 L v (Icc a b))
    (hH : ∀ n, MeasPer 0 L (H n) (Icc a b))
    (hbH : ∃ M, ∀ n, ∀ t ∈ Icc a b, SupLe (H n t) M)
    (hw : ∀ n, Solution L ν (velocity p L (H n) (w n)) (w n) (Icc a b))
    (hbw : ∃ M, ∀ n, ∀ t ∈ Icc a b, SupLe (w n t) M)
    (hlim : ∀ᵐ t ∂volume.restrict (Icc a b), TendstoUniformly (H · t) (v t) atTop)
    (hf : TendstoUniformly (w · a) f atTop) :
    let u := select p L ν v a b f
    (Solution L ν (velocity p L v u) u (Icc a b) ∧ u a = f) ∧
      ∀ t ∈ Icc a b, TendstoUniformly (w · t) (u t) atTop := by
  intro selected
  let ok z := Solution L ν (velocity p L v z) z (Icc a b) ∧ z a = f
  have visc : Visc ν (Icc a b) := hν.mono (subset_univ _)
  let u n := lift (w n)
  -- Apply Volterra closure starting at any s where we have convergence.
  have step {s : ℝ} (hs : s ∈ Icc a b) {x : X} (h : Tendsto (u · s) atTop (𝓝 x)) :
      ∃ y, Solves s b (kernel ν) (N p hL v) (free ν s x) y ∧
        TendstoUniformlyOn u y atTop (Icc s b) := by
    obtain ⟨C, hc⟩ := hbH
    obtain ⟨R, hr⟩ := hbw
    have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
    refine volterra_closed (C := C) (R := R) hs.2 (visc.mono sub) _
      ((hv.mono sub).histOn_toBUC hL measurableSet_Icc)
      (fun n => ((hH n).mono sub).histOn_toBUC hL measurableSet_Icc) ?_
      (fun n => holds p hL visc (hH n) (hw n) hs) ?_ ?_ h
    · exact fun n t ht => toBUC_le hL ((hH n).slice _ (sub ht)) (hc n t (sub ht))
    · exact fun n t ht => toBUC_le hL ((hw n).slice _ (sub ht)) (hr n t (sub ht))
    · refine ae_restrict_of_ae_restrict_of_subset sub ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hlim] with t ht hl
      exact tendsto_toBUC hL (fun n => (hH n).slice _ ht) (hv.slice _ ht) hl
  -- First use s = a: this gives convergence on the whole interval.
  have ha := left_mem_Icc.mpr hab
  have hwa n := (hw n).slice a ha
  have pf := per_lim hwa hf
  obtain ⟨y, hy, hl⟩ := step ha (tendsto_toBUC hL hwa pf hf)
  obtain ⟨_, hk⟩ := kernelOn hab visc
  have hc := hy.continuousOn hk (N_ok p hL hv) (visc.diffusive.continuousOn_free hab _)
  let z t := ⇑(y t)
  have hzlim t (ht : t ∈ Icc a b) : TendstoUniformly (w · t) (z t) atTop := by
    simpa only [u, coe_lift (hw _) hL t ht] using tendsto_iff.mp (hl.tendsto_at ht)
  have hz : ok z := by
    refine ⟨solution p hL visc hv hc (fun _ _ => rfl) ?_ ?_ ?_, ?_⟩
    · exact fun t ht => (per_lim (fun n => (hw n).slice t ht) (hzlim t ht)).per
    · exact fun t ht => solenoidal_of_tendstoLocallyUniformly
        (y t).continuous.locallyIntegrable (Eventually.of_forall (fun n => (hw n).div t ht))
        (hzlim t ht).tendstoLocallyUniformly
    · intro s hs
      -- Restart to get the equation for this starting time as well.
      obtain ⟨_, h, l⟩ := step hs (hl.tendsto_at hs)
      exact h.congr (fun _ ht => tendsto_nhds_unique
        (hl.tendsto_at (Icc_subset_Icc_left hs.1 ht)) (l.tendsto_at ht))
    · exact funext fun x => tendsto_nhds_unique ((hzlim a ha).tendsto_at x) (hf.tendsto_at x)
  have sel : ok selected := Classical.epsilon_spec ⟨_, hz⟩
  have eq := unique p hL hab hν hv sel.1 hz.1 (sel.2.trans hz.2.symm)
  exact ⟨sel, fun t ht => eq ht ▸ hzlim t ht⟩

/-! ### Holomorphy -/

variable {U : Set ℂ}

public theorem hol_bs {f : ℂ → VF} {r : ℝ} (hr : 0 < r) (hL : 0 < L) (hU : IsOpen U)
    (hf : ∀ z ∈ U, SpatiallyPeriodic 0 L (f z)) (hb : ∃ M, ∀ z ∈ U, SupLe (f z) M)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => f z x) U) (x : R3) :
    DifferentiableOn ℂ (fun z => biotSavart r (f z) x) U := by
  obtain ⟨_, hb⟩ := hb
  exact Chamber.hol_biotSavart hr hL hf (differentiableOn_toBUC hU hL hf
    (fun z hz => bcNorm_zero_order_le (hb z hz)) hd) x

variable {μ : ℂ → ℝ → ℂ}

/-- Holomorphic dependence for solutions, given bounded holomorphic coefficients and
data. Holomorphy throughout can be tested pointwise. -/
public theorem hol (p : Mode) {H w : ℂ → ℝ → VF} {f : ℂ → VF}
    (hL : 0 < L) (hab : a ≤ b)
    (hin : HolInputs L μ H (Icc a b) U)
    (hw : ∀ z ∈ U, Solution L (μ z) (velocity p L (H z) (w z)) (w z) (Icc a b))
    (ha : ∀ z ∈ U, w z a = f z)
    {D : ℝ} (hf : ∀ z ∈ U, SupLe (f z) D)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => f z x) U) :
    ∀ t ∈ Icc a b, ∀ x, DifferentiableOn ℂ (fun z => w z t x) U := by
  obtain ⟨η, ε, near⟩ := hin.visc
  rcases U.eq_empty_or_nonempty with eq | ⟨z, hz⟩
  · rw [eq]
    exact fun _ _ _ => differentiableOn_empty
  have visc z (hz : z ∈ U) : Visc (μ z) (Icc a b) :=
    (near z hz).visc.mono (subset_univ _)
  have hn : HolVisc U (Icc a b) μ :=
    ⟨visc, ⟨η / 2, half_pos (near z hz).pos, fun y hy t _ => (near y hy).lower t trivial⟩,
      ⟨_, fun y hy t _ => (near y hy).upper t trivial⟩, fun t _ => hin.hol_ν t⟩
  obtain ⟨M, hM⟩ := hin.bdd_H
  -- Same holomorphy engine as for the classical chamber. Here we
  -- post-compose the propagator with curl.
  refine (hol_solution (-crossOp) curlOp (B hL p) hin.isOpen hL hab hn.fluid
    (holHist_toBUC hin.isOpen hL hin.reg ⟨M, fun y hy t ht =>
      bcNorm_zero_order_le (hM y hy t ht)⟩ hin.hol_H)
    (.const 0) (fun y hy => (hw y hy).reg)
    ⟨D, fun y hy => ha y hy ▸ bcNorm_zero_order_le (hf y hy)⟩
    (fun x => (hd x).congr (fun y hy => congrFun (ha y hy) x)) ?_).1
  intro y hy
  rw [← source_poly]
  exact holds p hL (visc y hy) (hin.reg y hy) (hw y hy) (left_mem_Icc.mpr hab)

/-! ## Agreement with classical solutions -/

open scoped ContDiff

variable [Chamber.ExistCore]

/-- Classical transport gives a solution in the flux sense. -/
public theorem solution_of_vorts {v w : ℝ → VF}
    (hL : 0 < L) (hab : a ≤ b) (hν : parabolic ν)
    (hv : CxRPer ∞ L v (Icc a b)) (hw : Advects L ν v w (Icc a b)) :
    Solution L ν v w (Icc a b) := by
  obtain ⟨hw, hsol, hpde⟩ := hw
  have visc : Visc ν (Icc a b) := hν.mono (subset_univ _)
  refine ⟨hw.continuousOn, hw.per,
    fun t ht => (solenoidal_iff_coordDivergence
      ((hw.slice t ht).smooth.of_le (by simp))).mpr (hsol t ht),
    ?_⟩
  intro s hs t ht hst x
  dsimp only
  constructor
  · have mild : MildVorticityEquation ν v 0 w (Icc a b) :=
      (vorts_iff_mild hL hab visc (hv.of_le (by simp)) .zero (hw.of_le (by per_order))).mp hpde
    rw [mild s hs t ht hst x, add_right_inj]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hst]
    intro r hr
    have hm := Icc_subset_Icc hs.1 ht.2 hr
    have vr := hv.slice r hm
    have wr := hw.slice r hm
    have he : -lieTwo (v r) (w r) = curl (fun y => cross (v r y) (w r y)) :=
      funext fun y => neg_lieTwo_of_coordDivergence_zero
        (vr.smooth.differentiable (by simp) y) (wr.smooth.differentiable (by simp) y)
        (congrFun (hsol r hm) y)
    simp only [Pi.zero_apply, add_zero, he]
    rcases hr.2.eq_or_lt with e | h
    · rw [e, intervalIntegral.integral_same, heat_zero, heat_zero]
    · exact congrFun (curl_heat_comm ((visc.diffusive.restrict hm.1 ht.2).pos_elapsed h)
        ((vr.bil0 wr hL .cross).of_le (by simp) |>.bc hL)).symm x
  · have sub := Icc_subset_Icc hs.1 ht.2
    have hc : CxPer 0 L w (Icc s t) := (hw.mono sub).of_le (by simp)
    exact (pic_eval .passive hL (visc.mono sub)
      (((hv.mono sub).of_le (by simp)).measPer hL measurableSet_Icc)
      (hc.continuousOn_toBUC hL) (fun r hr => (hc.slice r hr).coe_toBUC hL)
      (right_mem_Icc.mpr hst) x).2

end

end Flux

public section

/-! ## To passive holomorphy along an active flow -/

theorem SupLe.bs_chamber [KernelTheory] {f : VF} {M L : ℝ}
    (hf : SupLe f M) (hL : 0 < L) :
    SupLe (biotSavart L f) (shellC 3 * newtonC * L * M) :=
  fun _ => norm_biotSavart_local hL (fun y _ => hf y)

namespace Flux

/-- With a uniform bound on active vorticity, the `HolInputs` hypotheses
transfer to the full velocity including the BS term. -/
theorem HolInputs.flow [KernelTheory] {L a b : ℝ} {U : Set ℂ} {ν H} {f : ℂ → VF}
    (h : HolInputs L ν H (Icc a b) U) (hL : 0 < L) (hle : a ≤ b)
    {w : ℂ → ℝ → VF} {M : ℝ}
    (hw : ∀ z ∈ U, Solution L (ν z) (induced L (H z) (w z)) (w z) (Icc a b))
    (ha : ∀ z ∈ U, w z a = f z)
    (hb : ∀ z ∈ U, ∀ t ∈ Icc a b, SupLe (w z t) M)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => f z x) U) :
    HolInputs L ν (fun z => induced L (H z) (w z)) (Icc a b) U ∧
    (∀ t ∈ Icc a b, ∀ x, DifferentiableOn ℂ (fun z => w z t x) U) :=
  have wh := hol .active hL hle h hw ha (fun z hz => ha z hz ▸ hb z hz _ ⟨le_rfl, hle⟩) hd
  ⟨{ h with
      reg := fun z hz => (hw z hz).induced_meas hL (h.reg z hz)
      hol_H := fun t ht x =>
        (h.hol_H t ht x).add (hol_bs hL hL h.isOpen (fun z hz => (hw z hz).slice t ht)
          ⟨_, fun z hz => hb z hz t ht⟩ (wh t ht) x)
      bdd_H := let ⟨_, hv⟩ := h.bdd_H
               ⟨_, fun z hz t ht => (hv z hz t ht).add ((hb z hz t ht).bs_chamber hL)⟩ }, wh⟩

end Flux

/-! ## Disk holomorphy in the chamber

The hypothesis on active runs gives a uniform amplitude bound (in
particular at the initial time). No quantitative bound on individual
wire strengths is needed.
-/

theorem Transport.Ride.flux [KernelTheory] [Chamber.ExistCore]
    {L a b : ℝ} {ν : ℝ → ℂ} {v w : ℝ → VF} {u : VF}
    (h : Transport.Ride L ν v a b u w) :
    Flux.Solution L ν v w (Icc a b) :=
  Flux.solution_of_vorts h.course.pos h.course.le h.course.visc h.course.reg h.toAdvects

open Chamber (ViscousTheory)

theorem RunPrefix.disk [Chamber.ViscousTheory] [KernelTheory]
    {r : Room} {S : MotionSchedule} {U : Set ℂ} {M A η ε : ℝ}
    {e : ℂ → Env} {F : ℂ → VF}
    (hU : IsOpen U)
    (h : ∀ z ∈ U, RunPrefix r S (e z) (F z) S.b)
    (hv : ∀ z ∈ U, Chamber.Near (e z).ν univ η ε)
    (hb : ∀ z ∈ U, ∀ t ∈ S.I, SupLe ((e z).w t) A)
    (hm : ∀ z ∈ U, ∀ t ∈ S.I, SupLe (run r S (e z) (F z) t) M)
    (he : Env.Hol S.I e U)
    (hf : ∀ x, DifferentiableOn ℂ (fun z => F z x) U) :
    (∀ t ∈ S.I, ∀ x, DifferentiableOn ℂ (fun z => wind r S (e z) (F z) t x) U) ∧
    (∀ t ∈ S.I, ∀ x, DifferentiableOn ℂ (fun z => run r S (e z) (F z) t x) U) ∧
    ∀ {G : ℂ → VF} {C : ℝ}, (∀ z ∈ U, WellField r.L (G z)) →
      (∀ z ∈ U, SupLe (G z) C) → (∀ x, DifferentiableOn ℂ (fun z => G z x) U) →
      ∀ t ∈ S.I, ∀ x, DifferentiableOn ℂ (fun z => probe r S (e z) (F z) (G z) t x) U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ _ _ _ hz => hz.elim, fun _ _ _ _ hz => hz.elim, fun _ _ _ _ _ _ _ hz => hz.elim⟩
  have h₀ := h z₀ hz₀
  have hin : Flux.HolInputs r.L (fun z => (e z).ν) (S.drift ∘ e) S.I U := {
    isOpen := hU
    visc := ⟨_, _, hv⟩
    reg := fun z hz =>
      ((S.drift_regular h₀.L h₀.H (h z hz).env).of_le (nat_le_infty 0)).measPer
        h₀.L measurableSet_Icc
    bdd_H := by
      obtain ⟨C, hC⟩ := (h₀.H.of_le (nat_le_infty 0)).exists_jetOn h₀.L
      have base t (ht : t ∈ S.I) : SupLe (fun x => ofRealVec ℂ (S.H t x)) C :=
        fun x => (norm_ofRealVec ..).trans_le ((hC t ht).everywhere x).norm_le
      exact ⟨_, fun z hz t ht => (base t ht).add (hb z hz t ht)⟩
    hol_ν := he.2
    hol_H := fun t ht x => (he.1 t ht x).const_add (ofRealVec ℂ (S.H t x)) }
  obtain ⟨flow, wh⟩ := hin.flow h₀.L h₀.time.1 (fun z hz => (h z hz).ride.flux)
    (fun _ _ => run_start ..) hm hf
  exact ⟨flow.hol_H, wh, fun hw hc hd => Flux.hol .passive h₀.L h₀.time.1 flow
    (fun z hz => ((h z hz).test (hw z hz)).flux)
    (fun _ _ => probe_start ..) hc hd⟩

variable {ι : Type} [Fintype ι]

theorem Wire.Hol.total {w : ℂ → Wire ι} {U : Set ℂ} (h : Wire.Hol w U) (x) :
    DifferentiableOn ℂ (fun z => (w z).total x) U := by
  simp only [Wire.total, Finset.sum_apply, Pi.smul_apply]
  exact DifferentiableOn.fun_sum (fun i _ => (h.2 i).smul (h.1 i x))

theorem ArrayRun.disk [Chamber.ViscousTheory] [KernelTheory]
    {r : Room} {S : MotionSchedule} {U : Set ℂ} {M A η ε C : ℝ}
    {e : ℂ → Env} {w : ℂ → Wire ι}
    (h : ∀ z ∈ U, ArrayRun r S (e z) (w z) M)
    (hU : IsOpen U)
    (hv : ∀ z ∈ U, Chamber.Near (e z).ν univ η ε)
    (hb : ∀ z ∈ U, ∀ t ∈ S.I, SupLe ((e z).w t) A)
    (hw : ∀ z ∈ U, ∀ i, WellField r.L ((w z).f i))
    (hf : ∀ z ∈ U, ∀ i, SupLe ((w z).f i) C)
    (hd : Env.Hol S.I e U) (hd' : Wire.Hol w U) :
    (∀ t ∈ S.I, ∀ x, DifferentiableOn ℂ (fun z => run r S (e z) (w z).total t x) U) ∧
    (∀ i, ∀ t ∈ S.I, ∀ x, DifferentiableOn ℂ (fun z => tested r S (e z) (w z) i t x) U) := by
  obtain ⟨_, active, probe⟩ := RunPrefix.disk hU
    (fun z hz => (h z hz).toRunPrefix) hv
    hb (fun z hz => (h z hz).bound) hd hd'.total
  exact ⟨active, fun i => probe (fun z hz => hw z hz i) (fun z hz => hf z hz i) (hd'.1 i)⟩

end

namespace Flux
open Chamber
open scoped FastVorticity

/-! ## A Hölder bound from the curl-flux formula

The tame transport theory has a response estimate gaining 1.9 spatial derivatives
from bounded forcing. Here the source is a product of velocity and vorticity.
Apply that estimate and take curl: given sup bounds on the factors, the Duhamel
term gains Hölder exponent 0.9.
-/

open scoped ContDiff

@[expose] public section

/-- Rough and smooth input bounds for the Hölder norm at the end of a ride. -/
structure HolderExit (K d : ℝ) (u f : VF) (M : ℝ) : Prop where
  late : 0 < d → HolderJetOn 0 (9 / 10) 1 f univ (K ^ 20 * (1 + d⁻¹) * M)
  early : HolderJetOn 0 (9 / 10) 1 f univ (K ^ 20 * (M + bcNorm 1 u))

/-- Hölder smoothing with polynomial losses. No quantitative derivative bounds
on velocity needed. -/
def HolderLaw (K : ℝ) : Prop :=
  ∀ ⦃L V a b : ℝ⦄ ⦃ν : ℝ → ℂ⦄ ⦃v w : ℝ → VF⦄ ⦃M : ℝ⦄,
    0 < L → 1 ≤ V → V ≤ K →
    ContinuousOnR ν univ → (∀ t, ‖(V : ℂ) ^ 2 * ν t - 1‖ ≤ 1 / 2) →
    a ≤ b →
    CxRPer ∞ L v (Icc a b) → (∀ t ∈ Icc a b, SupLe (v t) K) →
    Advects L ν v w (Icc a b) → (∀ t ∈ Icc a b, SupLe (w t) M) →
    HolderExit K (b - a) (w a) (w b) M

end

theorem holder_curl {f : VF} {A : ℝ} (hf : HolderJetOn 1 (9 / 10) 1 f univ A) :
    HolderJetOn 0 (9 / 10) 1 (curl f) univ (3 * A) := by
  rw [curl_op.eq, show 3 * A = ∑ _ : Fin 3, A from by simp]
  refine HolderJetOn.sum fun i _ =>
    ((hf.dir one_pos (unitVec i)).map ((curlCoeff (𝕜 := ℂ) i).restrictScalars ℝ)).weaken ?_
  simpa using mul_le_mul_of_nonneg_right
    ((curl_op (𝕜 := ℂ)).le i) (hf.nonneg univ_nonempty)

variable [KernelTheory] {ν : ℝ → ℂ} {K L a b M : ℝ} {v w : ℝ → VF}

structure Setting (ν : ℝ → ℂ) (K L a b M : ℝ) (v w : ℝ → VF) : Prop where
  big : 64 ≤ K
  large : Tame.Large ℂ 3 C3 0 (K ^ 2)
  pos : 0 < L
  le : a ≤ b
  visc : Visc ν (Icc a b)
  low : Lower ν (Icc a b) (K ^ 2)
  vel : MeasPer 0 L v (Icc a b)
  speed : ∀ t ∈ Icc a b, SupLe (v t) K
  sol : Solution L ν v w (Icc a b)
  bound : ∀ t ∈ Icc a b, SupLe (w t) M

section
variable (h : Setting ν K L a b M v w)
include h

omit [KernelTheory] in
theorem Setting.nonneg : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound b (right_mem_Icc.mpr h.le) 0)

/-- Late time value split at any s within the last unit interval:
response is bounded, so it suffices to control the homogeneous term. -/
theorem Setting.step {s D : ℝ} (hs : s ∈ Icc a b) (hd : b - s ≤ 1)
    (hf : HolderJetOn 0 (9 / 10) 1 (heat (elapsed ν b s) (w s)) univ D) :
    HolderJetOn 0 (9 / 10) 1 (w b) univ (D + K ^ 16 * M) := by
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have hv := (h.visc.mono sub).diffusive
  let S t := N .passive h.pos v t (lift w t)
  have hS : HistOn S (Icc s b) :=
    source_hist _ ((h.vel.mono sub).histOn_toBUC h.pos measurableSet_Icc)
      ((cont_lift h.sol h.pos).mono sub)
  have eq : w b = heat (elapsed ν b s) (w s) + curl (response ν 1 S s b) := by
    rw [← coe_lift h.sol h.pos b (right_mem_Icc.mpr h.le),
      ← coe_lift h.sol h.pos s hs,
      (holds .passive h.pos h.visc h.vel h.sol hs).eqn (right_mem_Icc.mpr hs.2),
      ← hv.coe_prop hs.2 le_rfl]
    have e := curlOp.intervalIntegral_comp_comm (hv.integrable_prop hs.2 (.inr rfl) hS)
    exact congrArg (fun z : X => ⇑(free ν s (lift w s) b + z)) e
  rw [eq]
  apply hf.add
  apply (holder_curl (h.large.holder_response hs.2 hd hv (h.low.mono sub) hS
    (A := K * M) ?_)).weaken
  · pay [h.big, h.nonneg, hd, sub_nonneg.mpr hs.2]
  · intro t ht
    apply norm_le
    rw [coe_N .passive h.pos (h.vel.slice t (sub ht)) _ (coe_lift h.sol h.pos t (sub ht))]
    exact fun x => (norm_cross_le ..).trans (mul_le_mul (h.speed t (sub ht) x)
      (h.bound t (sub ht) x) (norm_nonneg _) (by pay [h.big]))

theorem Setting.late {s : ℝ} (hs : s ∈ Icc a b) (hd : b - s ≤ 1) (hp : 0 < b - s) :
    HolderJetOn 0 (9 / 10) 1 (w b) univ (K ^ 20 * (b - s)⁻¹ * M) := by
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have hv := (h.visc.mono sub).diffusive
  let f := lift w s
  have hnorm : ‖f‖ ≤ M := toBUC_le h.pos (h.sol.slice s hs) (h.bound s hs)
  have hf := (h.large.holder (sub_pos.mp hp) hd hv (h.low.mono sub) f).order (Nat.zero_le _)
  rw [hv.coe_prop_lt (sub_pos.mp hp), coe_lift h.sol h.pos s hs] at hf
  exact (h.step hs hd hf).weaken (by pay [hnorm, h.big, hp, hd])

theorem Setting.exit (ha : SpatiallyPeriodic 1 L (w a)) :
    HolderExit K (b - a) (w a) (w b) M := by
  let f : BUC 1 R3 C3 := ha.buc h.pos
  have hK : 0 ≤ K := by pay [h.big]
  have hM := h.nonneg
  rcases le_total (b - a) 1 with hd | hd
  · refine ⟨fun hp => (h.late (left_mem_Icc.mpr h.le) hd hp).weaken
      (by gcongr; exact le_add_of_nonneg_left one_pos.le), ?_⟩
    -- For the second bound, instead of losing an inverse power of duration,
    -- propagate one derivative of initial data.
    obtain ⟨c, hc, hcost⟩ := h.large.high
    have hf := (BUC.norm_le_iff.mp ((prop (d := 3) (E := C3) ν 1 1 b a).le_of_opNorm_le
        (hc.flat h.visc.diffusive h.le 1) f)).holder convex_univ
      (α := 9 / 10) ⟨by norm_num, by norm_num⟩ one_pos
    rw [h.visc.diffusive.coe_prop h.le le_rfl] at hf
    change HolderJetOn _ _ _ _ _ (K ^ 20 * (M + ‖f‖))
    exact (h.step (left_mem_Icc.mpr h.le) hd hf).weaken
      (by push_cast; pay [h.big, h.nonneg, hc.one_le, hcost])
  · -- Long interval: restart one unit from the end.
    have e : b - (b - 1) = 1 := sub_sub_cancel ..
    have g := h.late ⟨by linarith, by linarith⟩ e.le (e.symm ▸ one_pos)
    rw [e, inv_one, mul_one] at g
    refine ⟨fun hp => g.weaken ?_, g.weaken ?_⟩
    · rw [mul_assoc]
      gcongr
      exact le_mul_of_one_le_left h.nonneg (le_add_of_nonneg_right (by positivity))
    · gcongr
      exact le_add_of_nonneg_right (norm_nonneg f)

end

public theorem eventually_holder [Chamber.ExistCore] : ∀ᶠ K in atTop, HolderLaw K := by
  filter_upwards [eventually_ge_atTop 64,
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually
      (Tame.eventually_large ℂ 3 C3 0)] with K big large
  intro L V a b ν v w M hL hV hvk hc hn hab hv hb hw hu
  have n := near_of hc hn (by positivity) le_rfl
  have d := n.mono (subset_univ (Icc a b))
  have s : Setting ν K L a b M v w :=
    ⟨big, large, hL, hab, d.visc, d.toLower (one_le_pow₀ (hV.trans hvk))
      (by rw [inv_inv]; gcongr),
      (hv.of_le (by simp)).measPer hL measurableSet_Icc, hb,
      solution_of_vorts hL hab n.visc hv hw, hu⟩
  exact s.exit ((hw.reg.slice a (left_mem_Icc.mpr hab)).of_le (by simp))

end Flux

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
