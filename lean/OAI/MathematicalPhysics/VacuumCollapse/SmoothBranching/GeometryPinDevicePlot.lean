module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Plot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Persistence and convergence for pin devices

The detuning measurement Device uses an ordinary finite-dimensional implicit
solve. Here we prove its stability: if armed on the limit, remains armed,
with convergence in plots for strong data. This is local in spacetime (one
flight through the cage).

As in Xa and Ib, we use first-order contact to analyze the shooting graph:
the derivative of displacement essentially *is* the (log) frequency change.
Rather than construct center coordinates, mark the distinguished point where
this derivative vanishes; too many nearly neutral roots would force a similar
degeneracy in the linear shot. At a neutral tangency root the critical point
is nondegenerate in the frequency coordinate by the center sign.

This file implements `Pin.DeviceAPI`, including existence of a device at
tangency and the variation formula for its reading along inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

section
open SmoothBranching.Extensions
open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff FastInstances FastInstances.Normed

/-! ### A simple zero in a compact set -/

namespace TendsCOn
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {ι : Type*} {l : Filter ι} {f : E → F} {fi : ι → E → F} {x : E}

/-- Inequality with residual for a converging zero. -/
lemma residual {K : Set E} (hf : TendsCOn 1 l fi f K)
    (hK : IsCompact K) (hd : (fderiv ℝ f x).IsInvertible)
    (hu : ∀ y ∈ K, f y = 0 → y = x)
    {xi : ι → E} (hxi : Tendsto xi l (𝓝 x)) (he : ∀ᶠ i in l, fi i (xi i) = 0) :
    ∃ C, 0 < C ∧ ∀ᶠ i in l, ∀ y ∈ K, dist y (xi i) ≤ C * ‖fi i y‖ := by
  let p (C : ℝ) (z : ι × E) := dist z.2 (xi z.1) ≤ C * ‖fi z.1 z.2‖
  have hm : Monotone p :=
    fun _ _ h _ hy => hy.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  suffices ∀ y ∈ K, ∃ C, ∀ᶠ z in l ×ˢ 𝓝 y, p C z by
    obtain ⟨C, h⟩ := hK.exists_uniform_bound hm this
    exact ⟨max C 1, lt_max_of_lt_right one_pos,
      (h.mono (hm (le_max_left C 1))).all_of_nhdsSet⟩
  intro y hy
  by_cases hz : f y = 0
  swap
  · obtain ⟨C, hc⟩ := exists_gt (dist y x / ‖f y‖)
    have hc' := (div_lt_iff₀ (norm_pos_iff.mpr hz)).mp hc
    exact ⟨C, ((tendsto_snd.dist (hxi.comp tendsto_fst)).eventually_lt
      ((hf y hy).tendsto.norm.const_mul C) hc').mono fun _ h => h.le⟩
  obtain rfl := hu _ hy hz
  obtain ⟨A, hA⟩ := hd
  rcases A.subsingleton_or_nnnorm_symm_pos with hs|hp
  · exact ⟨0, .of_forall fun z => by simp [p, Subsingleton.elim z.2 (xi z.1)]⟩
  obtain ⟨c, hc, hc'⟩ := exists_between (inv_pos.mpr hp)
  obtain ⟨r, hr, h⟩ := (hf y hy).approximatesLinear (NNReal.coe_pos.mpr hc)
  rw [← hA] at h
  have hb := Metric.closedBall_mem_nhds y hr
  refine ⟨((nnnorm (A.symm : F →L[ℝ] E))⁻¹ - c)⁻¹.toReal, ?_⟩
  filter_upwards [tendsto_snd.eventually hb, tendsto_fst.eventually (hxi.eventually hb),
    tendsto_fst.eventually h, tendsto_fst.eventually he] with z hz hxi h he
  have ha : ApproximatesLinearOn (fi z.1) (A : E →L[ℝ] F) (Metric.closedBall y r) c :=
    fun _ hx _ hy => h _ hy _ hx
  dsimp only [p]
  rw [← dist_zero_right, ← he]
  exact (ha.antilipschitz (.inr hc')).le_mul_dist ⟨_, hz⟩ ⟨_, hxi⟩

/-- Persistence of regular zero and residual bound in a compact set. -/
lemma stable_zero [CompleteSpace E] {K : Set E} (hf : TendsCOn 1 l fi f K)
    (hK : IsCompact K) (hx : x ∈ interior K) (hz : f x = 0)
    (hu : ∀ y ∈ K, f y = 0 → y = x)
    (hd : (fderiv ℝ f x).IsInvertible) :
    ∃ xi : ι → E, Tendsto xi l (𝓝 x) ∧
      ∃ C, 0 < C ∧ ∀ᶠ i in l, xi i ∈ interior K ∧ fi i (xi i) = 0 ∧
        (fderiv ℝ (fi i) (xi i)).IsInvertible ∧
        ∀ y ∈ K, dist y (xi i) ≤ C * ‖fi i y‖ := by
  have ht := hf x (interior_subset hx)
  obtain ⟨gi, g, h, _, hl, hr, _⟩ := ht.exists_inverse le_rfl hd
  have he := hl.self_of_nhds
  rw [hz] at h hr he
  have ht' := h.tendsto_apply tendsto_const_nhds
  rw [he] at ht'
  have hz' := (tendsto_id.prodMk tendsto_const_nhds).eventually hr
  obtain ⟨C, hp, hc⟩ := hf.residual hK hd hu ht' hz'
  refine ⟨_, ht', _, hp, ?_⟩
  exact (ht'.eventually (isOpen_interior.mem_nhds hx)).and (hz'.and
    (((tendsto_id.prodMk ht').eventually (ht.eventually_invertible le_rfl hd)).and hc))

end TendsCOn

/-! ### Persistence for fixed or plotted inputs -/

namespace Pin.Device
open Bichar
open scoped _root_.Matrix Matrix.Norms.Elementwise

lemma compact_ball (D : Device) : IsCompact D.ball :=
  isCompact_closedBall ..

variable {D : Device} {U : Set (V 4)} {ι : Type} {l : Filter ι}

/-- Build armed device from regular solution. -/
lemma armed_of_root {g : Met} {P k : ℝ}
    (ht : ∀ w ∈ D.ball, Through g (interior U) 0 w.1 P)
    (z : Phase × ℝ) (hm : z ∈ interior D.ball) (he : D.residual g P k z = 0)
    (hs : z.1.2 ⬝ᵥ D.dir < 0)
    (hd : (fderiv ℝ (D.residual g P k) z).IsInvertible)
    (hu : ∀ w ∈ D.ball, D.residual g P k w = 0 → w = z) :
    D.Armed g P k U ∧ D.shot g P k = z := by
  have h : D.shot g P k ∈ D.ball ∧ D.residual g P k (D.shot g P k) = 0 :=
    Classical.epsilon_spec (p := fun w => w ∈ D.ball ∧ D.residual g P k w = 0)
      ⟨_, interior_subset hm, he⟩
  obtain rfl := hu _ h.1 h.2
  exact ⟨⟨ht, hm, he, hu, hs, hd⟩, rfl⟩

section
variable {g : Met} {P k : ℝ} {gi : ι → Met} {Pi ki : ι → ℝ}

/-- Stability conclusions on a filter. -/
structure Stable (D : Device) (U : Set (V 4)) (g : Met) (P k : ℝ)
    (l : Filter ι) (gi : ι → Met) (Pi ki : ι → ℝ) : Prop where
  armed : ∀ᶠ i in l, D.Armed (gi i) (Pi i) (ki i) U
  tends : Tendsto (fun i => D.shot (gi i) (Pi i) (ki i)) l (𝓝 (D.shot g P k))
  bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ w ∈ D.ball,
    dist w (D.shot (gi i) (Pi i) (ki i)) ≤ C * ‖D.residual (gi i) (Pi i) (ki i) w‖

private lemma Armed.stable (h : D.Armed g P k U)
    (hr : TendsCOn 1 l (fun i => D.residual (gi i) (Pi i) (ki i)) (D.residual g P k) D.ball)
    (ht : ∀ w ∈ D.ball, ∀ᶠ z in l ×ˢ 𝓝 w, Through (gi z.1) (interior U) 0 z.2.1 (Pi z.1)) :
    D.Stable U g P k l gi Pi ki := by
  obtain ⟨w, hw, C, hp, hb⟩ := hr.stable_zero D.compact_ball h.inside h.solves h.unique h.invertible
  have ha : ∀ᶠ i in l, D.Armed (gi i) (Pi i) (ki i) U ∧ D.shot (gi i) (Pi i) (ki i) = w i := by
    have hc : Continuous (fun z : Phase × ℝ => z.1.2 ⬝ᵥ D.dir) :=
      continuous_fst.snd.dotProduct continuous_const
    have ht : ∀ᶠ i in l, ∀ z ∈ D.ball, Through (gi i) (interior U) 0 z.1 (Pi i) :=
      D.compact_ball.eventually_all ht
    filter_upwards [ht, hb,
      ((hc.tendsto _).comp hw).eventually (gt_mem_nhds h.sign)] with i ht hb hs
    obtain ⟨hm, he, hd, hb⟩ := hb
    refine armed_of_root ht _ hm he hs hd (fun z hz e => ?_)
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    simpa only [e, norm_zero, mul_zero] using hb z hz
  refine ⟨ha.mono fun _ h => h.1, hw.congr' (ha.mono fun _ h => h.2.symm), _, hp, ?_⟩
  filter_upwards [ha, hb] with i ha hb
  rw [ha.2]
  exact hb.2.2.2

/-- Endpoint and domain comparison on all trial rays. -/
structure Endpoints (D : Device) (U : Set (V 4)) (g : Met) (P : ℝ)
    (l : Filter ι) (gi : ι → Met) (Pi : ι → ℝ) : Prop where
  ray : ∀ w ∈ D.ball, TendsCAt 1 l
    (fun i z => Bichar.ray (gi i) 0 z (Pi i)) (fun z => Bichar.ray g 0 z P) w.1
  through : ∀ w ∈ D.ball, ∀ᶠ z in l ×ˢ 𝓝 w.1, Through (gi z.1) (interior U) 0 z.2 (Pi z.1)

theorem Endpoints.stable (hp : Endpoints D U g P l gi Pi) (h : D.Armed g P k U)
    (hk : Tendsto ki l (𝓝 k)) :
    D.Stable U g P k l gi Pi ki := by
  refine h.stable (fun w hw => ?_) (fun w hw => ?_)
  · have he := tendsCAt_id (n := 1) (l := l) (x := w)
    have hne := (h.through w hw).lives.start.2
    exact ((he.fst.andThen (hp.ray w hw)).sub
      ((he.fst.fst.add (he.snd.smul (tendsCAt_fixed (c := D.dir)))).prodMk
        ((tendsCAt_const hk).smul he.fst.snd))).prodMk
          ((he.fst.snd.post (contDiffAt_rad hne)).sub (tendsCAt_fixed (c := 1)))
  · exact (tendsto_fst.prodMk ((continuous_fst.tendsto w).comp tendsto_snd)).eventually
      (hp.through w hw)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → Met} {P k : E → ℝ} {x : E} {gi : ι → E → Met} {Pi ki : ι → E → ℝ}

/-- Trial domain and endpoint convergence for varying inputs. -/
structure EndPlots (D : Device) (U : Set (V 4)) (n : ℕ∞ω)
    (l : Filter ι) (gi : ι → E → Met) (Pi : ι → E → ℝ)
    (g : E → Met) (P : E → ℝ) (x : E) : Prop where
  ray : ∀ w ∈ D.ball, TendsCAt n l
    (fun i p => Bichar.ray (gi i p.1) 0 p.2 (Pi i p.1))
    (fun p => Bichar.ray (g p.1) 0 p.2 (P p.1)) (x, w.1)
  through : ∀ w ∈ D.ball, ∀ᶠ p in 𝓝 (x, w.1), Through (g p.1) (interior U) 0 p.2 (P p.1)
  through_i : ∀ w ∈ D.ball, ∀ᶠ z in l ×ˢ 𝓝 (x, w.1),
    Through (gi z.1 z.2.1) (interior U) 0 z.2.2 (Pi z.1 z.2.1)

namespace EndPlots
variable {n : ℕ∞ω} (hp : D.EndPlots U n l gi Pi g P x) (hn : 1 ≤ n)
include hp hn

lemma endpoints₀ : D.Endpoints U (g x) (P x) (𝓝 x) g P where
  ray w hw := ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
    ((hp.ray w hw).contDiffAt.of_le hn).tendsCAt
  through w hw := by simpa only [nhds_prod_eq] using hp.through w hw

lemma endpoints : D.Endpoints U (g x) (P x) (l ×ˢ 𝓝 x)
    (fun z => gi z.1 z.2) (fun z => Pi z.1 z.2) where
  ray w hw := ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
    (((hp.ray w hw).of_le hn).reindex tendsto_fst)
  through w hw := by
    have ht := hp.through_i w hw
    rw [nhds_prod_eq] at ht
    exact tendsto_prodAssoc.eventually ht

lemma stable (h : D.Armed (g x) (P x) (k x) U) (hk : TendsCAt n l ki k x) :
    D.Stable U (g x) (P x) (k x) (l ×ˢ 𝓝 x)
      (fun z => gi z.1 z.2) (fun z => Pi z.1 z.2) (fun z => ki z.1 z.2) :=
  (hp.endpoints hn).stable h hk.tendsto

lemma shot [CompleteSpace E] (h : D.Armed (g x) (P x) (k x) U) (hk : TendsCAt n l ki k x) :
    TendsCAt n l (fun i t => D.shot (gi i t) (Pi i t) (ki i t))
      (fun t => D.shot (g t) (P t) (k t)) x := by
  have ht := hp.stable hn h hk
  have ht₀ := (hp.endpoints₀ hn).stable h hk.contDiffAt.continuousAt
  let w := D.shot (g x) (P x) (k x)
  have hw : w ∈ D.ball := interior_subset h.inside
  have hi := tendsCAt_id (n := n) (l := l) (x := (x,w))
  have he := hi.snd
  have hne := (h.through _ hw).lives.start.2
  have hr := (hi.fst.prodMk he.fst).andThen (hp.ray w hw)
  have hr' : TendsCAt n l
      (fun i p => D.residual (gi i p.1) (Pi i p.1) (ki i p.1) p.2)
      (fun p => D.residual (g p.1) (P p.1) (k p.1) p.2) (x,w) :=
    (hr.sub ((he.fst.fst.add (he.snd.smul (tendsCAt_fixed (c := D.dir)))).prodMk
      ((hi.fst.andThen hk).smul he.fst.snd))).prodMk
      ((he.fst.snd.post (contDiffAt_rad hne)).sub (tendsCAt_fixed (c := 1)))
  exact TendsCAt.implicit hr' hn h.invertible ht.tends ht₀.tends
    (ht.armed.mono fun _ h => h.solves) (ht₀.armed.mono fun _ h => h.solves)

omit hn in
lemma cylinder (t : ℝ) :
    D.EndPlots U n l (fun i (p : E × ℝ) => gi i p.1)
      (fun i p => Pi i p.1) (fun p => g p.1) (fun p => P p.1) (x,t) := by
  have hi (w : Phase) := tendsCAt_id (n := n) (l := l) (x := ((x,t),w))
  have hf (w : Phase) := (hi w).fst.fst.prodMk (hi w).snd
  exact ⟨fun w hw => (hf _).andThen (hp.ray w hw),
    fun w hw => (hf _).contDiffAt.continuousAt.eventually (hp.through w hw),
    fun w hw => (tendsto_fst.prodMk (hf _).tendsto).eventually (hp.through_i w hw)⟩

variable [CompleteSpace E] (h : D.Armed (g x) (P x) 1 U)
include h

lemma state :
    TendsCAt n l (fun i t => D.state (gi i t) (Pi i t)) (fun t => D.state (g t) (P t)) x :=
  (hp.shot hn h (tendsCAt_fixed (c := 1))).fst

lemma read :
    TendsCAt n l (fun i t => D.read (gi i t) (Pi i t)) (fun t => D.read (g t) (P t)) x :=
  (hp.shot hn h (tendsCAt_fixed (c := 1))).snd

variable {m : ℕ∞ω}

omit hn in
lemma axis (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i t => D.axis (gi i t) (Pi i t)) (fun t => D.axis (g t) (P t)) x := by
  have hs := (hp.cylinder 1).shot (le_add_self.trans hm) h tendsCAt_snd
  have hd := ((hs.fderiv2 hm).clm_apply (tendsCAt_fixed (c := (1 : ℝ)))).fst
  exact ((tendsCAt_id (x := x)).prodMk (tendsCAt_fixed (c := (1 : ℝ)))).andThen hd

omit hn in
lemma shape (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i t => D.shape (gi i t) (Pi i t)) (fun t => D.shape (g t) (P t)) x := by
  have hd : ContDiff ℝ m (fun y : V 3 × V 3 => y.1 ⬝ᵥ y.2) :=
    contDiff_fst.dotProduct contDiff_snd
  have hs := ((hp.state (le_add_self.trans hm) h).of_le (le_self_add.trans hm)).snd
  exact ((hs.prodMk (hp.axis h hm).fst).post hd.contDiffAt).div
    ((hs.prodMk (tendsCAt_fixed (c := D.dir))).post hd.contDiffAt) h.sign_state.ne

omit hn in
lemma scale (hm : m + 1 ≤ n) (hs : D.shape (g x) (P x) ≠ 0) :
    TendsCAt m l (fun i t => D.scale (gi i t) (Pi i t)) (fun t => D.scale (g t) (P t)) x :=
  ((hp.read (le_add_self.trans hm) h).of_le (le_self_add.trans hm)).div
    ((tendsCAt_fixed (c := 2)).mul (hp.shape h hm)) (mul_ne_zero two_ne_zero hs)

end EndPlots
end

section
variable {g : Met} {P k : ℝ} {gi : ι → Met} {Pi : ι → ℝ}

lemma Endpoints.const (hp : D.Endpoints U g P l gi Pi) (h : D.Armed g P k U) :
    D.EndPlots U 1 l (fun i _ => gi i) (fun i _ => Pi i) (fun _ => g) (fun _ => P) k where
  ray w hw := (tendsCAt_id (x := (k,w.1))).snd.andThen (hp.ray w hw)
  through w hw :=
    (tendsto_const_nhds.prodMk_nhds ((continuous_snd.tendsto (k,w.1)).prodMk_nhds tendsto_const_nhds)).eventually
      ((h.through w hw).eventually isOpen_interior)
  through_i w hw :=
    (tendsto_fst.prodMk ((continuous_snd.tendsto (k,w.1)).comp tendsto_snd)).eventually (hp.through w hw)

lemma Endpoints.freq (hp : D.Endpoints U g P l gi Pi) (h : D.Armed g P k U) :
    TendsCAt 1 l (fun i => D.shot (gi i) (Pi i)) (D.shot g P) k :=
  (hp.const h).shot le_rfl h tendsCAt_id

lemma Endpoints.axis (hp : D.Endpoints U g P l gi Pi) (h : D.Armed g P 1 U) :
    Tendsto (fun i => D.axis (gi i) (Pi i)) l (𝓝 (D.axis g P)) :=
  ((hp.const h).axis h (m := 0) (by simp)).tendsto_apply tendsto_const_nhds

lemma Endpoints.shape (hp : D.Endpoints U g P l gi Pi) (h : D.Armed g P 1 U) :
    Tendsto (fun i => D.shape (gi i) (Pi i)) l (𝓝 (D.shape g P)) :=
  ((hp.const h).shape h (m := 0) (by simp)).tendsto_apply tendsto_const_nhds

end

/-! ### Producing endpoint hypotheses -/

namespace Armed

section
variable {g : Met} {P k : ℝ} {gi : ι → Met} {Pi : ι → ℝ}
  (h : D.Armed g P k U)
include h

lemma constant (l : Filter ι) : D.Endpoints U g P l (fun _ => g) (fun _ => P) where
  ray w hw :=
    ((h.through w hw).lives.cd1.comp w.1
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).tendsCAt
  through w hw :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_snd.prodMk_nhds tendsto_const_nhds)).eventually
      ((h.through w hw).eventually isOpen_interior)

lemma of_plus {V : Set (SmoothBranching.V 4)} (hV : interior U ⊆ V)
    (hg : Plus l gi (fun _ => Corr.unit) g V) (hP : Tendsto Pi l (𝓝 P)) :
    D.Endpoints U g P l gi Pi where
  ray w hw :=
    ((tendsCAt_fixed (c := (0 : ℝ))).prodMk
      ((tendsCAt_id (x := w.1)).prodMk (tendsCAt_const hP))).andThen
      (hg.full (0,w.1,P) ((h.through w hw).mono hV))
  through w hw := by
    have t := h.through w hw
    have tf := tendsto_fst (g := 𝓝 w.1) (f := l)
    have ts := tendsto_snd (g := 𝓝 w.1) (f := l)
    refine eventually_through (g := g) (s := 0) (e := w.1)
      tendsto_const_nhds (hP.comp tf) ?_ ?_ ?_
    · exact (tf.prodMk (tendsto_const_nhds.prodMk_nhds (ts.prodMk_nhds (hP.comp tf)))).eventually
        (hg.lives (0,w.1,P) (t.mono hV))
    · intro u hu
      exact (hg.flow (0,w.1,u) ((t.sub hu).mono hV)).tendsto.comp
        ((tf.comp (tendsto_fst (g := 𝓝 u))).prodMk
          (tendsto_const_nhds.prodMk_nhds ((ts.comp tendsto_fst).prodMk_nhds tendsto_snd)))
    · exact fun u hu => tendsto_snd.eventually (isOpen_interior.mem_nhds (t.mem u hu))

lemma eventually_freq : ∀ᶠ t in 𝓝 k, D.Armed g P t U :=
  ((h.constant _).stable h tendsto_id).armed

lemma cd_freq : ContDiffAt ℝ 1 (D.shot g P) k :=
  ((h.constant (pure ())).freq h).contDiffAt

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {g : E → Met} {P k : E → ℝ} {x : E} {gi : ι → E → Met} {Pi ki : ι → E → ℝ}

lemma of_plots {k₀ : ℝ} (h : D.Armed (g x) (P x) k₀ U)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hw : n ≠ ω)
    (hg : ∀ z ∈ interior U, PlotAt (n + 1) l gi g (x, z))
    (hP : TendsCAt n l Pi P x) :
    D.EndPlots U n l gi Pi g P x := by
  have hf (z : Phase) := tendsCAt_id (l := l) (n := n) (x := (x,z))
  have he (z : Phase) :=
    (hf z).fst.prodMk ((tendsCAt_fixed (c := (0 : ℝ))).prodMk
      ((hf z).snd.prodMk ((hf z).fst.andThen hP)))
  constructor <;> intro w hm
  all_goals
    have ht := h.through w hm
  · exact (he w.1).andThen ((ht.lives.tends_param hn hw
      (fun u hu => hg _ (ht.mem u hu))).1)
  · have ha := ht.eventually_param (l := pure ()) (Gi := fun _ => g)
      isOpen_interior (fun u hu =>
        ((hg _ (ht.mem u hu)).of_le (add_le_add_left hn 1)).family.plot le_rfl)
    exact (tendsto_const_pure.prodMk (he w.1).contDiffAt.continuousAt).eventually ha
  · exact (tendsto_fst.prodMk (he w.1).tendsto).eventually
      (ht.eventually_param isOpen_interior fun u hu =>
        (hg _ (ht.mem u hu)).of_le (add_le_add_left hn 1))

lemma tends_shot_plot (h : D.Armed (g x) (P x) (k x) U)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hw : n ≠ ω)
    (hg : ∀ z ∈ interior U, PlotAt (n + 1) l gi g (x, z))
    (hP : TendsCAt n l Pi P x) (hk : TendsCAt n l ki k x) :
    TendsCAt n l (fun i t => D.shot (gi i t) (Pi i t) (ki i t))
      (fun t => D.shot (g t) (P t) (k t)) x :=
  (h.of_plots hn hw hg hP).shot hn h hk

variable (h : D.Armed (g x) (P x) 1 U)
include h

lemma tends_shape {n : ℕ} (hg : ∀ z ∈ interior U, PlotAt (n + 2) l gi g (x, z))
    (hP : TendsCAt (n + 1) l Pi P x) :
    TendsCAt n l (fun i t => D.shape (gi i t) (Pi i t)) (fun t => D.shape (g t) (P t)) x :=
  (h.of_plots (n := n + 1) le_add_self (by simp)
    (by simpa only [add_assoc, one_add_one_eq_two] using hg) hP).shape h le_rfl

lemma tends_scale {n : ℕ} (hg : ∀ z ∈ interior U, PlotAt (n + 2) l gi g (x, z))
    (hP : TendsCAt (n + 1) l Pi P x) (hs : D.shape (g x) (P x) ≠ 0) :
    TendsCAt n l (fun i t => D.scale (gi i t) (Pi i t)) (fun t => D.scale (g t) (P t)) x :=
  (h.of_plots (n := n + 1) le_add_self (by simp)
    (by simpa only [add_assoc, one_add_one_eq_two] using hg) hP).scale h le_rfl hs

lemma persists_plot (hg : ∀ z ∈ interior U, PlotAt 2 l gi g (x, z))
    (hP : TendsCAt 1 l Pi P x) (hs : 0 < D.shape (g x) (P x)) :
    ∀ᶠ z in l ×ˢ 𝓝 x, D.Armed (gi z.1 z.2) (Pi z.1 z.2) 1 U ∧
      0 < D.shape (gi z.1 z.2) (Pi z.1 z.2) := by
  have hp := h.of_plots le_rfl (by simp) hg hP
  exact ((hp.stable le_rfl h (tendsCAt_fixed (c := 1))).armed).and
    ((hp.shape h (m := 0) (by simp)).tendsto.eventually (lt_mem_nhds hs))

end Armed

/-! ### Differential of the frequency shot -/

open ContinuousLinearMap in
/-- Endpoint for an ideal shot (unchanged frequency). -/
noncomputable def target (D : Device) : Phase × ℝ →L[ℝ] Phase :=
  let P := fst ℝ Phase ℝ
  let d := snd ℝ Phase ℝ
  ((fst ..).comp P + d.smulRight D.dir).prod ((snd ..).comp P)

lemma target_apply (D : Device) (w : Phase × ℝ) :
    D.target w = (w.1.1 + w.2 • D.dir, w.1.2) := by rfl

lemma target_of_zero {w : Phase × ℝ} (h : w.2 = 0) : D.target w = w.1 := by
  rw [target_apply, h, zero_smul, add_zero]

lemma taut_target (D : Device) (e : Phase) (w : Phase × ℝ) :
    taut e (D.target w) = taut e w.1 + (e.2 ⬝ᵥ D.dir) * w.2 := by
  rw [target_apply]
  unfold taut
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm]

namespace Armed
variable {g : Met} {P k : ℝ}

section
variable (h : D.Armed g P k U)
include h

lemma p_target (hk : 0 < k) :
    pRay g 0 (D.shot g P k).1 P = D.target (D.shot g P k) := by
  rw [pRay, h.endpoint]
  exact Prod.ext rfl ((dir_smul hk _).trans (dir_eq h.unit))

lemma mult_target (hk : 0 < k) : mult g 0 (D.shot g P k).1 P = k⁻¹ := by
  rw [mult, h.endpoint, rad_smul, abs_of_pos hk, h.unit, mul_one, one_div]

lemma deriv_shot : HasDerivAt (D.shot g P) (deriv (D.shot g P) k) k :=
  (h.cd_freq.differentiableAt one_ne_zero).hasDerivAt

lemma d_target (hk : 0 < k) :
    phaseD (pRay g) 0 (D.shot g P k).1 P (deriv (D.shot g P) k).1 =
      D.target (deriv (D.shot g P) k) := by
  apply ((phaseD_deriv h.path.lives.p_cd1).comp_hasDerivAt k h.deriv_shot.fst).unique
  exact (D.target.hasFDerivAt.comp_hasDerivAt k h.deriv_shot).congr_of_eventuallyEq
    ((h.eventually_freq.and (lt_mem_nhds hk)).mono fun _ h => h.1.p_target h.2)

/-- The displacement derivative along shots is proportional to
`(k⁻¹ - 1)`; in particular always stationary at the unit shot. -/
lemma stationary (hk : 0 < k) :
    ((D.shot g P k).1.2 ⬝ᵥ D.dir) * (deriv (D.shot g P) k).2 =
      (k⁻¹ - 1) * taut (D.shot g P k).1 (deriv (D.shot g P) k).1 := by
  have ht := h.path.lives.taut_pRay_unit h.unit (deriv (D.shot g P) k).1
  rw [h.d_target hk, h.p_target hk, h.mult_target hk] at ht
  change taut (D.shot g P k).1 _ = _ at ht
  rw [sub_mul, one_mul, ← ht, taut_target, add_sub_cancel_left]

end

variable (h : D.Armed g P 1 U)
include h

lemma stationary_one : (deriv (D.shot g P) 1).2 = 0 :=
  (mul_eq_zero.mp (by rw [h.stationary one_pos, inv_one, sub_self, zero_mul])).resolve_left h.sign.ne

lemma fixed_axis : phaseD (pRay g) 0 (D.state g P) P (D.axis g P) = D.axis g P :=
  (h.d_target one_pos).trans (target_of_zero h.stationary_one)

lemma mult_axis : fderiv ℝ (fun z => mult g 0 z P) (D.state g P) (D.axis g P) = -1 := by
  have hd := (cd_phase h.path.lives.mult_cd1).differentiableAt one_ne_zero
  apply (hd.hasFDerivAt.comp_hasDerivAt 1 h.deriv_shot.fst).unique
  have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero (α := ℝ))
  exact hi.congr_of_eventuallyEq ((h.eventually_freq.and (lt_mem_nhds one_pos)).mono
    fun _ h => h.1.mult_target h.2)

end Armed

/-! ### Tangency linear algebra -/

end Pin.Device

namespace Pin
open Bichar
open scoped _root_.Matrix Matrix.Norms.Elementwise

variable {g : Met} {P : ℝ} {K : Set (V 3)} {e v c : Phase} {D : Device} {U : Set (V 4)}

lemma HyperSide.zero_fixed (h : HyperSide g P e) (hv : phaseD (pRay g) 0 e P v = v)
    (ht : taut e v = 0) : v = 0 :=
  congrFun (h (fun _ => v) (fun _ => hv.symm) (fun _ => ht) ⟨_, fun _ => le_rfl⟩) 0

lemma Center.eq_smul (h : Center g P e c) (hs : HyperSide g P e)
    (hv : phaseD (pRay g) 0 e P v = v) :
    v = -taut e v • c := by
  apply sub_eq_zero.mp
  apply hs.zero_fixed
  · rw [map_sub, map_smul, hv, h.fixed]
  · rw [taut_eq, map_sub, map_smul, ← taut_eq, ← taut_eq, h.pair, smul_eq_mul,
      neg_mul_neg, mul_one, sub_self]

lemma Tangency.zero_fixed (h : Tangency g P K e)
    (hv : phaseD (pRay g) 0 e P v = v)
    (hm : fderiv ℝ (fun z => mult g 0 z P) e v = 0) : v = 0 := by
  obtain ⟨c,hc⟩ := h.center
  rw [hc.eq_smul h.side hv, map_smul, smul_eq_mul] at hm
  rw [hc.eq_smul h.side hv, (mul_eq_zero.mp hm).resolve_right hc.sign.ne, zero_smul]

lemma Tangency.pair_neg (h : Tangency g P K e)
    (hv : phaseD (pRay g) 0 e P v = v)
    (hm : fderiv ℝ (fun z => mult g 0 z P) e v < 0) : taut e v < 0 := by
  obtain ⟨c,hc⟩ := h.center
  rw [hc.eq_smul h.side hv, map_smul, smul_eq_mul] at hm
  exact neg_pos.mp (pos_of_mul_neg_left hm hc.sign.le)

lemma Device.Centered.pos_shape (h : D.Centered g P U e) (ht : Tangency g P K e) :
    0 < D.shape g P := by
  obtain rfl := h.state_eq
  exact div_pos_of_neg_of_neg (ht.pair_neg h.toArmed.fixed_axis
    (h.toArmed.mult_axis.trans_lt (neg_neg_of_pos one_pos))) h.toArmed.sign_state

/-! ### Regularity at zero displacement -/

lemma Root.endpoint_eq (h : Root g P K e) :
    ray g 0 e P = rescale (mult g 0 e P)⁻¹ e := by
  rw [mult, h.unit, one_div, inv_inv]
  refine Eq.trans ?_ (congrArg (rescale _) h.fixed)
  exact Prod.ext rfl (smul_inv_smul₀ (h.stays P).lives.rad_pos.ne' _).symm

lemma Tangency.endpoint_fixed (h : Tangency g P K e) : ray g 0 e P = e := by
  rw [h.toRoot.endpoint_eq, h.neutral, inv_one, rescale_one]

/-- If the full return fixes a vector, the multiplier derivative vanishes on it. -/
lemma gain_deriv_fixed (h : Lives g 0 e P) (he : ray g 0 e P = e)
    (hv : phaseD (ray g) 0 e P v = v) :
    fderiv ℝ (fun z => mult g 0 z P) e v = 0 := by
  let f (p : Phase × Phase) := rad p.1.2 / rad p.2.2
  have hd : ContDiffAt ℝ 1 (fun z : Phase => rad z.2) e :=
    (contDiffAt_rad h.start.2).comp e contDiffAt_snd
  have hr := (rad_pos_iff.mpr h.start.2).ne'
  have hf : DifferentiableAt ℝ f (e,e) :=
    ((hd.comp (f := Prod.fst) (e,e) contDiffAt_fst).div
      (hd.comp (f := Prod.snd) (e,e) contDiffAt_snd) (by exact hr)).differentiableAt one_ne_zero
  have hi := hasFDerivAt_id (𝕜 := ℝ) e
  have hs : HasFDerivAt f (fderiv ℝ f (e,e)) (e, ray g 0 e P) := he.symm ▸ hf.hasFDerivAt
  have ha := hs.comp e (hi.prodMk (phaseD_deriv h.cd1))
  have hb := hf.hasFDerivAt.comp (f := fun z => (z,z)) e (hi.prodMk hi)
  have hc := (hasFDerivAt_const (1 : ℝ) e).unique (hb.congr_of_eventuallyEq
    ((hd.continuousAt.eventually_ne hr).mono fun _ h => (div_self h).symm))
  change fderiv ℝ (f ∘ fun z => (id z, ray g 0 z P)) e v = 0
  rw [ha.fderiv]
  change fderiv ℝ f (e,e) (v, phaseD (ray g) 0 e P v) = 0
  rw [hv]
  exact (DFunLike.congr_fun hc v).symm

lemma Tangency.zero_tangent_fixed (h : Tangency g P K e)
    (hv : phaseD (ray g) 0 e P v = v) (hu : e.2 ⬝ᵥ v.2 = 0) : v = 0 := by
  have hl := (h.stays P).lives
  refine h.zero_fixed ?_ (gain_deriv_fixed hl h.endpoint_fixed hv)
  rw [hl.p_phaseD_eq, ContinuousLinearMap.comp_apply, h.endpoint_fixed, hv]
  exact fderiv_normed_fix h.unit hu

namespace Device

lemma residual_one (D : Device) (g : Met) (P : ℝ) :
    D.residual g P 1 = fun w => (ray g 0 w.1 P - D.target w, rad w.1.2 - 1) := by
  funext w
  rw [residual, one_smul, target_apply]

lemma residual_root (D : Device) (h : Root g P K e) :
    D.residual g P (mult g 0 e P)⁻¹ (e,0) = 0 := by
  rw [residual, h.unit, h.endpoint_eq, zero_smul, add_zero, rescale, sub_self, sub_self]
  rfl

lemma residual_tangent (D : Device) (h : Tangency g P K e) :
    D.residual g P 1 (e,0) = 0 :=
  by simpa only [h.neutral, inv_one] using D.residual_root h.toRoot

lemma cd_residual_one (D : Device) {w : Phase × ℝ} (h : Lives g 0 w.1 P) :
    ContDiffAt ℝ 1 (D.residual g P 1) w := by
  rw [residual_one]
  exact (((cd_phase h.cd1).comp w contDiffAt_fst).sub D.target.contDiff.contDiffAt).prodMk
    (((contDiffAt_rad h.start.2).comp w contDiffAt_fst.snd).sub contDiffAt_const)

lemma d_residual_one (D : Device) {w : Phase × ℝ} (h : Lives g 0 w.1 P)
    (hu : rad w.1.2 = 1) (v : Phase × ℝ) :
    fderiv ℝ (D.residual g P 1) w v =
      (phaseD (ray g) 0 w.1 P v.1 - D.target v, w.1.2 ⬝ᵥ v.1.2) := by
  have hne : w.1.2 ≠ 0 := h.start.2
  have hd := ((contDiffAt_rad hne).differentiableAt one_ne_zero).hasFDerivAt
  have hi := (hasFDerivAt_id (𝕜 := ℝ) w).fst
  have h₁ := ((phaseD_deriv h.cd1).comp w hi).sub D.target.hasFDerivAt
  have h₂ := (hd.comp w hi.snd).sub_const 1
  rw [residual_one]
  refine (DFunLike.congr_fun (h₁.prodMk h₂).fderiv v).trans (Prod.ext rfl ?_)
  exact (fderiv_rad hne v.1.2).trans (by rw [dir_eq hu])

private lemma inv_of_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (f : E →L[ℝ] E)
    (h : ∀ v, f v = 0 → v = 0) : f.IsInvertible := by
  have hi := (injective_iff_map_eq_zero f.toLinearMap).mpr h
  have hs := LinearMap.injective_iff_surjective.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

/-- Regularity at tangency. -/
lemma inv_residual_one (h : Tangency g P K e) (hs : e.2 ⬝ᵥ D.dir < 0) :
    (fderiv ℝ (D.residual g P 1) (e,0)).IsInvertible := by
  refine inv_of_ker _ (fun v hv => ?_)
  have hl := (h.stays P).lives
  rw [D.d_residual_one hl h.unit] at hv
  have hx : phaseD (ray g) 0 e P v.1 = D.target v := sub_eq_zero.mp (congrArg Prod.fst hv)
  have ht := hl.taut_ray v.1
  rw [h.endpoint_fixed, hx, taut_target] at ht
  have hz := (mul_eq_zero.mp (add_eq_left.mp ht)).resolve_left hs.ne
  exact Prod.ext (h.zero_tangent_fixed (hx.trans (target_of_zero hz)) (congrArg Prod.snd hv)) hz

end Device

lemma Tangency.center_device (h : Tangency g P K e) (hU : Through g (interior U) 0 e P)
    (v : V 3) (hv : e.2 ⬝ᵥ v < 0) :
    ∃ D : Device, D.dir = v ∧ D.seed = e ∧ D.Centered g P U e := by
  let D : Device := ⟨v,e,0⟩
  let z := (e, (0 : ℝ))
  have hd := Device.inv_residual_one (D := D) h hv
  have hz := D.residual_tangent h
  obtain ⟨_, _, _, _, hl, _⟩ :=
    ((D.cd_residual_one (w := z) hU.lives).tendsCAt (l := pure ())).exists_inverse le_rfl hd
  have hu : ∀ᶠ w in 𝓝 z, D.residual g P 1 w = 0 → w = z :=
    hl.mono fun _ hw he => hw.symm.trans (by rw [he, ← hz]; exact hl.self_of_nhds)
  have ht := (tendsto_const_nhds.prodMk_nhds
    ((continuous_fst.tendsto z).prodMk_nhds tendsto_const_nhds)).eventually
      (hU.eventually isOpen_interior)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.and ht)
  let D' := { D with radius := r }
  obtain ⟨ha,he⟩ := Device.armed_of_root (D := D') (k := 1)
    (fun _ hw => (hb hw).2) z (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr))
    hz hv hd (fun _ hw => (hb hw).1)
  exact ⟨_, rfl, rfl, ha, congrArg Prod.fst he, congrArg Prod.snd he⟩

end Pin

/-! ### Variation along inputs -/

namespace Pin.Device
open Bichar
open scoped _root_.Matrix Matrix.Norms.Elementwise

variable {D : Device} {U : Set (V 4)} {ι : Type} {l : Filter ι}
 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
 {g : E → Met} {P : E → ℝ} {x : E} {gi : ι → E → Met} {Pi : ι → E → ℝ}

/-- Contact formula for displacement variation along arbitrary first-order inputs.
We only need joint endpoint regularity and persistence of shots. -/
lemma EndPlots.read_deriv (hp : D.EndPlots U 1 l gi Pi g P x)
    (h : D.Armed (g x) (P x) 1 U) (v : E) :
    let e := D.state (g x) (P x)
    (e.2 ⬝ᵥ D.dir) * fderiv ℝ (fun t => D.read (g t) (P t)) x v =
      taut e (fderiv ℝ (fun t => Bichar.ray (g t) 0 e (P t)) x v) := by
  intro e
  let R (z : E × Phase) := Bichar.ray (g z.1) 0 z.2 (P z.1)
  have hdr : DifferentiableAt ℝ R (x,e) :=
    (hp.ray _ (interior_subset h.inside)).contDiffAt.differentiableAt one_ne_zero
  let f t := D.shot (g t) (P t) 1
  have hf : DifferentiableAt ℝ f x :=
    (hp.shot le_rfl h (tendsCAt_fixed (c := 1))).contDiffAt.differentiableAt one_ne_zero
  have hd := hf.hasFDerivAt
  let w := fderiv ℝ f x v
  have he : fderiv ℝ R (x,e) (v,w.1) = D.target w := by
    have h₁ := hdr.hasFDerivAt.comp (f := fun t => (t,(f t).1)) x
      ((hasFDerivAt_id x).prodMk hd.fst)
    have h₂ := D.target.hasFDerivAt.comp x hd
    refine DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq ?_)) v
    exact ((hp.endpoints₀ le_rfl).stable h tendsto_const_nhds).armed.mono
      fun _ h => h.endpoint_state
  have ht : taut e (phaseD (Bichar.ray (g x)) 0 e (P x) w.1) = taut e w.1 := by
    have t := h.path_state.lives.taut_ray w.1
    rw [h.endpoint_state] at t
    exact t
  have hc := congrArg (tautB e) he
  rw [prod_split hdr, map_add, ← taut_eq, ← taut_eq, ← taut_eq, taut_target] at hc
  change _ + taut e (phaseD (Bichar.ray (g x)) 0 e (P x) w.1) = _ at hc
  rw [ht, add_comm] at hc
  have : fderiv ℝ (fun t => D.read (g t) (P t)) x v = w.2 :=
    DFunLike.congr_fun hd.snd.fderiv v
  rw [this]
  exact add_left_cancel hc.symm

lemma Armed.of_cd {k : ℝ} (h : D.Armed (g x) (P x) k U)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hw : n ≠ ω)
    (hs : ∀ y ∈ interior U, ∀ᶠ z in 𝓝 (x,y), Sliced (g z.1 z.2))
    (hg : ∀ y ∈ interior U, ContDiffAt ℝ (n + 1) (Function.uncurry g) (x,y))
    (hP : ContDiffAt ℝ n P x) :
    D.EndPlots U n (pure ()) (fun _ => g) (fun _ => P) g P x :=
  h.of_plots hn hw
    (fun y hy => FamilyAt.plot ⟨hg y hy, hs y hy⟩ (add_le_add_left hn 1)) hP.tendsCAt

end Pin.Device

/-! ### Assembly -/

open Bichar in
theorem Pin.makeDeviceAPI : Pin.DeviceAPI where
  exists_centered h _ := h.center_device
  persists h _ _ _ _ _ hg hP hk := by
    have hs := (h.of_plus Subset.rfl hg hP).stable h hk
    exact ⟨hs.armed, hs.tends⟩
  persists_le h _ _ _ _ _ hg hP hk := ((h.of_plus Subset.rfl hg hP).stable h hk).bound
  persists_shape h _ _ _ _ hg hP := by
    have hs := h.of_plus Subset.rfl hg hP
    exact ⟨hs.axis h, hs.shape h⟩
  axis_fixed h := h.fixed_axis
  axis_gain h := h.mult_axis
  shape_pos h := h.pos_shape
  fderiv_read h hs hg hP := (h.of_cd le_rfl (by simp) hs hg hP).read_deriv h
  tends_shot h _ _ _ _ _ n hn hs hsi hg hP hk := by
    have hn' : 1 ≤ (n : ℕ∞ω) := by exact_mod_cast hn
    exact h.tends_shot_plot hn' (by simp)
      (fun y hy => plotAt_of_sliced (hg y hy) (add_le_add_left hn' 1) (hs y hy) (hsi y hy)) hP hk
  cd_shot h n hn hs hg hP hk := by
    have hn' : 1 ≤ (n : ℕ∞ω) := by exact_mod_cast hn
    exact ((h.of_cd hn' (by simp) hs hg hP).shot hn' h hk.tendsCAt).contDiffAt
  cd_shape h n hs hg hP :=
    ((h.of_cd (n := n+1) le_add_self (by simp) hs
      (by simpa only [add_assoc, one_add_one_eq_two] using hg) hP).shape h le_rfl).contDiffAt

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Pin.makeDeviceAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
