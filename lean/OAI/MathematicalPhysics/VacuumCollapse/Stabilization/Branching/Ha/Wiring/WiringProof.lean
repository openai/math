module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring

open scoped Names

open_stabilization_methods

/-!
# Proof of the wiring estimates

* Collect sensors by boxed integration. No derivative of the domain is needed:
  the reading window is fixed across the box.
* Environment bounds for bare wires and actuation.
* Local constraint sensor evaluation: compact smooth calculus.
* Taylor estimate for signals.
* Delay coefficient bounds.

We establish bounds against any common budget, with standard
number of differencing directions (the box dimension).
Use dimension control when multiplying boxed quantities, so the
combinatorial loss costs at most a budget factor.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching

open Set Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ultra SmoothBranching.Ultra
open SmoothBranching.Ground (Span Iso WS)
open scoped ContDiff ENat Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed FastGround

sb_fix_matrix

set_option synthInstance.maxSize 2048

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

section Sample

variable {span : ℝ} {n : ℤ}

theorem sample_cdif (axes : Finset ℕ) {f : Cu (Ground ℝ)}
    (hc : ∀ [CIdx], sampleCont span n f) :
    sampleCont span n (cdif axes f) ∧ cdif axes (sample span n f) = sample span n (cdif axes f) := by
  induction axes using Finset.induction_on generalizing f with
  | empty =>
    rw [cdif_empty, cdif_empty]
    exact ⟨@hc ⟨∅⟩, rfl⟩
  | @insert i s hi ih =>
    rw [cdif_insert hi, cdif_insert hi]
    obtain ⟨h,e⟩ := ih hc
    obtain ⟨h',e'⟩ := ih (f := cshift {i} f) (fun [_] => @hc ⟨bits ∪ {i}⟩)
    refine ⟨h'.sub h, ?_⟩
    rw [e, sample_sub h' h]
    exact congrArg (· - _) e'

theorem sample_box {b : Box} {f : Cu (Ground ℝ)} {c : ℝ}
    (hs : 0 < span) (hc : b.At (sampleCont span n f))
    (h : ∀ z ∈ window span n, Gauge.ofNorm.box b (f.uncurry z) c) :
    Gauge.ofNorm.box b (sample span n f) (c * (span/2)) := by
  intro g hg
  change ‖b.coeff g.axes (sample span n (g.pull f))‖ ≤ _
  rw [Box.coeff, (sample_cdif (f := g.pull f) g.axes (fun [_] => hg.pull hc)).2, ← sample_smul]
  apply sample_bound hs
  intro t ht x hx
  have hp := h (tx t x) (tx_mem_window.mpr ⟨ht,hx⟩)
  simp only [Ground.uncurry_tx] at hp
  rw [Pi.smul_apply, Pi.smul_apply, cdif_apply, cdif_apply]
  exact hp g hg

end Sample

variable {B : Budget} {b : Hy Box} {r : Hy ℝ}

local notation "boxNorm" => Gauge.ofNorm.box

section

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem nValid : EvValid (Gauge.ofNorm (E := E)) :=
  Ev.of_forall Gauge.ofNorm_valid

theorem sample_bound_box {span : Hy ℝ} {n : Hy ℤ} {f : HC (Ground ℝ)}
    (hs : Ev (0 < span)) (hs' : span ≲[B] 1)
    (hc : Ev (b.At (sampleCont span n f)))
    (h : ∀ z : Hy (V 4), Ev (z ∈ window span n) →
      f.uncurry z ≲g[B, boxNorm b] r) :
    sample span n f ≲g[B, boxNorm b] r := by
  obtain ⟨c,hc',_,h⟩ := (nValid.box b).uniform_const (· ∈ window span n)
    (fun z => f.uncurry z) r h
  exact ⟨c * (span/2),
    (hs.and (hc.and h)).mono fun h => sample_box h.1 h.2.1 h.2.2,
    by ugrow [hs',hc']⟩

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem op2 (L : E →L[ℝ] F →L[ℝ] H) :
    (Gauge.ofNorm.op (Gauge.ofNorm.op Gauge.ofNorm)) (fun x y => L x y) ‖L‖ :=
  ⟨norm_nonneg _, fun x _ hx => ⟨mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hx),
    fun y _ hy => (L.le_opNorm₂ x y).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hy (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hx)))⟩⟩

theorem bi2 (L : E →L[ℝ] F →L[ℝ] H) : Biadditive (fun x y => L x y) :=
  ⟨fun _ _ _ => by rw [map_add]; rfl, fun _ _ _ => map_add ..⟩

theorem pow {m : Hy ℕ} (hm : Std 0 m) : B.PowClosed m :=
  let ⟨n,h⟩ := std_zero_iff.mp hm
  (Budget.PowClosed.const n).of_le (h.mono fun e => e.le)

theorem box_bilin (hd : Std 0 b.dim) (L : E →L[ℝ] F →L[ℝ] H)
    {x : HC E} {y : HC F}
    (hx : x ≲g[B, boxNorm b] 1) (hy : y ≲g[B, boxNorm b] r) :
    L x y ≲g[B, boxNorm b] r := by
  simpa only [one_mul] using nValid.box_bilinear (R := B.Bound) (d := 1)
    nValid nValid (pow hd) (.of_forall (bi2 L))
    ⟨_, .of_forall (op2 L), B.of_bound (.const _)⟩ hx hy

end

/-! ## Sensor estimates -/

variable {k : ℕ} {base : Hy Setup} {s : HC Scene}
variable {T : Hy (Set ℝ)} {R : Hy (Set (V 4))}

namespace Mix

variable (mix : Mix B b k base s)
include mix

theorem span : Ev (0 < base.span) := by
  filter_upwards [mix.keys,mix.shape] with i hk hs
  exact (hk.vertex (Finset.empty_subset _)).span ▸ (hs.vertex (Finset.empty_subset _)).span_pos

theorem span_size : base.span ≲[B] 1 := by
  have he : Ev (base.span ≤ ↑base.total + base.span) := .of_forall (le_add_of_nonneg_left (by positivity))
  ugrow [mix.size,he,mix.span]

theorem total_size : ↑base.total ≲[B] 1 := by
  have he : Ev ((base.total : ℝ) ≤ ↑base.total + base.span) :=
    mix.span.mono fun h => le_add_of_nonneg_right h.le
  have hp : Ev (0 ≤ (base.total : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [mix.size,he,hp]

theorem read {I : Type} [Fintype I] {n : Hy ℤ}
    {u v : HC (Ground (I → ℝ))} (hn : Ev (first base.span n ⊆ T))
    (hR : Cover b s T R) (hu : Contact B b R u r)
    (hv : v ≲g[B, (Iso (k+1) univ).box b] 1)
    (hc : Ev (b.At (Profile ((k : ℕ∞) + 1) v)))
    (hs : Ev (b.At (footprint v ⊆ s.sensors))) :
    sample s.setup.span n (fun t x => v t x ⬝ᵥ u t x) ≲g[B, boxNorm b] r := by
  have he : Ev (b.At (∀ z ∈ window base.span n, z ∈ footprint v → z ∈ R)) := by
    filter_upwards [hR,hn,hs] with _ h hn hs
    exact fun _ hx _ hz hv => h hx ⟨hs hx hv,hn hz.1⟩
  refine (sample_bound_box (n := n) (f := fun t x => v t x ⬝ᵥ u t x)
    mix.span mix.span_size ?_ ?_).box_congr
    (mix.keys.mono fun h _ hx => by rw [(h hx).span])
  · filter_upwards [he,hc,hu.cont] with _ he hc hu
    exact fun _ hx => sampleCont_dot (hc hx).cd.continuous
      fun z hz hv => hu hx z (he hx z hz hv)
  intro z hz
  change v.uncurry z ⬝ᵥ u.uncurry z ≲g[B, boxNorm b] r
  by_cases hz' : Ev (z ∈ R)
  · let dot : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))
    exact box_bilin mix.dim dot (box_value hv (z := z) (.of_forall trivial)) (hu.value z hz')
  refine ((nValid.box b).zero).box_congr ?_
  filter_upwards [hz,ev_not.mpr hz',he] with _ hz hz' he
  intro _ hx
  have : v.uncurry z = 0 :=
    by_contradiction fun hv => hz' (he hx z hz (mem_footprint hz.2 hv))
  change 0 = v.uncurry z ⬝ᵥ u.uncurry z
  rw [this, zero_dotProduct]

theorem collect {u : HC (Ground G)} {c : HC (Ground X)} (hR : Cover b s T R)
    (hu : Contact B b R u r) (hc : Contact B b R c r) :
    s.collect u c ≲g[B, (level base.span T).box b] r := by
  obtain ⟨he,hp,-⟩ := score_box_iff.mp mix.score
  replace he := iso_box_iff.mp he
  refine level_box_iff.mpr ⟨slotsOn_box_iff.mpr fun n hn i => ?_,
    slotsOn_box_iff.mpr fun n hn i => ?_, slotsOn_box_iff.mpr fun n hn i => ?_,
    seqOn_box_iff.mpr fun n hn => ?_⟩
  · exact mix.read (v := s.setup.recvX i) hn hR hu (he i).2.1
      (mix.shape.mono fun h _ hx => (h hx).smooth.setup.recvX i)
      (.of_forall fun _ => (s.setup.recvX_subset i).trans subset_union_left)
  · exact mix.read (v := s.setup.recvC i) hn hR hc (he i).2.2.2.1
      (mix.shape.mono fun h _ hx => (h hx).smooth.setup.recvC i)
      (.of_forall fun _ => (s.setup.recvC_subset i).trans subset_union_left)
  · exact mix.read (v := s.setup.recvA i) hn hR hu (he i).2.2.2.2.2.1
      (mix.shape.mono fun h _ hx => (h hx).smooth.setup.recvA i)
      (.of_forall fun _ => (s.setup.recvA_subset i).trans subset_union_left)
  · exact mix.read (v := s.paint.recv) hn hR hu (paint_box_iff.mp hp).2.2.1
      (mix.shape.mono fun h _ hx => (h hx).smooth.paint.recv)
      (.of_forall fun _ => subset_union_right)

end Mix

/-! ## Taylor estimate for the signals -/

section Taylor

open Filter Topology Metric

-- Smooth Taylor bound along a tiny increment on a compact.

theorem remainder {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ∀ z ∈ K, ContDiffAt ℝ 2 f z)
    {x v : Hy E} (hx : Ev (x ∈ K)) {δ : Hy ℝ} (hδ : δ ≺[B] 1) (hv : ‖v‖ ≲[B] δ) :
    Ev (ContDiffAt ℝ 1 f (x+v)) ∧
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≲[B] δ^2 := by
  obtain ⟨z,hz,e⟩ := hK.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr hx)
  have ht : Tendsto (@x) uf (𝓝 z) := e
  have hc := hf z hz
  have he := (hc.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide)
  obtain ⟨C,S,hS,hC⟩ := (hc.fderiv_right (m := 1) (by decide)).exists_lipschitzOnWith
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp (he.and (eventually_mem_set.mpr hS))
  have htiny : ‖v‖ ≺ 1 := by ugrow [hv,hδ]
  have est : Ev (ContDiffAt ℝ 1 f (x+v) ∧
      ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ (C : ℝ) * ‖v‖ * ‖v‖) := by
    filter_upwards [htiny.lt_mul (half_pos hd), Metric.tendsto_nhds.mp ht (d/2) (half_pos hd)]
      with _ ht hx
    rw [abs_norm, abs_one, mul_one] at ht
    have sub := closedBall_subset_ball' ((add_lt_add ht hx).trans_eq (add_halves d))
    have h₁ := mem_closedBall_self (x := x) (norm_nonneg v)
    have h₂ : x+v ∈ closedBall x ‖v‖ := by simp [mem_closedBall]
    refine ⟨(he (sub h₂)).1, ?_⟩
    simpa only [add_sub_cancel_left] using
      (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le' (C := (C:ℝ)*‖v‖)
        (fun _ hw => (he (sub hw)).1.differentiableAt one_ne_zero)
        (fun _ hw => (hC.norm_sub_le (he (sub hw)).2 (he (sub h₁)).2).trans
          (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hw)
            C.coe_nonneg))
        h₁ h₂
  exact ⟨est.mono fun h => h.1, by ugrow [est.mono fun h => h.2,hv]⟩

def errC (D : Doctrine) (s : Scene) (u v : Ground G) (δ : ℝ) : Ground X :=
  D.localC s (u+δ•v) - D.localC s u - δ • D.dlocalC s u v

variable {D : Doctrine}

-- Exact algebra on a window, using additivity of the integral there.

theorem err_signal {s : Scene} {u v : Ground G} {δ : ℝ} {n : ℤ}
    (hs : s.Smooth 1)
    (hu : D.ListenOK s u (s.probe n)) (hv : OneNear (s.probe n) v)
    (he : ContNear (s.probe n) (errC D s u v δ)) (ξ : Slots ℝ) :
    (D.signals {s with xi := s.xi + δ • ξ} (u+δ•v)
      - D.signals s u - δ • D.dsignalsξ s u v ξ).at n =
    (s.collect 0 (errC D s u v δ)).at n := by
  let c := D.localC s u
  let d := D.dlocalC s u v
  let e := errC D s u v δ
  have hu' := hu.one.cont
  have hv' : ContNear (s.probe n) (δ • v) := fun z hz => (hv.cont z hz).const_smul δ
  have hc : ContNear (s.probe n) c := hu.localC hs
  have hd : ContNear (s.probe n) (δ • d) :=
    fun z hz => ((hu.feed hs).dlocalC hv z hz).const_smul δ
  rw [D.signals_inc, Signals.alloc_smul, D.signals_eq, D.signals_eq,
    D.dsignalsξ_eq, D.dsignals_eq]
  have ec : D.localC s (u+δ•v) = c + δ • d + e := by unfold e errC c d; abel
  rw [ec, smul_add, add_sub_right_comm, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub, ← s.collect_smul]
  have hf := hs.collect_add (u := u + δ • v) (c := c + δ • d)
    (fun z hz => (hu' z hz).add (hv' z hz))
    (v := 0) (fun _ _ => continuousAt_const)
    (fun z hz => (hc z hz).add (hd z hz)) he
  rw [add_zero, hs.collect_add hu' hv' hc hd] at hf
  have sub (a b : Signals ℝ) : (a-b).at n = a.at n - b.at n := rfl
  rw [sub, sub, hf, add_sub_right_comm, add_sub_cancel_left, add_sub_cancel_left]

variable {s : Hy Scene} {u v : Hy (Ground G)}

theorem PointReady.listen (hu : PointReady D T s u) : Ev (D.ListenOK s u (s.region T)) :=
  let ⟨_,_,hf,h⟩ := hu.safe
  (hu.cd.and h).mono fun h => ⟨h.1, fun z hz => (hf _ (h.2 z hz)).of_le (by decide)⟩

theorem err_contact (hs : Ev (s.Smooth 1)) (hu : PointReady D T s u)
    (hv : PointTouch B (s.region T) v 1) {δ : Hy ℝ} (hδ : δ ≺[B] 1) :
    Contact B b (s.region T) (errC D s u v δ) (δ^2) := by
  obtain ⟨K,hK,hf,h⟩ := hu.safe
  have est (z : Hy (V 4)) (hz : Ev (z ∈ s.region T)) :
      Ev (ContinuousAt (errC D s u v δ).uncurry z) ∧
      ‖(errC D s u v δ).uncurry z‖ ≲[B] δ^2 := by
    let x := fun [UIdx] => (s.envBase.uncurry z, u.j1.uncurry z)
    let a := fun [UIdx] => ((0 : EAlg.Reduced.Param), v.j1.uncurry z)
    have hx : Ev (x ∈ K) := (h.and hz).mono fun h => h.1 z h.2
    obtain ⟨hc,he⟩ := remainder hK (fun z hz => (hf z hz).of_le (by decide))
      hx (v := δ • a) hδ (by
        have e : Ev (‖δ • a‖ = |δ| * ‖v.j1.uncurry z‖) := Ev.of_forall (by
          intro
          rw [norm_smul, Real.norm_eq_abs, Prod.norm_def]
          simp [a])
        ugrow [e,hv.jet z hz])
    have hw : Ev (OneNear (s.region T) (u+δ•v)) :=
      (hu.cd.and hv.cd).mono fun h z hz => (h.1 z hz).add ((h.2 z hz).const_smul δ)
    have eq : Ev (x + δ • a = (s.envBase.uncurry z, (u+δ•v).j1.uncurry z)) := by
      filter_upwards [hz,hu.cd,hv.cd] with _ hz hu hv
      have e := j1_add_at (t := z 0) (x := sp z) (u := u) (v := δ • v)
        (by rw [tx_sp]; exact hu z hz)
        (by rw [tx_sp]; exact (hv z hz).const_smul δ)
      rw [j1_smul_at] at e
      exact Prod.ext (by simp [x,a]) e.symm
    constructor
    · filter_upwards [hs,hz,hu.listen,hv.cd,hw,hc,eq] with _ hs hz hu hv hw hc eq
      rw [eq] at hc
      have hh := hc.continuousAt.comp
        (f := fun z => (s.envBase.uncurry z,(u+δ•v).j1.uncurry z))
        ((hs.envBase (k := 0)).cd.continuous.continuousAt.prodMk (hw.jet z hz))
      exact (hh.sub (hu.localC hs z hz)).sub (((hu.feed hs).dlocalC hv z hz).const_smul δ)
    · have eq' : Ev ((errC D s u v δ).uncurry z =
          D.C (x+δ•a) - D.C x - fderiv ℝ D.C x (δ•a)) := by
        filter_upwards [eq] with _ eq
        rw [map_smul,eq]
        rfl
      ugrow [he,eq'.mono fun e => congrArg norm e]
  constructor
  · have he : Ev (ContNear (s.region T) (errC D s u v δ)) :=
      ev_forall.mpr fun z => ev_imp.mpr fun hz => (est z hz).1
    exact he.mono fun h _ _ => h
  · exact fun z hz => (gbound_ofNorm_iff.mpr (est z hz).2).const_box nValid b

theorem onFirst_congr {E : Type} {p : Gauge E} {x y : ℤ → E} {span r : ℝ} {T : Set ℝ}
    (hx : onFirst span T p x r) (e : ∀ n, first span n ⊆ T → x n = y n) :
    onFirst span T p y r :=
  onFirst_iff.mpr <| (onFirst_iff.mp hx).imp_right fun h n hn => e n hn ▸ h n hn

theorem level_congr {x y : Signals ℝ} {span r : ℝ} {T : Set ℝ}
    (hx : level span T x r) (e : ∀ n, first span n ⊆ T → x.at n = y.at n) :
    level span T y r :=
  ⟨onFirst_congr hx.1 (fun n hn => congrArg Prod.fst (e n hn)),
   onFirst_congr hx.2.1 (fun n hn => congrArg (·.2.1) (e n hn)),
   onFirst_congr hx.2.2.1 (fun n hn => congrArg (·.2.2.1) (e n hn)),
   onFirst_congr hx.2.2.2 (fun n hn => congrArg (·.2.2.2) (e n hn))⟩

theorem taylor (mix : Mix B b k base s) (hu : PointReady D T s u)
    (hv : PointTouch B (s.region T) v 1)
    {δ : Hy ℝ} (hδ : δ ≺[B] 1) (ξ : Hy (Slots ℝ)) :
    D.signals {(s : Scene) with xi := s.xi + δ • ξ} (u + δ • v)
      - D.signals s u - δ • D.dsignalsξ s u v ξ ≲g[B, level base.span T] δ^2 := by
  have hs : Ev (s.Smooth 1) :=
    mix.shape.mono fun h => (h.vertex (Finset.empty_subset _)).smooth.of_le (by simp)
  have hc := err_contact (b := b) hs hu hv hδ
  refine (mix.collect (T := T) (Ev.of_forall fun _ => Subset.rfl)
    Contact.zero hc).of_const_box.map ?_
  filter_upwards [mix.keys,hs,hc.cont,hu.listen,hv.cd] with _ hk hs hc hu hv
  intro _ h
  apply level_congr h
  intro n hn
  rw [(hk.vertex (Finset.empty_subset _)).span] at hn
  have e := s.probe_subset hn
  exact (err_signal hs (hu.mono e) (hv.mono e)
    ((hc.vertex (Finset.empty_subset _)).mono e) ξ).symm

end Taylor

/-! ## Bare environment and local constraint evaluation -/

theorem iso_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    0 ≲g[B, (Iso (E := E) k univ).box b] r :=
  (Ground.Iso_evValid.box b).zero

namespace Mix

variable (mix : Mix B b k base s)
include mix

theorem smooth : Ev (b.At (s.Smooth 1)) :=
  mix.shape.mono fun h _ hx => (h hx).smooth.of_le (by simp)

theorem envBase : s.envBase ≲g[B, (Iso k univ).box b] 1 := by
  obtain ⟨he,hp,-⟩ := score_box_iff.mp mix.score
  have hs : s.setup.localS ≲g[B, (Iso (k+1) univ).box b] 1 := (iso_box_iff.mp he 0).1
  have hd : s.paint.dell ≲g[B, (Iso (k+1) univ).box b] 1 := (paint_box_iff.mp hp).1
  exact (hs.box_iso_j1 (mix.smooth.mono fun h _ hx => (h hx).setup.localS.class)
    (.of_forall .univ)).box_iso_prod
    ((hd.box_iso_j1 (mix.smooth.mono fun h _ hx => (h hx).paint.dell.class)
      (.of_forall .univ)).box_iso_prod
      (iso_zero.box_iso_prod ((paint_box_iff.mp hp).2.1.box_iso_of_le (by simp))))

end Mix

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem box_pair {x : HC E} {y : HC F}
    (hx : x ≲g[B, boxNorm b] r) (hy : y ≲g[B, boxNorm b] r) :
    (x,y) ≲g[B, boxNorm b] r := by
  have h : (x,y) ≲g[B, (Gauge.ofNorm.prod Gauge.ofNorm).box b] r :=
    (nValid.box_prod_iff nValid).mpr ⟨hx,hy⟩
  exact h.map (.of_forall fun _ h f hf => by
    change ‖_‖ ≤ _
    rw [Prod.norm_def]
    exact max_le_iff.mpr (h f hf))

theorem compact_box {f : E → F} {K : Set E} (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z)
    {x : HC E} (hx : Ev (b.At (x ∈ K))) (hd : Std 0 b.dim)
    (h : x ≲g[B, boxNorm b] 1) : f x ≲g[B, boxNorm b] 1 := by
  obtain ⟨n,hn⟩ := std_zero_iff.mp hd
  refine gbound_box_of_N (cube_of_contDiffAt hK
    (fun z hz => (hf z hz).of_le (by exact_mod_cast le_top (α := ℕ∞) (a := n))) (hn.mono fun e => e.le) hx ?_)
  have he : Ev (b.osc x ≤ b.N x) := .of_forall (b.osc_le_N x)
  have hz : Ev (0 ≤ b.osc x) := .of_forall (b.osc_nonneg x)
  ugrow [he,hz,h.box_N (pow hd)]

end

variable {D : Doctrine} {u v : HC (Ground G)}

theorem CReady.listen (hc : CReady D b T s R u) (hu : Touch B b R u 1) :
    Ev (b.At (D.ListenOK s u R)) :=
  let ⟨_,_,hf,h⟩ := hc.safe
  (hu.cd.and h).mono fun h _ hx =>
    ⟨h.1 hx, fun z hz => (hf _ (h.2 hx z hz)).of_le (by decide)⟩

namespace Mix

variable (mix : Mix B b k base s)
include mix

theorem localC (hc : CReady D b T s R u) (hu : Touch B b R u 1) :
    Contact B b R (D.localC s u) 1 where
  cont := ((hc.listen hu).and mix.smooth).mono fun h _ hx =>
    (h.1 hx).localC (h.2 hx)
  value z hz :=
    let ⟨_,hK,hf,h⟩ := hc.safe
    compact_box hK hf ((h.and hz).mono fun h _ hx => h.1 hx z h.2) mix.dim
      (box_pair (box_value mix.envBase (z := z) (.of_forall trivial)) (hu.jet z hz))

theorem dlocalC (hc : CReady D b T s R u) (hu : Touch B b R u 1)
    (hv : Touch B b R v r) :
    Contact B b R (D.dlocalC s u v) r where
  cont := ((hc.listen hu).and (mix.smooth.and hv.cd)).mono fun h _ hx =>
    ((h.1 hx).feed (h.2.1 hx)).dlocalC (h.2.2 hx)
  value z hz :=
    let ⟨_,hK,hf,h⟩ := hc.safe
    box_bilin mix.dim (ContinuousLinearMap.id ℝ _)
      (compact_box hK (fun y hy => (hf y hy).fderiv_right (by simp))
        ((h.and hz).mono fun h _ hx => h.1 hx z h.2) mix.dim
        (box_pair (box_value mix.envBase (z := z) (.of_forall trivial)) (hu.jet z hz)))
      (box_pair (nValid.box b).zero (hv.jet z hz))

end Mix

/-! ## Actuator profiles -/

section Weave
variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)}

theorem weave_pair (n : Hy ℕ) {f g : HC (ℕ → E)}
    (hf : ∀ i : Hy ℕ, f i ≲g[B, p.box b] r)
    (hg : ∀ i : Hy ℕ, g i ≲g[B, p.box b] r)
    (i : Hy ℕ) :
    weaveTwo n f g i ≲g[B, p.box b] r := by
  by_cases h : Ev (i < n)
  · exact (hf i).box_congr (h.mono fun h _ _ => (ite_eq_left h).symm)
  · exact (hg (i-n)).box_congr ((ev_not.mpr h).mono fun h _ _ => (ite_eq_right h).symm)

theorem Mix.weave (mix : Mix B b k base s) {x c a : HC (ℕ → E)} {scale : HC E}
    (hx : ∀ i : Hy ℕ, x i ≲g[B, p.box b] r)
    (hc : ∀ i : Hy ℕ, c i ≲g[B, p.box b] r)
    (ha : ∀ i : Hy ℕ, a i ≲g[B, p.box b] r)
    (hs : scale ≲g[B, p.box b] r)
    (i : Hy ℕ) :
    s.setup.weave x c a scale i ≲g[B, p.box b] r := by
  have h : base.weave x c a scale i ≲g[B, p.box b] r :=
    weave_pair base.nx (f := x) (g := weaveTwo base.nc c
      (weaveTwo base.na a fun _ => scale))
      hx (weave_pair base.nc (f := c) (g := weaveTwo base.na a fun _ => scale)
        hc (weave_pair base.na (f := a) (g := fun _ => scale) ha (fun _ => hs))) i
  exact h.box_congr (mix.keys.mono fun h _ hi => by rw [(h hi).weave])

end Weave

namespace Mix

variable (mix : Mix B b k base s)
include mix

theorem setup : s.setup.wires ≲g[B, (Setup.iso (k+1)).box b] 1 :=
  (score_box_iff.mp mix.score).1

theorem paint : s.paint.wires ≲g[B, (Iso (k+1) univ).box b] 1 :=
  (score_box_iff.mp mix.score).2.1

theorem XWire (i : Hy ℕ) : s.XWire i ≲g[B, (Iso k univ).box b] 1 := by
  have h : s.setup.sendX i ≲g[B, (Iso (k+1) univ).box b] 1 := (iso_box_iff.mp mix.setup i).2.2.1
  exact ((h.box_iso_j1 (mix.smooth.mono fun h _ hx => ((h hx).setup.sendX i).class)
    (.of_forall .univ)).box_iso_clm Scene.targetJet).box_iso_prod iso_zero

theorem CWire (i : Hy ℕ) : s.CWire i ≲g[B, (Iso k univ).box b] 1 :=
  iso_zero.box_iso_prod (iso_zero.box_iso_prod
    ((iso_zero.box_iso_prod ((Ground.Iso_evValid.box b).neg
        ((iso_box_iff.mp mix.setup i).2.2.2.2.1.box_iso_of_le (by simp)))).box_iso_prod iso_zero))

theorem AWire (i : Hy ℕ) : s.AWire i ≲g[B, (Iso k univ).box b] 1 :=
  iso_zero.box_iso_prod (iso_zero.box_iso_prod
    ((((iso_box_iff.mp mix.setup i).2.2.2.2.2.2.box_iso_of_le (by simp)).box_iso_prod iso_zero).box_iso_prod
      iso_zero))

theorem scaleWire : s.scaleWire ≲g[B, (Iso k univ).box b] 1 := by
  have h : s.paint.send ≲g[B, (Iso (k+1) univ).box b] 1 := (paint_box_iff.mp mix.paint).2.2.2
  exact iso_zero.box_iso_prod
    ((h.box_iso_j1 (mix.smooth.mono fun h _ hx => (h hx).paint.send.class)
     (.of_forall .univ)).box_iso_prod iso_zero)

theorem actuator (i : Hy ℕ) : s.actuator i ≲g[B, (Iso k univ).box b] 1 :=
  mix.weave mix.XWire mix.CWire mix.AWire mix.scaleWire i

end Mix

/-! ## Actuation

At any time the actuation agrees locally with a field where the signals
are frozen (or zero on the quiet half). Estimate this substitute globally
as a sum of actuator profiles. Then localize for the iso box gauge using
smoothness and the pointwise jet characterization.
-/

open Topology Filter

theorem patch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Box} {T : Set ℝ} {u : Cu (Ground E)} {a : ℝ} (hT : Span T) (ha : 0 ≤ a)
    (hu : b.At (u.Class k T))
    (h : ∀ t ∈ T, ∃ v : Cu (Ground E), b.At (u =ᶠ[𝓝 t] v) ∧
      b.At (v.Class k univ) ∧ (Iso k univ).box b v a) :
    (Iso k T).box b u a := by
  intro f hf
  apply (Ground.Iso_jnorm_iff hT (hf.class_coeff hu)).mpr
  refine ⟨ha, fun z hz => ?_⟩
  obtain ⟨v,he,hc,hv⟩ := h _ hz
  have he' : ∀ᶠ t in 𝓝 (z 0), ∀ i ∈ b.axes.powerset, vertex i u t = vertex i v t :=
    (eventually_all_finset _).mpr fun _ hi => he.vertex (Finset.mem_powerset.mp hi)
  refine le_trans (jnorm_congr ?_).le
    (((Ground.Iso_jnorm_iff .univ (hf.class_coeff hc)).mp (hv f hf)).2 z trivial)
  filter_upwards [((continuous_apply 0).tendsto z).eventually he'] with y hy
  have e : b.At (EqOn u v {y 0}) := by
    intro _ hi t ht
    simpa only [show t = y 0 from ht,vertex_bits] using hy bits (Finset.mem_powerset.mpr hi)
  exact congrFun (hf.eqOn_coeff e rfl) _

def hold (m : Signals ℝ) (n : ℤ) : Signals ℝ :=
  (fun _ => m.x n, fun _ => m.c n, fun _ => m.a n, fun _ => m.scale n)

lemma act_hold (s : Scene) (m : Signals ℝ) (n : ℤ) :
    (∑ i ∈ Finset.range s.setup.total, s.setup.pack m n i • s.actuator i) =
    s.act (hold m n) := by
  rw [Scene.act_eq_push]
  funext t x
  rw [Finset.sum_apply,Finset.sum_apply]
  rfl

theorem sum_bound {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Hy (Gauge E)} (hp : EvValid p)
    {n : Hy ℕ} (hn : ↑n ≲[B] 1) {f : Hy (ℕ → E)}
    (h : ∀ i : Hy ℕ, f i ≲g[B,p] r) :
    ∑ i ∈ Finset.range n, f i ≲g[B,p] r := by
  obtain ⟨t,ht,_,hf⟩ := hp.uniform_const (fun _ => True) f r (fun i _ => h i)
  refine ⟨n*t, ?_, by ugrow [hn, ht]⟩
  filter_upwards [hp,hf] with _ hp hf
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    hp.sum (t := Finset.range n) (fun i _ => hf i trivial)

namespace Mix

variable (mix : Mix B b k base s)
variable {m : HC (Signals ℝ)} (hm : m ≲g[B, (level base.span T).box b] r)
include mix hm

theorem pack (n : Hy ℤ) (hn : Ev (first base.span n ⊆ T)) (i : Hy ℕ) :
    s.setup.pack m n i ≲g[B, boxNorm b] r :=
  let ⟨hx,hc,ha,hs⟩ := level_box_iff.mp hm
  mix.weave (slotsOn_box_iff.mp hx n hn) (slotsOn_box_iff.mp hc n hn)
    (slotsOn_box_iff.mp ha n hn) (seqOn_box_iff.mp hs n hn) i

theorem act_hold_bound (n : Hy ℤ) (hn : Ev (first base.span n ⊆ T)) :
    s.act (hold m n) ≲g[B, (Iso k univ).box b] r := by
  let f := fun [UIdx] i [CIdx] => s.setup.pack m n i • s.actuator i
  refine (sum_bound (Ground.Iso_evValid.box b) mix.total_size (f := f) ?_).box_congr ?_
  · intro i
    simpa only [mul_one] using Ground.Iso_evValid.box_smul_right (pow mix.dim)
      (mix.pack hm n hn i) (mix.actuator i)
  · filter_upwards [mix.keys] with _ he
    intro c hc
    rw [(he hc).total]
    exact (Finset.sum_apply c _ f).trans (act_hold ..)

theorem act (hT : Ev (Time base.span T)) :
    s.act m ≲g[B, (Iso k T).box b] r := by
  obtain ⟨a,hb,ha,h⟩ := (Ground.Iso_evValid.box b).uniform_const
    (fun n => first base.span n ⊆ T)
    (fun n => s.act (hold m n)) r (mix.act_hold_bound hm)
  refine ⟨a, ?_, hb⟩
  filter_upwards [hT,mix.span,mix.keys,mix.shape,ha,h] with _ hT hs he hc ha h
  apply patch hT.len ha (fun _ hi => ((hc hi).act m).class)
  intro t ht
  let n := slabNo base.span t
  rcases lt_or_ge (base.span/2) (t - n * base.span) with lt | le
  · refine ⟨_, ?_, fun _ hi => ((hc hi).act _).class, h n (hT.listens t ht lt)⟩
    intro _ hi
    filter_upwards [eventually_slabNo hs (sub_pos.mp ((half_pos hs).trans lt))] with t' e
    exact s.act_congr (by rw [← (he hi).span, e]; rfl)
  · have hf : t ∈ first base.span n :=
      ⟨slabNo_le hs t, by rw [add_comm]; exact sub_le_iff_le_add.mp le⟩
    refine ⟨0, ?_, fun _ _ => Ground.Class.zero,
      (Ground.Iso_valid.box b).mono (Ground.Iso_valid.box b).zero ha⟩
    intro _ hi
    exact (hc hi).act_off (n := n) m (by rw [← (he hi).span]; exact hf)

end Mix

/-! ## Delay coefficients -/

section
variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem box_iso_bilin (hd : Std 0 b.dim) (L : E →L[ℝ] F →L[ℝ] H)
    {u : HC (Ground E)} {v : HC (Ground F)}
    (hu : u ≲g[B, (Iso k T).box b] r) (hv : v ≲g[B, (Iso k T).box b] 1) :
    (fun t x => L (u t x) (v t x)) ≲g[B, (Iso k T).box b] r := by
  simpa only [one_mul,mul_one] using
    Ground.Iso_evValid.box_bilinear Ground.Iso_evValid
      (Ground.Iso_evValid (E := H) (k := k) (T := T)) (pow hd)
      (L := fun u v t x => L (u t x) (v t x)) (R := B.Bound) (d := 1)
      (Ev.of_forall ⟨fun _ _ _ => by funext t x; exact (bi2 L).1 ..,
        fun _ _ _ => by funext t x; exact (bi2 L).2 ..⟩)
      ⟨2^k * ‖L‖, .of_forall (by
        intro
        refine ⟨by positivity, fun u a hu =>
          ⟨mul_nonneg (by positivity) (Ground.Iso_valid.nonneg hu), fun v c hv => ?_⟩⟩
        rw [mul_assoc (2^k), mul_assoc (2^k)]
        exact Gauge.ofNorm_valid.cube_bilinear Gauge.ofNorm_valid Gauge.ofNorm_valid
          (f := u.uncurry) (g := v.uncurry) (k := k) (S := {z : V 4 | z 0 ∈ T})
          (L := fun x y => L x y) hu hv (bi2 L) (op2 L)), B.of_bound (.const _)⟩ hu hv

theorem restrict {u : HC (Ground E)}
    (hu : u ≲g[B, (Iso (k+1) univ).box b] 1) :
    u ≲g[B, (Iso k T).box b] 1 :=
  (hu.box_iso_of_le (by simp)).box_iso_mono (.of_forall fun _ => trivial)

theorem to_ws [Ground.RegAPI] [FiniteDimensional ℝ E] {q : ℝ} {j : ℕ}
    (hq : 8 ≤ q) (hk : q + j + 1 ≤ k) {u : HC (Ground E)}
    (hu : u ≲g[B, (Iso k T).box b] 1) (hp : Ev (b.At (u.Per T))) :
    u ≲g[B, (WS q j T).box b] 1 := by
  have hc : ⌈q⌉₊ + 1 + j ≤ k := by
    rw [add_assoc, add_comm 1 j, ← add_assoc,
      ← Nat.ceil_add_natCast (by linarith : 0 ≤ q),
      ← Nat.ceil_add_one (add_nonneg (by linarith) (by positivity))]
    exact Nat.ceil_le.mpr hk
  exact ((hu.box_iso_rg hc).box_rg_ws hp).box_ws_of_le (Nat.le_ceil q) le_rfl

end

namespace Mix

variable (mix : Mix B b k base s)
include mix

theorem sensor {p : Hy (Gauge (Ground (Jet1 G)))} (d : HC Duty) (I : Hy (Set ℝ))
    (val : ∀ u : HC (Ground G), u ≲g[B, (Iso k I).box b] 1 → Ev (b.At (u.Per I)) →
      Duty.valSensor u ≲g[B, p.box b] 1)
    (jet : ∀ u : HC (Ground X), u ≲g[B, (Iso k I).box b] 1 → Ev (b.At (u.Per I)) →
      d.jetSensor u ≲g[B, p.box b] 1) (i : Hy ℕ) :
    (d.delay s).sensor i ≲g[B, p.box b] 1 := by
  have h := iso_box_iff.mp mix.setup
  refine mix.weave
    (x := fun j => Duty.valSensor (s.setup.recvX j))
    (c := fun j => d.jetSensor (s.setup.recvC j))
    (a := fun j => Duty.valSensor (s.setup.recvA j))
    (scale := Duty.valSensor s.paint.recv) ?_ ?_ ?_ ?_ i
  · exact fun i => val _ (restrict (h i).2.1) (mix.smooth.mono fun h _ hx _ _ =>
      ((h hx).setup.recvX i).per _)
  · exact fun i => jet _ (restrict (h i).2.2.2.1) (mix.smooth.mono fun h _ hx _ _ =>
      ((h hx).setup.recvC i).per _)
  · exact fun i => val _ (restrict (h i).2.2.2.2.2.1) (mix.smooth.mono fun h _ hx _ _ =>
      ((h hx).setup.recvA i).per _)
  · exact val _ (restrict (paint_box_iff.mp mix.paint).2.2.1)
      (mix.smooth.mono fun h _ hx _ _ => (h hx).paint.recv.per _)

theorem sender {p : Hy (Gauge (Ground G))} (d : HC Duty) (I : Hy (Set ℝ))
    (send : ∀ u : HC (Ground Reduced.Param),
      u ≲g[B, (Iso k I).box b] 1 → Ev (b.At (u.Per I)) →
      d.sender u ≲g[B, p.box b] r)
    (i : Hy ℕ) :
    (d.delay s).sender i ≲g[B, p.box b] r := by
  simp_rw [Duty.delay_sender]
  exact send _ ((mix.actuator i).box_iso_mono (.of_forall fun _ => trivial))
    (mix.shape.mono fun h _ hx _ _ => ((h hx).smooth.actuator i).per _)

end Mix

theorem sob {q : ℝ} (hq : 8 ≤ q) : Micro.SobProd 3 q q q :=
  Or.inl ⟨by linarith, le_rfl, le_rfl, by push_cast; linarith⟩

variable [Ground.RegAPI] [Micro.TorBoxAPI]

theorem Mix.get (mix : Mix B b k base s) : Bounds B b k base s where
  envBase := mix.envBase
  XWire := mix.XWire
  CWire := mix.CWire
  AWire := mix.AWire
  scaleWire := mix.scaleWire
  actuator := mix.actuator
  act := by
    intro T ht m r hm
    exact mix.act hm ht
  collect := by
    intro T R hr u c r hu hc
    exact mix.collect hr hu hc
  localC := by
    intro T R D u hc hu
    exact mix.localC hc hu
  dlocalC := by
    intro T R D u v hc hu r hv
    exact mix.dlocalC hc hu hv
  sensor_iso := by
    intro d T hd
    refine mix.sensor d T ?_ ?_
    · intro u hu _
      have z := hu.box_iso_clm (ContinuousLinearMap.inl ℝ G (Fin 4 → G))
      exact z
    · intro u hu _
      have z := box_iso_bilin mix.dim Duty.jetReadL hu hd
      exact z
  sender_iso := by
    intro d T r hd
    refine mix.sender d T ?_
    intro u hu _
    have z := box_iso_bilin mix.dim (ContinuousLinearMap.id ℝ (Reduced.Param →L[ℝ] G)) hd hu
    exact z
  sensor_ws := by
    intro d T q j hd hq hk
    refine mix.sensor d T
      (fun _ hu hp => (to_ws hq hk hu hp).box_ws_clm (ContinuousLinearMap.inl ℝ G (Fin 4 → G))) ?_
    intro u hu hp
    simpa only [one_mul] using!
      (to_ws hq hk hu hp).box_ws_bilin hd Duty.jetReadL (sob hq) (pow mix.dim)
  sender_ws := by
    intro d T q j r hd hq hk
    refine mix.sender d T ?_
    intro u hu hp
    simpa only [mul_one] using! hd.box_ws_bilin (to_ws hq hk hu hp)
      (ContinuousLinearMap.id ℝ (Reduced.Param →L[ℝ] G)) (sob hq) (pow mix.dim)

public theorem estimates : API where
  bounds mix := mix.get
  signals_taylor := by
    intro B b k base s mix T D u v hu hv δ hδ ξ
    exact taylor mix hu hv hδ ξ
  touch_of_iso hu hc ht := Touch.of_jet hc (hu.box_iso_j1 hc ht)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Wiring.estimates

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
