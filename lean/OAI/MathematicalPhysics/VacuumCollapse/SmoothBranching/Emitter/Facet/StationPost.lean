module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.StationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet.StationDiagonal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet.Fine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# The station and ticket tests applied to actual launches

Especially for red ticket precision:

from tests along a sequence of portraits, with controlled metric errors.
See the Jacobi maximum reading.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions

section

open Slope _root_.Set _root_.Filter Asymptotics Obs
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Reciprocal log-log comparison -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Two convergent sequences with a controlled difference. -/
structure Twin (f g : ℕ → E) (x : E) : Prop where
  left : Tendsto f atTop (𝓝 x)
  right : Tendsto g atTop (𝓝 x)
  error : (fun n => f n - g n) =O[atTop] rr

namespace Twin

variable {f g j : ℕ → E} {x : E}

lemma of_right [YearAPI] (t : Tendsto g atTop (𝓝 x)) (e : (fun n => f n - g n) =O[atTop] rr) :
    Twin f g x :=
  ⟨by simpa using (e.trans_tendsto YearAPI.rr_tendsto).add t, t, e⟩

lemma refl (t : Tendsto f atTop (𝓝 x)) : Twin f f x :=
  ⟨t, t, by simpa only [sub_self] using isBigO_zero rr atTop⟩

lemma prod {f' g' : ℕ → F} {y : F} (t : Twin f g x) (u : Twin f' g' y) :
    Twin (fun n => (f n, f' n)) (fun n => (g n, g' n)) (x, y) :=
  ⟨t.left.prodMk_nhds u.left, t.right.prodMk_nhds u.right, t.error.prod_left u.error⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]
  {Φ : ℕ → E → F} {ψ : E → F}

lemma eval (t : Twin f g x) (h : TendsCAt 1 atTop Φ ψ x) :
    Twin (fun n => Φ n (f n)) (fun n => Φ n (g n)) (ψ x) :=
  ⟨h.tendsto_apply t.left, h.tendsto_apply t.right,
    (((h.isLittleO t.right t.left).add_isBigO ((fderiv ℝ ψ x).isBigO_comp _ _)).trans
      t.error).congr_left fun _ => sub_add_cancel ..⟩

lemma post (t : Twin f g x) (h : ContDiffAt ℝ 1 ψ x) :
    Twin (fun n => ψ (f n)) (fun n => ψ (g n)) (ψ x) :=
  t.eval h.tendsCAt

lemma of_eval (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 x))
    (h : TendsCAt 1 atTop Φ ψ x)
    (iso : ∃ A : E ≃L[ℝ] F, fderiv ℝ ψ x = A.toContinuousLinearMap)
    (step : (fun n => Φ n (f n) - Φ n (g n)) =O[atTop] rr) :
    Twin f g x := by
  obtain ⟨A, ha⟩ := iso
  have he := h.isLittleO hg hf
  rw [ha] at he
  have hl := A.isBigO_comp_rev (fun n => f n - g n) atTop
  have ht : (fun n => Φ n (f n) - Φ n (g n)) ~[atTop] (fun n => A (f n - g n)) :=
    (he.trans_isBigO hl)
  exact ⟨hf, hg, (hl.trans ht.isBigO_symm).trans step⟩

end Twin
end

/-! ## Metric perturbations

For two sequences converging in C³ we compare by inserting a smooth parameter.
Thus we can use precision on the scale of a single window:
our inputs include the (better than) reciprocal log-log control in C³,
and the parametric flow theorem + mean value give that control on
ray evolution through its first derivatives.
-/

open Coord

namespace Fine
variable {f g : ℕ → MatField} {σ : MatField} {p : V 4}
variable [Slope.API] {s t : ℝ} {z : Z}
variable (hl : Lives σ s z t)
variable (h : ∀ u ∈ uIcc s t, Fine rr f g σ (pos u (flow σ s z u)))
include hl h

variable [YearAPI] {x y : ℕ → Z}

omit hl h [Slope.API] in
lemma trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : MatField → Z → E) (ht : Twin x y z)
    (ha : TendsCAt 1 atTop (fun n v => a (line rr f g n v.1) v.2) (fun v => a σ v.2) (0, z)) :
    Twin (fun n => a (f n) (x n)) (fun n => a (g n) (y n)) (a σ z) := by
  have hw : Twin rr (fun _ => 0) 0 :=
    ⟨YearAPI.rr_tendsto, tendsto_const_nhds, by simpa using isBigO_refl rr atTop⟩
  simpa only [finish (fun n => (rr_pos n).ne'), start] using (hw.prod ht).eval ha

lemma step (ht : Twin x y z) :
    Twin (fun n => flow (f n) s (x n) t) (fun n => flow (g n) s (y n) t)
      (flow σ s z t) :=
  trace (fun m v => flow m s v t) ht ((step_line hl h).of_le (by decide))

lemma affine (ht : Twin x y z) :
    Twin (fun n => theta (f n) s (x n) t) (fun n => theta (g n) s (y n) t)
      (theta σ s z t) :=
  trace (fun m v => theta m s v t) ht ((theta_line hl h).of_le (by decide))

lemma D (ht : Twin x y z) :
    Twin (fun n => Dflow (f n) s (x n) t) (fun n => Dflow (g n) s (y n) t)
      (Dflow σ s z t) :=
  trace (fun m v => Dflow m s v t) ht ((step_line hl h).fderiv2 le_rfl)

omit hl h in
lemma normSq (h : Fine rr f g σ (pos t z)) (ht : Twin x y z) :
    Twin (fun n => b (f n) t (x n)) (fun n => b (g n) t (y n)) (b σ t z) :=
  trace (fun m => b m t) ht (h.b_line.of_le (by decide))

end Fine

/-! ## Preparing red steps

We may use poses from the periodic tickets rather than actual rays.
First the ticket poses must converge to the limiting red seam, using
uniqueness from the affine rate. Then the poses themselves step slowly:
use the return minus identity, whose derivative is invertible at red.
-/

variable {p : Profile}

structure Pack (s : Station p) (g : MatField) (κ a β : ℝ)
    (G : ℕ → MatField) (α : ℕ → ℝ) (z : ℕ → Z) : Prop where
  good : Good p s g
  portrait : Portrait p.D p.P s.g s.z κ a β
  unique : s.MarksRed
  size : (fun n => Real.log (s.L (n + 1) / s.L n) + p.P) =O[atTop] rr
  slow : Twin (fun n => α (n+1)) α a
  ticket : ∀ᶠ n in atTop, Portrait p.D p.P (G n) (z n) κ (α n) β
  next : ∀ t ∈ uIcc 0 p.P, ∀ x ∈ p.D,
    Fine rr (fun n => G (n+1)) G s.g (tx t x)
  now : ∀ t ∈ uIcc 0 p.P, ∀ x ∈ p.D, Fine rr (s.window g) G s.g (tx t x)

namespace Pack

variable {s : Station p} {g : MatField} {κ a β : ℝ} {G : ℕ → MatField}
  {α : ℕ → ℝ} {z : ℕ → Z}
  (h : Pack s g κ a β G α z)
include h

lemma conv : ∀ t ∈ uIcc 0 p.P, ∀ x ∈ p.D,
    TendsMetricAt 2 atTop G s.g (tx t x) :=
  fun t ht x hx => (h.now t ht x hx).right.of_le (by decide)

variable [Slope.API] [CompactAPI] [AffAPI]

lemma pose : Tendsto z atTop (𝓝 s.z) := by
  obtain ⟨C, _, hc⟩ := CompactAPI.bound h.good.compact h.conv h.good.temporal
  refine (isCompact_closedBall (0 : Z) C).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [h.ticket, hc] with n hn hc
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hc 0 left_mem_uIcc _ (interior_subset hn.stay.start) hn.null.ge).1
  intro w _ hw
  obtain ⟨U, hu, hz⟩ := mapClusterPt_iff_ultrafilter.mp hw
  have tt := h.ticket.filter_mono hu
  have cv t ht x hx := (h.conv t ht x hx).filter_mono hu
  have st := stays_of_tendsto h.good.compact cv h.good.temporal hz
    (tt.mono fun _ hn => ⟨hn.stay.mono interior_subset, hn.null.ge⟩)
  have al := st.along cv
  apply h.unique w st
  · exact tendsto_nhds_unique_of_eventuallyEq
      (st.lives.tendsto_flow al tendsto_const_nhds hz tendsto_const_nhds)
      hz (tt.mono fun _ hn => hn.fixed)
  · have cb := tendsCAt_b (z := w) (cv 0 left_mem_uIcc _ st.start)
    exact tendsto_nhds_unique_of_eventuallyEq
      (cb.tendsto_apply (tendsto_const_nhds.prodMk_nhds hz))
      tendsto_const_nhds (tt.mono fun _ hn => hn.null)
  · exact tendsto_nhds_unique_of_eventuallyEq
      (st.lives.tendsto_theta al tendsto_const_nhds hz tendsto_const_nhds)
      tendsto_const_nhds (tt.mono fun _ hn => hn.rate.trans h.portrait.rate.symm)

variable [ContactAPI] [YearAPI]

lemma stride : Twin (fun n => z (n+1)) z s.z := by
  have hz : Tendsto (fun n => z (n+1)) atTop (𝓝 s.z) :=
    h.pose.comp (tendsto_add_atTop_nat 1)
  have st := h.good.stays
  have ct := st.lives.tendsCAt_slice (st.along h.conv) tendsto_const_nhds tendsto_const_nhds
  refine Twin.of_eval hz h.pose (tendsCAt_id.sub ct) ?_ ?_
  · let L := ContinuousLinearMap.id ℝ Z - Dflow s.g 0 s.z p.P
    have i : Function.Injective L.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun x hx => h.portrait.not_fixed x
        (sub_eq_zero.mp (show x - Dflow s.g 0 s.z p.P x = 0 from hx)).symm
    let e := LinearEquiv.ofBijective _ ⟨i, LinearMap.injective_iff_surjective.mp i⟩
    exact ⟨e.toContinuousLinearEquiv, ((hasFDerivAt_id _).sub st.lives.hasFDerivAt).fderiv⟩
  · have q := Fine.step st.lives (fun u hu => h.next _ hu _ (st.mem u hu)) (Twin.refl hz)
    refine q.error.congr' ?_ (.refl ..)
    filter_upwards [h.ticket, (tendsto_add_atTop_nat 1).eventually h.ticket] with n hn hn'
    simp only [hn.fixed, hn'.fixed, sub_self, sub_zero]

lemma next_D :
    Twin (fun n => Dflow (G (n+1)) 0 (z (n+1)) p.P)
      (fun n => Dflow (G n) 0 (z n) p.P) (Dflow s.g 0 s.z p.P) :=
  Fine.D h.good.stays.lives (fun u hu => h.next _ hu _ (h.good.stays.mem u hu)) h.stride

omit [Slope.API] [CompactAPI] [AffAPI] [ContactAPI] [YearAPI] in
lemma gap :
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, δ ≤ modes p.P κ (α n) β 0 ∧
      ∀ i, i ≠ 0 → |modes p.P κ (α n) β i| ≤ modes p.P κ (α n) β 0 - δ := by
  have h0 : Tendsto (fun n => modes p.P κ (α n) β 0) atTop (𝓝 (modes p.P κ a β 0)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.sub h.slow.right))).rexp
  obtain ⟨δ, hδ, hd⟩ := exists_between
    (sub_pos.mpr (h.portrait.weights.modes_anti h.good.period (show (0:Fin 4)<1 from by decide)))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h.ticket, h0.eventually (lt_mem_nhds (lt_sub_iff_add_lt.mp hd))] with n hn hi
  have le : δ + modes p.P κ (α n) β 1 < modes p.P κ (α n) β 0 := hi
  refine ⟨(le_add_of_nonneg_right (modes_pos _).le).trans le.le, ?_⟩
  intro i hne
  rw [abs_of_pos (modes_pos _)]
  exact ((hn.weights.modes_anti h.good.period).antitone (show 1 ≤ i from by omega)).trans
    (le_sub_iff_add_le'.mpr le.le)

lemma score :
    ∃ c, OnScore s g c (fun n => (1 - α n)*κ*p.P) := by
  obtain ⟨probe, hp, hsep, hprobe⟩ := h.portrait.hasProbes
  let D n := Dflow (G n) 0 (z n) p.P
  let Q n := probe (α n, D n)
  let q := probe (a, Dflow s.g 0 s.z p.P)
  let d n := modes p.P κ (α n) β
  let c := (⟨z, Q, q, d⟩ : Score)
  have ht : Twin (fun n => Q (n+1)) Q q := (h.slow.prod h.next_D).post hp.contDiffAt
  have hl := h.good.stays.lives
  have f t ht := h.now t ht _ (h.good.stays.mem t ht)
  refine ⟨c, h.size, h.pose, ?_, ?_, ht.right, hsep, h.gap, ?_, ?_, ?_⟩
  · have e := (Fine.step hl f (Twin.refl h.pose)).error
    refine (e.sub h.stride.error).congr' ?_ (.refl ..)
    filter_upwards [h.ticket] with n hn
    rw [hn.fixed, sub_sub_sub_cancel_right]
  · have e := ((h.now _ left_mem_uIcc _ h.good.stays.start).normSq (Twin.refl h.pose)).error
    refine e.congr' ?_ (.refl ..)
    filter_upwards [h.ticket] with n hn
    rw [hn.null, sub_zero]
  · refine (isBigO_zero ..).congr_left fun n => ?_
    change 0 = Real.log (modes p.P κ (α n) β 0) - _
    rw [modes, Real.log_exp, ramp_zero, mul_comm κ, mul_comm p.P, sub_self]
  · intro y hy
    refine (Fine.affine hl f (Twin.of_right h.pose hy)).error.congr' ?_ (.refl ..)
    filter_upwards [h.ticket] with n hn
    rw [hn.rate, ← h.portrait.rate]
    rfl
  · intro y hy
    let E n := Dflow (s.window g n) 0 (y n) p.P
    let A n := (Q (n+1)).comp (E n) - (Q n).comp (D n)
    have e : A =O[atTop] rr :=
      ((ht.prod (Fine.D hl f (Twin.of_right h.pose hy))).post
        (contDiffAt_fst.clm_comp contDiffAt_snd)).error
    obtain ⟨C, hC⟩ := isBigO_iff.mp e
    refine ⟨C, ?_⟩
    filter_upwards [h.ticket, hC] with n hn he
    rw [Real.norm_eq_abs, abs_of_pos (rr_pos n)] at he
    intro v
    have eq : d n * Q n v = Q n (D n v) := (funext (hprobe hn v)).symm
    change ‖Q (n+1) (E n v) - d n * Q n v‖ ≤ _
    rw [eq]
    exact ((A n).le_opNorm v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

end Pack

end

/-! ## Actual launches -/

section

open Slope _root_.Set _root_.Filter Asymptotics Obs
open Coord hiding P
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open BaseStation Merger EngineConfig Stride

section
variable [BaseStation] [Stride] [EmitterStart] [EngineConfig] [Era] [Issue]

public lemma tide [Staged] [JacobiAnalysis] : Tide := by
  obtain ⟨_, _, hg, hb, _⟩ := Staged.bench
  constructor
  rw [← hg]
  exact JacobiAnalysis.noFlatTide hb.good hb.test hb.slices
end

namespace Post

def idx [Stride] (n : ℕ) := n * reps

lemma deep [Stride] : Tendsto idx atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_right n Stride.pos) tendsto_id

lemma deep_launch [Stride] (m : ℕ) :
    Tendsto (fun n => (m, idx n)) atTop deepI :=
  (tendsto_deeper_mk m).comp deep

def p [BaseStation] [Stride] [EmitterStart] := EmitterStart.onPeriod T

lemma time [BaseStation] [Stride] [EmitterStart] (n : ℕ) :
    (idx n : ℝ) * P = p.a n := by
  rw [idx, Nat.cast_mul, mul_assoc]
  rfl

def W [IField] : Set (V 4) :=
  {x | -IField.margin < x 0 ∧ rad (sp x) < 0.13}

lemma open_window [IField] : IsOpen W :=
  (isOpen_lt continuous_const (continuous_apply _)).inter
    (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const)

lemma radius [IField] {x} (hx : x ∈ W) : rad (sp x) < 0.1302 :=
  hx.2.trans (by norm_num)

def Bright [IField] (m : ℕ) : Prop :=
  ∀ x ∈ W, (IField.phys m x).IsSymm

lemma bright [Run] [BaseStation] [IField] [ITracks] :
    ∀ᶠ m in atTop, Bright m := by
  filter_upwards [ITracks.smooth] with m hm x hx using
    (hm x hx.1 (radius hx)).2.isSymm

section
variable [BaseStation] [Stride] [EmitterStart] [IField]

def lift (s : Station p) (m : ℕ) : Station p :=
  {s with L := fun n => IField.unit m (p.a n)}

lemma inside (hp : 0 < p.P) {t} {x} (ht : t ∈ uIcc 0 p.P) (hx : x ∈ p.D) :
    tx t x ∈ W := by
  rw [uIcc_of_le hp.le] at ht
  constructor
  · rw [tx_zero]
    exact (neg_lt_zero.mpr IField.margin_pos).trans_le ht.1
  · rw [sp_tx]
    exact (show rad x ≤ World.rim from hx).trans_lt (by norm_num [World.rim])

lemma sym (s : Station p) (hp : 0 < p.P) {m} (hm : Bright m)
    {x} (hx : x ∈ W) (n) :
    (((lift s m).window (IField.phys m)) n x).IsSymm := by
  refine (hm _ ⟨?_, ?_⟩).smul _
  · rw [Pi.add_apply, tx_zero]
    exact hx.1.trans_le (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp.le))
  · rw [sp_add, sp_tx, zero_add]
    exact hx.2

end

lemma order_le [Run] : (3 : ℕ∞ω) ≤ ↑(Merger.order Run.r) := by
  have : 3 ≤ Merger.order Run.r := by unfold Merger.order; omega
  exact_mod_cast this

section
variable [BaseStation] [Stride] [EmitterStart] [IField] [Run] [ITracks]
  {s : Station (Post.p)} {κ a β : ℝ}
  (h : Bench s κ a β) (hg : s.g = BaseStation.gi)
  {m : ℕ} (hm : Bright m)

include h hg hm

lemma track {t} (ht : t ∈ uIcc 0 p.P) {x} (hx : x ∈ p.D) :
    TendsMetricAt 3 atTop ((lift s m).window (IField.phys m)) s.g (tx t x) := by
  have hi := inside h.good.period ht hx
  have c := ((ITracks.window hi.1 (radius hi)).of_le order_le).reindex (deep_launch m)
  simp only [time, ← hg] at c
  have g := (h.good.conv t ht x hx).metric
  refine ⟨c, ⟨c.contDiffAt, g.eventually_isSymm, g.det_ne⟩, ?_⟩
  filter_upwards [tendsto_snd.eventually (open_window.eventually_mem hi)] with v hv
  exact sym s h.good.period hm hv _

lemma good : Good p (lift s m) (IField.phys m) := {
  h.good with
    scale := fun _ => IField.unit_pos _ _
    ratio := by
      have r := (ITracks.unit_ratio p.P).comp (deep_launch m)
      simp only [Function.comp_def, time, ← p.a_succ] at r
      exact r
    conv := fun _ ht _ hx => (track h hg hm ht hx).of_le (by decide)
}

omit [Run] [ITracks] hg hm in
lemma curv (wind : Bool) : (lift s m).Curvature wind :=
  ⟨h.curvature.peak, fun _ => h.curvature.winds rfl⟩

omit [Run] [ITracks] hg hm in
lemma test : JTest (lift s m) :=
  ⟨h.test.slice, h.test.fixed⟩

end

open scoped Assembly.Merger

section
variable [BaseStation] [BaseOK] [Stride] [EmitterStart] [IField] [Run] [ITracks]
  [EngineConfig] [Era] [Issue] [Staged] [EField]

lemma emitter (w : Bool) : EmitterGO w where
  engine := by
    obtain ⟨_, _, hg, h, _⟩ := Staged.bench
    filter_upwards [bright] with m hm
    exact ⟨_, good h hg hm, curv h w⟩

public lemma emitterA : EmitterGO true := emitter _
public lemma emitterC : EmitterGO false := emitter _
end

/-! ## Reading tickets on the launch stride

For fixed launch, compare its window at seam n to the ticket for index
n × reps, *without* the initial cycle offset. Indeed ticket-to-ticket errors,
even added over a bounded number of cycles, are affordable. Here we also
pass from powers of h to the slower reciprocal log-log scale.
-/

open Era (cal)

def mark [Era] [EngineConfig] [Stride] (n : ℕ) : ℝ :=
  cal.alpha script (idx n : ℤ)

lemma mark_tendsto [Era] [EngineConfig] [Stride] [ConfigValid] :
    Tendsto mark atTop (𝓝 script.lim) := by
  let j n := cal.label (idx n : ℤ)
  have hy : Tendsto (fun n => (j n).yr) atTop atTop :=
    cal.tendsto_yearOfCycle.comp (tendsto_natCast_atTop_atTop.comp deep)
  have hl := ConfigValid.allows.lim_a
  rw [Metric.tendsto_nhds]
  intro ε he
  have hb := hl.eventually (Metric.ball_mem_nhds _ he)
  filter_upwards [hy.eventually hb, hy.eventually ((tendsto_add_atTop_nat 1).eventually hb)]
    with n h₀ h₁
  exact convex_ball script.lim ε h₀ h₁ (sub_nonneg.mpr (cal.age_le_one (j n)))
    (cal.age_nonneg (j n)) (sub_add_cancel ..)

lemma idx_succ [Stride] (n : ℕ) : idx (n+1) = reps + idx n := by
  rw [idx, idx, add_mul, one_mul, add_comm]

lemma timed [BaseStation] [EngineConfig] [Era] [Era.Valid] :
    fw.Timed cal :=
  ⟨Era.Valid.period, Era.Valid.b, Era.Valid.slip, Era.runs⟩

lemma offset [Stride] (m : ℕ) : Tendsto (fun n => m + idx n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_left (idx n) m) deep

section
variable [BaseStation] [EngineConfig] [ConfigValid] [Era] [Era.Valid] [YearAPI]

lemma calendar_bounds : YearBounds cal script :=
  YearAPI.bounds ConfigValid.valid timed ConfigValid.allows

variable [Stride]

lemma slow : Twin (fun n => mark (n+1)) mark script.lim := by
  refine Twin.of_right mark_tendsto ?_
  have hr : (fun n => rr (idx n)) ~[atTop] rr := by
    simpa only [zero_add, idx] using YearAPI.rr_scale 0 reps Stride.pos
  have ha := calendar_bounds.alpha_step reps 1
  simp only [pow_one] at ha
  refine (((ha.comp_tendsto deep).isBigO.trans hr.isBigO)).congr_left ?_
  intro n
  rw [Function.comp_apply, mark, mark, idx_succ, add_comm reps]

lemma ratio (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Era.h (m + idx n)^a / rr n) atTop (𝓝 0) := by
  have h := calendar_bounds.h_rpow a ha 1
  simp only [pow_one] at h
  exact ((h.comp_tendsto (offset m)).trans_isBigO
    (YearAPI.rr_scale m reps Stride.pos).isBigO).tendsto_div_nhds_zero

lemma adjust {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {k : ℕ∞ω} {f : ℕ → E → F} {x : E} {a : ℝ} (ha : 0 < a)
    (h : TendsCAt k atTop (fun n v => (Era.h (m+idx n)^a)⁻¹ • f n v) 0 x) :
    TendsCAt k atTop (fun n v => (rr n)⁻¹ • f n v) 0 x := by
  refine ((tendsCAt_const (ratio m ha)).smul h).congr ?_ ?_
  · filter_upwards with ⟨n, v⟩
    have hp : 0 < Era.h (m+idx n)^a := Real.rpow_pos_of_pos (cal.h_pos _) a
    rw [div_eq_inv_mul, mul_smul, smul_inv_smul₀ hp.ne']
  · filter_upwards with v
    rw [Pi.zero_apply, smul_zero]

end

def book [Stride] [Issue] (n : ℕ) := Issue.gi (idx n)

def Rapid (u v : ℕ → MatField) (x : V 4) : Prop :=
  TendsCAt 3 atTop (fun n p => (rr n)⁻¹ • (u n p - v n p)) 0 x

lemma Rapid.refl (u) (x) : Rapid u u x := by
  unfold Rapid
  simp only [sub_self, smul_zero]
  exact tendsCAt_fixed

lemma Rapid.trans {u v w x} (h : Rapid u v x) (k : Rapid v w x) : Rapid u w x := by
  unfold Rapid at *
  refine (h.add k).congr ?_ ?_
  · filter_upwards with ⟨n, p⟩
    rw [← smul_add, sub_add_sub_cancel]
  · filter_upwards with p
    rw [Pi.zero_apply, add_zero]

lemma scale_tends (x : V 4) :
    TendsCAt 3 (atTop : Filter ℕ) (fun _ p => Real.exp (2 * stamp 0 (p 0)))
       (fun p => Real.exp (2 * stamp 0 (p 0))) x := by
  apply ContDiffAt.tendsCAt
  exact (contDiffAt_const.mul
    (((contDiffAt_pi.mp contDiffAt_id) 0).neg.add contDiffAt_const)).exp

section
variable [BaseStation] [Era] [Stride] [Issue]

section
variable [Target] [BiSeries] [BiGauge] [ECore] [Interior.Scene] [OnSchedule]

lemma limit {x : V 4} (hx : rad (sp x) < 0.13) :
    TendsCAt 3 atTop book BaseStation.gi x := by
  have le : 3 ≤ reserve Target.r := by unfold reserve; omega
  exact (scale_tends x).smul (((OnSchedule.limit x (hx.trans (by norm_num))).reindex deep).of_le
    (by exact_mod_cast le))

variable [EngineConfig] [ConfigValid] [Era.Valid] [YearAPI]

lemma single {x : V 4} (hx : rad (sp x) < 0.13) (m : ℕ) :
    Rapid (fun n => Issue.gi (m+1+idx n)) (fun n => Issue.gi (m+idx n)) x := by
  obtain ⟨a, ha, step⟩ := OnSchedule.step
  have le : 3 ≤ order2 := by unfold order2 reserve; omega
  refine adjust (m := m) ha ?_
  have s := (((step x (hx.trans (by norm_num))).reindex (offset m)).of_le
    (m := 3) (by exact_mod_cast le))
  refine ((scale_tends x).smul s).congr ?_ ?_
  · filter_upwards with ⟨n, q⟩
    simp only [Issue.gi, contracting]
    rw [add_right_comm m 1, ← smul_sub, smul_comm]
  · filter_upwards with q
    rw [Pi.zero_apply, smul_zero]

lemma multiple {x : V 4} (hx : rad (sp x) < 0.13) (m : ℕ) :
    Rapid (fun n => Issue.gi (m+idx n)) book x := by
  induction m with
  | zero =>
    simp only [zero_add]
    exact Rapid.refl book x
  | succ m ih => exact (single hx m).trans ih

lemma next {x : V 4} (hx : rad (sp x) < 0.13) :
    Rapid (fun n => book (n+1)) book x := by
  simp only [book, idx_succ]
  exact multiple hx reps

end

variable [Run] [IField] [IAccuracy] [EmitterStart] [EngineConfig] [ConfigValid] [Era.Valid] [YearAPI]

lemma transfer {x : V 4} (hx : x ∈ W) (m : ℕ) (s : Station p) :
    Rapid ((lift s m).window (IField.phys m)) (fun n => Issue.gi (m+idx n)) x := by
  obtain ⟨a, ha, h⟩ := IAccuracy.rate
  refine adjust (m := m) ha ?_
  have c := ((h.window hx.1 (radius hx)).of_le order_le).reindex (deep_launch m)
  simp only [time] at c
  exact c

lemma size (m : ℕ) (s : Station p) :
    (fun n => Real.log ((lift s m).L (n+1)/(lift s m).L n) + p.P) =O[atTop] rr := by
  obtain ⟨a, ha, h⟩ := IAccuracy.rate
  have c := (h.drift p.P).reindex (deep_launch m)
  simp only [time] at c
  have d := (adjust ha c).tendsto_apply tendsto_const_nhds
  refine isBigO_of_div_tendsto_nhds (.of_forall fun n h => ((rr_pos n).ne' h).elim) 0
    (d.congr fun n => ?_)
  simp only [Pi.div_apply, lift, IField.unit, smul_eq_mul]
  rw [← Real.exp_sub, Real.log_exp, p.a_succ, stamp, stamp, div_eq_inv_mul]
  congr 1
  abel

end

section

variable [BaseStation] [Era] [Stride] [Issue] [EmitterStart] [EngineConfig] [IField]
  {s : Station (Post.p)} {β : ℝ} (h : Bench s fw.κ script.lim β)
  (hg : s.g = BaseStation.gi)
  (hp : Prints T Issue.gi fw.κ (fun n => cal.alpha script (n : ℤ)) β)

variable [Target] [BiSeries] [BiGauge] [ECore] [Interior.Scene] [OnSchedule]
include h hg hp

lemma metric {t} (ht : t ∈ uIcc 0 p.P) {x} (hx : x ∈ p.D) :
    TendsMetricAt 3 atTop book s.g (tx t x) := by
  have hi := inside h.good.period ht hx
  have c := limit hi.2
  rw [← hg] at c
  have g := (h.good.conv t ht x hx).metric
  refine ⟨c, ⟨c.contDiffAt, g.eventually_isSymm, g.det_ne⟩, ?_⟩
  filter_upwards [tendsto_snd.eventually (open_window.eventually_mem hi),
    tendsto_fst.eventually (deep.eventually hp.sliced)] with v hv hm
  exact (hm v.2 hv.2).isSymm

variable [Run] [ITracks] [IAccuracy] [ConfigValid] [Era.Valid] [YearAPI]
  {m : ℕ} (hm : Bright m)

include hm

lemma prepare :
    ∃ z, Pack (lift s m) (IField.phys m) fw.κ script.lim β book mark z := by
  obtain ⟨U, hU, hu⟩ := eventually_iff_exists_mem.mp (deep.eventually hp.fire)
  choose! z hz using hu
  refine ⟨z, good h hg hm, h.portrait, h.unique, size m s, slow, ?_, ?_, ?_⟩
  · filter_upwards [hU] with n hn using hz n hn
  · intro t ht x hx
    have c := metric h hg hp ht hx
    exact ⟨c.reindex (tendsto_add_atTop_nat 1), c, next (inside h.good.period ht hx).2⟩
  · intro t ht x hx
    have hi := inside h.good.period ht hx
    exact ⟨track h hg hm ht hx, metric h hg hp ht hx,
      (transfer hi m s).trans (multiple hi.2 m)⟩

variable [Ready] [Slope.API] [CompactAPI] [AffAPI] [ContactAPI] [JacobiAnalysis]

lemma theoremAJ (ang : Tangential s.g s.z BaseStation.P fw.κ script.lim) :
    AJInputs fw script p BaseStation.gi (IField.phys m) := by
  obtain ⟨_, pack⟩ := prepare h hg hp hm
  obtain ⟨c, hs⟩ := pack.score
  have hp : p.P = reps * cal.P := by rw [← Era.Valid.aligned]; rfl
  have hk : fw.κ < 1 := by exact_mod_cast (Ready.κ_lt.trans (by norm_num) : (fw.κ : ℝ) < 1)
  have hd : p.schedule fw script cal reps = fun n => (1-mark n) * fw.κ * p.P := by
    funext n
    rw [Profile.schedule, mark, idx, Nat.cast_mul]
  rw [← hg]
  exact JacobiAnalysis.aj (s := lift s m) (c := c) ConfigValid.valid ConfigValid.allows
    timed Ready.lo_pos hk hp Ready.d_eq rfl pack.good (curv h true) (test h)
    (hd.symm ▸ hs) (by rw [← timed.period, ← Era.Valid.aligned]; exact ang) pack.unique

omit h hg hp hm in
public lemma launch [BaseOK] [Staged] [EField] : AJGO where
  success := by
    obtain ⟨_, _, hg, h, ang, hp⟩ := Staged.bench
    exact bright.mono fun _ hm => theoremAJ h hg hp hm ang

end
end Post
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Emitter.Facet.tide SmoothBranching.Emitter.Facet.Post.launch
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Emitter.Facet.Post.emitterA
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Emitter.Facet.Post.emitterC

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet
