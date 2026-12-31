module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Gate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.GateEinsteinScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Expansion and passage to gate

Take a small top margin for joining to I. On the buffer, the
expansion prototype in physical units matches exactly through that
margin, and solves the reduced equation. Throughout a core collar
we have approximate solution, with error on the scale of the square
budget. We verify the inputs for the auxiliary solver, with even its
correction fitting the year budget.

All choices are made before receiving the interior solution fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions

open BaseStation (P)
open _root_.Set _root_.Filter PDE World Gate Gate.Auxiliary
open scoped Topology _root_.ContDiff _root_.Matrix

local notation "X" => V 4
local notation "M" => Mat 4 4

/-! ### Plan -/

@[expose] public def lip := radiusAt 1

@[expose] public def topMargin [BaseStation] [IZone] := hem/8

open Splice ECore

public class EPlan [Target] [Era] [BaseStation] [Issue] [BiGauge] [ECore] [IZone] where
  rays : Set ((ℝ → X) × ℝ)
  w : ℝ
  pos : 0 < w
  small : w < clearance
  short : w < 1
  station : Station (order Target.r) (site rays)
  residual : ∀ p ∈ Metric.cthickening w K,
    TendsCAt order2 atTop (fun n q => price n • Ein.F BiGauge.e (Issue.ge n) q) 0 p
  margin : ∀ p ∈ Metric.thickening w K, -hem/2 < radClock (sp p)
  gate : RadGraph
  R : Gate.Region
  fit : GateFit P BaseStation.e Γ pin gate (w/2)
  choice : GateChoice P BaseStation.e pin K (w/2) lip R
  one : ∀ p, rim ≤ rad (sp p) → gate.gap p ≤ 0 → R.rho p = 1
  solver : Solver
  valid : Valid (order Target.r) (site rays) w solver

section

variable [Target] [Era] [BaseStation] [BaseOK] [Issue] [BiGauge] [ECore] [IZone]
  [BiSeries] [Interior.Scene] [OnSchedule] [EBase] [GateReady] [EinsteinAPI]

public theorem plan_exists : Nonempty EPlan := by
  obtain ⟨D, hD, h⟩ := OnSchedule.book.residual
  obtain ⟨rays, s⟩ := GateReady.station
  let d := (rim - radiusAt (-hem/2)) / Real.sqrt (3:ℕ)
  have hd : 0 < d := div_pos (sub_pos.mpr (by
    rw [← radiusAt_zero]
    exact radiusAt_strictMono (by linarith only [hem_pos]))) (by positivity)
  have z := lt_min (lt_min hD EBase.clearance_pos) (lt_min hd zero_lt_one)
  obtain ⟨w, ⟨solver, valid⟩, hw0, hw⟩ := ((EinsteinAPI.solver _ _ s).and
    (show ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioo 0 _ from Ioo_mem_nhdsGT z)).exists
  simp only [lt_min_iff] at hw
  obtain ⟨⟨wD, wc⟩, wd, w1⟩ := hw
  obtain ⟨g, R, f, c, o⟩ := GateReady.gate _ (half_pos hw0)
  have high : rim ≤ lip :=
    radiusAt_zero ▸ (radiusAt_strictMono zero_lt_one).le
  refine ⟨⟨rays, w, hw0, wc, w1, s, ?_, ?_, g, R, f, c _ le_rfl _ high, o, solver, valid⟩⟩
  · intro p hp
    have : p ∈ Metric.thickening D K :=
      Metric.cthickening_subset_thickening (δ₁ := ⟨w, hw0.le⟩) wD _ hp
    simpa only [slack_eq] using! h p this
  · intro p hp
    obtain ⟨q, hq, hqp⟩ := Metric.mem_thickening_iff.mp hp
    rw [dist_comm] at hqp
    have b := (rad_sub_rad_le (sp q) (sp p)).trans (rad_le _)
    rw [← dist_eq_norm] at b
    have c := (lt_div_iff₀' (by positivity : 0 < Real.sqrt (3:ℕ))).mp
      ((dist_sp_le q p).trans_lt (hqp.trans wd))
    rw [← not_le, radClock_le_iff (by linarith only [hem_le])]
    exact fun h => (b.trans_lt c).not_ge (sub_le_sub hq.1 h)

@[expose, instance_reducible] public def makePlan : EPlan :=
  Classical.choice plan_exists

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.makePlan

end

section
open EPlan

variable [Target] [Era] [BaseStation] [Issue] [IZone] [Shelf] [BiSeries]

@[expose] public def row (r : ERequest) : Row where
  σ p := dbl r.c (p 0)
  g := proto r
  δ t := BiSeries.δ r.n t / 4
  Λ := r.lambda
  μ p := r.lambda * taper hem (p 0)

variable [BaseOK] [BiGauge] [ECore] [EPlan]

@[expose, instance_reducible] public def makeEWorker : EWorker where
  solve r := solver.solve (row r)
  good r := Fresh r ∧ solver.good (row r)
  o := topMargin
  o_pos := div_pos hem_pos (by norm_num)
  gate := gate
  width := w/2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.makeEWorker

attribute [local instance] makeEWorker

public theorem makeEWorkerOK : EWorkerOK where
  continuous {s r} hr hs h := by
    let k := reserve Target.r
    have u (p : X) : TendsCAt k atTop (fun j => (row (s j)).σ) (row r).σ p := by
      have t := (contDiff_apply ℝ ℝ (0:Fin 4)).neg (n := k)
      exact tendsCAt_fixed.mul (t.contDiffAt.tendsCAt.neg.add
        (t.contDiffAt.tendsCAt.andThen (h.c _)))
    have out := valid.tends (p := fun j => row (s j)) (q := row r)
      (fun j => (hs j).2) hr.2
    refine fun p => out ?_ ?_ ?_ p trivial
    · exact fun p _ => (proto_tends hr.1 (fun j => (hs j).1) h p).of_le
        (by exact_mod_cast (show order Target.r ≤ reserve Target.r by unfold order reserve; omega))
    · have hk : (1 : ℕ∞ω) + 1 ≤ k := by
        exact_mod_cast (show 1+1 ≤ k by unfold k reserve; omega)
      exact fun p _ => ((u p).fderiv_right hk).clm gradRead
    · intro p _
      have t := ((cd_taper hem).of_le (show (k : ℕ∞ω) ≤ ∞ from
        WithTop.coe_le_coe.mpr le_top)).comp (contDiff_apply ℝ ℝ (0:Fin 4))
      exact (((tendsCAt_const h.lambda).mul t.contDiffAt.tendsCAt).mul
        ((u p).post (g := Real.exp) (by fun_prop))).of_le (by simp)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.makeEWorkerOK

end

/-! ### Cost of residuals -/

namespace Near

variable {I : Type} {l : Filter I} {k m : ℕ} {c : I → ℝ} {p : X}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma gradient {f g : I → X → F} {z} (h : Near k l c f g z p)
    (hm : m + 1 ≤ k) :
    Near m l c (fun i => grad (f i)) (fun i => grad (g i)) (grad z) p :=
  (h.fderiv_right hm).post (φ := gradRead) (gradRead (d := 4) (F := F)).contDiff.contDiffAt

lemma partials {f g : I → X → F} {z} (h : Near k l c f g z p)
    (hm : m + 1 ≤ k) (j) :
    Near m l c (fun i => pd j (f i)) (fun i => pd j (g i)) (pd j z) p :=
  (h.gradient hm).post (contDiff_apply ℝ F j).contDiffAt

lemma sum {f g : Fin 4 → I → X → F} {z : Fin 4 → X → F}
    (h : ∀ i, Near k l c (f i) (g i) (z i) p) (s : Finset (Fin 4)) :
    Near k l c (fun j x => ∑ i ∈ s, f i j x) (fun j x => ∑ i ∈ s, g i j x)
      (fun x => ∑ i ∈ s, z i x) p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .refl tendsCAt_fixed
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((h a).prodMk ih).post (φ := fun z => z.1 + z.2) (contDiffAt_fst.add contDiffAt_snd)

lemma wave {f g : I → X → M} {z} (h : Near k l c f g z p) (hz : (z p).det ≠ 0)
    (hm : m + 2 ≤ k) :
    Near m l c (fun i x => wavePrincipal (f i x)⁻¹ (f i) x)
      (fun i x => wavePrincipal (g i x)⁻¹ (g i) x)
      (fun x => wavePrincipal (z x)⁻¹ z x) p := by
  unfold wavePrincipal
  have h1 : m + 1 + 1 ≤ k := hm
  have h0 := h.of_le (show m ≤ k by omega)
  refine sum ?_ _
  intro a
  refine sum ?_ _
  intro b
  have inv := h0.post (φ := fun y => y⁻¹ a b)
    ((contDiffAt_id.matrix_inv hz).matrix_elem a b)
  exact (inv.prodMk ((h.partials h1 b).partials le_rfl a)).post
    (φ := fun y => y.1 • y.2) (contDiffAt_fst.smul contDiffAt_snd)

lemma op {f g : I → X → M} {z} (h : Near k l c f g z p) (hz : (z p).det ≠ 0)
    {S : X → Ein.Settings} (hs : ContDiffAt ℝ k S p)
    (hm : m + 2 ≤ k) :
    Near m l c (fun i => Ein.F S (f i)) (fun i => Ein.F S (g i)) (Ein.F S z) p := by
  have h1 : m + 1 ≤ k := by omega
  have h0 : m ≤ k := by omega
  have s := Near.refl (l := l) (c := c) hs.tendsCAt
  have u := ((s.of_le h0).prodMk (s.gradient h1)).prodMk ((h.of_le h0).prodMk (h.gradient h1))
  have low := u.post (φ := fun y => Ein.P y.1.1 y.1.2 y.2.1 y.2.2)
    (Ein.P_cd contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.fst contDiffAt_snd.snd hz)
  exact ((h.wave hz hm).prodMk low).post (φ := fun y => y.1 - y.2)
    (contDiffAt_fst.sub contDiffAt_snd)

end Near

section

variable [BaseStation]

/-- Physical windows in constant length units. -/
@[expose] public def viewport [IField] (g : ℕ → X → M) (i : Slot) : X → M :=
  Coord.window (expanding (IField.c i.1) (g i.1)) (i.2 * P)
    (IField.unit i.1 (-(i.2 * P)))

public lemma Near.viewport [Issue] [IField] {k : ℕ} {c : Slot → ℝ} {g : ℕ → X → M} {p}
    (h : Near k deep c (spread g) (fun i => Issue.e (page i)) BaseStation.e p)
    (hc : Near k deep c increment 0 0 (-(p 0))) :
    Near k deep c (viewport g) (fun i => Issue.ge (page i)) BaseStation.ge p := by
  refine (h.stamped ((contDiff_apply ..).neg).contDiffAt hc).congr ?_
    (.of_forall fun _ => rfl) (.refl ..)
  filter_upwards with ⟨i, x⟩
  unfold increment
  rw [shift_unit, Merger.viewport, Coord.window, expanding, smul_smul, Pi.add_apply, tx_zero, neg_add]
  rfl

lemma mkTracks {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → X → F} {f₀}
    (s : ∀ n, ContDiff ℝ ∞ (f n))
    (p : ∀ n, PerOn univ (f n))
    (b : BiPer P f₀)
    (h : ∀ (j : ℕ) x, TendsCAt j deep (spread f) f₀ x) (k : ℕ) :
    Tracks k P f f₀ :=
  ⟨s, p, b, h k, .of_forall fun n x =>
    ⟨.of_forall fun _ => ((s n).comp (cd_wake _)).contDiffAt,
     fun j => Slow.of_tendsto (((h j x).reindex (tendsto_deeper_mk n)).tendsto_jet j le_rfl)⟩⟩

end

namespace Expand

open EPlan
open scoped Assembly.Target

variable [Run] [Era] [BaseStation] [IField] [BiSeries] [Supply]

lemma rise_tends (j : ℕ) (x) :
    TendsCAt j deep (rise IField.c) stationScale x := by
  have ht := (contDiff_apply ℝ ℝ (0 : Fin 4) (n := j)).contDiffAt (x := x)
  refine ((tendsCAt_fixed (c := (2:ℝ))).mul (ht.tendsCAt.add
    (ht.neg.tendsCAt.andThen (Supply.drift j (-(x 0))).left))).congr ?_ ?_
  · filter_upwards with ⟨i, y⟩
    rw [rise, dbl, dbl, time_wake, neg_add, ← mul_sub, ← shift_stamp, stamp, neg_neg]
    rfl
  · filter_upwards with y
    rw [Pi.zero_apply, add_zero]
    rfl

variable [Issue] [Shelf] [IZone]

@[expose] public def input (n : ℕ) := row (request n)

lemma smooth_scale (n) : ContDiff ℝ ∞ (input n).σ := by
  have ht := (contDiff_apply ℝ ℝ (0 : Fin 4) (n := ∞)).neg
  exact contDiff_const.mul (ht.neg.add ((Supply.smooth n).comp ht))

omit [Supply] in
lemma per_scale (n) : PerOn univ (input n).σ := by
  refine PerOn.mk fun x _ v => ?_
  simp only [input, row, time_add_latt4]

lemma track_scale (k) : Tracks k P (fun n => (input n).dσ) (grad stationScale) := by
  refine mkTracks ?_ ?_ ?_ ?_ k
  · intro n
    exact (gradRead (d := 4) (F := ℝ)).contDiff.comp
      ((smooth_scale n).fderiv_right (by decide))
  · exact fun n => ((per_scale n).fderiv isOpen_univ).comp gradRead
  · let L : X →L[ℝ] ℝ := (2:ℝ) • ContinuousLinearMap.proj 0
    have e : grad stationScale = fun _ => gradRead L := by
      funext x
      change gradRead (fderiv ℝ L x) = _
      rw [L.fderiv]
    rw [e]
    exact BiPer.const _
  · intro j x
    refine (((rise_tends (j+1) x).fderiv_right (by simp)).clm gradRead).congr ?_ (.refl ..)
    filter_upwards with ⟨i,y⟩
    have e : rise IField.c i = fun z =>
      (input i.1).σ (tx (i.2 * P) 0 + z) - dbl (IField.c i.1) (i.2 * P) := rfl
    rw [e, fderiv_sub_const, fderiv_comp_add_left]
    rfl

variable [BaseOK] [ITracks]

lemma pot (k : ℕ) (p) :
    Near k deep weight (spread fun n => (input n).lam) 0 0 p :=
  near_potential Supply.tiny (ITracks.drift.mono fun _ h => h.1)
    (rise_tends k) ⟨hem_pos, hem_short⟩ p

lemma track_pot (k) : Tracks k P (fun n => (input n).lam) 0 := by
  refine mkTracks ?_ ?_ (BiPer.const _) (fun j p => (pot j p).left) k
  · exact fun n => (contDiff_const.mul ((cd_taper _).comp
      (contDiff_apply ..))).mul (smooth_scale n).exp
  · intro n
    refine PerOn.mk fun x _ v => ?_
    simp only [Row.lam, input, row, time_add_latt4]

variable [IRule] [BiGauge] [ECore] [Interior.Scene] [OnSchedule] [EBase] [EPlan]

local notation "ord" => order Run.r

omit [ITracks] in
lemma track_metric : Tracks (ord+6) P (fun n => (input n).g) BaseStation.e where
  smooth _ := proto_smooth _
  space _ := proto_per _
  bi := station.per
  approaches p := ((fine_proto p).left.of_le (by
    exact_mod_cast (show ord+6 ≤ Run.r+12000-2 by unfold order; omega)))
  slow := .of_forall fun n p => (fine_proto p).slow n

lemma residual_tiny {p} (hp : p ∈ Metric.cthickening w K) :
    TendsCAt (ord+4 : ℕ) deep
      (fun i x => weight i •
        spread (fun n => (input n).residual (site rays) (input n).g) i x) 0 p := by
  have h2 : ord+4+2 ≤ order2 := by
    change Run.r+11300+4+2 ≤ Run.r+12000-2; omega
  have h0 : ord+4 ≤ order2 := by omega
  have det : (BaseStation.ge p).det ≠ 0 :=
    ((EBase.sliced p).smul (Real.exp_pos _)).det_ne
  have v : Near order2 deep weight (viewport fun n => (input n).g)
      (fun i => Issue.ge (page i)) BaseStation.ge p :=
    (fine_proto p).toNear.viewport (Supply.drift ..)
  have hs := (EBase.smooth.of_le
    (show (↑order2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := p)
  -- Geometry part of the wave error, in windows.
  have wav : TendsCAt (ord+4 : ℕ) deep
      (fun i x => weight i • Ein.F BiGauge.e (viewport (fun n => (input n).g) i) x) 0 p := by
    have t := ((residual _ hp).of_le (Nat.cast_le.mpr h0)).reindex page_tendsto
    simpa only [← smul_add, sub_add_cancel, weight, Pi.zero_apply, add_zero] using!
      (v.op det hs h2).small.add t
  -- Cosmological part.
  have tiny : TendsCAt (ord+4 : ℕ) deep
      (fun i x => weight i * spread (fun n => (input n).lam) i x) 0 p := by
    simpa using! (pot (ord+4) p).small
  have g : TendsCAt (ord+4 : ℕ) deep (spread fun n => (input n).g) BaseStation.e p :=
    (fine_proto p).left.of_le (by exact_mod_cast h0)
  refine (wav.add (((tendsCAt_fixed (c := (2:ℝ))).mul tiny).smul (g.clm symmMat))).congr ?_ ?_
  · filter_upwards with ⟨i,x⟩
    have shift : Ein.F BiGauge.e (viewport (fun n => (input n).g) i) x =
        Ein.F BiGauge.e ((input i.1).physical (input i.1).g) (wake i.2 x) := by
      have per : (fun y => BiGauge.e (wake i.2 y)) = BiGauge.e :=
        funext (periodic_wake EBase.time_s i.2)
      unfold viewport Coord.window
      rw [Ein.F_smul (inv_pos.mpr (pow_pos (IField.unit_pos ..) _))]
      have he := Ein.F_translate BiGauge.e ((input i.1).physical (input i.1).g)
        (tx (i.2 * P) 0) x
      simp_rw [add_comm _ (tx _ _)] at he
      unfold wake at per
      rw [per] at he
      exact he
    rw [shift, spread, spread, spread, Row.residual, Ein.FΛ, smul_add]
    rw [show (site rays).S = BiGauge.e from rfl]
    congr 1
    rw [Row.physical, map_smul, smul_smul, smul_smul, Row.lam]
    congr 1
    ring
  · exact .of_forall fun _ => by simp

end Expand

lemma tiny_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Era]
    {k : ℕ} {f : Slot → X → F} {p : X} {ε : ℝ} (hε : 0 < ε)
    (h : TendsCAt k deep (fun i x => weight i • f i x) 0 p) :
    ∀ᶠ z in deep ×ˢ 𝓝 p, jnorm k (f z.1) z.2 ≤ (weight z.1)⁻¹ * ε := by
  have hj : ∀ᶠ z in deep ×ˢ 𝓝 p, ∀ j : Fin (k+1),
      ‖iteratedFDeriv ℝ j (weight z.1 • f z.1) z.2‖ ≤ ε := by
    rw [eventually_all]
    intro j
    have t := (h.tendsto_jet j
      (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))).norm
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] at t
    exact t.eventually (ge_mem_nhds hε)
  filter_upwards [hj, h.eventually_contDiffAt le_rfl (by simp)] with ⟨i,x⟩ hj hx
  have hw := (inv_pos.mpr (weight_pos i)).le
  dsimp only
  nth_rw 1 [← inv_smul_smul₀ (weight_pos i).ne' (f i)]
  rw [jnorm_const_smul _ (show ContDiffAt ℝ k (weight i • f i) x from hx),
    Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left
    (jnorm_le_iff.mpr fun j h => hj ⟨_, Nat.lt_succ_of_le h⟩) hw

section

variable [BaseStation]

public lemma phase_rep [BaseOK] (x : X) :
    ∃ p : X, p 0 ∈ Icc 0 P ∧ wake (cycle P (x 0)) p = x := by
  refine ⟨x - tx (cycle P (x 0) * P) 0, Ico_subset_Icc_self (phase_mem BaseOK.P_pos (x 0)), ?_⟩
  exact add_sub_cancel ..

private lemma back_wake (k : ℤ) (p) : wake (-k) (wake k p) = p := by
  rw [wake, wake, ← add_assoc, ← tx_add]
  simp

lemma phase_thick {s : Set X} (hs : Function.Periodic (fun x => x ∈ s) (tx P 0))
    {k : ℤ} {p} {w} (h : wake k p ∈ Metric.thickening w s) :
    p ∈ Metric.thickening w s := by
  obtain ⟨q, hq, hd⟩ := Metric.mem_thickening_iff.mp h
  have e : wake (-k) q ∈ s := (periodic_wake hs (-k) q).symm ▸ hq
  refine Metric.mem_thickening_iff.mpr ⟨_, e, ?_⟩
  rw [← back_wake k p, wake, show wake (-k) q = tx ((-k:ℤ)*P) 0 + q from rfl, dist_add_left]
  exact hd

end

open scoped Assembly.Target
open EPlan
local notation "ord" => order Run.r

namespace Expand

variable [Run] [IField] [Era] [BaseStation] [Issue] [IZone] [Shelf] [BiSeries]
  [BiGauge] [ECore] [EPlan] [BaseOK] [EBase]
  [ITracks] [IRule] [Supply] [Interior.Scene] [OnSchedule]

lemma residual_bound :
    ∀ᶠ n in atTop, ∀ x ∈ Metric.thickening w K,
      jnorm (ord+4) ((input n).residual (site rays) (input n).g) x ≤ (input n).δ (x 0) ^ 2 := by
  let R := Real.sqrt (3:ℕ) * 2
  have ALL : ∀ᶠ i in deep, ∀ x ∈ {x : X | x 0 ∈ Icc 0 P ∧ rad (sp x) ≤ R} ∩ Metric.cthickening w K,
      jnorm (ord+4) (spread (fun n => (input n).residual (site rays) (input n).g) i) x ≤
        (weight i)⁻¹ * (1 / 4 ^ 2) :=
    (compact_box.inter_right Metric.isClosed_cthickening).eventually_all
      fun _ hp => tiny_bound (by norm_num) (residual_tiny hp.2)
  filter_upwards [(eventually_deeper.mp ALL).1] with n hn
  intro x hx
  obtain ⟨p,t,e⟩ := phase_rep x
  have hp : p ∈ Metric.thickening w K :=
    phase_thick station.ramps.periodic (e.symm ▸ hx)
  have r : rad (sp p) ≤ R := by
    apply (rad_le _).trans
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨q,hq,d⟩ := Metric.mem_thickening_iff.mp hp
    obtain ⟨c,hc,a⟩ := station.ramps.fit
    have b := (norm_sub_norm_le (sp p) (sp q))
    rw [← dist_eq_norm] at b
    linarith only [b.trans_lt (((dist_sp_le p q).trans_lt d).trans short), a q hq, hc]
  have b := hn (cycle P (x 0)) p ⟨⟨t,r⟩, Metric.thickening_subset_cthickening _ _ hp⟩
  unfold spread wake at b
  unfold wake at e
  dsimp only at b
  rw [jnorm_comp_add_left, e, weight, price, inv_inv, mul_one_div] at b
  change _ ≤ (BiSeries.δ n (x 0) / 4) ^ 2
  rwa [div_pow, delta]

omit [ITracks] in
lemma sliced_buffer :
    ∀ᶠ n in atTop, ∀ x, rad (sp x) < 1 →
      Sliced ((input n).physical (input n).g x) := by
  have sl : ∀ᶠ i in deep, ∀ p : X, (p 0 ∈ Icc 0 P ∧ rad (sp p) ≤ 1) →
      Sliced ((input i.1).g (wake i.2 p)) :=
    compact_box.eventually_all fun p _ =>
      ((track_metric.approaches p).tendsto.eventually (EBase.sliced p).eventually_symm).mono
        fun _ h => h (proto_symm ..)
  filter_upwards [(eventually_deeper.mp sl).1] with n hn
  intro x hx
  obtain ⟨p,t,e⟩ := phase_rep x
  rw [← e] at hx ⊢
  rw [sp_wake] at hx
  exact (hn _ p ⟨t,hx.le⟩).smul (Real.exp_pos _)

end Expand

/-- Constraint and reduced equation wherever the buffer match is
in force locally. -/
public lemma buffer [BiGauge] [Compatible] [Ein.Reduction] [CurvatureAPI]
    {Λ : ℝ} {i e : X → M} {x : X}
    (hi : Coord.IsMetricAt 2 i (switch x))
    (hr : Coord.ricci i (switch x) = Λ • i (switch x))
    (he : ContDiffAt ℝ 2 e x) (hs : ContDiffAt ℝ 1 BiGauge.e x)
    (hm : e =ᶠ[𝓝 x] Coord.pullback switch i)
    (h : ∀ᶠ y in 𝓝 x, radClock (sp y) ∈ Icc (-0.5) 2 ∧
      Sliced (e y) ∧ (∀ᶠ z in 𝓝 (switch y), Sliced (i z)) ∧ Ein.C BiGauge.i i (switch y) = 0) :
    Ein.FΛ Λ BiGauge.e e x = 0 ∧ Ein.C BiGauge.e e x = 0 := by
  have sl : ∀ᶠ y in 𝓝 x, Sliced (Coord.pullback switch i y) := (hm.and h).mono fun _ hy => hy.1 ▸ hy.2.2.1
  have cd := continuous_switch.continuousAt.eventually
    (hi.contDiffAt.eventually (by decide))
  have hc : ∀ᶠ y in 𝓝 x, Ein.C BiGauge.e (Coord.pullback switch i) y = 0 := by
    filter_upwards [h, sl, cd] with y hy hs hd
    exact Compatible.gauge _ _ hy.1 (hd.of_le (by decide)) hy.2.2.1 hs hy.2.2.2
  have mp : Coord.IsMetricAt 2 (Coord.pullback switch i) x :=
    ⟨he.congr_of_eventuallyEq hm.symm, sl.mono fun _ s => s.isSymm, sl.self_of_nhds.det_ne⟩
  rw [Ein.FΛ_congr _ .rfl hm, Ein.C_congr .rfl hm]
  refine ⟨(Ein.ricci_iff Λ hs mp hc).mp ?_, hc.self_of_nhds⟩
  rw [hi.ricci_pullback (contDiff_switch.contDiffAt.of_le (by decide))
      (pull_det_ne_iff.mp mp.det_ne).2, Coord.pullback, hr, smul_pull]
  rfl

public lemma strict_iff_temporal (g : M) (f : X → ℝ) (x) :
    Strict g (fderiv ℝ f x) ↔ (Cone.ofSlice g).temporal (grad f x) := by
  have e (v) : fderiv ℝ f x v = grad f x ⬝ᵥ v := by
    rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
    rfl
  simp_rw [Strict, Cone.temporal, e]

public lemma lip_rad [Target] [BaseStation] [BiGauge] [ECore] [EBase] (x : X)
    (h : rad (sp x) = lip) :
    (Cone.ofSlice (BaseStation.e x)).temporal (grad (fun y => rad (sp y)) x) := by
  rw [← strict_iff_temporal]
  exact EBase.radial _ (by rw [(radClock_eq_iff (by norm_num)).mpr h]; exact ⟨by norm_num, le_rfl⟩)

namespace Expand

section

variable [Run] [IField] [Era] [BaseStation] [Issue] [IZone] [Shelf] [BiSeries]
  [BiGauge] [ECore] [EPlan]

public class Unlocked : Prop where
  outcome : Result ord (site rays) w R lip topMargin input solver

omit [BiGauge] [ECore] [EPlan] in
lemma early_mu [BaseOK] (n) (x : X) (h : x 0 < topMargin) :
    (input n).μ x = Run.lambda n := by
  change x 0 < hem / 8 at h
  change Run.lambda n * taper hem (x 0) = _
  rw [taper_one hem_pos (by linarith only [h, hem_pos]), mul_one]

end

variable [Run] [IField] [Era] [BaseStation] [Issue] [IZone] [Shelf] [BiSeries]
  [BiGauge] [ECore] [EPlan] [BaseOK] [EBase]
  [ITracks] [IRule] [Supply] [Interior.Scene] [OnSchedule]

variable [Compatible] [Ein.Reduction] [CurvatureAPI] [IFacts] [IGauge]

public theorem makeUnlocked : Unlocked := by
  refine ⟨valid.result ?_⟩
  refine
    { radius := ⟨radiusAt_pos _, ((radiusAt_strictMono (show (1:ℝ)<2 by norm_num)).trans
        radius_two).trans (by norm_num)⟩
      temporal := lip_rad
      gate := choice
      pos := fun _ _ => div_pos (delta_pos ..) (by norm_num)
      mono := fun n _ _ h => div_le_div_of_nonneg_right (delta_mono n h) (by norm_num)
      small := ?_
      mu := early_mu
      smooth := smooth_scale
      metric := track_metric
      scale := track_scale _
      potential := track_pot _
      symm := .of_forall fun _ _ => proto_symm ..
      residual := residual_bound
      exact := ?_ }
  · simpa only [zero_div] using! tends_delta.div_const 4
  filter_upwards [proto_match, sliced_buffer, IFacts.smooth, IFacts.vac, IGauge.gauge]
    with n eq sl sm vac gauge
  intro x hx ht hr
  have hx' : ∀ᶠ y in 𝓝 x,
      y 0 ≤ hem/4 ∧ radClock (sp y) ∈ Icc (-hem/2) (1+1/4) :=
    ((continuous_apply 0).continuousAt.eventually
      (ge_mem_nhds (show x 0 < hem/4 by
        unfold topMargin at ht; linarith only [ht, hem_pos]))).and
    ((continuous_radClock.comp continuous_sp).continuousAt.eventually
      (Icc_mem_nhds (margin _ hx)
        (((radClock_le_iff (by norm_num)).mpr hr).trans_lt (by norm_num))))
  have ok : ∀ᶠ y in 𝓝 x, -IField.margin < switch y 0 ∧
      rad (sp (switch y)) ∈ Ioo 0.124 0.1302 := by
    filter_upwards [hx'] with y hy
    rw [IRule.eq, sp_switch]
    exact buffer_ok (by linarith only [hy.1, hem_pos])
      ⟨by linarith only [hy.2.1, hem_pos], hy.2.2.trans (by norm_num)⟩
  have sq : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 (switch y), Sliced (IField.phys n z) := by
    filter_upwards [ok] with y hy
    filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hy.1),
      (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hy.2.2)]
      with z t hz
    exact (sm z t hz).2
  obtain ⟨t,-,r⟩ := ok.self_of_nhds
  obtain ⟨cd,s⟩ := sm _ t r
  have mi : Coord.IsMetricAt 2 (IField.phys n) (switch x) :=
    ⟨cd.of_le (by decide), sq.self_of_nhds.mono fun _ h => h.isSymm, s.det_ne⟩
  rw [Row.residual, early_mu n x ht]
  refine buffer mi (vac _ t r)
    (((smooth_scale n).exp.smul (track_metric.smooth n)).contDiffAt.of_le (by decide))
    (EBase.smooth.contDiffAt.of_le (by decide))
    (hx'.mono fun _ h => eq _ h.1 h.2) ?_
  filter_upwards [ok, sq, hx'] with y h g hy
  exact ⟨⟨by linarith only [hy.2.1, hem_le], hy.2.2.trans (by norm_num)⟩,
    sl y (by rw [← sp_switch]; exact h.2.2.trans (by norm_num)),
    g, gauge _ h.1 h.2.2 h.2.1⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.Expand.makeUnlocked

end Expand

/-! ### Reporting from solver to the chambers -/

namespace Expand

open Era
open scoped Assembly.Worker

attribute [local instance] makeEWorker

section
variable [Era]

def toll (i : Slot) := Y (page i) ^ 3

lemma toll_pos (i) : 0 < toll i := pow_pos (Y_pos _) _

lemma tends_toll : Tendsto toll deep atTop :=
  ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_Y).comp page_tendsto

lemma toll_β :
    Tendsto (fun i => toll i * β (page i)) deep (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_Y.comp page_tendsto)).congr fun i => ?_
  simp only [Function.comp_apply, toll, β]
  have := (Y_pos (page i)).ne'
  field_simp

lemma toll_ratio : Tendsto (fun i => toll i / weight i) deep (𝓝 0) := by
  simp only [weight, price, div_inv_eq_mul, sq, ← mul_assoc]
  simpa only [mul_zero] using! toll_β.mul (tendsto_β.comp page_tendsto)

lemma toll_moved (d : ℤ) :
    Tendsto (fun i => toll i * β (page (move d i))) deep (𝓝 0) := by
  have t := toll_β.mul (move_ratio' d).sqrt
  rw [zero_mul] at t
  refine t.congr fun i => ?_
  rw [weight, weight, price, price, inv_div_inv, ← div_pow,
    Real.sqrt_sq (div_pos (β_pos _) (β_pos _)).le, mul_assoc, mul_div_cancel₀ _ (β_pos _).ne']

end

variable [Run] [IField] [Era] [BaseStation] [Issue] [IZone] [Shelf] [BiSeries]
  [BiGauge] [ECore] [EPlan] [BaseOK] [Unlocked]

local notation "solved" => fun n => solver.solve (input n)

omit [Unlocked] in
lemma physical (n : ℕ) :
    EField.phys n = (input n).physical (solver.solve (input n)) := rfl

public theorem makeEReady [ITracks] [IRule] : EReady where
  often := by
    filter_upwards [Unlocked.outcome.success, fresh_requests] with n s f
    exact ⟨f,s.1⟩

public theorem makeETracks [Supply] [ITracks] [IRule] : ETracks where
  tends := Unlocked.outcome.approach
  short := (by unfold topMargin; linarith only [hem_pos] : topMargin < hem).trans hem_short
  over := by
    change 2 * (hem/8) < IField.margin
    rw [IRule.eq]
    linarith only [hem_le_zone, hem_pos]
  matched := by
    filter_upwards [Unlocked.outcome.success, proto_match] with n s eq
    intro p ht hx
    change p 0 < hem/8 at ht
    rw [physical, Row.physical,
      s.2.buffer _ ht ((radClock_le_iff (by norm_num)).mp hx.2)]
    exact eq p (by linarith only [ht, hem_pos]) ⟨
      le_trans (by linarith only [hem_pos] : -hem/2 ≤ -(hem/8)) hx.1,
      hx.2.trans (by norm_num)⟩
  reg := by
    filter_upwards [Unlocked.outcome.success] with n s
    rw [physical]
    exact ⟨((smooth_scale n).exp.of_le (WithTop.coe_le_coe.mpr le_top)).smul (Unlocked.outcome.cd n),
      fun x => (s.2.sliced x).smul (Real.exp_pos _)⟩

section

variable [Supply] [IRule] [EBase] [Interior.Scene] [OnSchedule]

lemma accurate (p) :
    Near ord deep toll (spread solved) (fun i => Issue.e (page i)) BaseStation.e p := by
  have bg : Near ord deep toll (spread fun n => (input n).g)
      (fun i => Issue.e (page i)) BaseStation.e p :=
    ((fine_proto p).toNear.of_le order_order2).ratio
      (.of_forall fun _ => (weight_pos _).ne') toll_ratio
  refine Near.trans (Near.of_small tends_toll bg.left ?_) bg
  obtain ⟨d, hd⟩ := exists_int_gt (p 0 / P)
  have b : ∀ n k (x : X), x 0 < d * P →
      (input n).δ (wake k x 0) ≤ β (page (move d (n,k))) := by
    intro n k x hx
    apply le_trans (div_le_self (delta_pos ..).le (by norm_num : (1:ℝ) ≤ 4))
    refine (delta_mono n (show wake k x 0 ≤ (↑(k+d) : ℝ) * P from ?_)).trans_eq ?_
    · rw [time_wake, Int.cast_add, add_mul]; gcongr
    · rw [delta, (cycle_eq_iff BaseOK.P_pos).mpr ⟨le_rfl, lt_add_of_pos_right _ BaseOK.P_pos⟩]
      rfl
  refine tiny_of_bound (f := spread fun n => solver.solve (input n) - (input n).g)
    (toll_moved d) toll_pos ?_
  filter_upwards [tendsto_snd.eventually ((continuous_apply 0).continuousAt.eventually
    (gt_mem_nhds ((div_lt_iff₀ BaseOK.P_pos).mp hd)))] with ⟨⟨n,k⟩,x⟩ hx
  constructor
  · exact (((Unlocked.outcome.cd n).sub ((proto_smooth _).of_le
      (WithTop.coe_le_coe.mpr le_top))).comp (cd_wake k)).contDiffAt
  · unfold spread wake
    rw [jnorm_comp_add_left]
    exact (Unlocked.outcome.close n _).trans (b _ _ _ hx)

public theorem makeEAccuracy : EAccuracy where
  normalized p := (accurate p).small
  window p :=
    ((accurate p).viewport ((Supply.drift _ _).ratio
      (.of_forall fun _ => (weight_pos _).ne') toll_ratio)).small

lemma launch_close :
    ∀ᶠ i in deepTime, ∀ x : V 3,
      ‖EField.e i.1 (tx i.2 x) - BiSeries.e i.1 (tx i.2 x)‖ ≤ BiSeries.δ i.1 i.2 / 2 := by
  have slab : ∀ᶠ i in deep, ∀ x ∈ slabReps (Icc 0 P),
      ‖spread (fun n => (input n).g) i x - Issue.e (page i) x‖ ≤ β (page i) / 4 := by
    refine (isCompact_slabReps isCompact_Icc).eventually_all fun x _ => ?_
    filter_upwards [tiny_bound (f := fun i x =>
        spread (fun n => (input n).g) i x - Issue.e (page i) x)
        (by norm_num : (0:ℝ)<1/4) (fine_proto x).small,
      (tendsto_β.comp (page_tendsto.comp tendsto_fst)).eventually
        (ge_mem_nhds zero_lt_one)] with z h hz
    refine (norm_le_jnorm _ (fun x =>
      spread (fun n => (input n).g) z.1 x - Issue.e (page z.1) x) _).trans (h.trans ?_)
    rw [weight, price, inv_inv, mul_one_div, sq]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (β_pos _).le hz) (by norm_num)
  filter_upwards [(tendsto_cycle_deep BaseOK.P_pos).eventually slab] with ⟨n,t⟩ h
  intro x
  have solver_near : ‖EField.e n (tx t x) - (input n).g (tx t x)‖ ≤ BiSeries.δ n t / 4 :=
    (norm_le_jnorm _ (solver.solve (input n) - (input n).g) _).trans (Unlocked.outcome.close n _)
  suffices near : ‖(input n).g (tx t x) - BiSeries.e n (tx t x)‖ ≤ BiSeries.δ n t / 4 by
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add solver_near near).trans_eq (by ring))
  obtain ⟨p,hp,e⟩ := phase_rep (tx t x)
  rw [tx_zero] at e
  specialize h (reduce4 p) (reduce4_mem_slabReps hp)
  obtain ⟨v, hv⟩ := exists_reduce4 p
  dsimp only at h
  have per : PerOn univ (input n).g := proto_per _
  rw [hv, (OnSchedule.book.per _).add_latt4 trivial, spread, wake, ← add_assoc,
    per.add_latt4 trivial] at h
  rw [OnSchedule.book.page, tx_zero, delta, ← e, periodic_wake (OnSchedule.book.time _)]
  exact h

end

variable [GateAPI]

local notation "band" => R.band topMargin (1/2)

lemma passage : ∀ᶠ n in atTop,
    Output (Run.lambda n) band BiGauge.e (EField.phys n) (EField.e n) :=
  Unlocked.outcome.success.mono fun _ h =>
    GateAPI.run (h.2.input _ (by norm_num) band (Subset.refl _))

lemma slow_out : ∀ᶠ n in atTop, ∀ p, rim ≤ rad (sp p) → gate.gap p ≤ 0 →
    SlowCAt (atBot : Filter ℤ) (fun k => k) (fun k p => EField.e n (wake k p)) p := by
  have period : Function.Periodic R.rho (tx P 0) := by
    convert R.periodic using 1
    rw [choice.period]
    ext i
    cases i using Fin.cases <;> simp
  filter_upwards [passage] with n g
  intro p hp hg
  have late : Tendsto (fun z => wake z.1 z.2) (atBot ×ˢ 𝓝 p) (principal band) := by
    have t := ((tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const BaseOK.P_pos).eventually
      (eventually_le_atBot (topMargin - (p 0 + 1)))
    have x := R.smooth.continuous.continuousAt (x := p)
    have hi : 1/2 < R.rho p := by rw [one p hp hg]; norm_num
    rw [tendsto_principal]
    filter_upwards [tendsto_fst.eventually t, tendsto_snd.eventually (x.eventually (le_mem_nhds hi)),
      tendsto_snd.eventually ((continuous_apply 0).continuousAt.eventually
        (gt_mem_nhds (lt_add_one (p 0))))] with ⟨k,y⟩ h e u
    exact ⟨lt_of_lt_of_le (add_lt_add_right u _) (le_sub_iff_add_le.mp h),
      by rw [periodic_wake period]; exact e⟩
  refine ⟨(tendsto_principal.mp late).mono fun z hz =>
    (g.norm_smooth _ hz).self_of_nhds.comp _ (cd_wake _).contDiffAt, fun j => ?_⟩
  unfold wake
  simp_rw [iteratedFDeriv_comp_add_left]
  refine ((g.slow j).comp late).time_le (B := |p 0|+1) BaseOK.P_pos ?_
  filter_upwards [tendsto_snd.eventually ((continuous_apply 0).abs.continuousAt.eventually
    (ge_mem_nhds (lt_add_one |p 0|)))] with ⟨k,y⟩ h
  rw [time_wake]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_pos BaseOK.P_pos, mul_comm]
  exact add_le_add le_rfl h

variable [Supply]

omit [Unlocked] [BaseOK] [GateAPI] [BiGauge] [ECore] [EPlan] [Issue] [Shelf] [IZone] in
lemma slow_rise (n p) :
    SlowCAt (atBot : Filter ℤ) (fun k => k) (fun k => rise IField.c (n,k)) p := by
  have t := (contDiff_apply ℝ ℝ (0:Fin 4) (n := ∞)).neg
  have g : ContDiff ℝ ∞ (fun p : X => dbl (IField.c n) (p 0)) :=
    contDiff_const.mul (t.neg.add ((Supply.smooth n).comp t))
  exact ⟨.of_forall fun _ => (g.comp (cd_wake _)).contDiffAt.sub contDiffAt_const,
    fun j => Slow.of_tendsto (((rise_tends j p).reindex (tendsto_deeper_mk n)).tendsto_jet j le_rfl)⟩

lemma slow_window :
    ∀ᶠ n in atTop, ∀ p, rim ≤ rad (sp p) → gate.gap p ≤ 0 →
      SlowCAt (atBot : Filter ℤ) (fun k => k) (fun k => viewport EField.e (n,k)) p := by
  filter_upwards [slow_out] with n h
  intro p hp hg
  have t := (((rise_tends ord p).prodMk
    (Unlocked.outcome.approach p)).reindex (tendsto_deeper_mk n)).tendsto
  have c : ContDiff ℝ ∞ (fun z : ℝ × M => Real.exp z.1 • z.2) :=
    contDiff_fst.exp.smul contDiff_snd
  refine (((slow_rise n p).prodMk (h p hp hg)).andThen t c.slowCAt).congr ?_
  filter_upwards with ⟨k,x⟩
  rw [viewport, Coord.window, expanding, rise, Real.exp_sub, div_eq_inv_mul, IField.unit,
    smul_smul, ← Real.exp_nat_mul, Nat.cast_ofNat]
  rfl

variable [GateReady] [EBase] [IRule] [Interior.Scene] [OnSchedule]

public theorem makeSuccess : ESuccess where
  pos := half_pos pos
  small := (half_lt_self pos).trans small
  fit := fit
  per := by
    refine .of_forall fun n => ?_
    rw [physical]
    exact ((per_scale n).prodMk (Unlocked.outcome.space n)).comp
      (fun z => Real.exp z.1 • z.2)
  close := launch_close
  wave := by
    filter_upwards [Unlocked.outcome.success] with n s
    intro p ht hx hg
    have h : p ∈ Metric.thickening (w/2) K := by
      have hlow : rim ≤ lip + clearance :=
        le_trans (by unfold lip; rw [← radiusAt_zero]; exact (radiusAt_strictMono zero_lt_one).le)
          (le_add_of_nonneg_right EBase.clearance_pos.le)
      exact GateReady.reg.mem_thickening rim_pos
        (fun _ _ e => hlow.trans (EBase.lower _ _ e)) (half_pos pos)
        ((sub_nonpos.mpr hx).trans_lt (half_pos pos)) hg
    filter_upwards [Metric.isOpen_thickening.eventually_mem h,
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht)] with q hq t
    rw [physical, ← early_mu n q t]
    exact s.2.solves _ hq
  sealed := by
    filter_upwards [passage] with n g
    intro p ht hx hg
    have h : p ∈ band := ⟨ht, by rw [one _ hx hg]; norm_num⟩
    exact (g.smooth _ h).and ((g.constraint _ h).and (g.ric _ h))
  slow := slow_out
  slow_window := slow_window

end Expand

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Merger.Expand.makeEReady SmoothBranching.Merger.Expand.makeETracks
  SmoothBranching.Merger.Expand.makeEAccuracy SmoothBranching.Merger.Expand.makeSuccess

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
