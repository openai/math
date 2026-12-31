module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Speed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.EstimatesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.DriverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Frame
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.ThreadTime
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusOrientation
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra

/-!
# Exterior evolution from a gauged solution germ

1. The radial speed and the strict outflow certificate.
2. The feedback and the estimates give continuation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped Extensions.Matrix

set_option autoImplicit false

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

noncomputable section

section
namespace Kerr.Outer
open SmoothBranching SmoothBranching.Extensions
open SmoothBranching.CEFE

open _root_.Set

/-!
# Radial ratio and outflow walls

By parallelism, the covector `dx + x λ` reads as `η n` internally.
Squaring gives the radial inverse-metric coefficient with an explicit
factor `x`. This formula serves both to read off `speedX` and to ensure
outflow even for walls arbitrarily far out.

The outer wall moves as `x' = x`. Divide the quadratic form on its conormal
by x, using the radial ratio identity. This gives open tests ensuring
strict outflow, passing even through x = 0. Closeness to the models
(just solder and dilation slots) suffices.

For continuation we need a **closed certificate** implying the safety
tests still pass strictly. We construct it as a preimage of a compact
family of perturbations.
-/

section

/-! ## Radial ratio -/

section

def frame (a : Frm TAlg) : Mat 4 4 := legsMat (legs a)
def lambda (a : Frm TAlg) : V 4 := fun i => (a i).lam
def metric (a : Frm TAlg) : Mat 4 4 := pull (eta 4) (frame a)

def Radial (z : V 4) (a : Frm TAlg) : Prop :=
  covX z + x z • lambda a =
    (frame a)ᵀ *ᵥ eta 4 *ᵥ (Model.I z).n

theorem speed_bil (g : V 4 → Mat 4 4) (z : V 4) :
    speedX g z = bil (g z)⁻¹ (covX z) (covX z) :=
  (covX_dot z ((g z)⁻¹ *ᵥ covX z)).symm

variable {u : V 4 → Raw} {z : V 4}

theorem radial (hd : DifferentiableAt ℝ u z)
    (he : unsplitAt u z 0 = 0) (hI : ∀ᶠ y in 𝓝 z, (u y).I = Model.I y) :
    Radial z (u z).A := by
  funext i
  have hΩ : (fun y => (u y).I.Ω) =ᶠ[𝓝 z] x :=
    hI.mono fun _ h => congrArg Tcr.Ω h
  have hp : pd i (fun y => (u y).I.Ω) z =
      (pd i (fun y => (u y).I) z).Ω :=
    pd_fst hd.fst
  rw [show pd i (fun y => (u y).I.Ω) z = pd i x z from
    DFunLike.congr_fun hΩ.fderiv_eq _] at hp
  have eq :
      (pd i (fun y => (u y).I) z).Ω +
        (((u z).A i).lam * (u z).I.Ω - mdot ((u z).A i).e (u z).I.n) = 0 :=
    congrArg (fun r : Res => (r.E i).Ω) he
  rw [← hp, hI.self_of_nhds, Model.I_Ω, mdot_eq_bil, ← add_sub_assoc,
    mul_comm _ (x z)] at eq
  exact sub_eq_zero.mp eq

theorem Radial.square {a : Frm TAlg} (h : Radial z a) (hd : (frame a).det ≠ 0)
    (hI : (Model.I z).dot (Model.I z) = 0) :
    bil (metric a)⁻¹ (covX z) (covX z) =
      x z * ratio (x z) (covX z) (metric a) (lambda a) := by
  have hη : (eta 4).det ≠ 0 := (lorentz_eta 4).det_ne
  have hi : bil (eta 4) (Model.I z).n (Model.I z).n = (x z) ^ 2 := by
    rw [Tcr.dot, Model.I_Ω, Model.I_s, mdot_eq_bil] at hI
    linear_combination hI
  have hs : ((metric a)⁻¹).IsSymm := ((isSymm_eta 4).pull _).inv
  have he : bil (metric a)⁻¹ (covX z + x z • lambda a)
      (covX z + x z • lambda a) = (x z) ^ 2 := by
    rw [h, metric, bil_inv_pull _ hd, bil_lower (isSymm_eta 4) hη, hi]
  rw [bil_add_self hs, bil_smul_right, bil_smul_smul] at he
  unfold ratio
  linear_combination he

end

/-! ## Reading back vacuum via the raw geometry bridge -/

private lemma vac [BridgeAPI] {D : Set (V 4)} {u : V 4 → Raw}
    (hx : ∀ z ∈ D, x z ∈ Set.Ioo 0 (9 / 10))
    (near : ∀ z ∈ D, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y ∧ unsplitAt u y 0 = 0 ∧
      (u y).I = Model.I y ∧ (u y).cof.det ≠ 0) :
    VacuumOn ∞ D (Raw.metric ∘ u) := by
  constructor
  · exact fun z hz => cd_rawmetric (near z hz).self_of_nhds.1
  · exact fun z _ => (isSymm_eta 4).pull _
  · intro z hz
    have hnear := near z hz
    have hΩ : ∀ᶠ y in 𝓝 z, (u y).I.Ω = x y :=
      hnear.mono fun y h => congrArg Tcr.Ω h.2.2.1
    have he : physical (Raw.metric ∘ u) =ᶠ[𝓝 z] (cap u).physical := by
      filter_upwards [hΩ] with y hy
      change ((x y) ^ 2)⁻¹ • (u y).metric = (u y).I.Ω⁻¹ ^ 2 • (u y).metric
      rw [hy, inv_pow]
    have hb : x z < 2 := lt_trans (hx z hz).2 (by norm_num)
    have hex : ∀ᶠ y in 𝓝 z, Exact u 0 y 0 := by
      filter_upwards [hnear, continuous_x.continuousAt
        (isOpen_Iio.mem_nhds hb)] with y hy hb
      exact ⟨hy.2.2.2, hy.2.2.1 ▸ Model.dot_I_self hb, hy.2.1⟩
    rw [Coord.ricci_congr he,
      (recover_vac (hnear.self_of_nhds.1.of_le (by decide)) hex
        (hΩ.self_of_nhds ▸ (hx z hz).1.ne')).2, mul_zero, zero_smul]

public theorem readProvider [Model.Solution] [BridgeAPI] : ReadAPI where
  metric hx near := by
    refine ⟨vac hx near, ?_⟩
    intro z hz
    obtain ⟨hd, he, _, hv⟩ := (near z hz).self_of_nhds
    rw [speed_bil]
    exact (radial (hd.differentiableAt (by decide)) he
      ((near z hz).mono fun _ h => h.2.2.1)).square hv
      (Model.dot_I_self (lt_trans (hx z hz).2 (by norm_num)))
  model_speed hp hz := by
    rw [speed_bil, ← Model.metric_raw hp hz]
    exact (radial ((Model.contDiffAt_raw hp hz).differentiableAt (by decide))
      (Model.Solution.unsplit hp hz) (Eventually.of_forall fun _ => rfl)).square
      (Model.det_raw hp hz) (Model.dot_I_self (Model.band_lt hz))

/-! ## Open tests guaranteeing strict outflow -/

namespace Guard

/-- Inverse squared length of outer conormal `ρ dt − dx`, divided by `ρ`.
The formula applies under `Radial` with `ρ = x`. -/
def outerTest (ρ : ℝ) (dx : V 4) (g : Mat 4 4) (ℓ : V 4) : ℝ :=
  ratio ρ dx g ℓ - 2 * bil g⁻¹ Local.dt dx + ρ * bil g⁻¹ Local.dt Local.dt

structure Checks (r ρ : ℝ) (dx X : V 4) (m : Mat 4 4) (ℓ : V 4) : Prop where
  temporal : TimeFrame m
  time : bil (pull (eta 4) m) X X < 0
  inner : ρ ≠ 0.50001 ∨ bil (pull (eta 4) m)⁻¹ dx dx < 0
  outer : r < ρ ∨ outerTest ρ dx (pull (eta 4) m) ℓ < 0

lemma Checks.eventually {Y : Type*} [TopologicalSpace Y] {y : Y}
    {r ρ : Y → ℝ} {dx X : Y → V 4} {m : Y → Mat 4 4} {ℓ : Y → V 4}
    (h : Checks (r y) (ρ y) (dx y) (X y) (m y) (ℓ y))
    (hr : ContinuousAt r y) (hs : ContinuousAt ρ y) (hd : ContinuousAt dx y)
    (hX : ContinuousAt X y) (hm : ContinuousAt m y) (hl : ContinuousAt ℓ y) :
    ∀ᶠ z in 𝓝 y, Checks (r z) (ρ z) (dx z) (X z) (m z) (ℓ z) := by
  have hg := (continuousAt_const (y := eta 4)).pull hm
  have hi := hg.matrix_inv h.temporal.sliced.det_ne
  have hi' : ∀ᶠ z in 𝓝 y, ρ z ≠ 0.50001 ∨
      bil (pull (eta 4) (m z))⁻¹ (dx z) (dx z) < 0 :=
    h.inner.elim (fun hn => (hs.eventually_ne hn).mono fun _ => Or.inl)
      (fun hn => ((hi.bil hd hd).eventually_lt continuousAt_const hn).mono fun _ => Or.inr)
  have ho : ContinuousAt (fun z =>
      outerTest (ρ z) (dx z) (pull (eta 4) (m z)) (ℓ z)) y :=
    (((hs.sub (continuousAt_const.mul (hi.bil hd hl))).sub
      (hs.mul (hi.bil hl hl))).sub (continuousAt_const.mul
        (hi.bil continuousAt_const hd))).add
        (hs.mul (hi.bil continuousAt_const continuousAt_const))
  have ho' : ∀ᶠ z in 𝓝 y, r z < ρ z ∨
      outerTest (ρ z) (dx z) (pull (eta 4) (m z)) (ℓ z) < 0 :=
    h.outer.elim (fun hn => (hr.eventually_lt hs hn).mono fun _ => Or.inl)
      (fun hn => (ho.eventually_lt continuousAt_const hn).mono fun _ => Or.inr)
  filter_upwards [hm.eventually h.temporal.eventually,
    (hg.bil hX hX).eventually_lt continuousAt_const h.time, hi', ho']
  exact fun _ => Checks.mk

private lemma orient {m : Mat 4 4} (h : TimeFrame m) {X : V 4}
    (ht : (Cone.ofSlice (pull (eta 4) m)).time X)
    {p : V 4} (hneg : bil (pull (eta 4) m)⁻¹ p p < 0)
    (hpos : 0 < p ⬝ᵥ X) :
    timelike (p ᵥ* m⁻¹) := by
  rw [← h.temporal_iff, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, mat_inv_mul h.det, Matrix.transpose_one, Matrix.one_mulVec]
  exact (h.sliced.good.temporal_iff_bil ht).mpr ⟨hneg, hpos⟩

private lemma neg_outer {g : Mat 4 4} {ρ : ℝ} {dx ℓ : V 4}
    (hρ : 0 < ρ) (hs : g.IsSymm)
    (hrat : bil g⁻¹ dx dx = ρ * ratio ρ dx g ℓ)
    (h : outerTest ρ dx g ℓ < 0) :
    bil g⁻¹ (ρ • Local.dt - dx) (ρ • Local.dt - dx) < 0 := by
  refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg hρ h)
  rw [bil_sub_self hs.inv, bil_smul_smul, bil_smul_left, hrat, outerTest]
  ring

lemma Checks.safe {r : ℝ} {z : V 4} {a : Frm TAlg}
    (h : Checks r (x z) (covX z) (Thread.X z) (frame a) (lambda a))
    (hz : 0 < x z) (hz' : x z < 2)
    (hrad : Radial z a) (hI : (Model.I z).dot (Model.I z) = 0) :
    Local.Safe 0.50001 r z (frame a) := by
  have ht : (Cone.ofSlice (pull (eta 4) (frame a))).time (Thread.X z) :=
    ⟨h.time, by rw [Thread.X_zero]; exact zero_lt_one⟩
  have he : covX z ⬝ᵥ Thread.X z = Thread.speed (x z) :=
    (covX_dot ..).trans (Thread.fderiv_x_X hz')
  constructor
  · rw [h.temporal.thread_iff, show tx 1 (Local.vel z) = Thread.X z from tx_sp (Thread.X z)]
    exact h.time
  · intro ha
    apply orient h.temporal ht (p := covX z) (h.inner.resolve_left (not_not_intro ha))
    rw [he, ha]
    exact Thread.speed_pos (by norm_num)
  · intro ha
    apply orient h.temporal ht (p := x z • Local.dt - covX z)
    · exact neg_outer hz ((isSymm_eta 4).pull _) (hrad.square h.temporal.det hI)
        (h.outer.resolve_left ha.not_gt)
    · rw [sub_dotProduct, he, Local.dt, smul_dotProduct, single_one_dotProduct,
        Thread.X_zero, smul_eq_mul, mul_one, Thread.speed]
      linarith only [hz]

end Guard

/-! ## Closed certificate -/

def gaugeProbe : Frm TAlg →L[ℝ] Frm (V 4) × V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (legs a, lambda a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Neighborhood certificate: use any narrower outer-wall range at will. -/
structure Gate where
  r : ℝ
  pos : 0 < r
  s : Set (V 4 × Frm TAlg)
  closed : IsClosed s
  enter {z : V 4} {a : Frm TAlg} (hx : x z ∈ Icc 0 0.50001)
    (hrad : Radial z a) {p : V 4} (hp : ‖p‖ ≤ r)
    (ha : ‖gaugeProbe (a - (Model.raw p z).A)‖ ≤ r) : (z, a) ∈ s
  safe {b} (hb : b ≤ r) {z : V 4} {a : Frm TAlg} (hx : 0 < x z)
    (hs : (z, a) ∈ s) : Local.Safe 0.50001 b z (frame a)

namespace Guard

abbrev Probe := Frm (V 4) × V 4
abbrev Site := (ℝ × V 4) × V 4 × V 4

def site (z : V 4) : Site :=
  ((x z, covX z), Thread.X z, (Model.I z).n)

abbrev State := Site × Probe

/-- The radial identity on states. -/
def locus : Set State :=
  {s | s.1.1.2 + s.1.1.1 • s.2.2 =
    (legsMat s.2.1)ᵀ *ᵥ eta 4 *ᵥ s.1.2.2}

def test (r : ℝ) (s : State) : Prop :=
  Checks r s.1.1.1 s.1.1.2 s.1.2.1 (legsMat s.2.1) s.2.2

lemma contMat : Continuous legsMat :=
  (show Frm (V 4) →ₗ[ℝ] Mat 4 4 from
    { toFun := legsMat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  ).continuous_of_finiteDimensional

lemma closed : IsClosed locus :=
  isClosed_eq
    (continuous_fst.fst.snd.add (continuous_fst.fst.fst.smul continuous_snd.snd))
    ((contMat.comp continuous_snd.fst).matrix_transpose.matrix_mulVec
      (continuous_const.matrix_mulVec continuous_fst.snd.snd))

lemma site_cont {z} (h : x z ∈ rangeX) : ContinuousAt site z :=
  (continuous_x.continuousAt.prodMk (contDiffAt_covX (k := ∞) (range_lt h)).continuousAt).prodMk
    ((Thread.contDiffAt_X (n := ∞) (range_lt h)).continuousAt.prodMk
      (Model.contDiffAt_I (range_lt h)).continuousAt.snd.fst)

lemma stationary {z w : V 4} (h : sp z = sp w) : site z = site w := by
  have ex : covX z = covX w :=
    funext fun i => DFunLike.congr_fun (Model.fderiv_eq_of_sp_eq Model.x_eq h) _
  rw [site, site, ex, Model.x_eq h,
    Thread.X_stationary h, Model.I_eq_of_sp_eq h]

abbrev Params := ℝ × V 4 × Probe

def family (y : V 4 × Params) : State :=
  (site y.1, y.2.2.2 + gaugeProbe (Model.raw y.2.2.1 y.1).A)

lemma cont {y : V 4 × Params} (hx : x y.1 ∈ rangeX) (hp : ‖y.2.2.1‖ < 1 / 100) :
    ContinuousAt family y := by
  have raw := (Model.contDiffAt_raw_joint hp (range_band hx)).continuousAt
  have c := raw.comp (x := y) (f := fun y => (y.2.2.1, y.1))
    (continuousAt_snd.snd.fst.prodMk continuousAt_fst)
  exact ((site_cont hx).comp (f := Prod.fst) continuousAt_fst).prodMk
    (continuousAt_snd.snd.snd.add (gaugeProbe.continuous.continuousAt.comp c.snd.fst))

open Model in
lemma center {z} (hz : x z ∈ rangeX) : test 0 (family (z, 0)) := by
  simp only [family, Prod.fst_zero, Prod.snd_zero, zero_add]
  change Checks 0 (x z) (covX z) (Thread.X z) (Model.raw 0 z).cof (lambda (Model.raw 0 z).A)
  have hb := range_band hz
  have hm : pull (eta 4) (Model.raw 0 z).cof = g 0 z := metric_raw zero_small hb
  constructor
  · exact timeFrame_raw zero_small hb
  · rw [hm]
    exact Thread.timelike ((by norm_num : (-0.1 : ℝ) ≤ 0).trans hz.1) (hz.2.trans (by norm_num))
  · by_cases e : x z = 0.50001
    · right
      rw [hm, g_xx zero_small hb, e, q_zero, P_zero]
      norm_num
    · exact Or.inl e
  · rcases hz.1.lt_or_eq with h|h
    · exact Or.inl h
    · right
      have hl : lambda (Model.raw 0 z).A = 0 := by
        funext i
        change lam 0 z (Pi.single i 1) = 0
        simp [lam, Model.shift, ← h, mdot_eq]
      rw [hm, Guard.outerTest, ratio, Local.dt, g_tx zero_small hb, hl, bil_zero_right,
        ← h, s_far _ (by norm_num), P_zero, A_zero, q_zero]
      norm_num

lemma near {z} (hz : x z ∈ rangeX) :
    ∀ᶠ y in 𝓝 (z, 0), test y.2.1 (family y) ∧ ‖y.2.2.1‖ < 1 / 100 := by
  have hp : ‖(0 : Params).2.1‖ < 1 / 100 := by norm_num
  have c := cont (y := (z, 0)) hz hp
  refine (Checks.eventually ?_
    continuousAt_snd.fst c.fst.fst.fst c.fst.fst.snd c.fst.snd.fst
    (contMat.continuousAt.comp c.snd.fst) c.snd.snd).and
      (continuousAt_snd.snd.fst.norm.eventually_lt continuousAt_const hp)
  exact center hz

def box (r : ℝ) := shell ×ˢ (({r} : Set ℝ) ×ˢ Metric.closedBall (0 : V 4 × Probe) r)

lemma uniform :
    ∃ r, 0 < r ∧ ContinuousOn family (box r) ∧ ∀ y ∈ box r, test r (family y) := by
  have sub : shell ×ˢ {0} ⊆ interior {y | test y.2.1 (family y) ∧ ‖y.2.2.1‖ < 1 / 100} := by
    rintro ⟨z, q⟩ ⟨hz, (rfl : q = 0)⟩
    exact mem_interior_iff_mem_nhds.mpr (near hz.2)
  obtain ⟨s, t, _, ht, hs, h0, h⟩ := generalized_tube_lemma compact_shell
    isCompact_singleton isOpen_interior sub
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ht.mem_nhds (h0 (mem_singleton 0)))
  have ok (y) (hy : y ∈ box r) : test r (family y) ∧ ‖y.2.2.1‖ < 1 / 100 := by
    have e : y.2.1 = r := hy.2.1
    have ball : y.2 ∈ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, e]
      exact max_le (by simp [abs_of_pos hr]) (by simpa using hy.2.2)
    have mem : y ∈ s ×ˢ t := ⟨hs hy.1, hr' ball⟩
    rw [← e]
    have := interior_subset (h mem)
    exact this
  exact ⟨r, hr, (fun y hy => (cont hy.1.2 (ok y hy).2).continuousWithinAt), fun y hy => (ok y hy).1⟩

end Guard
open Guard

lemma gate_exists : Nonempty Gate := by
  obtain ⟨r, hr, cont, passed⟩ := uniform
  let K := locus ∩ family '' box r
  have cb : IsCompact (box r) :=
    compact_shell.prod (isCompact_singleton.prod (isCompact_closedBall ..))
  have ck : IsClosed K := closed.inter (cb.image_of_continuousOn cont).isClosed
  let D := {y : V 4 × Frm TAlg | x y.1 ∈ rangeX}
  have cl : IsClosed D := isClosed_Icc.preimage (continuous_x.comp continuous_fst)
  have cc : ContinuousOn (fun y => (site y.1, gaugeProbe y.2)) D :=
    fun _ hy => (((site_cont hy).comp (f := Prod.fst) continuousAt_fst).prodMk
      (gaugeProbe.continuous.comp continuous_snd).continuousAt).continuousWithinAt
  refine ⟨⟨r, hr, _, cc.preimage_isClosed_of_isClosed cl ck, ?_, ?_⟩⟩
  · intro z a hx hrad p hp ha
    let w := tx 0 (sp z)
    have e : sp w = sp z := sp_tx ..
    refine ⟨hx, hrad, (w, r, p, gaugeProbe (a - (Model.raw p z).A)), ?_, ?_⟩
    · refine ⟨⟨rfl, by rw [Model.x_eq e]; exact hx⟩, rfl, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le hp ha
    · simp only [family, stationary e, Model.raw_eq_of_sp_eq _ e, map_sub, sub_add_cancel]
  · rintro b hb z a hx ⟨hz, hrad, y, hy, eq⟩
    have t := passed y hy
    rw [eq] at t
    have lt : x z < 2 := range_lt hz
    have safe : Local.Safe 0.50001 r z (frame a) :=
      Checks.safe t hx lt hrad (Model.dot_I_self lt)
    exact ⟨safe.thread, safe.inner, fun hz => safe.outer (hz.trans hb)⟩

end

/-!
# Installing the driver and the estimates

Prepare the local continuation theorem with the feedback prescription.
Shrink constants in the right order.

On an arbitrary solution candidate the parameter stays small: while
small, we have the feedback law and hence all estimates; this controls
the displacement, keeping the parameter strictly smaller than the chosen
threshold.

The estimates then give two things needed for continuation:

* the closed certificate stays valid all the way up, in particular
  keeping both walls in the strict-outflow regime;
* ordinary bounded jets of sufficient order on this truncation.

Thus each datum has a global solution which is a candidate on every
allowed truncation.
-/

/-! ## Recover ordinary jet bounds by adding back the model -/

namespace Recover

open ContinuousLinearMap

variable {k : ℕ}

lemma fin : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma time_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ → E} {t : ℝ} (hq : ContDiffAt ℝ ∞ q t) :
    jnorm k q t ≤ max ‖q t‖ (jnorm k (deriv q) t) := by
  let L := smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
  have le : ‖L‖ ≤ 1 :=
    ((smulRightL ℝ ℝ E).le_opNorm _).trans (by simpa using norm_smulRightL_le)
  have eq : fderiv ℝ q = fun s => L (deriv q s) :=
    funext fun _ => DFunLike.ext _ _ (fun y => fderiv_eq_smul_deriv y)
  apply (jnorm_mono (Nat.le_succ k)).trans
  rw [jnorm_succ', eq]
  have dq := hq.derivWithin (show ∞ + 1 ≤ ∞ by decide)
  exact max_le_max le_rfl (jnorm_clm_comp_of_le_one L (dq.of_le fin) le)

public lemma time_jet' {q : ℝ → V 4} {z : V 4} (hq : ContDiffAt ℝ ∞ q (z 0)) :
    jnorm k (fun y : V 4 => q (y 0)) z ≤ max ‖q (z 0)‖ (jnorm k (deriv q) (z 0)) := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have le : ‖L‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul]; exact norm_le_pi_norm x 0)
  apply (jnorm_comp_clm L (y := z) (hq.of_le fin)).trans
  rw [max_eq_left le, one_pow, one_mul]
  exact time_jet hq

lemma param_bound {h : Hist} {S : Set (V 4)} {b}
    (valid : h.Valid S) (est : Estimate S k h.errA (perr h) b) (hb : 0 ≤ b)
    {z : V 4} (hz : z ∈ S) (ht : 0 ≤ z 0) :
    jnorm k (fun y : V 4 => h.p (y 0)) z ≤ max (1 / 100) b := by
  apply (time_jet' (valid.cd_p hz)).trans
  have eq : deriv (perr h) = deriv h.p :=
    funext fun _ => deriv_sub_const _
  rw [← eq]
  exact max_le_max (valid.small hz).le (est.deriv_bound hb hz ht)

end Recover
open Recover

lemma connection_bound {tube : Tube} {T b : ℝ} (good : tube.Good T)
    (hb : 0 ≤ b) (k : ℕ) :
    ∃ C : ℝ, ∀ {h : Hist} {S}, h.Valid S → Estimate S k h.errA (perr h) b →
      ∀ z ∈ S, z ∈ tube.dom T → ‖h.p (z 0)‖ ≤ 1 / 1000 →
        jnorm k (fun y => (h.u y).A) z ≤ C := by
  obtain ⟨L, lp, hl⟩ := exists_jnorm_le_bnorm (E := Frm TAlg)
    k (good.b_pos 0) good.a_lt
  obtain ⟨D, _, hd⟩ := jnorm_bound (tube.isCompact_dom (T := T))
    (k := k) (fun _ _ => contDiffAt_id)
  let K := Metric.closedBall (0 : V 4) (1 / 1000) ×ˢ tube.dom T
  have hc : IsCompact K := (isCompact_closedBall ..).prod tube.isCompact_dom
  have cd : ∀ w ∈ K, ContDiffAt ℝ k (fun y => (Model.raw y.1 y.2).A) w := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    have hp' : ‖p‖ ≤ 1 / 1000 := by simpa using hp
    have hz' : x z ∈ Model.band :=
      ⟨lt_trans (by norm_num) (good.x_pos hz),
        (hz.2.2.trans good.inner.2).trans_lt (by norm_num)⟩
    exact ((Model.contDiffAt_raw_joint (hp'.trans_lt (by norm_num)) hz').of_le fin).snd.fst
  obtain ⟨C, _, bound⟩ := jnorm_comp_compact (E := V 4)
    hc cd (max (max (1 / 100) b) D)
  refine ⟨L * b + C, ?_⟩
  intro h S valid est z hz wz hp
  have pa := (valid.cd_param hz).of_le (fin (k := k))
  have mb : jnorm k (fun y => (h.model y).A) z ≤ C := by
    refine @bound (fun y => (h.p (y 0), id y)) z (pa.prodMk contDiffAt_id) ⟨by simpa using hp, wz⟩ ?_
    rw [jnorm_prodMk pa contDiffAt_id]
    exact max_le_max (param_bound valid est hb hz wz.1.1) (hd z wz)
  have ea := (valid.cd_errA hz).of_le (fin (k := k))
  have eb : jnorm k h.errA z ≤ L * b :=
    (hl ⟨(good.b_mono wz.1.1).trans wz.2.1, wz.2.2⟩ ea).trans
      (mul_le_mul_of_nonneg_left (est.a_bound hz wz.1.1) lp.le)
  have eq : (fun y => (h.u y).A) = h.errA + (fun y => (h.model y).A) :=
    funext fun _ => (sub_add_cancel ..).symm
  rw [eq]
  exact (jnorm_add ea ((valid.cd_model hz).of_le fin).snd.fst).trans (add_le_add eb mb)

/-! ## Install the feedback -/

public lemma wall_ok : (0.50001 : ℝ) ∈ Icc 0.5 0.66 := by constructor <;> norm_num

/-- A uniform closed safety certificate. -/
public structure Certificate where
  d : ℝ
  pos : 0 < d
  region : Set (V 4 × Frm TAlg)
  closed : IsClosed region
  safe {z a} : z ∈ full → (z,a) ∈ region → Local.Safe 0.50001 d z (legsMat (legs a))

@[expose] public def Certified (c : Certificate) (h : Hist) (z : V 4) : Prop :=
  ‖h.p (z 0)‖ ≤ 1/1000 ∧ (z, (h.u z).A) ∈ c.region

section
variable [Gauge.Ctrl] {k : ℕ}

public structure Output (c : Certificate) (p : V 4) (u : V 4 → Raw) (h : Hist) : Prop where
  solves : Solves p u h
  sound : Sound p u h full
  cert {z} : z ∈ full → Certified c h z

namespace Installation

def ceiling (g : Gate) := min g.r (1 / 2000)

omit [Gauge.Ctrl] in
lemma clip (g : Gate) : ceiling g < 1 / 1000 :=
  min_lt_of_right_lt (by norm_num)

structure Tuning (w : Window k) where
  g : Gate
  d : ℝ
  pos : 0 < d
  win : d ≤ w.r
  start : d < ceiling g
  drift : w.C * d + d < ceiling g
  probe : ‖gaugeProbe‖ * (w.C * d) ≤ g.r

lemma tuning (w : Window k) : Nonempty (Tuning w) := by
  obtain ⟨g⟩ := gate_exists
  have c : 0 < ceiling g := lt_min g.pos (by norm_num)
  have hd : ∀ᶠ d in 𝓝 (0 : ℝ), w.C * d + d < ceiling g :=
    ((continuousAt_const.mul (continuousAt_id' _)).add (continuousAt_id' _)).eventually_lt
      continuousAt_const (by simpa)
  have hp : ∀ᶠ d in 𝓝 (0 : ℝ), ‖gaugeProbe‖ * (w.C * d) < g.r :=
    (continuousAt_const.mul (continuousAt_const.mul (continuousAt_id' _))).eventually_lt
      continuousAt_const (by simpa using g.pos)
  have h := (((eventually_lt_nhds w.rpos).and (eventually_lt_nhds c)).and
    (hd.and hp)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨d, pd, ⟨wd, sd⟩, dd, bd⟩ := ((eventually_mem_nhdsWithin).and h).exists
  exact ⟨⟨g, d, pd, wd.le, sd, dd, bd.le⟩⟩

variable {w : Window k}

structure Task (t : Tuning w) where
  p : V 4
  hp : ‖p‖ ≤ t.d
  u : V 4 → Raw
  germ : Germ p u
  small : Small w.N (u - Model.raw p) t.d
  dev : Gauge.Device
  ok : dev.OK p

variable {t : Tuning w} (j : Task t) {a : Tube} {T : ℝ} {f : V 4 → Raw}

def problem : Local.Problem := ⟨0.50001, t.d, Model.I, j.dev.drive, j.u⟩

lemma radius : t.d ≤ t.g.r :=
  t.start.le.trans (min_le_left ..)

def cert (t : Tuning w) : Certificate :=
  ⟨t.d, t.pos, t.g.s, t.g.closed, fun hz => t.g.safe radius hz.2.1⟩

omit [Gauge.Ctrl] in
lemma radial_of {z : V 4} {dir : V 4 → TAlg}
    (near : ∀ᶠ y in 𝓝 z, Local.Solves Model.I dir f y) : Radial z (f z).A :=
  radial (near.self_of_nhds.smooth.differentiableAt (by decide))
    near.self_of_nhds.equation (near.mono fun _ => Local.Solves.fixed)

lemma base_gate {z : V 4} (hz : z ∈ base) (hrad : Radial z (j.u z).A) :
    (z, (j.u z).A) ∈ t.g.s := by
  apply t.g.enter ⟨hz.2.1.le, hz.2.2⟩ hrad (j.hp.trans radius)
  refine le_trans ?_ radius
  rw [Prod.norm_def]
  exact max_le ((norm_le_bnorm ..).trans (j.small.e z hz))
    ((norm_le_bnorm ..).trans (j.small.lam z hz))

lemma initial (fits : Local.Fits 0.50001 t.d a 0) :
    (problem j).Candidate a 0 j.u := by
  have base_mem (z) (hz : z ∈ a.dom 0) : z ∈ base :=
    ⟨le_antisymm hz.1.2 hz.1.1, (dom_full fits hz).2⟩
  have near (z) (hz : z ∈ a.dom 0) :
      ∀ᶠ y in 𝓝 z, Local.Solves Model.I (j.dev.drive j.u) j.u y := by
    filter_upwards [j.germ z (base_mem z hz), (continuous_apply (0 : Fin 4)).continuousAt
      (gt_mem_nhds (hz.1.2.trans_lt zero_lt_one))] with y hy hlt
    refine ⟨hy.1, hy.2.1, ?_, hy.2.2.1⟩
    have h : y 0 < 1 := hlt
    rw [j.ok.drive_start j.u y h.le]
    exact hy.2.2.2
  constructor
  · exact mem_nhdsSet_iff_forall.mpr near
  · intro z hz
    exact t.g.safe radius (fits.good.x_pos hz)
      (base_gate j (base_mem z hz) (radial_of (near z hz)))
  · exact .rfl

lemma near_of (c : (problem j).Candidate a T f) {z} (hz : z ∈ a.dom T) :
    ∀ᶠ y in 𝓝 z, Local.Solves Model.I (j.dev.drive f) f y :=
  c.near.filter_mono (nhds_le_nhdsSet hz)

variable [Model.Solution]

/-- While the parameter remains under its ceiling. -/
lemma provisional (fits : Local.Fits 0.50001 t.d a T)
    (c : (problem j).Candidate a T f)
    (bound : ∀ s ∈ Icc 0 T, ‖j.dev.curve f s‖ ≤ ceiling t.g) :
    Sound j.p j.u (j.dev.hist f) (a.dom T) := by
  have sol {z} (hz : z ∈ a.dom T) := (near_of j c hz).self_of_nhds
  have small s (hs : s ∈ Icc 0 T) := (bound s hs).trans_lt (clip _)
  have small' {z} (hz : z ∈ a.dom T) :=
    (small _ hz.1).trans (by norm_num : (1 : ℝ) / 1000 < 1 / 100)
  have band {z} (hz : z ∈ a.dom T) : x z ∈ Model.band :=
    ⟨lt_trans (by norm_num) (fits.good.x_pos hz), (dom_full fits hz).2.2.trans_lt (by norm_num)⟩
  have eq t (h : t ≤ 1) : (j.dev.hist f).p t = j.p :=
    j.ok.start f t h
  apply Sound.attach
  · constructor
    · exact fun hz => (sol hz).smooth
    · intro z hz
      change RawVac f z
      refine ⟨(sol hz).smooth.differentiableAt (by decide), (c.safe z hz).thread.det,
        (sol hz).equation, ?_⟩
      rw [(sol hz).fixed]
      exact Model.dot_I_self (fits.good.x_lt hz)
    · exact fun hz => (sol hz).fixed
    · exact fun _ => (j.ok.smooth f).contDiffAt
    · exact fun _ hs => (eq _ hs).trans (eq _ zero_le_one).symm
    · exact fun hz => small' hz
    · exact fun hz => Model.contDiffAt_raw_joint (small' hz) (band hz)
    · exact fun hz => Model.rawVac (small' hz) (band hz)
  · exact j.ok.more _ _ _ (c.near.mono fun _ h => h.gauge) small
  · exact (eventually_lt_nhds zero_lt_one).mono fun s hs => eq s hs.le
  · intro z hz e
    have hz' : z ∈ a.dom 0 := ⟨⟨e.ge, e.le⟩, hz.2⟩
    exact c.base.filter_mono (nhds_le_nhdsSet hz')

lemma estimate (fits : Local.Fits 0.50001 t.d a T) (time : 0 < T) {h}
    (s : Sound j.p j.u h (a.dom T)) :
    Estimate (a.dom T) k h.errA (perr h) (w.C * t.d) :=
  w.single (fits_relax fits t.win) time (j.hp.trans t.win) s (j.small.relax t.win) t.pos j.small

lemma bounded (fits : Local.Fits 0.50001 t.d a T)
    (c : (problem j).Candidate a T f) :
    ∀ s ∈ Icc 0 T, ‖j.dev.curve f s‖ ≤ ceiling t.g := by
  have cont := (j.ok.smooth f).continuous.norm
  have closed : IsClosed {s | ‖j.dev.curve f s‖ ≤ ceiling t.g} :=
    isClosed_le cont continuous_const
  have init : ‖j.dev.curve f 0‖ ≤ t.d := by rw [j.ok.start f 0 zero_le_one]; exact j.hp
  apply (closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (init.trans t.start.le)
  intro s hs bound
  apply nhdsWithin_le_nhds
  suffices lt : ‖j.dev.curve f s‖ < ceiling t.g from
    cont.continuousAt (ge_mem_nhds lt)
  rcases hs.1.eq_or_lt with rfl | time
  · exact init.trans_lt t.start
  have fit := fits.mono ⟨time.le, hs.2.le⟩
  have sub := a.dom_mono hs.2.le
  have cs : (problem j).Candidate a s f :=
    ⟨c.near.filter_mono (nhdsSet_mono sub), fun z hz => c.safe z (sub hz), c.base⟩
  have est := estimate j fit time (provisional j fit cs (fun _ h => bound h))
  obtain ⟨z, hz⟩ := fit.good.face_nonempty
  have d := est.displacement z (a.face_subset fit.good.top_mem hz)
  rw [hz.1] at d
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_le_add d init).trans_lt t.drift)

lemma sound (fits : Local.Fits 0.50001 t.d a T)
    (c : (problem j).Candidate a T f) :
    Sound j.p j.u (j.dev.hist f) (a.dom T) :=
  provisional j fits c (bounded j fits c)

lemma certified (fits : Local.Fits 0.50001 t.d a T) (time : 0 < T)
    (c : (problem j).Candidate a T f) {z} (hz : z ∈ a.dom T) :
    Certified (cert t) (j.dev.hist f) z := by
  have hp := bounded j fits c _ hz.1
  have est := estimate j fits time (sound j fits c)
  refine ⟨hp.trans (clip _).le, ?_⟩
  apply t.g.enter ⟨(fits.good.x_pos hz).le, (dom_full fits hz).2.2⟩
    (radial_of (near_of j c hz)) (hp.trans (min_le_left ..))
  apply (gaugeProbe.le_opNorm _).trans
  exact (mul_le_mul_of_nonneg_left
    ((norm_le_bnorm ..).trans (est.a_bound hz hz.1.1)) (norm_nonneg _)).trans t.probe

lemma bound_ready (fits : Local.Fits 0.50001 t.d a T) (hk : 19 ≤ k) :
    (problem j).Bound a T := by
  obtain ⟨C, cb⟩ := connection_bound fits.good (mul_pos w.pos t.pos).le k
  refine ⟨t.g.s, t.g.closed,
    fun _ hz _ => t.g.safe radius (fits.good.x_pos hz), C, ?_⟩
  intro s hs f c z hz
  have fit := fits.mono ⟨hs.1.le, hs.2⟩
  have h := certified j fit hs.1 c hz
  have sd := sound j fit c
  have est := estimate j fit hs.1 sd
  exact ⟨h.2, (jnorm_mono hk).trans (cb sd.valid est z hz (a.dom_mono hs.2 hz) h.1)⟩

lemma ready (hk : 19 ≤ k) : (problem j).Ready (1 / 2) where
  delay := by norm_num
  feedback a T fits := j.ok.feedback a T fits.good
  scale a T fits := by
    refine mem_nhdsSet_iff_forall.mpr fun z hz => ?_
    change ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ Model.I y ∧ (Model.I y).Ω ≠ 0
    have hx : x z ∈ Ioo 0 2 := ⟨fits.good.x_pos hz, fits.good.x_lt hz⟩
    have h : ∀ᶠ y in 𝓝 z, x y ∈ Ioo 0 2 :=
      continuous_x.continuousAt (isOpen_Ioo.mem_nhds hx)
    exact h.mono fun _ hy => ⟨Model.contDiffAt_I hy.2, hy.1.ne'⟩
  initial _ fits := initial j fits
  bound _ _ fits := bound_ready j fits hk

omit [Model.Solution] in
lemma solves (h : ∀ a T, Local.Fits 0.50001 t.d a T → (problem j).Candidate a T f) :
    Solves j.p j.u (j.dev.hist f) where
  eq z hz := by
    obtain ⟨a, fit, hmem⟩ := Local.exists_fits wall_ok t.pos
      (z := z) ⟨hz.1.ge, hz.1.le⟩ hz.2
    exact (h a _ fit).base.filter_mono (nhds_le_nhdsSet hmem)
  near z hz := by
    obtain ⟨a, fit, hmem⟩ := Local.exists_fits wall_ok t.pos
      (z := z) ⟨hz.1, le_rfl⟩ hz.2
    have c := h a _ fit
    have n := near_of j c hmem
    have cd := (cd_rawcof n.self_of_nhds.smooth).continuousAt.matrix_det
    filter_upwards [n, cd.eventually_ne (c.safe z hmem).thread.det] with y ny dy
    exact ⟨ny.smooth, ny.equation, ny.fixed, dy⟩
  smooth _ _ := (j.ok.smooth f).contDiffAt
  start s hs := j.ok.start f s hs.2

lemma output (h : ∀ a T, Local.Fits 0.50001 t.d a T → (problem j).Candidate a T f) :
    Output (cert t) j.p j.u (j.dev.hist f) := by
  let g := j.dev.hist f
  have at_point {z} (hz : z ∈ full) :
      g.Valid {z} ∧ g.MoreValid {z} ∧ Certified (cert t) g z := by
    obtain ⟨T, ht⟩ := exists_gt (z 0)
    obtain ⟨a, fit, mem⟩ := Local.exists_fits wall_ok t.pos (z := z) ⟨hz.1, ht.le⟩ hz.2
    have c := h a T fit
    have s := sound j fit c
    exact ⟨s.valid.mono (singleton_subset_iff.mpr mem), s.more.mono (singleton_subset_iff.mpr mem),
      certified j fit (hz.1.trans_lt ht) c mem⟩
  have v {z} (hz : z ∈ full) := (at_point hz).1
  have sol := solves j h
  refine ⟨sol, Sound.attach ?_ ?_ ?_ (fun z hz e => sol.eq z ⟨e,hz.2⟩),
    fun hz => (at_point hz).2.2⟩
  · exact ⟨fun hz => (v hz).cd rfl, fun hz => (v hz).vac rfl, fun hz => (v hz).I rfl,
      fun hz => (v hz).cd_p rfl, fun hz => (v hz).start rfl, fun hz => (v hz).small rfl,
      fun hz => (v hz).regular rfl, fun hz => (v hz).frozen rfl⟩
  · exact fun i z hz => (at_point hz).2.1 i z rfl
  · exact (eventually_lt_nhds zero_lt_one).mono fun s hs => j.ok.start f s hs.le

end Installation
open Installation

public theorem install [Model.Solution] [Gauge.DriverAPI] [Local.API]
    (hk : 19 ≤ k) (w : Window k) :
    ∃ c : Certificate, c.d ≤ w.r ∧
      ∀ {p : V 4}, ‖p‖ ≤ c.d →
      ∀ u, Germ p u → Small w.N (u - Model.raw p) c.d →
      ∃ h, Output c p u h := by
  obtain ⟨t⟩ := tuning w
  refine ⟨cert t, t.win, ?_⟩
  intro p hp u germ small
  obtain ⟨dev, ok⟩ := Gauge.DriverAPI.existsDevice p
    (hp.trans_lt (t.start.trans (clip _)))
  let j : Task t := ⟨p, hp, u, germ, small, dev, ok⟩
  obtain ⟨f, h⟩ := Local.API.continue_all _ _ (ready j hk)
  exact ⟨_, output j h⟩

end

/-! ## Exhaustion -/

private lemma exhaust {d : ℝ} (hd : 0 < d) {k : ℕ}
    {a : V 4 → Frm TAlg} {q : ℝ → V 4} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u T, Local.Fits 0.50001 d u T → 0 < T → Estimate (u.dom T) k a q b) :
    Estimate full k a q b := by
  let T (n : ℕ) := (n : ℝ) + 1
  have tpos (n) : 0 < T n := by unfold T; positivity
  choose tube fits wall using fun n =>
    Local.fits_small wall_ok hd (tpos n).le (one_div_pos.mpr (tpos n))
  apply Estimate.exhaust hb (fun n => h _ _ (fits n) (tpos n))
  intro z hz
  have t : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have xgt : ∀ᶠ n in atTop, 1 / T n < x z :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hz.2.1)
  filter_upwards [xgt, t.eventually (eventually_ge_atTop (z 0))] with n hx ht
  exact ⟨⟨hz.1, ht⟩, ((fits n).good.b_mono ht).trans ((wall n).trans hx).le,
    hz.2.2.trans (fits n).inner.ge⟩

section
variable [Gauge.Ctrl] {c : Certificate} {k : ℕ} (w : Window k)
  (dr : c.d ≤ w.r) {p : V 4} (hp : ‖p‖ ≤ c.d)
  {u v : V 4 → Raw} {h g : Hist} {b : ℝ}

private lemma Output.tube (s : Output c p u h) {r T} {a}
    (fit : Local.Fits 0.50001 r a T) :
    Sound p u h (a.dom T) :=
  ⟨s.sound.valid.mono (dom_full fit), s.sound.more.mono (dom_full fit),
    s.sound.ref, fun z hz => s.sound.start z (dom_full fit hz)⟩

include dr hp

public theorem Window.bound [Model.Solution] (s : Output c p u h)
    (hu : Small w.N (u - Model.raw p) c.d) (hb : 0 < b)
    (data : Small w.N (u - Model.raw p) b) :
    Estimate full k h.errA (perr h) (w.C * b) :=
  exhaust w.rpos (mul_pos w.pos hb).le fun _ _ fit time =>
    w.single fit time (hp.trans dr) (s.tube fit) (hu.relax dr) hb data

public theorem Window.lip (s : Output c p u h) (s' : Output c p v g)
    (hu : Small w.N (u - Model.raw p) c.d)
    (hv : Small w.N (v - Model.raw p) c.d) (hb : 0 < b) (data : Small w.N (u - v) b) :
    Estimate full k (h.errA - g.errA) (perr h - perr g) (w.C * b) :=
  exhaust w.rpos (mul_pos w.pos hb).le fun a T fit time =>
    w.pair ⟨a, T, fit, time, p, hp.trans dr, u, v, h, g, s.tube fit, s'.tube fit,
      hu.relax dr, hv.relax dr, b, hb, data⟩

end

public theorem germProvider [Gauge.Ctrl] [Model.Solution] [Gauge.DriverAPI] [Local.API]
    [EstimatesAPI] : GermSolverAPI where
  solve k := by
    obtain ⟨w⟩ := window (max k 19)
    obtain ⟨c, dr, sol⟩ := install (le_max_right ..) w
    have le : k ≤ max k 19 := le_max_left ..
    refine ⟨w.N, w.C, c.d, le.trans w.le, w.pos, c.pos, ?_⟩
    intro p hp
    have : Nonempty Hist := ⟨Hist.stationary p⟩
    choose! f out using sol hp
    refine ⟨f, ?_, ?_⟩
    · intro u gu su
      exact ⟨(out u gu su).solves, fun _ hb data =>
        (w.bound dr hp (out u gu su) su hb data).lower le⟩
    · intro u v gu gv su sv b hb data
      exact (w.lip dr hp (out u gu su) (out v gv sv) su sv hb data).lower le

end Kerr.Outer
end

public section
namespace Assembly.Main

attribute [scoped instance] BlackHoleFormation.Kerr.Outer.germProvider BlackHoleFormation.Kerr.Outer.readProvider

end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
