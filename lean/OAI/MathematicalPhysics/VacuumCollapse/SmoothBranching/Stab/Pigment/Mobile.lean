module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Illumination
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Tri
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Device
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Passage
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.MeasureTheory.Integral.Bochner.Set
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Passive window smearing gives illumination

All that is required from the equation construction is the ability to send
a narrow packet (allowed also two classes of errors), and read back its
actuator response by pairing against the tester. We apply only at exact
center points of the laser-gain disk.

This is a weak-limit test as in Hp1.3. There need be *no bounds* at all on
the testers w as the station varies. We use comparison through a compact
outgoing segment, and also on the phase readings (which involve the
entire past tail).

Main theorem at the end: `Mobile.lit`, with inputs `Window` defined at
the start; we also give `test_unfold` to express the twisted force test
used to verify that we have a window.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab
open Set Filter MeasureTheory
open Ultra SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ground (Ten ℝ)

@[expose] public section

namespace Mobile

variable {θ : Turf} {d : ℕ}

/-- Packet with errors. The mid−lo error is smoothly small (with a power
gain); hi−mid negligible through k derivatives. Support remains close to
the same base outgoing ray arc. -/
structure Cargo (σ : Laser.Scale) (k : ℕ) (s : Show θ)
    (a : Node) (T : ℝ) (c : Hy ℝ) (F : Tri.Triple G) : Prop where
  base : Packet σ s a T c (F .lo)
  atAll : ∃ δ : Hy ℝ, (δ ≺[σ.sub] 1) ∧
    ∀ x : Hy (V 4), Tri.At σ δ k (fun i => (F i).uncurry) x
  lo : Ev (Ha.Profile ⊤ (F .lo))
  mid : Ev (Ha.Profile ⊤ (F .mid))
  hi : Ev (Ha.Profile k (F .hi))
  near (i : Tri.Layer) (U : Set (V 4)) :
    IsOpen U → track s.site.i (a.spot s.site.i 0) T ⊆ U →
    Ev (Ha.footprint (F i) ⊆ U)
  duration (i : Tri.Layer) (P : ℝ) : |(a.spot s.site.i 0).1 0| ≤ P →
    Ev (∀ t, P + T + 1 < |t| → F i t = 0)

/-- Error tolerance in testing, per component. -/
def tol (d : ℕ) : ℝ :=
  1 / (10 * ((d : ℝ) + 1) ^ 2)

lemma tol_le (d) : tol d ≤ 1 := by
  rw [tol, div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

lemma tol_pos (d) : 0 < tol d := by unfold tol; positivity

/-- Pair over all time. -/
def test (w f : G) :=
  ∫ x in sp ⁻¹' Ha.cube, w.uncurry x ⬝ᵥ f.uncurry x

/-- A single passive window at (i,j) tests component i of the forward mode
tuple and component j of the tester tuple. The scales r (reading) and p
(sending) apply at base mixed aperture derivative. -/
structure Window (σ : Laser.Scale) (k : ℕ) (s : Show θ) (a : Node) (T r p : ℝ)
    (φ : Cal.Farm) (b : Hy Cal.Shell) (u : Hy G) (v w : Hy (Fin d → G))
    (i j : Fin d) : Prop where
  node : a.Good s.site.i
  stroke : Stroke s.site.i s.u.uncurry (a.spot s.site.i 0) T
  exits (z : Hy Sky) (hz : Near (𝓝 (a.spot s.site.i 0)) z) :
    Ev (Exits φ b (z.t + T) z)
  decode (x : Hy (V 4)) : Ev (rad (sp x) < 0.12 →
    b.i x = Reduced.decode (u.uncurry x))
  state : ∃ δ : Hy ℝ, (δ ≺[σ.sub] 1) ∧ ∃ q : Hy (V 4 → Ten ℝ),
    ∀ x ∈ track s.site.i (a.spot s.site.i 0) T,
      Tri.Halo σ δ (k + 8) (Tri.trio s.u.uncurry q u.uncurry) x
  phaseOK (l : Fin d) (z : Hy Sky) (hz : Near (𝓝 (a.spot s.site.i 0)) z) :
    Ev (PhaseOK b.i u.uncurry (v l).uncurry (Iic z.t) z)
  receive (l : Fin d) : ∃ δ : Hy ℝ, (δ ≺[σ.sub] 1) ∧ ∃ f g : Hy (Sky → ℝ),
    (∀ z : Hy Sky, Near (𝓝 (a.spot s.site.i 0)) z → SmoothJetAt .base 1 f z) ∧
    Tri.Halo σ δ (k + 8)
      (Tri.trio f g (fun z => phase b.i u.uncurry (v l).uncurry (Iic z.t) z))
      (a.spot s.site.i 0) ∧
    Ev (|r * fixedTest s.site.shell a f - (if i = l then 1 else 0)| ≤ tol d)
  reply (t : Hy ℝ) : Ev (|t| ≤ 2) → ∀ F : Tri.Triple G, Cargo σ k s a T (p * t) F →
    Ev (∀ l : Fin d, |test (w l) (F .hi) - (if j = l then t else 0)| ≤ tol d)

end Mobile

end

/-!
## Unfold a packet test from a twisted source

Put the test over all time into a single period by twisting a time-
compact source and using the tester's opposite twist.
-/

namespace Mobile
open SmoothBranching.Extensions

open Stabilization Pole
open scoped Cx

variable {P : ℝ}

theorem cube_compact : IsCompact Ha.cube := isCompact_closedBall _ _

theorem brick_compact : IsCompact (brick 0 P) := by
  have e : brick 0 P = (fun p : ℝ × V 3 => tx p.1 p.2) '' (Icc 0 P ×ˢ Ha.cube) := by
    ext x
    constructor
    · exact fun h => ⟨(x 0, sp x), h, tx_sp x⟩
    · rintro ⟨⟨t, y⟩, h, rfl⟩
      simpa only [brick, mem_ofPred_eq, tx_zero, sp_tx, mem_prod] using h
  exact e ▸ (isCompact_Icc.prod cube_compact).image (continuous_fst.tx continuous_snd)

theorem tile (hP : 0 < P) :
    ∀ᵐ x : V 4, ∃! n : ℤ, x 0 + n * P ∈ Icc 0 P := by
  have h : ∀ᵐ x : V 4, ∀ n : ℤ, x 0 ≠ P - n * P := by
    refine ae_all_iff.mpr fun n => ae_iff.mpr ?_
    simp only [not_not]
    exact Measure.pi_hyperplane (fun _ => volume) _ _
  refine h.mono fun x hx => ?_
  have e : ∃! n : ℤ, x 0 + n * P ∈ Ico 0 P := by
    simpa only [zsmul_eq_mul, zero_add] using existsUnique_add_zsmul_mem_Ico hP (x 0) 0
  obtain ⟨n, hn, u⟩ := e
  refine ⟨n, Ico_subset_Icc_self hn, fun m hm => u m ?_⟩
  exact ⟨hm.1, hm.2.lt_of_ne (fun h => hx m (eq_sub_of_add_eq h))⟩

theorem fold (hP : 0 < P) {f : V 4 → ℝ} (hf : Continuous f)
    (s : Finset ℤ) (hs : ∀ x, f x ≠ 0 → ∀ n : ℤ, x 0 + n * P ∈ Icc 0 P → n ∈ s) :
    (∫ x in sp ⁻¹' Ha.cube, f x) =
      ∫ x in brick 0 P, ∑ n ∈ s, f (x - tx (n * P) 0) := by
  let d (n : ℤ) : V 4 := tx (n * P) 0
  let g (n : ℤ) := (brick 0 P).indicator (fun x => f (x - d n))
  have mk : MeasurableSet (brick 0 P) := brick_compact.measurableSet
  have int (n) : Integrable (fun x => f (x - d n)) (volume.restrict (brick 0 P)) :=
    (hf.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact brick_compact
  have int' (n) : Integrable (fun x => g n (x + d n)) :=
    ((integrable_indicator_iff mk).mpr (int n)).comp_add_right _
  rw [integral_finsetSum s (fun n _ => int n)]
  trans ∫ x, ∑ n ∈ s, g n (x + d n)
  swap
  · rw [integral_finsetSum s (fun n _ => int' n)]
    exact Finset.sum_congr rfl fun n _ =>
      (integral_add_right_eq_self (g n) (d n)).trans (integral_indicator mk)
  rw [← integral_indicator (cube_compact.measurableSet.preimage continuous_sp.measurable)]
  refine integral_congr_ae ((tile hP).mono ?_)
  rintro x ⟨n, hn, u⟩
  symm
  beta_reduce
  rw [Finset.sum_eq_single n]
  · classical
    simp only [g, d, indicator_apply, brick, mem_ofPred_eq, Pi.add_apply, tx_zero, hn, sp_add,
      sp_tx, add_zero, true_and, add_sub_cancel_right, mem_preimage]
  · intro m _ hm
    apply indicator_of_notMem
    simp only [brick, mem_ofPred_eq, Pi.add_apply, d, tx_zero]
    exact fun h => hm (u _ h.1)
  · intro h
    have : f x = 0 := Classical.byContradiction fun hx => h (hs x hx n hn)
    simp [g, this]

theorem shift {U : Type} [AddCommGroup U] [Module ℝ U] {w : ℝ → U}
    {z : ℝ} (hz : z ≠ 0) (tw : ∀ t, w (t + P) = z⁻¹ • w t) (t : ℝ) (n : ℤ) :
    w (t - n * P) = z ^ n • w t := by
  have sub (u : ℝ) : w (u - P) = z • w u := by
    have h := tw (u - P)
    rw [sub_add_cancel] at h
    rw [h, smul_smul, mul_inv_cancel₀ hz, one_smul]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← sub_sub, sub, ih, smul_smul,
      zpow_add₀ hz, zpow_one, mul_comm z]
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_sub_eq_add_sub, ← sub_add_eq_add_sub,
      tw, ih, smul_smul, zpow_sub₀ hz, zpow_one, div_eq_mul_inv, mul_comm z⁻¹]

theorem expand_send {a : Emitter 1} {s : Finset ℤ} {t : ℝ} (hP : 0 < P)
    (hs : ∀ n : ℤ, |t - n * P| ≤ a.width → n ∈ s)
    (short : a.Short) (z : ℝ) :
    a.send P z (Cx.single (fun _ => 1)) 1 t = ∑ n ∈ s, z ^ n • a.emit 0 (t - n * P) := by
  rw [short.send_eq hP _ _ _ _ _ hs]
  simp only [Fin.sum_univ_one, Cx.single_apply, one_mul, Pi.smul_apply,
    smul_eq_mul, mul_one, ← Complex.ofReal_zpow, Complex.ofReal_re]

public theorem test_unfold {a : Emitter 1} {z : ℝ} (hP : 0 < P) (hz : z ≠ 0)
    {w : Ground (Ten ℝ)}
    (hw : Continuous w.uncurry) (tw : ∀ t, w (t + P) = z⁻¹ • w t)
    (hf : Continuous (a.emit 0).uncurry) (short : a.Short) :
    test w (a.emit 0) = brickPair 0 P w (a.send P z (Cx.single (fun _ => 1)) 1) := by
  obtain ⟨s, hs⟩ := a.indices hP P
  unfold test brickPair
  rw [fold hP (hw.dotProduct hf) s]
  · refine setIntegral_congr_fun brick_compact.measurableSet fun x hx => ?_
    have h : |x 0| ≤ P := by rw [abs_of_nonneg hx.1.1]; exact hx.1.2
    simp only [Ground.uncurry, Pi.sub_apply, tx_zero, sp_sub, sp_tx, sub_zero, shift hz tw,
      expand_send hP (hs _ h) short, Finset.sum_apply, dotProduct_sum, Pi.smul_apply, smul_dotProduct,
      dotProduct_smul]
  · intro x hx n hn
    apply hs (x 0 + n * P) (by rw [abs_of_nonneg hn.1]; exact hn.2)
    rw [add_sub_cancel_right]
    exact le_of_not_gt fun h => hx (by simp [Ground.uncurry, short _ _ h])

end Mobile

/-!
## From vertical Hessians to tests

A criterion to conclude illumination by **every** quartet shape:
check that sky-smeared paired vertical Hessians give a sufficiently
rich family of matrices.

Indeed, pointwise we get the pair of Hessian tests from a limit of
quartet tests, up to scaling. Any obstruction to illumination must
annihilate all these tests, hence annihilate all such smeared matrices.

Here no uniform control is needed; we work at a single fixed station.
-/

section

open Fiber Stabilization

/-!
### The mixed test is a limit of rectangular differences
-/

namespace Rectangle

def diff (s : Stencil) (f : V 2 → ℝ) (r : ℝ) : ℝ :=
  ∑ i, Stencil.sign i * f (r • s.corner i)

def gain (s : Stencil) (r : ℝ) : ℝ :=
  ((2 * (r * s.a)) * (2 * (r * s.b)))⁻¹

def e (i : Fin 2) : V 2 := Pi.single i 1
def pt (x y : ℝ) : V 2 := x • e 0 + y • e 1

variable {f : V 2 → ℝ}

def Y (f : V 2 → ℝ) (p : V 2) := fderiv ℝ f p (e 1)
def XY (f : V 2 → ℝ) (p : V 2) := fderiv ℝ (Y f) p (e 0)

lemma cd_y {p} (h : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (Y f) p :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma mvt {c : ℝ} (hc : 0 < c) {g g' : ℝ → ℝ}
    (h : ∀ x ∈ Icc (-c) c, HasDerivAt g (g' x) x) :
    ∃ x ∈ Icc (-c) c, g' x = (g c - g (-c)) / (2 * c) := by
  obtain ⟨x, hx, hg⟩ := exists_hasDerivAt_eq_slope g g' (neg_lt_self hc)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  exact ⟨x, Ioo_subset_Icc_self hx, hg.trans (by rw [sub_neg_eq_add, two_mul])⟩

lemma mvt₂ {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ Icc (-a) a, ∀ y ∈ Icc (-b) b, ContDiffAt ℝ 2 f (pt x y)) :
    ∃ x ∈ Icc (-a) a, ∃ y ∈ Icc (-b) b, XY f (pt x y) =
      ((2 * a) * (2 * b))⁻¹ * (f (pt a b) + f (pt (-a) (-b)) -
        f (pt a (-b)) - f (pt (-a) b)) := by
  have v (x) (hx : x ∈ Icc (-a) a) (y) (hy : y ∈ Icc (-b) b) :
      HasDerivAt (fun t => f (pt x t)) (Y f (pt x y)) y := by
    refine ((h x hx y hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y ?_
    simpa only [one_smul] using! (((hasDerivAt_id' y).smul_const (e 1)).const_add (x • e 0))
  obtain ⟨y, hy, vy⟩ := mvt hb (g := fun t => f (pt a t) - f (pt (-a) t))
    (g' := fun t => Y f (pt a t) - Y f (pt (-a) t))
    (fun t ht => (v a ⟨(neg_lt_self ha).le, le_rfl⟩ t ht).sub
      (v (-a) ⟨le_rfl, (neg_lt_self ha).le⟩ t ht))
  have w (x) (hx : x ∈ Icc (-a) a) :
      HasDerivAt (fun t => Y f (pt t y)) (XY f (pt x y)) x := by
    refine ((cd_y (h x hx y hy)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => pt t y) x ?_
    simpa only [one_smul] using! (((hasDerivAt_id' x).smul_const (e 0)).add_const (y • e 1))
  obtain ⟨x, hx, vx⟩ := mvt ha (g' := fun t => XY f (pt t y)) w
  exact ⟨x, hx, y, hy, by rw [vx, vy]; ring⟩

lemma expand (s : Stencil) (r : ℝ) :
    diff s f r = f (pt (r * s.a) (r * s.b)) + f (pt (-(r * s.a)) (-(r * s.b))) -
      f (pt (r * s.a) (-(r * s.b))) - f (pt (-(r * s.a)) (r * s.b)) := by
  have eq (x y : ℝ) : r • ![x, y] = pt (r * x) (r * y) := by
    ext i
    fin_cases i <;> simp [pt, e]
  simp [diff, Fin.sum_univ_four, Stencil.sign, Stencil.corner, eq, sub_eq_add_neg]

lemma tends (s : Stencil) (h : ContDiffAt ℝ 2 f 0) :
    Tendsto (fun r => gain s r * diff s f r) (𝓝[>] 0) (𝓝 (Control.mixed f)) := by
  have eq : Control.mixed f = XY f 0 := by
    rw [Control.mixed, iteratedFDeriv_two_apply]
    exact (Fiber.hessian h (e 0) (e 1)).symm
  have ct : ContinuousAt (XY f) 0 :=
    (((cd_y h).fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 from le_rfl)).clm_apply
      contDiffAt_const).continuousAt
  have cp : Tendsto (fun p : ℝ × ℝ => pt p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have c : Continuous (fun p : ℝ × ℝ => pt p.1 p.2) := by unfold pt; fun_prop
    simpa [pt] using c.tendsto (0, 0)
  rw [eq]
  intro U hU
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp
    (cp.eventually ((h.eventually (by decide)).and (ct.eventually hU)))
  have lt (c : ℝ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * c < δ :=
    ((continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa))).filter_mono nhdsWithin_le_nhds
  rw [mem_map]
  filter_upwards [self_mem_nhdsWithin, lt s.a, lt s.b] with r hr ha hb
  have good (x) (hx : x ∈ Icc (-(r * s.a)) (r * s.a))
      (y) (hy : y ∈ Icc (-(r * s.b)) (r * s.b)) :=
    H (show dist (x, y) (0, 0) < δ from by
      simpa [Prod.dist_eq] using And.intro
        ((abs_le.mpr hx).trans_lt ha) ((abs_le.mpr hy).trans_lt hb))
  obtain ⟨x, hx, y, hy, he⟩ := mvt₂ (mul_pos (show 0 < r from hr) s.a_pos) (mul_pos hr s.b_pos)
    (fun x hx y hy => (good x hx y hy).1)
  change gain s r * diff s f r ∈ U
  rw [expand, gain, ← he]
  exact (good x hx y hy).2

end Rectangle

/-! ## Stencil limit -/

namespace Fan

attribute [local instance] Node.makeTheory

local notation "M" => Mat 4 4

variable {j : Fan} {z : Sky} {g : Met}

def chord (j : Fan) (s : Stencil) (m : M) (z : Sky) (c r : ℝ) : Chord :=
  ⟨z.1, fun i => (j.chart m z c (r • s.corner i)).2⟩

lemma Nice.valid (h : j.Nice (g z.1) z) (s : Stencil) {c r : ℝ} (hc : 0 < c)
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    (j.chord s (g z.1) z c r).Valid s g := by
  have o := h.good.origin
  refine ⟨_, r, c, hr, hc.ne', o.frame_pull, fun i => ?_⟩
  have hn : rad (s.corner i) = 1 := by
    simpa [rad_eq_one, dotProduct, Fin.sum_univ_two, pow_two] using s.corner_sq i
  have hl : rad (r • s.corner i) = r := by rw [rad_smul, hn, abs_of_pos hr.1, mul_one]
  have d : skyDir (r • s.corner i) = s.dir r i := by
    simp [skyDir, Stencil.dir, hl]
  have ew := o.frame_wav (rad_skyDir (hl.le.trans hr.2))
  change _ *ᵥ (Stencil.sign i • wav (g z.1)
    (c • j.leg (g z.1) z (skyDir (r • s.corner i)))) = _
  rw [wav_smul _ _ hc.le, Matrix.mulVec_smul, Matrix.mulVec_smul, ← mul_smul, leg, ew, d]

lemma Nice.stencils (h : j.Nice (g z.1) z) (s : Stencil) :
    ∃ C : ℝ → Chord, ∃ weight : ℝ → ℝ,
      (∀ i, Tendsto (fun r => (C r).sky i) (𝓝[>] 0) (𝓝 z)) ∧
      (∀ᶠ r in 𝓝[>] 0, (C r).Valid s g) ∧
      ∀ f, ContDiffAt ℝ 2 f z →
        Tendsto (fun r => weight r * (C r).sum f) (𝓝[>] 0) (𝓝 (op (j.form g) f z)) := by
  obtain ⟨c, hc, e⟩ := h.center
  have cd := j.cd_chart (g z.1) z (w := 0) (k := 2) (by simp) c
  refine ⟨j.chord s (g z.1) z c, fun r => (c ^ 2)⁻¹ * Rectangle.gain s r,
    fun i => ?_, ?_, fun f hf => ?_⟩
  · have t : Tendsto (j.chart (g z.1) z c) (𝓝 0) (𝓝 z) := by
      simpa only [e] using cd.continuousAt.tendsto
    have t' : Tendsto (fun r : ℝ => r • s.corner i) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_id.smul (continuous_const (y := s.corner i))).tendsto (0 : ℝ)
    exact (t.comp t').mono_left nhdsWithin_le_nhds
  · exact (eventually_mem_nhdsWithin.and ((eventually_le_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds)).mono fun _ hr => h.valid s hc hr
  · have t := Rectangle.tends s (cda hf _ cd e)
    rw [mixed_chart hf e] at t
    have t' := t.const_mul ((c ^ 2)⁻¹)
    rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hc.ne')] at t'
    simpa only [← mul_assoc] using! t'

end Fan

/-! ## Criterion -/

namespace Mobile

variable (φ : Cal.Farm) (b : Cal.Shell) (u : G)

/-- Past reading. -/
def dawn (v : G) (z : Sky) :=
  phase b.i u.uncurry v.uncurry (Iic z.t) z

/-- Future reading, duration `T`. -/
def eve (T : ℝ) (w : G) :=
  flash b.i u.uncurry w.uncurry T

def tint (p r : ℝ) (A : Form) (f : Sky → ℝ) (z : Sky) :=
  p * (r * op A f z)

/-- Smear over sky the pairing of the two Hessian tests. -/
def entry (T p r : ℝ) (A : Form) (k : Sky → ℝ) (v w : G) :=
  ∫ z, k z * (tint p r A (dawn b u v) z * op A (eve b u T w) z)

variable {φ b u} {T p r : ℝ} {z : Sky}

lemma ray_eve (w : G) :
    raytest 1 b.i u.uncurry w.uncurry (Icc z.t (z.t + T)) z = eve b u T w z := by
  rw [raytest, ← (measurePreserving_add_left volume z.t).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft _).measurableEmbedding,
    show (fun x => z.t + x) ⁻¹' Icc z.t (z.t + T) = Icc 0 T by ext; simp]
  simp only [one_mul, add_sub_cancel_left]
  rfl

lemma film {n : ℕ∞} (h : Wet n b.i u.uncurry T z) (hn : 2 ≤ (n : WithTop ℕ∞))
    {w} (hw : Ha.Profile 2 w) :
    ContDiffAt ℝ 2 (eve b u T w) z ∧
    RaytestOK 1 b.i u.uncurry w.uncurry (Icc z.t (z.t + T)) z := by
  refine ⟨h.cd_flash hn (fun _ _ => hw.cd.contDiffAt), ?_, ?_⟩
  · rintro t ⟨ht, ht'⟩
    have r := (h.on (e := t - z.t) ⟨by linarith, by linarith⟩).runs
    simpa only [runs, add_sub_cancel] using r
  · refine ContinuousOn.integrableOn_compact isCompact_Icc
      (fun t ht => ContinuousAt.continuousWithinAt ?_)
    have hd : t - z.t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    have c := (h.on hd).cd_flashAt hn hw.cd.contDiffAt
    apply (cda c t ((contDiffAt_id.sub contDiffAt_const).prodMk
      contDiffAt_const)).continuousAt.congr
    filter_upwards with x
    change w.uncurry (z.atTime b.i (z.t + (x - z.t))).1 ⬝ᵥ
      stress _ _ (x - z.t) (z.atTime b.i (z.t + (x - z.t))) = _
    rw [show z.t + (x - z.t) = x by ring, one_mul]

variable {d : ℕ} (φ b u) (v w : Fin d → G)

structure Look (T : ℝ) (j : Fan) (k : Sky → ℝ) (z : Sky) : Prop where
  nice : j.Nice (b.i z.1) z
  form (i) : ContDiffAt ℝ 2 (j.form b.i i) z
  exits : Exits φ b (z.t + T) z
  phase (l) : PhaseOK b.i u.uncurry (v l).uncurry (Iic z.t) z
  past (l) : ContDiffAt ℝ 2 (dawn b u (v l)) z
  ray (l) : ContDiffAt ℝ 2 (eve b u T (w l)) z ∧
    RaytestOK 1 b.i u.uncurry (w l).uncurry (Icc z.t (z.t + T)) z
  blot : ContinuousAt k z

def bit (i l : Fin d) : ℝ := if i = l then 1 else 0

def Renders (i j : Fin d) : Prop :=
  ∃ (T p r : ℝ) (a : Fan) (k : Sky → ℝ),
    HasCompactSupport k ∧
    (∀ z ∈ tsupport k, ∀ᶠ y in 𝓝 z, Look φ b u v w T a k y) ∧
    (∀ l m, |entry b u T p r (a.form b.i) k (v l) (w m) - bit i l * bit j m| ≤
      2 * tol d)

variable {φ b u v w} {j : Fan} {k : Sky → ℝ} {s : Stencil}

local notation "MapB" => V d →ₗ[ℝ] V d →ₗ[ℝ] ℝ

lemma probe {h : Chord} (hv : h.Valid s b.i)
    (hh : ∀ i, Look φ b u v w T j k (h.sky i)) :
    ((fun l => h.sum (dawn b u (v l))), (fun l => h.sum (eve b u T (w l)))) ∈
      pairs φ b u v w s := by
  refine ⟨h, h.x 0 + T,
    ⟨hv, fun i => (hh i).exits, fun i => (hh i).phase, fun i l => ((hh i).ray l).2⟩,
    Prod.ext ?_ ?_⟩
  · change (fun l => h.sum (dawn b u (v l))) = fromPast b u v h
    ext l
    unfold fromPast Chord.sum
    exact Finset.sum_congr rfl fun i _ => rfl
  · change (fun l => h.sum (eve b u T (w l))) = toExit b u w h (h.x 0 + T)
    ext l
    unfold toExit Chord.sum
    exact Finset.sum_congr rfl fun i _ => congrArg (Stencil.sign i * ·)
      (ray_eve (T := T) (b := b) (u := u) (z := h.sky i) (w l)).symm

def Cell (B : MapB) (i : Fin d × Fin d) :=
  B (bit i.1) (bit i.2)

lemma expand (B : MapB) (x y : V d) :
    B x y = ∑ i, Cell B i * (x i.1 * y i.2) := by
  have c (z : V d) : z = ∑ i, z i • bit i := by ext j; simp [bit]
  conv_lhs => rw [c x, c y]
  rw [map_sum B, LinearMap.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Cell]
  ring

lemma bdd (B : MapB) :
    Continuous (fun p : V d × V d => B p.1 p.2) := by
  simp_rw [expand]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd))

variable {B : V d →ₗ[ℝ] V d →ₗ[ℝ] ℝ} (hB : ∀ y z, (y, z) ∈ pairs φ b u v w s → B y z = 0)
include hB

local notation "D" l:arg => dawn b u (v l)
local notation "Y" l:arg => eve b u T (w l)
local notation "A" => j.form b.i

lemma point (h : ∀ᶠ y in 𝓝 z, Look φ b u v w T j k y) :
    B (fun l => op A (D l) z) (fun l => op A (Y l) z) = 0 := by
  have hz := h.self_of_nhds
  obtain ⟨C, m, hc, hv, hl⟩ := hz.nice.stencils (g := b.i) s
  let sum (f : Fin d → Sky → ℝ) t : V d := fun l => (C t).sum (f l)
  have lim (f : Fin d → Sky → ℝ) (hf : ∀ l, ContDiffAt ℝ 2 (f l) z) :
      Tendsto (fun t => m t • sum f t) (𝓝[>] 0) (𝓝 (fun l => op A (f l) z)) :=
    tendsto_pi_nhds.mpr fun l => hl _ (hf l)
  refine tendsto_nhds_unique (((bdd B).tendsto _).comp
    ((lim (fun l => D l) hz.past).prodMk_nhds (lim (fun l => Y l) (fun l => (hz.ray l).1))))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hv, eventually_all.mpr fun i => (hc i).eventually h] with t hct ht
  have e : B (sum (fun l => D l) t) (sum (fun l => Y l) t) = 0 :=
    hB _ _ (probe hct ht)
  simp [e]

lemma mean (hk : HasCompactSupport k)
    (h : ∀ z ∈ tsupport k, ∀ᶠ y in 𝓝 z, Look φ b u v w T j k y) :
    ∑ i, Cell B i * entry b u T p r A k (v i.1) (w i.2) = 0 := by
  simp only [entry, tint, ← integral_const_mul]
  rw [← integral_finsetSum]
  · refine (integral_congr_ae (g := fun _ => 0) (.of_forall fun z => ?_)).trans (integral_zero _ _)
    by_cases hz : z ∈ tsupport k
    · have he := point hB (h z hz)
      rw [expand] at he
      rw [← mul_zero (k z * p * r), ← he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · intro i _
    refine (int_of_support hk tsupport_mul_subset_left (fun z hz => ?_)).const_mul _
    have hy := (h z hz).self_of_nhds
    have opC {f} (hf : ContDiffAt ℝ 2 f z) : ContinuousAt (op A f) z :=
      (cd_op (n := 0) (fun i => (hy.form i).of_le (by decide)) hf).continuousAt
    exact hy.blot.mul ((continuousAt_const.mul
      (continuousAt_const.mul (opC (hy.past _)))).mul (opC (hy.ray _).1))

omit hB

lemma tol_lt (d : ℕ) : (d : ℝ) * d * (2 * tol d) < 1 := by
  unfold tol
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

lemma estimate (C M : Fin d × Fin d → ℝ) (i j : Fin d)
    (hp : ∀ l, |C l| ≤ |C (i, j)|) (hz : ∑ l, C l * M l = 0)
    (he : ∀ l, |M l - bit i l.1 * bit j l.2| ≤ 2 * tol d) :
    C (i, j) = 0 := by
  by_contra hn
  exact lt_irrefl _ <| calc
    |C (i, j)| = |∑ l, C l * (M l - bit i l.1 * bit j l.2)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, hz]
      simp [Fintype.sum_prod_type, bit]
    _ ≤ ∑ _l : Fin d × Fin d, |C (i, j)| * (2 * tol d) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact mul_le_mul (hp l) (he l) (abs_nonneg _) (abs_nonneg _))
    _ = |C (i, j)| * ((d : ℝ) * d * (2 * tol d)) := by simp; ring
    _ < |C (i, j)| := mul_lt_of_lt_one_right (abs_pos.mpr hn) (tol_lt d)

lemma lit_of_renders (h : ∀ i j, Renders φ b u v w i j) : Lit φ b u v w := by
  intro s B hB
  have hz l : Cell B l = 0 := by
    obtain ⟨⟨i, j⟩, _, hp⟩ := Finset.exists_max_image Finset.univ
      (fun i => |Cell B i|) ⟨l, Finset.mem_univ _⟩
    obtain ⟨_, _, _, _, _, hc, hr, he⟩ := h i j
    have e := estimate _ _ i j (fun l => hp l (Finset.mem_univ _))
      (mean hB hc hr) (fun l => he l.1 l.2)
    simpa [e] using hp l (Finset.mem_univ _)
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  rw [expand]
  simp [hz]

end Mobile

end

/-!
## Illumination from a grid of windows

At window (i,j), for each incoming mode l:

1. Take as tint the mixed vertical test of its past reading, suitably
   scaled, in each of three media. Multiply the narrow sky blot by
   this tint. Apply the adjoint vertical test to get send density.
2. At base, this density approximates a scalar multiple of the
   aperture functional, where the scalar is (send factor times) the
   tested reading. At all layers we have triple comparison.
   The resulting send therefore qualifies as cargo.
3. Test against mode m at the final layer. By integral pairing and
   adjunction this computes *exactly* our paired, smeared Hessian-test
   entry (l,m). From the window response, these entries must approximate
   a matrix unit at (i,j).

Thus the paired tests certify joint illumination.
-/

open Tri Tri.Layer Fiber

namespace Fan.Nice

variable {c : Tide} {z : Sky} {j : Fan}
  (hn : j.Nice (c.g₀ z.1) z) (h : c.Pool z.1)

include hn h

lemma local_ok :
    ∀ᶠ u in 𝓝 (c.q₀ z.1, z), j.Nice (Reduced.decode u.1) u.2 := by
  have t : Tendsto (fun u => (Reduced.decode u.1, u.2))
      (𝓝 (c.q₀ z.1, z)) (𝓝 (c.g₀ z.1, z)) := by
    rw [h.start.decode]
    exact ((Reduced.decode_cd (n := 1) contDiffAt_fst).continuousAt.prodMk
      continuousAt_snd)
  filter_upwards [t.eventually hn.nearby, continuousAt_fst.eventually
    (Reduced.isOpen_good.mem_nhds h.start.good)] with u hu hg
  exact hu ((Reduced.sliced_decode _).mpr hg)

lemma also {y : Hy Sky} (hy : Near (𝓝 z) y) (l) : Ev (j.Nice (c.g l y.1) y) := by
  have ok := ((h.near_q hy.fst l).prodMk hy) (hn.local_ok h)
  filter_upwards [ok, h.reads l _ hy.fst] with _ ok he
  rw [he]
  exact ok

lemma halo (i) : Halo c.σ c.δ (c.n + 2) (fun l => j.form (c.g l) i) z := by
  have model : Halo c.σ c.δ (c.n + 2)
      (fun l => fun y : Sky => j.coeff i (Reduced.decode (c.q l y.1), y)) z := by
    intro y hy
    have ident := At.standard (σ := c.σ) (δ := c.δ) (k := c.n + 2) hy
      (.of_forall fun _ => contDiffAt_id)
    have qh := ident.fst.andThen c.tiny hy.fst h.halo
    have sm : ∀ᶠ u in 𝓝 (c.q₀ z.1, z), ContDiffAt ℝ ∞
        (fun v => j.coeff i (Reduced.decode v.1, v.2)) u :=
      (hn.local_ok h).mono fun u hu => cda (hu.cd_coeff i) u
        ((Reduced.decode_cd contDiffAt_fst).prodMk contDiffAt_snd)
    exact (qh.prodMk ident).post c.tiny ((h.near_q hy.fst lo).prodMk hy) sm
  exact model.congr fun l _ hy => (h.reads l _ hy.fst).mono fun he => by rw [form, he]

end Fan.Nice

namespace Mobile
open scoped Ultra.Grow

variable {θ : Turf} {d : ℕ}

variable {p r T : ℝ}

lemma halo_tint {σ : Laser.Scale} {δ : Hy ℝ} {n : ℕ} {A : Triple Form}
    {f : Triple (Sky → ℝ)} {z : Sky}
    (ha : ∀ i, Halo σ δ n (fun s => A s i) z)
    (hf : Halo σ δ (n + 2) f z) :
    Halo σ δ n (fun s => tint p r (A s) (f s)) z :=
  fun y hy => (At.const (by ugrow [])).mul ((At.const (by ugrow [])).mul
    (at_op (fun i => ha i y hy) (hf y hy)))

lemma ink_tint {σ : Laser.Scale} {a : Node} {g : Met} {j : Fan}
    {k f : Hy (Sky → ℝ)}
    (hj : j.Fits a g) (hk : Blot σ (a.spot g 0) k)
    (hf : ∀ y : Hy Sky, Near (𝓝 (a.spot g 0)) y → SmoothJetAt .base 1 f y) :
    Ink σ g a (p * (r * Control.mixed (fun w => f (a.spot g (0, w)))))
      (dose (j.form g) k (tint p r (j.form g) f)) := by
  refine ink hj hk (fun y hy => ?_) ?_
  · exact jat_mul (JAt.const (by ugrow [])) (jat_mul (JAt.const (by ugrow []))
      (jat_op (fun i => JAt.of_near (hj.smooth.mono fun _ h => h i) hy) (hf y hy)))
  · exact ((hf _ (.const _)).jet 2).cd.mono fun h => by rw [hj.test h]; rfl

lemma bound {t : ℝ} {i l : Fin d} (ht : |t - bit i l| ≤ tol d) : |t| ≤ 2 := by
  calc |t| ≤ |t - bit i l| + |bit i l| := by simpa using abs_sub_le t (bit i l) 0
       _ ≤ 1 + 1 := add_le_add (ht.trans (tol_le _)) (by unfold bit; split <;> norm_num)
       _ = 2 := by norm_num

lemma combine {x t : ℝ} {i l j m : Fin d}
    (ht : |t - bit i l| ≤ tol d) (hx : |x - (if j = m then t else 0)| ≤ tol d) :
    |x - bit i l * bit j m| ≤ 2 * tol d := by
  rw [two_mul]
  refine (abs_sub_le x _ _).trans (add_le_add hx ?_)
  by_cases h : j = m
  · simpa [bit, h]
  · simpa [bit, h] using (tol_pos d).le

namespace Window

variable {σ : Laser.Scale} {k : ℕ} {s : Show θ} {a : Node}
    {φ : Cal.Farm} {b : Hy Cal.Shell} {u : Hy G} {v w : Hy (Fin d → G)}
    {i j : Fin d} (h : Window σ k s a T r p φ b u v w i j)
    {e : Fan} {K : Hy (Sky → ℝ)}

local notation "z₀" => a.spot s.site.i 0

include h

lemma past {y : Hy Sky} (hy : Near (𝓝 z₀) y) (l) :
    Ev (ContDiffAt ℝ 2 (dawn b u (v l)) y) := by
  obtain ⟨_, _, _, _, _, j, _⟩ := h.receive l
  exact ((j.of_le (j := 2) (by omega) y hy).jet hi).cd

lemma row (he : e.Fits a s.site.i) (hk : Blot σ z₀ K)
    (hw : Ev (∀ m, Ha.Profile 2 (w m))) (l) :
    (∀ y : Hy Sky, Near (𝓝 z₀) y → Ev (Look φ b u v w T e K y)) ∧
    ∀ m, Ev (|entry b u T p r (e.form b.i) K (v l) (w m) -
      bit i l * bit j m| ≤ 2 * tol d) := by
  obtain ⟨δ, hδ, q, hq⟩ := h.state
  obtain ⟨ε, hε, f, g, hf, hg, ht⟩ := h.receive l
  let c : Tide :=
    ⟨σ, |δ| + |ε|, by ugrow [hδ, hε], k + 2, s.site.i,
      Reduced.decode ∘ q, b.i, s.u.uncurry, q, u.uncurry⟩
  have hn : 2 ≤ c.n := Nat.le_add_left ..
  have walk : c.Wades T z₀ := Tide.wades h.stroke (fun x hx => by
    have bd : δ ≲[σ.sub] c.δ := by change δ ≲[σ.sub] |δ| + |ε|; ugrow []
    refine ⟨((hq x hx).mono bd).of_le (by dsimp [c]; omega), fun s y hy => ?_⟩
    have here := hy.mem (h.stroke.path hx)
    cases s
    · exact here.mono fun i => i.2.2.1
    · exact .of_forall rfl
    · exact (here.and (h.decode y)).mono fun ⟨i, j⟩ => j i.1)
  let A : Triple Form := fun s => e.form (c.g s)
  have ja (i) : Halo σ c.δ (c.n + 2) (fun s => A s i) z₀ :=
    he.nice.halo walk.start i
  have look (y : Hy Sky) (hy : Near (𝓝 z₀) y) : Ev (Look φ b u v w T e K y) := by
    have jac : Ev (∀ i, ContDiffAt ℝ 2 (A hi i) y) :=
      eventually_all.mpr fun i => (((ja i y hy).of_le (k' := 2) (by omega)).jet hi).cd
    filter_upwards [he.nice.also walk.start hy hi, jac, h.exits y hy,
      eventually_all.mpr (fun l => h.phaseOK l y hy),
      eventually_all.mpr (h.past hy), walk.wet h.stroke.pos hy hi, hw, (hk.jets y hy).sm]
      with _ nice form exits phase past wet hw cd
    refine ⟨nice, form, exits, phase, past, fun l => film wet ?_ (hw l), cd.continuousAt⟩
    change 2 ≤ (↑(c.n : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast hn)
  refine ⟨look, fun m => ?_⟩
  -- Tint and associated send.
  let D := trio f g (dawn b u (v l))
  have jd : Halo σ c.δ (c.n + 2 + 2) D z₀ :=
    (hg.of_le (by dsimp [c]; omega)).mono (by change ε ≲[σ.sub] |δ| + |ε|; ugrow [])
  let color : Triple (Sky → ℝ) := fun s => tint p r (A s) (D s)
  have jc : Halo σ c.δ (c.n + 2) color z₀ := halo_tint ja jd
  let ρ : Triple (Sky → ℝ) := fun s => dose (A s) K (color s)
  let t : Hy ℝ := r * fixedTest s.site.shell a f
  have ink : Ink σ s.site.i a (p * t) (ρ lo) := ink_tint he hk hf
  have flood : c.Flood T z₀ ρ :=
    ⟨h.stroke.pos, walk, fun _ => narrow_dose hk.narrow _ _, ink.tame.cd, halo_dose hk ja jc⟩
  have cargo : Cargo σ k s a T (p * t) (c.sends T ρ) := by
    have nk : k ≤ c.n := Nat.le_add_right ..
    refine ⟨⟨ρ lo, ink, .of_forall rfl⟩,
      ⟨c.δ, c.tiny, fun x => (flood.jets x).of_le nk⟩, flood.profile lo, flood.profile mid,
      ?_, flood.support, flood.duration⟩
    exact (flood.profile hi).mono (fun h => ⟨h.cd.of_le
      (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr nk)), h.per⟩)
  -- Testing computes the matrix entry.
  have adj := dose_pair hk (A := A hi) (c := color hi) (f := eve b u T (w m)) (fun y hy => by
    have cd := (((jc y hy).of_le (k' := 2) (by omega)).jet hi).cd
    exact ((look y hy).and cd).mono (fun ⟨h, c⟩ => ⟨h.form, c, (h.ray m).1⟩))
  change Ev (|t - bit i l| ≤ tol d) at ht
  filter_upwards [h.reply t (ht.mono bound) _ cargo,
      ht, flood.spray hi, hw, adj] with _ hr ht spray hw adj
  have pair : test (w m) (c.sends T ρ hi) =
      ∫ y, ρ hi y * eve b u T (w m) y :=
    spray.pair_send (fun _ _ => (hw m).cd.continuous.continuousAt)
  have eq : test (w m) (c.sends T ρ hi) =
      entry b u T p r (e.form b.i) K (v l) (w m) := pair.trans adj
  rw [← eq]
  exact combine ht (hr m)

lemma renders (hw : Ev (∀ m, Ha.Profile 2 (w m))) : Ev (Renders φ b u v w i j) := by
  obtain ⟨e, he⟩ := Fan.fits h.node
  obtain ⟨K, hk⟩ := blot σ z₀
  have row := h.row he hk hw
  have ok := hk.narrow.transfer
    (P := fun z => ∀ᶠ y in 𝓝 z, Look φ b u v w T e K y) (fun _ hz => germ hz (row i).1)
  filter_upwards [hk.narrow.compact, ok,
      eventually_all.mpr fun l => eventually_all.mpr (row l).2]
    with _ ck ok err
  exact ⟨T, p, r, e, K, ck, ok, err⟩

end Window

/-- Illumination from a grid of windows. -/
public theorem lit {σ : Laser.Scale} {k : ℕ} {s : Show θ}
    {φ : Cal.Farm} {b : Hy Cal.Shell} {u : Hy G} {v w : Hy (Fin d → G)}
    (hw : Ev (∀ i, Ha.Profile 2 (w i)))
    (h : ∀ i j, ∃ a T r p, Window σ k s a T r p φ b u v w i j) :
    Ev (Lit φ b u v w) := by
  refine Ev.mono ?_ lit_of_renders
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain ⟨_, _, _, _, hw'⟩ := h i j
  exact hw'.renders hw

end Mobile

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment
