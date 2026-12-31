module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Energy.RenderLebesgue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWeakRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube.RenderTubeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# A compactness argument of Korn type

Used for robustness of Killing-field witnesses (manuscript Me4)
and for gauge exclusion. On a bounded domain with witness, suppose
a covector field of bounded L² norm solves the Killing equation up to
an error small in L^(4/3). Then it is small in L² on any open ball
inside the domain, including if the ball *is* the domain.

First such a field is small in distributions: apply the density lemma. Then it's small in L²: test against arbitrary smooth
compactly supported forces in the ball. Use the advancing kernel on each
of finitely many patches to write the test as the divergence of a compact
stress (bounded in L⁴) plus a compact remainder. This works even in
patches at the edge of the ball, since the kernel can advance strictly
inwards.

Also a version with infinitesimal homothety equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Energy

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Size EAlg EAlg.Weak Ultra _root_.Matrix MeasureTheory _root_.Set Metric _root_.Filter
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Normed
open scoped FastInstances.Elementwise Topology

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4

variable {U : Set X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "vol" s:max => volume.restrict s

public theorem LP.test {f : X → E} {k : ℕ∞ω} (h : Test k U f) (p) :
    LP big volume p f := .fixed (h.cd.continuous.memLp_of_hasCompactSupport h.inside.1)

omit [NormedSpace ℝ E] in
public theorem LP.compact {f : X → E} (hU : IsCompact U) (hf : ContinuousOn f U) (p) :
    LP big (vol U) p f := by
  have : IsFiniteMeasure (vol U) := ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hU.exists_bound_of_continuousOn hf
  exact .fixed (.of_bound (hf.aestronglyMeasurable hU.measurableSet) C
    ((ae_restrict_mem hU.measurableSet).mono hC))

public theorem LP.reg {f : X → E} {k : ℕ∞ω} (hU : IsCompact U) (h : Weak.Reg k U f) (p) :
    LP big (vol U) p f :=
  .compact hU (fun x hx => (h x hx).continuousAt.continuousWithinAt) _

public theorem LP.pairing {I : Type} [Fintype I] {p q} [ENNReal.HolderTriple p q 1]
    {a b : Size} {v y : Hy (X → I → ℝ)}
    (hv : LP a (vol U) p v) (hy : LP b (vol U) q y) (hU : MeasurableSet U)
    (h : Ev (Inside U v)) : Cost (a.mul b) (pairing y v) := by
  have t := (hv.dot (r := 1) hy).whole hU (h.mono fun h =>
    (subset_tsupport _).trans (h.post (fun _ he => by simp [he])).2)
  exact t.int.congr (t.integrable.mono fun hi => Tube.hamInt_of_integrable _ hi)

/-- The equation and bounds on a region. -/
public structure Approx (U : Set X) (g : X → G) (c : Hy ℝ) (y : Hy (X → X)) : Prop where
  op : IsOpen U
  compact : IsCompact (closure U)
  metric : Healthy 16 (closure U) g
  reg : Ev (Weak.Reg 1 U y)
  cost : Cost big c
  lp : LP big (vol U) 2 y
  equation : LP tiny (vol U) (4/3) (kOp (conn g) y - c • g)

variable {g : X → G} {y : Hy (X → X)} {c : Hy ℝ}

namespace Approx

theorem healthy (h : Approx U g c y) : Healthy 16 U g :=
  ⟨fun _ hx => h.metric.1 _ (subset_closure hx), fun _ hx => h.metric.2 _ (subset_closure hx)⟩

theorem finite (h : Approx U g c y) : IsFiniteMeasure (vol U) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_mono subset_closure
    |>.trans_lt h.compact.measure_lt_top⟩

theorem test (h : Approx U g c y) {s : Hy (X → G)} (hs : Ev (Test 1 U s))
    (hl : LP big (vol U) 4 s) :
    Cost tiny (pairing y (dOp (conn g) s) - c * pairing g s) := by
  refine (hl.pairing h.equation h.op.measurableSet (hs.mono fun h => h.inside)).congr ?_
  filter_upwards [hs, h.reg] with i hs hr
  rw [pairing_sub, pairing_smul, pair_d (conn g) hs hr]

/-! ## Distributional convergence -/

theorem weak (h : Approx U g c y) (hne : U.Nonempty) {hom : Bool}
    (hw : Coord.NoSymmetry hom (fun x => mat (g x)) U) (hc : hom = false → Ev (c = 0))
    {f : X → X} (hf : Test 0 U f) (b : ℝ) :
    Cost tiny (pairing y f - c*b) := by
  obtain ⟨ε, hε, _, hs⟩ := small (fun ε => ∃ s, Test 1 U s ∧
    (∀ x, ‖dOp (conn g) s x - f x‖ ≤ ε) ∧ (hom = true → |pairing g s - b| ≤ ε) ∧
    |pairing y (dOp (conn g) s) - c * pairing g s| ≤ ε) (by
    intro ε he
    obtain ⟨s, hs, hf', hb⟩ := density_zero h.op h.healthy hw hf b (fun _ => hne) he.1
    have h1 : Test 1 U s := hs.lower (by decide)
    have ht := h.test (.of_forall h1) ((LP.test hs 4).restrict U)
    filter_upwards [ht.strict.little he.1] with i hi
    refine ⟨s, h1, fun x => ?_, hb, by simpa using hi⟩
    rw [dOp_conn (h1.cd.differentiable one_ne_zero x)]
    exact hf' x)
  obtain ⟨s, hs⟩ := ev_exists.mp hs
  have ht : Ev (Test 0 U (dOp (conn g) s - f)) :=
    hs.left.mono fun h1 => (h1.d (n := 0) (Healthy.conn (h.healthy.of_le (by decide)))).sub hf
  have := h.finite
  have hv : LP tiny (vol U) 2 (dOp (conn g) s - f) :=
    (LP.sup hε (ht.mono fun ht => ht.cd.continuous.aestronglyMeasurable)
      (hs.right.left.mono fun hh => .of_forall hh)).lower le_top
  have hp := hv.pairing h.lp h.op.measurableSet (ht.mono fun ht => ht.inside)
  have he := hε.down (.of_abs_le (hs.right.right.right.mono fun h => h.trans (le_abs_self _)))
  have hc' : Cost tiny (c * (pairing g s - b)) := by
    cases eh : hom
    · exact Cost.zero.congr ((hc eh).mono fun hz => by rw [hz, zero_mul])
    · exact h.cost.mul (hε.down (.of_abs_le
        (hs.right.right.left.mono fun hh => (hh eh).trans (le_abs_self _))))
  refine ((he.sub hp).add hc').congr (.of_forall ?_)
  intro
  rw [map_sub]
  ring

end Approx

/-! ## Localized tori

We move back and forth between fields compactly supported in a ball of
radius less than half and periodic fields. -/

open Micro

namespace Patch

variable {z : X} {f : X → E}

def gate (z : X) := ball z (1/2)

omit [NormedSpace ℝ E] in
def cut (z : X) (f : X → E) := (gate z).indicator f

/-- Field supported well within the half-ball, no condition outside. -/
def Local (z : X) (f : X → E) (s : Set X) :=
  ∀ x ∈ gate z, f x ≠ 0 → x ∈ s ∧ x ∈ closedBall z (1/4)

variable {s : Set X}

omit [NormedSpace ℝ E] in
theorem cut_in {x} (hx : x ∈ gate z) : cut z f =ᶠ[𝓝 x] f :=
  Eventually.mono (isOpen_ball.mem_nhds hx) fun y hy => indicator_of_mem (show y ∈ gate z from hy) _

omit [NormedSpace ℝ E] in
theorem Local.support (h : Local z f s) :
    Function.support (cut z f) ⊆ s ∩ closedBall z (1/4) := by
  rw [cut, support_indicator]
  exact fun x hx => h x hx.1 hx.2

omit [NormedSpace ℝ E] in
theorem Local.ts (h : Local z f s) :
    tsupport (cut z f) ⊆ closedBall z (1/4) :=
  closure_minimal (h.support.trans inter_subset_right) isClosed_closedBall

omit [NormedSpace ℝ E] in
theorem Local.cut_out (h : Local z f s) {x} (hx : x ∉ gate z) :
    cut z f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h' =>
    hx (closedBall_subset_ball (by norm_num) (h.ts h'))

theorem Local.test {k : ℕ∞ω} (h : Local z f s) (hf : ContDiff ℝ k f) (hs : IsClosed s) :
    Test k s (cut z f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) h.ts,
    closure_minimal (h.support.trans inter_subset_left) hs⟩
  by_cases hx : x ∈ gate z
  · exact hf.contDiffAt.congr_of_eventuallyEq (cut_in hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (h.cut_out hx)

theorem Local.pd_cut (h : Local z f s) (i) :
    pd i (cut z f) = cut z (pd i f) := by
  funext x
  by_cases hx : x ∈ gate z
  · rw [(cut_in hx).eq_of_nhds, pd, pd, (cut_in hx).fderiv_eq]
  · rw [pd, (h.cut_out hx).fderiv_eq, cut, indicator_of_notMem hx]
    simp

variable [FiniteDimensional ℝ E]

theorem l2 {r : ℝ} (h : TorBall (sob 0) f r) :
    MemLp (cut z f) 2 volume ∧
      ∫ x, ‖cut z f x‖ ^ 2 ≤ (frameCost E * r)^2 := by
  rw [sob_zero] at h
  constructor
  · have ht := ((LP.compact (isCompact_closedBall z (1/2)) h.continuous.continuousOn 2).subset
      ball_subset_closedBall).indicator measurableSet_ball
    exact ht.mem.exists.choose_spec
  · have e : (fun x => ‖cut z f x‖ ^ 2) = (gate z).indicator (fun x => ‖f x‖ ^ 2) := by
      funext x
      by_cases hx : x ∈ gate z <;> simp [cut, hx]
    rw [e, gate, integral_indicator measurableSet_ball,
      (h.per.map (fun x => ‖x‖ ^ 2)).integral_ball]
    exact h.l2

theorem lp {a : Size} {r : Hy ℝ} {f : Hy (X → E)}
    (h : Ev (TorBall (sob 0) f r)) (hr : Cost a r) :
    LP a volume 2 (cut z f) :=
  .two (h.mono fun h => (l2 h).1)
    (((Cost.const (frameCost E)).mul hr).sq.down
      (.of_le (.of_forall (integral_nonneg fun _ => sq_nonneg _))
        (h.mono fun h => (l2 h).2)))

theorem lp4 {r : Hy ℝ} {s : Hy (Set X)} {f : Hy (X → E)}
    (h : Ev (TorBall (sob 1) f r)) (hr : Cost big r)
    (hc : Ev (ContDiff ℝ 1 f)) (hs : Ev (Local z f s)) :
    LP big volume 4 (cut z f) := by
  refine sobolev (by simp [V]) ?_ (LP.of_columns fun i => ?_)
  · filter_upwards [hs, hc] with j hj hj'
    have hl : Local z f univ := fun x hx h => ⟨trivial, (hj x hx h).2⟩
    have ht := hl.test hj' isClosed_univ
    exact ⟨ht.cd, ht.inside.1⟩
  · have ht : Ev (TorBall (sob 0) (pd i f) r) := (h.and hc).mono fun ⟨h, hc⟩ => by
      simpa only [sub_self] using h.pd_lower hc i
    exact (lp ht hr).congr (hs.mono fun hs => hs.pd_cut i)

theorem shadow {r : ℝ} {f : Hy (X → E)} (h : Ev (TorBall (sob 4) f r))
    (hs : Ev (Local z f s)) (hsc : IsClosed s) :
    ∃ t, Test 0 s t ∧ LP tiny volume 2 (cut z f - t) := by
  have hd : (↑(4 : ℕ) : ℝ) / 2 < 4 := by norm_num
  obtain ⟨g, hg, hfg⟩ := (isCompact_torBall_sob hd r).ultrafilter_le_nhds
    (ultra.map @f) (le_principal_iff.mpr h)
  change TorBall _ g r at hg
  change Tendsto @f uf (𝓝 g) at hfg
  have hl : Local z g s := by
    intro x hx hx'
    have hx0 := ((tendsto_pi_nhds.mp hfg x).eventually_ne hx').and hs
    obtain ⟨i, hi, hli⟩ := hx0.exists
    exact hli _ hx hi
  refine ⟨cut z g, hl.test (contDiff_zero.mpr hg.continuous) hsc, ?_⟩
  obtain ⟨ε, hε, _, hle⟩ := small (fun ε => ∀ x, dist (g x) (f x) < ε)
    (fun ε he => tendstoUniformly_iff.mp (torBall_uniform (fits_one_sob hd) hfg h) ε he.1)
  have hp : LP tiny volume ⊤ (f - g) :=
    LP.sup hε (h.mono fun h => (h.continuous.sub hg.continuous).aestronglyMeasurable)
      (hle.mono fun h => .of_forall fun x => by
        simpa only [Pi.sub_apply, ← dist_eq_norm, dist_comm] using (h x).le)
  let A := ball z (1/2)
  have : IsFiniteMeasure (vol A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine (((hp.restrict A).lower le_top).indicator measurableSet_ball).congr (.of_forall ?_)
  intro i
  funext x
  change (gate z).indicator f x - (gate z).indicator g x = (gate z).indicator (f-g) x
  by_cases hx : x ∈ gate z <;> simp [hx]

end Patch

/-! ## Inward tubes -/

open Patch

/-- A local patch `A` with velocities `K` such that every positive advancement
takes one into the interior `B`, together with the corresponding periodic kernel. -/
structure Wand (B : Set X) (z : X) where
  A : Set X
  op : IsOpen A
  center : z ∈ A
  small : A ⊆ closedBall z (1/8)
  K : Set X
  compact : IsCompact K
  short : ∀ v ∈ K, ‖v‖ ≤ 1/8
  inward : ∀ x ∈ closure (B ∩ A), ∀ v ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • v ∈ B
  P : ℝ → (X → X) →ₗ[ℝ] (X → M)
  Q : ℝ → (X → X) →ₗ[ℝ] (X → X)
  pipe : Tube.Pipe K P Q

variable {B : Set X} {z : X}

theorem wand [Tube.API] (ho : IsOpen B) (hb : Convex ℝ B) (hz : z ∈ closure B) :
    Nonempty (Wand B z) := by
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hz _ (by norm_num : (0 : ℝ) < 1/8)
  have n : {p : X × X | p.1 + p.2 ∈ B} ∈ 𝓝 z ×ˢ 𝓝 (x-z) := by
    rw [← nhds_prod_eq]
    exact (ho.preimage (continuous_fst.add continuous_snd)).mem_nhds
      (show z + (x-z) ∈ B by simpa)
  obtain ⟨s, hs, w, hw, e⟩ := Filter.mem_prod_iff.mp n
  have w' : ball (0 : X) (1/8) ∈ 𝓝 (x-z) :=
    isOpen_ball.mem_nhds (by simpa [← dist_eq_norm, dist_comm] using hd)
  obtain ⟨δ, hδ, h⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs
    (closedBall_mem_nhds (x := z) (by norm_num : (0 : ℝ) < 1/8)))
  obtain ⟨K, hK, hsub, P, Q, hp⟩ := Tube.API.pipe (by decide) isOpen_interior
    ⟨x-z, mem_interior_iff_mem_nhds.mpr (inter_mem hw w')⟩
  replace hsub := hsub.trans interior_subset
  refine ⟨ball z δ, isOpen_ball, mem_ball_self hδ,
    fun y hy => (h (ball_subset_closedBall hy)).2, K, hK, ?_, ?_, P, Q, hp⟩
  · intro v hv
    simpa using (mem_ball.mp (hsub hv).2).le
  · intro y hy v hv t ht
    have hy' : y ∈ closedBall z δ :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hy
    have hi : y+v ∈ B := e (show (y, v) ∈ s ×ˢ w from ⟨(h hy').1, (hsub hv).1⟩)
    rw [show y + t • v = t • (y+v) + (1-t) • y by rw [sub_smul, one_smul, smul_add]; abel]
    exact interior_subset (hb.combo_interior_closure_mem_interior
      (ho.interior_eq.symm ▸ hi) (closure_mono inter_subset_left hy)
      ht.1 (sub_nonneg.mpr ht.2) (by ring))

namespace Wand

variable (w : Wand B z) {δ : ℝ} {f : X → X}

def endpoint (t : ℝ) :=
  (fun p => p.1 + t • p.2) '' (closure (B ∩ w.A) ×ˢ w.K)

def tail (δ : ℝ) (f : X → X) := cut z (w.Q δ (periodSum f))

def body (δ : ℝ) (f : X → X) := cut z (w.P δ (periodSum f))

def stress (δ : ℝ) (f : X → X) (x : X) := dualTen (w.body δ f x)

theorem closed (δ : ℝ) : IsClosed (w.endpoint δ) := by
  have h : IsCompact (closure (B ∩ w.A)) :=
    (isCompact_closedBall ..).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans w.small) isClosed_closedBall)
  exact ((h.prod w.compact).image
    (continuous_fst.add (continuous_snd.const_smul δ))).isClosed

theorem inward_endpoint (hd : δ ∈ Ioc (0 : ℝ) 1) : w.endpoint δ ⊆ B := by
  rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
  exact w.inward x hx v hv _ hd

variable (hf : Test ∞ (B ∩ w.A) f)
include hf

theorem support : Function.support f ⊆ closedBall z (1/8) :=
  fun _ hx => w.small (hf.inside.2 (subset_tsupport _ hx)).2

theorem unwrap {x v : X} {t : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ gate z)
    (hv : v ∈ w.K) (hp : periodSum f (x - t • v) ≠ 0) :
    x - t • v ∈ tsupport f ∧ x ∈ closedBall z (1/4) := by
  have hs : dist x (x - t • v) ≤ 1/8 := by
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (w.short _ hv)
  rw [periodSum_eq_ball (w.support hf)] at hp
  · exact ⟨subset_tsupport _ hp, (dist_triangle ..).trans
      ((add_le_add hs (w.support hf hp)).trans (by norm_num))⟩
  · rw [dist_comm] at hs
    exact (dist_triangle ..).trans_lt
      (((add_le_add hs (mem_ball.mp hx).le)).trans_lt (by norm_num))

theorem smooth : ContDiff ℝ ∞ (periodSum f) :=
  contDiff_periodSum hf.inside.1 hf.cd

variable (hd : δ ∈ Ioc (0 : ℝ) 1)
include hd

theorem local_tail : Local z (w.Q δ (periodSum f)) (w.endpoint δ) := by
  intro x hx hq
  obtain ⟨v, hv, hp⟩ := w.pipe.prop_B hd (tper_periodSum _) (w.smooth hf).continuous hq
  have h := w.unwrap hf (Ioc_subset_Icc_self hd) hx hv hp
  exact ⟨⟨(_, v), ⟨subset_closure (hf.inside.2 h.1), hv⟩, sub_add_cancel ..⟩, h.2⟩

def sweep (f : X → X) :=
  (fun p => p.1 + p.2.2 • p.2.1) '' (tsupport f ×ˢ (w.K ×ˢ Icc (0 : ℝ) 1))

theorem local_body : Local z (w.P δ (periodSum f)) (w.sweep f) := by
  intro x hx hq
  obtain ⟨v, hv, t, ht, hp⟩ := w.pipe.prop_P hd (tper_periodSum _) (w.smooth hf).continuous hq
  have ht' : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans hd.2⟩
  have h := w.unwrap hf ht' hx hv hp
  exact ⟨⟨(_, v, t), ⟨h.1, hv, ht'⟩, sub_add_cancel ..⟩, h.2⟩

theorem cd : ContDiff ℝ 1 (w.P δ (periodSum f)) := by
  obtain ⟨r, h⟩ := tor_mem_smooth (tper_periodSum _) (w.smooth hf) 3
  obtain ⟨C, _, hC⟩ := w.pipe.gain 3
  exact TorBall.contDiff (k := 1) ((hC _ hd).2 h) (by norm_num)

theorem body_test : Test 1 B (w.body δ f) := by
  have hs : IsClosed (w.sweep f) :=
    ((show IsCompact (tsupport f) from hf.inside.1).prod
      (w.compact.prod isCompact_Icc) |>.image
        (continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst))).isClosed
  refine ((w.local_body hf hd).test (w.cd hf hd) hs).mono ?_
  rintro _ ⟨⟨x, v, t⟩, ⟨hx, hv, ht⟩, rfl⟩
  rcases ht.1.eq_or_lt with h | h
  · change x + t • v ∈ B
    simpa [← show (0 : ℝ) = t from h] using (hf.inside.2 hx).1
  · exact w.inward _ (subset_closure (hf.inside.2 hx)) _ hv _ ⟨h, ht.2⟩

theorem stress_test : Test 1 B (w.stress δ f) :=
  (w.body_test hf hd).clm _

omit hf hd in
theorem encode : (fun x => dualMat (w.stress δ f x)) = w.body δ f := by
  funext x
  refine dualMat_dualTen_of_isSymm ?_
  unfold body cut
  by_cases hx : x ∈ gate z
  · rw [indicator_of_mem hx]
    exact w.pipe.symm ..
  · rw [indicator_of_notMem hx]
    exact isSymm_zero

theorem identity (g : Connection) :
    dOp g (w.stress δ f) = (fun x => g x *ᵥ w.stress δ f x) + (f - w.tail δ f) := by
  funext x
  refine congrArg (_ + ·) (show ∑ i, q i *ᵥ pdL i (w.stress δ f) x = _ from ?_)
  have e (i j) :
      (q i *ᵥ pdL i (w.stress δ f) x) j =
      cut z (pd i (w.P δ (periodSum f))) x j i := by
    have hx := (w.stress_test hf hd).cd.differentiable one_ne_zero x
    rw [pdL_eq hx, q_mulVec, (isSymm_dualMat _).apply, ← pd_clm_comp dualMat hx, w.encode,
      body, (w.local_body hf hd).pd_cut]
  funext j
  simp only [Finset.sum_apply, e, cut, Pi.sub_apply, tail]
  by_cases hx : x ∈ gate z
  · simp only [indicator_of_mem hx]
    rw [w.pipe.identity hd (tper_periodSum _) ((w.smooth hf).of_le (by decide)),
      periodSum_eq_ball (w.support hf) ((mem_ball.mp hx).trans_le (by norm_num))]
  · have hf0 : f x = 0 :=
      by_contra fun hn => hx (closedBall_subset_ball (by norm_num) (w.support hf hn))
    simp [hx, hf0]

theorem tail_inside : Inside B (w.tail δ f) :=
  let l := w.local_tail hf hd
  ⟨(isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) l.ts,
    (closure_minimal (l.support.trans inter_subset_left) (w.closed δ)).trans
      (w.inward_endpoint hd)⟩

omit hd in
theorem period_bound :
    TorBall (sob 0) (periodSum f) (lpNorm f 2 volume) := by
  rw [sob_zero]
  refine torBall_of_integral (tper_periodSum _) (w.smooth hf).continuous lpNorm_nonneg ?_
  have hs : Function.support f ⊆ closedBall z (1/2) :=
    (w.support hf).trans (closedBall_subset_closedBall (by norm_num))
  exact ((integral_comp_periodSum («G» := fun _ y => ‖y‖ ^ 2) hs (fun _ _ => rfl)
    (fun _ => by norm_num)).trans
      (power hf.cd.continuous.aestronglyMeasurable 2 (by decide)).symm).le

end Wand

/-! ## Up to the edge

The endpoint `tail` is smoothing and supported away from the edge, hence
pairs negligibly for each standard advancement time. Make this time tend
slowly to zero, so that the tube `body` is L²-small, at bounded L⁴ cost.
Integration by parts now shows weak smallness even against moving tests. -/

/-- Weak momentum bound tested against stresses of infinitesimal L²
with finite L⁴. -/
public structure Driven (U : Set X) (g : Connection) (y : Hy (X → X)) : Prop where
  op : IsOpen U
  compact : IsCompact (closure U)
  reg : Ev (Weak.Reg 1 U y)
  con : LP big (vol U) ⊤ g
  lp : LP big (vol U) 2 y
  test (s : Hy (X → G)) : Ev (Test 1 U s) →
    LP tiny (vol U) 2 s → LP big (vol U) 4 s →
    Cost tiny (pairing y (dOp g s))

namespace Driven

variable {g : Connection}
variable (h : Driven U g y) (hs : B ⊆ U)
  (ht : ∀ t, Test 0 U t → Cost tiny (pairing y t))

include h hs ht

theorem endpoint (w : Wand B z) {δ : ℝ} (hd : δ ∈ Ioc (0 : ℝ) 1)
    {f : Hy (X → X)} (hf : Ev (Test ∞ (B ∩ w.A) f))
    (hl : LP big volume 2 f) :
    Cost tiny (pairing y (w.tail δ f)) := by
  obtain ⟨r, _, hr⟩ := hl.cost
  obtain ⟨C, hC⟩ := w.pipe.smoothing 0 4 hd
  have hb : Ev (TorBall (sob 4) (w.Q δ (periodSum f)) (C*r)) := by
    filter_upwards [hf, hr] with i hf hr
    rw [abs_one, mul_one, abs_of_nonneg lpNorm_nonneg] at hr
    exact hC.2 ((w.period_bound hf).mono hr)
  obtain ⟨t, htt, herr⟩ := Patch.shadow hb (hf.mono fun hf => w.local_tail hf hd) (w.closed δ)
  replace htt := htt.mono ((w.inward_endpoint hd).trans hs)
  have hi : Ev (Inside U (w.tail δ f - t)) := by
    filter_upwards [hf] with i hf
    have hq := w.tail_inside hf hd
    exact ⟨hq.1.sub htt.inside.1, (tsupport_sub ..).trans
      (union_subset (hq.2.trans hs) htt.inside.2)⟩
  change LP tiny volume 2 (w.tail δ f - t) at herr
  have he := (herr.restrict U).pairing h.lp h.op.measurableSet hi
  exact (he.add (ht t htt)).congr (.of_forall (by intro; rw [map_sub, sub_add_cancel]))

theorem patch (w : Wand B z)
    {f : Hy (X → X)} (hf : Ev (Test ∞ (B ∩ w.A) f)) (hl : LP big volume 2 f) :
    Cost tiny (pairing y f) := by
  obtain ⟨δ, hδ, hd, hq⟩ := small (fun δ => |pairing y (w.tail δ f)| ≤ δ) fun d hd =>
    ((h.endpoint hs ht w hd hf hl).strict.little hd.1).mono fun h => by simpa using h
  have hq' := hδ.down (.of_abs_le (hq.mono fun h => h.trans (le_abs_self _)))
  let s : Hy (X → G) := w.stress δ f
  have hs' : Ev (Test 1 U s) :=
    (hf.and hd).mono fun ⟨hf, hd⟩ => (w.stress_test hf hd).mono hs
  have h4 : LP big (vol U) 4 s := by
    obtain ⟨C, _, hC⟩ := w.pipe.gain 0
    rw [zero_add] at hC
    exact ((lp4 ((hf.and hd).mono fun ⟨hf, hd⟩ => (hC _ hd).2 (w.period_bound hf))
      ((Cost.const C).mul hl.cost)
      ((hf.and hd).mono fun ⟨hf, hd⟩ => w.cd hf hd)
      ((hf.and hd).mono fun ⟨hf, hd⟩ => w.local_body hf hd)).map dualTen).restrict _
  have h2 : LP tiny (vol U) 2 s := by
    obtain ⟨C, _, hC⟩ := w.pipe.small 0
    exact ((Patch.lp ((hf.and hd).mono fun ⟨hf, hd⟩ => (hC _ hd).2 (w.period_bound hf))
      (((Cost.const C).mul hδ).mul hl.cost)).map dualTen).restrict _
  have hi := hs'.mono fun hs' => hs'.inside
  have hp := h.test s hs' h2 h4
  have hc := h.con
  have he := (hc.mv (r := 2) h2).pairing h.lp h.op.measurableSet
    (hi.mono fun h => h.post (fun _ he => by rw [he, mulVec_zero]))
  refine ((hp.sub he).add hq').congr ?_
  filter_upwards [hf, hd] with i hf hd
  dsimp only [s]
  rw [w.identity hf hd g, map_add, map_sub]
  ring

public theorem strong [Tube.API] (ho : IsOpen B) (hb : Convex ℝ B) :
    LP tiny (vol B) 2 y := by
  refine .of_local ho.measurableSet
    (h.compact.of_isClosed_subset isClosed_closure (closure_mono hs)) fun z hz => ?_
  obtain ⟨w⟩ := wand ho hb hz
  refine ⟨w.A, w.op, w.center, ?_⟩
  have hA : B ∩ w.A ⊆ U := inter_subset_left.trans hs
  have : IsFiniteMeasure (vol U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt h.compact.measure_lt_top⟩
  refine dual_test (ho.inter w.op)
    (measure_mono hA |>.trans_lt (by
      rw [← Measure.restrict_apply_univ]; exact measure_lt_top _ _)).ne
    (h.lp.subset hA) fun f hf hl => ?_
  have hf' : Ev (Test ∞ (B ∩ w.A) f) := hf.mono fun h => ⟨h.1, h.2⟩
  refine (h.patch hs ht w hf' hl).congr ?_
  filter_upwards [hf', h.reg] with i hf hr
  rw [pairing_eq (hf.mono hA) hr]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have : f x = 0 := by_contra fun he => hx (hf.inside.2 (subset_tsupport _ he))
  rw [this, zero_dotProduct]

end Driven

namespace Approx

variable (h : Approx U g c y)

include h

theorem driven : Driven U (conn g) y where
  op := h.op
  compact := h.compact
  reg := h.reg
  con := (LP.reg h.compact (h.metric.conn (n := 15)) ⊤).subset subset_closure
  lp := h.lp
  test _ hs h2 h4 := by
    have hg := (LP.reg h.compact h.metric.1 2).subset subset_closure
    simpa using (h.test hs h4).add
      (h.cost.mul (h2.pairing hg h.op.measurableSet (hs.mono fun ht => ht.inside)))

/-- With a witness on a bounded open set, approximate symmetries go
strongly to zero, even up to the edge in the convex case. -/
public theorem vanish [Tube.API] (hne : U.Nonempty) {hom : Bool}
    (hw : Coord.NoSymmetry hom (fun x => mat (g x)) U) (hc : hom = false → Ev (c = 0)) :
    Cost tiny c ∧ ∀ S, S ⊆ U → IsOpen S → Convex ℝ S → LP tiny (vol S) 2 y := by
  constructor
  · simpa using (h.weak hne hw hc Test.zero 1).neg
  · exact fun _ hs => h.driven.strong hs fun f hf => by simpa using h.weak hne hw hc hf 0

end Approx

/-! ## Connection coefficients -/

@[expose] public def gamma (a : G) : (Ix → G) →L[ℝ] Mat 4 10 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => chr (a, v)
    map_add' := chr_add _
    map_smul' := chr_smul _ }

public theorem conn_eq (g : X → G) (x) : conn g x = gamma (g x) (grad g x) := rfl

theorem gamma_open : IsOpen {a : G | (EAlg.mat a).det ≠ 0} :=
  isOpen_ne_fun mat.continuous.matrix_det continuous_const

public theorem gamma_cd {a : G} {k} (ha : (EAlg.mat a).det ≠ 0) :
    ContDiffAt ℝ k gamma a := by
  refine ContDiffOn.contDiffAt ?_ (gamma_open.mem_nhds ha)
  refine contDiffOn_clm_apply.mpr fun v x hx => ?_
  change ContDiffWithinAt ℝ k (fun y => chr (y, v)) _ x
  exact (chr_cd (contDiffAt_id.prodMk contDiffAt_const) hx).contDiffWithinAt

public theorem gamma_control (hu : IsCompact U) (hg : Healthy 0 U g) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ x ∈ U, ∀ a, ‖a - g x‖ ≤ δ →
      (EAlg.mat a).det ≠ 0 ∧ ‖gamma a‖ ≤ C ∧ ∀ b, ‖b - g x‖ ≤ δ →
        ‖gamma a - gamma b‖ ≤ C * ‖a - b‖ := by
  have hs := hu.image_of_continuousOn
    (fun _ hx => (hg.1 _ hx).continuousAt.continuousWithinAt)
  obtain ⟨δ, hδ, hd⟩ := hs.exists_cthickening_subset_open gamma_open
    (image_subset_iff.mpr fun x hx => hg.2 _ hx)
  let K := cthickening δ (g '' U)
  have hK : IsCompact K := hs.cthickening
  have c (a) (ha : a ∈ K) := gamma_cd (k := 1) (hd ha)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (fun a ha => (c a ha).continuousAt.continuousWithinAt)
  have hl : LocallyLipschitzOn K gamma := by
    intro a ha
    obtain ⟨b, t, ht, h⟩ := (c a ha).exists_lipschitzOnWith
    exact ⟨b, t, nhdsWithin_le_nhds ht, h⟩
  obtain ⟨D, hD⟩ := hl.exists_lipschitzOnWith_of_compact hK
  refine ⟨δ, hδ, max C D, fun x hx => ?_⟩
  have h {a} (ha : ‖a - g x‖ ≤ δ) : a ∈ K :=
    mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx) (by rwa [dist_eq_norm])
  exact fun a ha => ⟨hd (h ha), le_max_of_le_left (hC _ (h ha)), fun b hb =>
    (hD.norm_sub_le (h ha) (h hb)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩

public theorem gamma_diff (hu : IsCompact U) (hg : Healthy 0 U g) {f : Hy (X → G)}
    (hf : Ev (Healthy 0 U f)) (h : LP tiny (vol U) ⊤ (f - g)) :
    LP tiny (vol U) ⊤ (fun x => gamma (f x) - gamma (g x)) := by
  obtain ⟨δ, d, C, c⟩ := gamma_control hu hg
  have hm {f} (hf : Healthy 0 U f) : ContinuousOn (fun x => gamma (f x)) U := fun x hx =>
    ((gamma_cd (k := 0) (hf.2 _ hx)).continuousAt.comp
      (hf.1 _ hx).continuousAt).continuousWithinAt
  refine h.dominated (Cost.const C) (hf.mono fun hf =>
    ((hm hf).sub (hm hg)).aestronglyMeasurable hu.measurableSet) ?_
  filter_upwards [h.mem, h.cost.strict.little d] with i hi hie
  rw [abs_one, mul_one, abs_of_nonneg lpNorm_nonneg] at hie
  filter_upwards [ae_restrict_mem hu.measurableSet, ae_le_lpNorm_exponent_top hi] with x hx h
  exact (c x hx _ (h.trans hie)).2.2 _ (by simpa using d.le)

public theorem LP.clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Size} {μ : Measure X} {p q r} [ENNReal.HolderTriple p q r]
    {l : Hy (X → E →L[ℝ] F)} {f : Hy (X → E)}
    (hl : LP a μ p l) (hf : LP b μ q f) :
    LP (a.mul b) μ r (fun x => l x (f x)) := bil (.id ..) hl hf

public theorem gamma_lp (hu : IsCompact U) (hg : Healthy 0 U g) :
    LP big (vol U) ⊤ (fun x => gamma (g x)) :=
  .reg hu (k := 0) (fun x hx => (gamma_cd (hg.2 x hx)).comp x (hg.1 x hx)) _

public theorem LP.grad_reg (hu : IsCompact U) {f : X → E} (hf : Weak.Reg 1 U f) (p) :
    LP big (vol U) p (grad f) :=
  pi fun i => reg hu (k := 0) (fun x hx => (hf x hx).pd i le_rfl) _

public theorem conn_diff (hu : IsCompact U) (hg : Healthy 1 U g) {f : Hy (X → G)}
    (hf : Ev (Healthy 0 U f)) (h : LP tiny (vol U) ⊤ (f - g)) {p}
    (hd : LP tiny (vol U) p (grad f - grad g)) :
    LP tiny (vol U) p (conn f - conn g) := by
  have hg0 := hg.of_le (show 0 ≤ (1 : ℕ∞ω) by decide)
  have hc := gamma_diff hu hg0 hf h
  have hcg := gamma_lp hu hg0
  have hd' : LP big (vol U) p (grad f) := by
    simpa using hd.bound.add (LP.grad_reg hu hg.1 p)
  refine ((hc.clm hd').add (hcg.clm hd)).congr (.of_forall ?_)
  intro
  funext x
  simp [conn_eq]

/-! ## Witness robustness -/

namespace Witness

open Coord

variable {hom : Bool}

def pack (g : X → M) (x) := ten (g x)

variable {h : X → M} {x : X} {k : ℕ∞ω}

theorem unpack (hx : IsMetricAt k h x) : (fun x => EAlg.mat (pack h x)) =ᶠ[𝓝 x] h :=
  hx.eventually_isSymm.mono fun _ hv => mat_ten_of_isSymm hv

theorem pack_health (hh : ∀ x ∈ U, IsMetricAt k h x) : Healthy k U (pack h) :=
  ⟨fun x hx => ten.contDiff.contDiffAt.comp x (hh x hx).contDiffAt, fun x hx => by
    simpa only [show EAlg.mat (pack h x) = h x from (unpack (hh x hx)).eq_of_nhds]
      using (hh x hx).det_ne⟩

theorem pack_symgrad (hx : IsMetricAt k h x) (y : X → X) :
    symgrad (fun x => EAlg.mat (pack h x)) y x = symgrad h y x := by
  rw [symgrad, symgrad, christ_congr (unpack hx)]

theorem pack_no (hh : ∀ x ∈ U, IsMetricAt k h x) (hw : NoSymmetry hom h U) :
    NoSymmetry hom (fun x => EAlg.mat (pack h x)) U := by
  intro y c hc hy he
  refine hw y c hc hy fun x hx => ?_
  rw [← pack_symgrad (hh x hx), he hx]
  exact congrArg (c • ·) (unpack (hh x hx)).eq_of_nhds

structure Bad (hom : Bool) (B : Set X) (f : X → G) (y : X → X) (c : ℝ) : Prop where
  reg : Weak.Reg 1 B y
  mem : MemLp y 2 (vol B)
  norm : lpNorm y 2 (vol B) + |c| = 1
  condition : hom = false → c = 0
  equation : EqOn (kOp (conn f) y) (c • f) B

theorem bad [KillingAPI] (ho : IsOpen U) (hc : IsPreconnected U) (hb : IsOpen B)
    (hB : IsCompact (closure B)) (hs : closure B ⊆ U) (hne : B.Nonempty)
    (hh : ∀ x ∈ U, IsMetricAt 2 h x) (hw : ¬ NoSymmetry hom h U) :
    ∃ y c, Bad hom B (pack h) y c := by
  unfold NoSymmetry at hw
  push Not at hw
  obtain ⟨y, a, ha, hy, he, hn⟩ := hw
  have sub : B ⊆ U := subset_closure.trans hs
  have r : Weak.Reg 1 (closure B) y :=
    fun _ hx => (hy _ (hs hx)).of_le (by decide)
  have m := ((LP.reg hB r 2).subset subset_closure).mem.exists.choose_spec
  have lp : lpNorm y 2 (vol B) ≠ 0 := by
    intro hz
    have e := Measure.eqOn_open_of_ae_eq ((lpNorm_eq_zero m (by simp)).mp hz) hb
      (fun _ hx => (hy _ (sub hx)).continuousAt.continuousWithinAt) continuousOn_const
    obtain ⟨x, hx⟩ := hne
    exact hn (KillingAPI.propagate ho hc hh hy he (sub hx) (e hx) (by
      rw [((e.eventuallyEq_of_mem (hb.mem_nhds hx))).fderiv_eq]; simp))
  let c := (-1/2) * a
  let d := lpNorm y 2 (vol B) + |c|
  have hd : 0 < d := add_pos_of_pos_of_nonneg (lpNorm_nonneg.lt_of_ne lp.symm) (abs_nonneg _)
  refine ⟨d⁻¹ • y, d⁻¹ * c, ⟨fun x hx => contDiffAt_const.smul (r x (subset_closure hx)),
    m.const_smul _, ?_, fun h => by simp [c, ha h], ?_⟩⟩
  · rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_mul, ← mul_add,
      abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  intro x hx
  rw [map_smul, mul_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
  congr 1
  have hei : EAlg.mat (K (pack h) y x) = (-1/2 : ℝ) • symgrad h y x := by
    rw [← pack_symgrad (hh x (sub hx))]
    exact killing_j1 (((pack_health hh).1 x (sub hx)).differentiableAt (by decide)) y
  rw [he (sub hx), Pi.smul_apply, ← mul_smul] at hei
  rw [kOp_conn ((hy _ (sub hx)).differentiableAt (by decide)), ← ten_mat (K (pack h) y x),
    hei, map_smul]
  rfl

theorem rule_out [Tube.API] (ho : IsOpen B) (hb : Convex ℝ B)
    (hB : IsCompact (closure B)) (hne : B.Nonempty)
    (hg : Healthy 16 (closure B) g) (hw : NoSymmetry hom (fun x => EAlg.mat (g x)) B)
    {f : Hy (X → G)}
    (hl : LP tiny (vol B) ⊤ (f - g))
    (hn : LP tiny (vol B) 4 (conn f - conn g))
    (h : Ev (∃ y c, Bad hom B f y c)) : False := by
  obtain ⟨y, h⟩ := ev_exists.mp h
  obtain ⟨c, h⟩ := ev_exists.mp h
  have hc : Cost big c :=
    (Cost.const 1).down (.of_abs_le (h.mono fun h => by
      rw [abs_one, ← h.norm]
      exact le_add_of_nonneg_left lpNorm_nonneg))
  have hp : LP big (vol B) 2 y := ⟨h.mono Bad.mem,
    ((Cost.const 1).sub hc.abs).congr (h.mono fun h => eq_sub_of_add_eq h.norm)⟩
  have : IsFiniteMeasure (vol B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hB.measure_lt_top⟩
  have ha : Approx B g c y := by
    refine ⟨ho, hB, hg, h.mono Bad.reg, hc, hp, ?_⟩
    refine (((hl.scale hc).lower le_top).sub (hn.transpose.mv hp)).eqOn ho.measurableSet
      (h.mono fun h x hx => ?_)
    suffices kOp (conn g) y x = kOp (conn f) y x - (conn f x - conn g x)ᵀ *ᵥ y x by
      dsimp only [Pi.sub_apply, Pi.smul_apply]
      rw [this, h.equation hx, smul_sub, Pi.smul_apply]
      abel
    rw [transpose_sub, sub_mulVec]
    simp only [kOp, LinearMap.coe_mk, AddHom.coe_mk]
    abel
  obtain ⟨hc, hy⟩ := ha.vanish hne hw fun he => h.mono fun h => h.condition he
  have hv : Cost tiny 1 :=
    ((hy _ Subset.rfl ho hb).cost.add hc.abs).congr (h.mono fun h => h.norm.symm)
  exact hv.strict .rfl

variable {K' : Set X} {ε : Hy ℝ}

theorem perturb {v : Hy (X → M)}
    (hk : IsCompact K') (hh : ∀ x ∈ K', IsMetricAt 2 h x)
    (he : Cost tiny ε)
    (hv : Ev (∀ x ∈ K', IsMetricAt 2 v x))
    (h0 : Ev (∀ x ∈ K', ‖v x - h x‖ ≤ ε))
    (h1 : Ev ((∫ x in K', ‖fderiv ℝ v x - fderiv ℝ h x‖ ^ 4) ≤ ε)) :
    LP tiny (vol K') ⊤ (pack v - pack h) ∧
    LP tiny (vol K') 4 (conn (pack v) - conn (pack h)) := by
  have ms := hk.measurableSet
  have hl : LP tiny (vol K') ⊤ (v-h) :=
    .sup he (hv.mono fun hv => ContinuousOn.aestronglyMeasurable
      (fun x hx => ((hv x hx).contDiffAt.continuousAt.sub
        (hh x hx).contDiffAt.continuousAt).continuousWithinAt) ms)
      (h0.mono fun h => (ae_restrict_mem ms).mono h)
  have hl' : LP tiny (vol K') ⊤ (pack v - pack h) :=
    (hl.map ten).congr (.of_forall (by intro; funext x; exact (map_sub ten _ _).symm))
  have hm {u : X → M} (hu : ∀ x ∈ K', IsMetricAt 2 u x) :
      MemLp (fderiv ℝ u) 4 (vol K') :=
    (LP.compact hk (fun x hx =>
      ((hu x hx).contDiffAt.continuousAt_fderiv (by decide)).continuousWithinAt)
      4).mem.exists.choose_spec
  have hd : LP tiny (vol K') 4 (fderiv ℝ v - fderiv ℝ h) :=
    .four (hv.mono fun hv => (hm hv).sub (hm hh))
      (he.down (.of_le (.of_forall (integral_nonneg fun _ => by positivity)) h1))
  refine ⟨hl', conn_diff hk ((pack_health hh).of_le (by decide))
    (hv.mono fun hv => (pack_health hv).of_le (by decide)) hl' (LP.pi fun i => ?_)⟩
  refine ((hd.eval (Pi.single i 1)).map ten).eqOn ms (hv.mono fun hv x hx => ?_)
  change pd i (pack v) x - pd i (pack h) x = ten (pd i v x - pd i h x)
  unfold pack
  rw [pd_clm_comp ten ((hv x hx).contDiffAt.differentiableAt (by decide)),
    pd_clm_comp ten ((hh x hx).contDiffAt.differentiableAt (by decide)), map_sub]

public theorem robust [KillingAPI] [Tube.API] : RobustAPI where
  local_ball {hom h z r} w hr hh := by
    have hh' : ∀ x ∈ closedBall z r, IsMetricAt 2 h x := fun _ hx =>
      (hh _ hx).of_le (by decide)
    obtain ⟨s, hs, hw⟩ := w.inset_ball hr (fun _ hx => hh' _ (ball_subset_closedBall hx))
    let B := ball z s
    have hk : IsCompact (closure B) := by
      unfold B
      rw [closure_ball _ hs.1.ne']
      exact isCompact_closedBall ..
    have hi : closure B ⊆ ball z r := closure_minimal ball_subset_closedBall
        isClosed_closedBall |>.trans (closedBall_subset_ball hs.2)
    have hi' := hi.trans ball_subset_closedBall
    by_contra! hn
    obtain ⟨ε, hε, he, _⟩ := small (fun _ => True) (fun _ _ => .of_forall trivial)
    obtain ⟨v, hv⟩ := ev_exists.mp (he.mono fun he => hn _ he.1)
    obtain ⟨hl, hc⟩ := perturb (isCompact_closedBall ..) hh' hε hv.left hv.right.left
      hv.right.right.left
    have wb := pack_no (fun _ hx => hh _ (hi' (subset_closure hx))) hw
    have ne : B.Nonempty := ⟨z, mem_ball_self hs.1⟩
    refine rule_out isOpen_ball (convex_ball ..) hk ne
      (pack_health fun _ hx => (hh _ (hi' hx)).of_le (by decide)) wb
      (hl.subset (subset_closure.trans hi')) (hc.subset (subset_closure.trans hi'))
      (hv.mono fun h => bad isOpen_ball (convex_ball ..).isPreconnected isOpen_ball hk hi ne
        (fun _ hx => h.1 _ (ball_subset_closedBall hx)) h.2.2.2)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Energy.Witness.robust

end Witness

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Energy
