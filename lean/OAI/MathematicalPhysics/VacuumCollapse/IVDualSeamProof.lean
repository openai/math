module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.DualSeam
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IBP
import OAI.MathematicalPhysics.VacuumCollapse.IVDualReverse
import OAI.MathematicalPhysics.VacuumCollapse.IVDualCoefficients
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# The literal seam transpose: proof

Cf. IV, `iv:Ha6`, especially the Green pairing that transposes the
one-period returns. We work in coordinate variables (literal transpose
for ordinary Euclidean pairing); the physical volume factor is for the
later change of variables to stress, not in the pairing here. And we
use the Green identity at **high regularity on both sides**. Rather
than an isomorphism to the dual of an entire phase space, we exploit
dichotomies on both sides to get perfect duality just where it's needed,
on finite-dimensional spaces. All over the reals.

Here is the mechanism.

* **Identity.** The machines are second-order wave systems, periodic
  in time, with feedback sensing first jets and injecting forces on
  time-separated windows. Partners run in opposite clocks, one the
  literal transpose of the other (with time reversal). On local terms
  we use standard Green current (`LC.current`), and in transposing
  feedback we first integrate the sensor by parts (`readings_form`).
  We work on a spatial torus. So the current contributes only temporal
  flux; and on complete feedback blocks no boundary feedback term
  arises. See `Divergence`.

  Each machine solves on its shop. Its equation might not hold on the
  full torus, but where not imposed, the opposite field is zero by
  support. Thus we get an exact seam flux identity for the two solutions
  and their forces (`sol` here). Its endpoint terms use the same bilinear
  form `seam` on phase data (pairs of field and velocity), with the
  velocity of the second partner flipped within the form. As a result
  the returns are transposes for this form; we also get identities for
  kicks (inhomogeneous responses).

  By high regularity (e.g., levels 20 and 32) all pairings are well
  defined and bounded, and we can separate in either slot: pure velocity
  tests on one side read displacement of the other by the spatial dot
  product (normalized principal coefficient), enough to detect
  displacement in the shop via localized smooth tests and canonical
  extension (`detect_shop`); then test velocity in the same way.

* **Dichotomy transfer.** This is abstract (`Green.Counterpart`).
  Fix a common rate per step r and call a sequence bounded if it is
  O(exp(nr)). The data admitting bounded orbits into the past form the
  past space, similarly into the future for the stable space.
  Suppose the first system has dichotomy (`Split`); in particular each
  datum splits as past plus stable, and inhomogeneous recurrence
  equations on bounded whole-line sequences have a Green solver.

  We show past data and stable data on opposite sides pair to zero
  (`Pair.ortho`). Let A be the first operator, and let x and y be
  bounded orbits on the two sides, one into the past, the other into
  the future (either way). The pairing of x(n) with y(-n) is constant.
  Use Green to find bounded g solving

      g(n) - A g(n-1) = x(n)

  (extend right-hand side by zero to the other half-line). Then pairing
  g(n) with y(-n) gives an ordinary bounded scalar sequence on a
  half-line whose first differences equal that constant. Hence zero.

  Consequently a datum both past and stable on the other side pairs
  to zero with everything; thus it vanishes, i.e., the other system
  is also at gap. If both have the resulting splitting, with
  finite-dimensional past spaces, orthogonality gives perfect pairing
  on these spaces and transposition of the projections.

  We package this for frozen partners (each with the requisite
  microlocal decay for return spectral theory); see `perfect`.
-/

set_option autoImplicit false

noncomputable section
section
namespace Stabilization.Return
open Stabilization.Branching
namespace Seam
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.Micro Stabilization.Branching.Micro Stabilization.IBP MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

local notation "H" => Phase (I → ℝ)
local notation "D" => V 3 → I → ℝ

/-! ## Nondegeneracy

A displacement or velocity fitting `c` is determined by its
restriction to `c.out`, and vanishes off `d.out` for a back-to-back
pair. To detect it we use smooth torus tests supported in `c.out`;
these are safely zero on `d.inner` and may be cut for `d` without
changing the pairing.
-/

lemma bump {O : Set (V 3)} (h : TorOpen O) {x} (hx : x ∈ O) :
    ∃ f : V 3 → ℝ, ContDiff ℝ ∞ f ∧ TPer f ∧ 0 ≤ f ∧ 0 < f x ∧ Function.support f ⊆ O := by
  obtain ⟨f, hs, hc, hd, hn, hp⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (h.isOpen.mem_nhds hx)
  have hn' y : 0 ≤ f y := (hn (mem_range_self _)).1
  refine ⟨periodSum f, contDiff_periodSum hc hd, tper_periodSum _, fun _ =>
    tsum_nonneg fun _ => hn' _, ?_, ?_⟩
  · exact (hasSum_period hc x).summable.tsum_pos (fun _ => hn' _) 0 (by simp [hp])
  · intro y hy; by_contra ho; apply hy
    have e k : f (y + grid k) = 0 := by
      by_contra h'
      exact ho ((h.shift y k).mp (hs (subset_tsupport _ h')))
    simp [periodSum, e]

def overlap (f g : D) : ℝ :=
  integralL (volume.restrict cube) fun y => f y ⬝ᵥ g y

lemma overlap_comm (f g : D) : overlap f g = overlap g f := by
  unfold overlap; congr 1; ext; apply dotProduct_comm

lemma detect {O : Set (V 3)} (h : TorOpen O) {f : D}
    (hc : Continuous f) (hp : TPer f)
    (hz : ∀ g : D, ContDiff ℝ ∞ g → TPer g → Function.support g ⊆ O →
      overlap f g = 0) : EqOn f 0 O := by
  intro x hx
  change f x = 0; by_contra hne
  have hcont : Continuous (fun y => f y ⬝ᵥ f x) := hc.dotProduct continuous_const
  have hp0 : 0 < f x ⬝ᵥ f x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm <| by
    simpa only [Ne, dotProduct_self_eq_zero] using hne)
  have hopen : TorOpen (O ∩ {y | 0 < f y ⬝ᵥ f x}) :=
    ⟨h.isOpen.inter (isOpen_lt continuous_const hcont), fun y k => by
      simp only [mem_inter_iff, mem_ofPred_eq, hp y k, h.shift]⟩
  obtain ⟨p, dp, pp, hn, hpx, hs⟩ := bump hopen ⟨hx, hp0⟩
  let g y := p y • f x
  have gp : TPer g := fun y k => by simp only [g, pp y k]
  have dg : ContDiff ℝ ∞ g := dp.smul contDiff_const
  have z := hz g dg gp (fun y hy => (hs (show p y ≠ 0 from fun he =>
    hy (by simp [g, he]))).1)
  let w y := f y ⬝ᵥ g y
  have cw : Continuous w := hc.dotProduct dg.continuous
  have wp : TPer w := fun y k => by simp only [w, hp y k, gp y k]
  have wn : 0 ≤ w := by
    intro y
    simp only [Pi.zero_apply, w, g, dotProduct_smul, smul_eq_mul]
    by_cases e : p y = 0
    · simp [e]
    exact mul_nonneg (hn y) (hs e).2.le
  have i : IntegrableOn w cube := cw.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  change integralL (volume.restrict cube) w = 0 at z
  rw [integralL_eq _ i, cube, wp.integral_closedBall,
    integral_eq_zero_iff_of_nonneg wn (integrable_tvol cw)] at z
  have h0 := congrFun (wp.eq_of_ae (fun _ _ => rfl) cw continuous_zero z) x
  simp only [Pi.zero_apply, w, g, dotProduct_smul, smul_eq_mul] at h0
  exact (mul_pos hpx hp0).ne' h0

variable {c d : Shop} {v w : Phase (I → ℝ)}

lemma probes [StateAPI] (p : c.BackToBack d) (hd : d.Good)
    {g : D} (dg : ContDiff ℝ ∞ g) (gp : TPer g) (gs : Function.support g ⊆ c.out) :
    EqOn (d.cut g) g d.out ∧
    (d.state 32 0).mem (d.cut g, 0) ∧ (d.state 32 0).mem (0, d.cut g) := by
  have safe : d.Safe 0 g := by
    intro y hy
    have ho : y ∈ c.outᶜ := by rw [← (p 0).2]; exact subset_closure hy
    by_contra h; exact ho (gs h)
  obtain ⟨a,ha⟩ := tor_mem_smooth gp dg 32
  have nn := (torGauge_valid _).nonneg ha
  have gv : (Phase.gauge 32).mem (g,0) :=
    ⟨a, ha, (torGauge_valid _).mono (torGauge_valid _).zero nn⟩
  have gw : (Phase.gauge 32).mem (0,g) :=
    ⟨a, (torGauge_valid _).mono (torGauge_valid _).zero nn,
      TorBall.wmono ha (Phase.sob_mono (by norm_num))⟩
  have le : (20:ℝ) ≤ 32 := by norm_num
  have hv := StateAPI.cut_mem hd le gv safe Shop.safe_zero
  have hw := StateAPI.cut_mem hd le gw Shop.safe_zero safe
  have he := ((StateAPI.cut_congr hd
    (Shop.state_mem.mp (Shop.state_mem_of_le hv le)).2
    (Phase.gauge_mem_of_le gv le)).mp (Shop.cutPair_of_state hv)).1
  exact ⟨he, by simpa [Shop.cutPair] using hv, by simpa [Shop.cutPair] using hw⟩

lemma detect_shop [StateAPI] (p : c.BackToBack d) (hc : c.Good) (hd : d.Good)
    {f : D} (fit : c.Fits 0 f) {a} (hf : TorBall (sob (20-1)) f a)
    (hz : ∀ g : D, (d.state 32 0).mem (g,0) → (d.state 32 0).mem (0,g) →
      overlap f g = 0) : f = 0 := by
  have gv : (Phase.gauge 20).mem (0,f) :=
    ⟨a, (torGauge_valid _).mono (torGauge_valid _).zero hf.nonneg, hf⟩
  have h0 : c.cutPair (0,f) = c.cutPair 0 := by
    refine (StateAPI.cut_congr hc gv ⟨_, Phase.gauge_valid.zero⟩).mpr
      ⟨fun _ _ => rfl, detect hc.out.torOpen hf.continuous hf.per ?_⟩
    intro g dg gp gs
    change overlap f g = 0
    obtain ⟨he,h₁,h₂⟩ := probes p hd dg gp gs
    rw [← hz _ h₁ h₂]
    unfold overlap; congr 1; ext y
    by_cases hy : y ∈ d.out
    · rw [he hy]
    · have e : EqOn f 0 (closure (c.inner 0)) :=
        EqOn.closure fit.2 hf.continuous continuous_zero
      rw [(p 0).1] at e; rw [e hy]; simp
  rw [map_zero] at h0
  exact fit.1.symm.trans (congrArg Prod.snd h0)

lemma separates [StateAPI] (p : c.BackToBack d) (hc : c.Good) (hd : d.Good)
    (f : H → H → ℝ)
    (right : ∀ (v : H) (g : D), Differentiable ℝ v.1 →
      f v (0,g) = overlap v.1 g)
    (left : ∀ (g : D) (w : H), Differentiable ℝ w.1 →
      f (0,g) w = overlap g w.1)
    (hv : (c.state 20 0).mem v) (hz : ∀ w, (d.state 32 0).mem w → f v w = 0) :
    v = 0 := by
  obtain ⟨_, ⟨fit₁,fit₂⟩, hv₁, hv₂⟩ := hv
  have dv : Differentiable ℝ v.1 :=
    (TorBall.contDiff (k := 1) hv₁ (by norm_num)).differentiable (by decide)
  have h : v.1 = 0 := by
    refine detect_shop p hc hd fit₁ (TorBall.wmono hv₁ (Phase.sob_mono (by norm_num)))
      (fun g _ hg => ?_)
    rw [← right _ _ dv, hz _ hg]
  refine Prod.ext h (detect_shop p hc hd fit₂ hv₂ (fun g hg _ => ?_))
  obtain ⟨_, _, hg₁, _⟩ := id hg
  have dg : Differentiable ℝ g :=
    (TorBall.contDiff (k := 1) hg₁ (by norm_num)).differentiable (by decide)
  have he := left v.2 (g,0) dg
  rw [show ((0,v.2) : H) = v by rw [← h], hz _ hg] at he
  exact he.symm

variable {x y : Return I} {r s : ℝ}

section
variable [DecidableEq I]

lemma right (hx : x.Base r) (v : H) (g : D) (dv : Differentiable ℝ v.1) :
    x.seam v (0,g) = overlap v.1 g := by
  change LC.flux x.m.lc 0 v (0,-g) = _
  rw [flux_eq, overlap]; congr 1; ext z
  rw [spatial_eq (dv z), spatial_eq (p := (0,-g)) (differentiableAt_const _),
    current_eq, Fin.sum_univ_succ]
  simp [pd_zero, (hx.est.layout.good 0 z).2]

lemma left (hx : x.Base r) (g : D) (w : H) (dw : Differentiable ℝ w.1) :
    x.seam (0,g) w = overlap g w.1 := by
  change LC.flux x.m.lc 0 (0,g) (w.1,-w.2) = _
  rw [flux_eq, overlap]; congr 1; ext z
  rw [spatial_eq (p := (0,g)) (differentiableAt_const _),
    spatial_eq (p := (w.1,-w.2)) (dw z), current_eq, Fin.sum_univ_succ]
  simp [pd_zero, (hx.est.layout.good 0 z).2]

end

/-! ## Bounds -/

local notation "J" => Jet1 (I → ℝ)

def C := jetEmbedC 3 1 (20 - 1)

lemma spatial_bound {a} (hv : Phase.gauge 20 v a) :
    Continuous (fun z => LC.spatial z v) ∧ ∀ z, ‖LC.spatial z v‖ ≤ C * a := by
  have hf := TorBall.wmono hv.1
    (Phase.sob_mono (show (20:ℝ) - 1 ≤ 20 by norm_num))
  have dh := TorBall.contDiff (k := 1) hf (by norm_num)
  simp only [spatial_eq (dh.differentiable (by decide) _)]
  constructor
  · refine dh.continuous.prodMk (continuous_pi fun i => ?_)
    cases i using Fin.cases with
    | zero => exact TorBall.continuous hv.2
    | succ j => exact (dh.pd (m := 0) j (by decide)).continuous
  · intro z
    have h : jnorm 1 v.1 z ≤ C * a := TorBall.jnorm_le hf (by norm_num) _
    rw [Prod.norm_def]
    refine max_le ((norm_le_jnorm 1 v.1 z).trans h)
      ((pi_norm_le_iff_of_nonneg ((jnorm_nonneg ..).trans h)).mpr fun i => ?_)
    cases i using Fin.cases with
    | zero =>
      exact (norm_le_jnorm 1 v.2 z).trans (TorBall.jnorm_le hv.2 (by norm_num) _)
    | succ j =>
      exact (norm_pds_le_jnorm (l := [j]) dh.contDiffAt (by simp)).trans h

lemma phase_flip {a} (hv : Phase.gauge 20 v a) : Phase.gauge 20 (flip v) a :=
  ⟨hv.1, (torGauge_valid _).neg hv.2⟩

local notation "Slot" => LC I ℝ × (Fin 4 → Matrix I I ℝ)

def density (p : Slot × J × J) : ℝ :=
  (∑ j, p.1.1.a 0 j *
    (p.2.1.1 ⬝ᵥ p.2.2.2 j - p.2.1.2 j ⬝ᵥ p.2.2.1)) -
    p.1.2 0 *ᵥ p.2.1.1 ⬝ᵥ p.2.2.1

lemma continuous_density : Continuous (density (I := I)) := by
  unfold density LC.a
  apply Continuous.sub
  · apply continuous_finsetSum; intro j _
    apply Continuous.mul (continuous_fst.fst.fst.matrix_elem ..)
    apply Continuous.sub <;> apply Continuous.dotProduct <;> fun_prop
  · apply Continuous.dotProduct
    · apply Continuous.matrix_mulVec <;> fun_prop
    · exact continuous_snd.snd.fst

variable [DecidableEq I]

def extract (l : Ground (LC I ℝ)) : Ground Slot :=
  fun t x => (l t x, LC.remainder l t x)

lemma skill : Skill 1 0 (extract (I := I)) :=
  .pair (.mono (by decide)) LC.skill_remainder

omit [DecidableEq I] in
lemma class_lc (hx : x.Base r) : x.m.lc.Class 1 univ :=
  let ⟨_,hi⟩ := Cake_mem_iso hx.est.lc
  Iso_class (Iso_of_le hi (by decide)) isOpen_univ

lemma slot_cont (hx : x.Base r) :
    Continuous (extract x.m.lc 0) :=
  ((skill.smooth (class_lc hx)).space (mem_univ 0)).continuous

def cost (x : Return I) (v w : H) (z : V 3) : ℝ :=
  density (extract x.m.lc 0 z, LC.spatial z v, LC.spatial z (flip w))

lemma seam_eq : x.seam v w = integralL (volume.restrict cube) (cost x v w) := rfl

lemma cost_cont (hx : x.Base r)
    (hv : (Phase.gauge 20).mem v) (hw : (Phase.gauge 20).mem w) :
    Continuous (cost x v w) :=
  let ⟨_,hv⟩ := hv
  let ⟨_,hw⟩ := hw
  continuous_density.comp ((slot_cont hx).prodMk
    ((spatial_bound hv).1.prodMk (spatial_bound (phase_flip hw)).1))

lemma compact_cube : IsCompact cube := isCompact_closedBall ..

lemma integral_le {f : V 3 → ℝ} {a} (cf : Continuous f)
    (h : ∀ z ∈ cube, ‖f z‖ ≤ a) :
    ‖integralL (volume.restrict cube) f‖ ≤ a * volume.real cube := by
  rw [integralL_eq _ (cf.continuousOn.integrableOn_compact compact_cube)]
  exact norm_setIntegral_le_of_norm_le_const compact_cube.measure_lt_top h

lemma bound (hx : x.Base r) :
    ((x.X 20).op ((y.X 20).op Gauge.ofNorm)).mem (fun v w => x.seam v w) := by
  obtain ⟨a,ha⟩ := ((compact_cube.image (slot_cont hx)).prod
    ((isCompact_closedBall (0:J) C).prod (isCompact_closedBall (0:J) C))).exists_bound_of_continuousOn
    continuous_density.continuousOn
  refine ⟨a * volume.real cube,
    Gauge.op_of_unit Shop.state_valid (Shop.state_valid.op Gauge.ofNorm_valid) ?_ ?_⟩
  · intro _ _ _; ext; simp
  intro v hv
  refine Gauge.op_of_unit Shop.state_valid Gauge.ofNorm_valid (fun _ _ _ => map_smul ..) ?_
  intro w hw
  rw [seam_eq]
  refine integral_le (cost_cont hx ⟨_,hv.2⟩ ⟨_,hw.2⟩) (fun z hz =>
    ha _ ⟨mem_image_of_mem _ hz, mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩)
  · simpa only [mul_one] using (spatial_bound hv.2).2 z
  · simpa only [mul_one] using (spatial_bound (phase_flip hw.2)).2 z

/-! ## Reciprocity on a return -/

section

omit [DecidableEq I]

lemma cake {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Ground E} (h : (Cake r).mem u) : Profile 2 u := by
  obtain ⟨_,hi⟩ := Cake_mem_iso h
  have c : u.Class 2 univ := Iso_class (Iso_of_le hi (by decide)) isOpen_univ
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ?_), fun t => Cake_mem_per h t trivial⟩
  rw [← tx_sp z]; exact c _ trivial _

lemma shiny (hx : x.Base r) : x.m.Shiny x.P 2 where
  one := hx.est.one
  layout := hx.est.layout
  period := hx.est.period
  lc := cake hx.est.lc
  sensor i hi := cake (hx.est.sensor i hi)
  sender i hi := cake (hx.est.sender i hi)

lemma pos (hx : x.Base r) : 0 < x.P := zero_lt_one.trans_le hx.est.one

lemma per {u f : Ground (I → ℝ)} {T} (hu : x.m.Sol x.c 20 T f u) :
    u.Per T := fun t ht =>
  let ⟨_,hw⟩ := hu.wave
  TorBall.per (hw.pair t ht).1

lemma pair_reflect (u : Ground (I → ℝ)) (t) :
    (x.reflect u).pair t = flip (u.pair (-t + x.P)) := by
  rw [reflect, pair_rev, dt_advance]; rfl

lemma brick_zero (a b) (u : Ground (I → ℝ)) :
    brickPair a b 0 u = 0 := by simp [brickPair, Ground.uncurry]

lemma brick_zero' (a b) (u : Ground (I → ℝ)) :
    brickPair a b u (x.reflect 0) = 0 := (brickPair_comm ..).trans (brick_zero a b u)

variable [LabelAPI]

lemma ready (hx : x.Base r) {T} : x.m.Ready x.c r T :=
  let ⟨_,h⟩ := hx.est.regular hx.fit
  h.ready.mono (subset_univ _)

variable [RunAPI]

lemma raw (hx : x.Base r) {u f : Ground (I → ℝ)} {T} (hu : x.m.Sol x.c 20 T f u)
    (win : x.m.Window T) {t} (ht : t ∈ T) :
    EqOn (x.m.raw u t) (f t) x.c.out := by
  rw [← (ready hx).op_eq win hu.smooth ht]; exact hu.eqn t ht

lemma solve (hx : x.Base r) {f} (hv : (x.X 20).mem v) (hf : (x.Y 20).mem f) :
    x.m.Sol x.c 20 x.slab f (x.solve (v,f)) ∧
    (x.solve (v,f)).pair 0 = v ∧
    (x.solve (v,f)).pair x.P = x.A v + x.kick f := by
  obtain ⟨h,e⟩ := (ready hx).can20.solve (pos hx) Machine.aligned_zero le_rfl hv hf
  refine ⟨h,e,?_⟩
  change x.m.Sol _ _ _ _ (x.solve (v,f)) at h
  rw [← (h.smooth.of_le (by decide : 1 ≤ 2)).trace_eq (right_mem_Icc.mpr (pos hx).le),
    show (v,f) = (v,0) + (0,f) by ext <;> simp, map_add, map_add]
  rfl

lemma homogeneous (hx : x.Base r) (hv : (x.X 20).mem v) :
    x.m.Sol x.c 20 x.slab 0 (x.solve (v,0)) ∧
    (x.solve (v,0)).pair 0 = v ∧
    (x.solve (v,0)).pair x.P = x.A v := by
  simpa only [map_zero, add_zero] using solve hx hv ⟨_,Shop.force_valid.zero⟩

lemma inhomogeneous (hx : x.Base r) {f} (hf : (x.Y 20).mem f) :
    x.m.Sol x.c 20 x.slab f (x.solve (0,f)) ∧
    (x.solve (0,f)).pair 0 = 0 ∧
    (x.solve (0,f)).pair x.P = x.kick f := by
  simpa only [map_zero, zero_add] using solve hx ⟨_,Shop.state_valid.zero⟩ hf

end

section

variable [RunAPI] [LabelAPI]

attribute [local instance] reciprocityAPI fluxAPI

lemma sol (p : x.Partners y) (hx : x.Base r) (hy : y.Base s)
    {u v f g : Ground (I → ℝ)} (hu : x.m.Sol x.c 20 x.slab f u)
    (hv : y.m.Sol y.c 20 y.slab g v) :
    brickPair 0 x.P f (x.reflect v) = brickPair 0 x.P u (x.reflect g) +
      (x.seam (u.pair x.P) (v.pair 0) - x.seam (u.pair 0) (v.pair y.P)) := by
  have wx : x.m.Window x.slab := fun _ ht =>
    ⟨_,ht.1,Machine.aligned_zero,Icc_subset_Icc le_rfl ht.2⟩
  let T := Icc (-x.P) 0
  have hp : y.m.Periodic x.P := p.period ▸ hy.est.period
  have pc : y.c.Periodic x.P := p.period ▸ hy.periodic
  have wy : y.m.Window T := fun _ ht =>
    ⟨_,ht.1,Delay.Aligned.neg hp.aligned,Icc_subset_Icc le_rfl ht.2⟩
  have hm : MapsTo (· + x.P) T y.slab := by
    rintro _ ⟨h₁,h₂⟩
    exact ⟨by linarith, by rw [p.period]; linarith⟩
  have ha := hv.advance (ready hy) hp.aligned hm wy
  rw [hp.advance, pc.advance] at ha
  have neg : MapsTo Neg.neg x.slab T :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩
  have hr : (x.reflect v).Class 2 x.slab := ha.smooth.rev fun _ ht => neg ht
  have ve t (ht : t ∈ x.slab) :
      EqOn (x.m.formal (x.reflect v) t) (x.reflect g t) y.c.out := by
    rw [← ReciprocityAPI.dual (shiny hx) (pos hx) Machine.aligned_zero
      hx.est.period.aligned hr ht, ← p.machine, reflect, rev_rev]
    exact raw hy ha wy (neg ht)
  have e := reciprocity p.shop (shiny hx) (pos hx) Machine.aligned_zero
    hx.est.period.aligned hu.smooth (per hu) hr (fun _ ht => per ha _ (neg ht))
    (fun t ht => ⟨t, (hu.fits t ht).1.2⟩)
    (fun t ht => ⟨-t, (ha.fits _ (neg ht)).1.2⟩)
    (fun _ ht => raw hx hu wx ht) ve
  have he := FluxAPI.flux_periodic hx.est.period.lc 0
  rw [zero_add] at he
  rw [he, pair_reflect, pair_reflect, neg_add_cancel, neg_zero, zero_add] at e
  rw [p.period]; exact e

lemma exchange [StateAPI] (p : x.Partners y) (hx : x.Base r) (hy : y.Base s) :
    x.Exchange y where
  sol := sol p hx hy
  A hv hw := by
    obtain ⟨h,a,b⟩ := homogeneous hx hv
    obtain ⟨k,c,d⟩ := homogeneous hy hw
    have e := sol p hx hy h k
    rw [brick_zero, brick_zero', a,b,c,d, zero_add] at e
    exact sub_eq_zero.mp e.symm
  kick_left hf hw := by
    obtain ⟨h,a,b⟩ := inhomogeneous hx hf
    obtain ⟨k,c,d⟩ := homogeneous hy hw
    have e := sol p hx hy h k
    rw [brick_zero', a,b,c,d, map_zero, LinearMap.zero_apply, sub_zero, zero_add] at e
    exact e.symm
  kick_right hv hg := by
    obtain ⟨h,a,b⟩ := homogeneous hx hv
    obtain ⟨k,c,d⟩ := inhomogeneous hy hg
    have e := sol p hx hy h k
    rw [brick_zero, a,b,c,d, map_zero, zero_sub, ← sub_eq_add_neg] at e
    exact (sub_eq_zero.mp e.symm).symm
  bound := bound hx
  separates_left := separates p.shop hx.fit.shop hy.fit.shop
    (fun v w => x.seam v w) (right hx) (left hx)
  separates_right := separates p.shop.symm hy.fit.shop hx.fit.shop
    (fun w v => x.seam v w)
    (fun w g dw => (left hx g w dw).trans (overlap_comm ..))
    (fun g v dv => (right hx v g dv).trans (overlap_comm ..))

end

end Seam
end Stabilization.Return
end

/-! ## Pairing transfer for dichotomies

If just the left problem has a dichotomy, a left and a right half-orbit,
one stable and one ancient, are orthogonal. Indeed the pairing is
constant on the common ray by exchange. Using the left orbit itself
(truncated) as forcing, solve by the Green operator on the left. Pairing
this bounded solution with the right half-orbit gives a bounded scalar
primitive of the constant, so the constant vanishes.

This avoids varying the cut or passing to a weaker phase space.
-/

namespace SmoothBranching.Green.Counterpart
open Stabilization.Branching

open Set

lemma drift {R : Set ℤ} (hr : R = Ici 0 ∨ R = Iic 0)
    {f g : ℤ → ℝ} {b : ℝ} (bd : ∀ n ∈ R, |g n| ≤ b)
    (step : ∀ n ∈ R, n+1 ∈ R → f (n+1) = f n ∧ g (n+1) - g n = f (n+1)) :
    f 0 = 0 := by
  have h (n : ℕ) : (n:ℝ) * |f 0| ≤ 2*b := by
    rcases hr with rfl|rfl
    · have e (k : ℕ) : f k = f 0 ∧ g k - g 0 = k * f 0 := by
        induction k with
        | zero => simp
        | succ k ih =>
          obtain ⟨e,t⟩ := step k (by simp) (by simp; omega)
          rw [Nat.cast_succ, Nat.cast_succ, add_mul]
          exact ⟨e.trans ih.1, by linarith⟩
      rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul, ← (e n).2]
      exact (abs_sub _ _).trans (by linarith [bd n (by simp), bd 0 (by simp)])
    · have e (k : ℕ) : f (-k) = f 0 ∧ g 0 - g (-k) = k * f 0 := by
        induction k with
        | zero => simp
        | succ k ih =>
          obtain ⟨e,t⟩ := step (-(k+1)) (by simp) (by simp)
          rw [show -(k+1:ℤ)+1 = -k by omega] at e t
          rw [Nat.cast_succ, Nat.cast_succ, add_mul]
          exact ⟨e.symm.trans ih.1, by linarith⟩
      rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul, ← (e n).2]
      exact (abs_sub _ _).trans (by linarith [bd (-n) (by simp), bd 0 (by simp)])
  by_contra hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (2*b / |f 0|)
  exact (h n).not_gt ((div_lt_iff₀ (abs_pos.mpr hn)).mp hn')

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge E} {q : Gauge F} {A : Module.End ℝ E} {B : Module.End ℝ F}
    {L : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {v : E} {w : F} {r M : ℝ}

structure Pair (p : Gauge E) (q : Gauge F) (A : Module.End ℝ E) (B : Module.End ℝ F)
    (L : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) : Prop where
  left : p.Valid
  right : q.Valid
  bd : ∃ c : ℝ, ∀ ⦃v w a b⦄, p v a → q w b → |L v w| ≤ c * a * b
  exch {v : E} {w : F} (hv : p.mem v) (hw : q.mem w) : L (A v) w = L v (B w)
  sepL {v : E} (hv : p.mem v) (h : ∀ w, q.mem w → L v w = 0) : v = 0
  sepR {w : F} (hw : q.mem w) (h : ∀ v, p.mem v → L v w = 0) : w = 0

lemma Pair.symm (h : Pair p q A B L) : Pair q p B A L.flip :=
  { left := h.right
    right := h.left
    exch := fun hv hw => (h.exch hw hv).symm
    sepL := h.sepR
    sepR := h.sepL
    bd := by
      obtain ⟨c,hc⟩ := h.bd
      exact ⟨c,fun _ _ _ _ hw hv => (hc hv hw).trans_eq (mul_right_comm ..)⟩ }

def Follows (p : Gauge E) (A : Module.End ℝ E) (r : ℝ) (R : Set ℤ) (v : E) : Prop :=
  ∃ x, (window p r R).mem x ∧
    (∀ n ∈ R, n+1 ∈ R → x (n+1) = A (x n)) ∧ x 0 = v

lemma follows_past (hp : p.Valid) (hv : v ∈ Past p A r) : Follows p A r (Iic 0) v :=
  let ⟨x,hx,h,e⟩ := (mem_past hp).mp hv
  ⟨x,hx,fun n _ _ => homogeneous_iff.mp h n,e⟩

lemma follows_stable (hp : p.Valid) (hv : v ∈ Stable p A r) : Follows p A r (Ici 0) v := by
  obtain ⟨a,h⟩ := (mem_stable hp).mp hv
  refine ⟨fun n => (A ^ n.toNat) v, ⟨a, ?_, ?_⟩, ?_, by simp⟩
  · simpa using hp.nonneg (h 0)
  · intro n (hn : 0 ≤ n)
    simpa only [Int.toNat_of_nonneg hn] using h n.toNat
  · intro n (hn : 0 ≤ n) _
    beta_reduce
    rw [show (n+1).toNat = n.toNat + 1 by omega, pow_succ']
    rfl

lemma Pair.ortho (pair : Pair p q A B L) (sp : Split p p A r M)
    {R S} (hr : R = Ici 0 ∨ R = Iic 0) (hs : MapsTo Neg.neg R S)
    (hv : Follows p A r R v) (hw : Follows q B r S w) :
    L v w = 0 := by
  classical
  obtain ⟨x,⟨a,a0,hx⟩,ex,rfl⟩ := hv
  obtain ⟨y,⟨b,_,hy⟩,ey,rfl⟩ := hw
  let f := R.indicator x
  have hf : full p r f a := by
    refine ⟨a0, fun n _ => ?_⟩
    by_cases hn : n ∈ R
    · simpa [f, hn] using hx n hn
    · simp only [f, indicator_of_notMem hn]
      exact pair.left.mono pair.left.zero (mul_nonneg a0 (w_nn ..))
  let g := green p A r f
  have hg : full p r g (M * a) := sp.green_bound.2 hf
  have eg : defect A g = f := sp.green_solves ⟨_,hf⟩
  obtain ⟨c,hc⟩ := pair.bd
  suffices L (x 0) (y (-0)) = 0 by simpa
  refine drift hr (f := fun n => L (x n) (y (-n))) (g := fun n => L (g n) (y (-n)))
    (b := c * (M * a) * b) ?_ ?_
  · intro n hn
    refine (hc (full_at hg n) (hy _ (hs hn))).trans_eq ?_
    rw [← mul_assoc c, mul_mul_mul_comm _ (weight r n),
      ← w_add, add_neg_cancel, w_zero, mul_one]
  intro n hn hnn
  have e : y (-n) = B (y (-(n+1))) := by
    have ar : -(n+1)+1 = -n := by omega
    simpa only [ar] using ey _ (hs hnn) (ar.symm ▸ hs hn)
  have m : q.mem (y (-(n+1))) := ⟨_,hy _ (hs hnn)⟩
  constructor
  · rw [ex _ hn hnn, e, pair.exch ⟨_,hx _ hn⟩ m]
  · have e₁ := congrFun eg (n+1)
    rw [defect_succ, show f (n+1) = _ from indicator_of_mem hnn x] at e₁
    rw [← e₁, map_sub, LinearMap.sub_apply, pair.exch ⟨_,full_at hg n⟩ m, e]

namespace Pair

variable (pair : Pair p q A B L) (sp : Split p p A r M)
include pair sp

lemma stable_past (hv : v ∈ Stable p A r) (hw : w ∈ Past q B r) :
    L v w = 0 :=
  pair.ortho sp (.inl rfl) (fun n hn => show -n ≤ 0 from neg_nonpos.mpr hn)
    (follows_stable pair.left hv) (follows_past pair.right hw)

lemma past_stable (hv : v ∈ Past p A r) (hw : w ∈ Stable q B r) :
    L v w = 0 :=
  pair.ortho sp (.inr rfl) (fun _ hn => neg_nonneg.mpr hn)
    (follows_past pair.left hv) (follows_stable pair.right hw)

lemma proj_left (hv : p.mem v) (hw : w ∈ Past q B r) :
    L (proj p A r v) w = L v w := by
  have e := pair.stable_past sp (sp.stable hv) hw
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at e
  exact e.symm

lemma perfect (hw : w ∈ Past q B r) (h : ∀ v ∈ Past p A r, L v w = 0) :
    w = 0 :=
  pair.sepR (past_mem pair.right hw) fun v hv =>
    (pair.proj_left sp hv hw).symm.trans (h _ (sp.projects.mem v))

lemma gap : Gap q B r :=
  Submodule.disjoint_def.mpr fun _ hw hw' =>
    pair.perfect sp hw (fun _ hv => pair.past_stable sp hv hw')

lemma rank_le : Module.finrank ℝ (Past q B r) ≤ Module.finrank ℝ (Past p A r) := by
  let := sp.fd
  let j : Past q B r →ₗ[ℝ] Module.Dual ℝ (Past p A r) :=
    (L.comp (Past p A r).subtype).flip.comp (Past q B r).subtype
  have inj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).mpr fun w h => ?_
    refine Subtype.ext (pair.perfect sp w.property (fun v hv => ?_))
    exact DFunLike.congr_fun h ⟨v,hv⟩
  simpa using LinearMap.finrank_le_finrank_of_injective inj

lemma scalar {M'} (sp' : Split q q B r M') (c : ℝ)
    (h : ∀ v ∈ Past p A r, A v = c • v) (hw : w ∈ Past q B r) :
    B w = c • w := by
  refine sub_eq_zero.mp (pair.perfect sp
    ((Past q B r).sub_mem (sp'.bij.mapsTo hw) ((Past q B r).smul_mem _ hw)) ?_)
  intro v hv
  rw [map_sub, ← pair.exch (sp.higher hv) (sp'.higher hw), h v hv]
  simp

end Pair
end SmoothBranching.Green.Counterpart

section
namespace Stabilization.Return.Seam
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Green.Counterpart
open scoped SmoothBranching.FastInstances

variable {I : Type} [Fintype I] [DecidableEq I]
    {x y : Return I} {r s : ℝ}

lemma pair (ex : x.Exchange y) : Pair (x.X 32) (y.X 32) x.A y.A x.seam where
  left := Shop.state_valid
  right := Shop.state_valid
  bd := by
    obtain ⟨c,hc⟩ := ex.bound
    exact ⟨c,fun _ _ _ _ hv hw =>
      (hc.2 (Shop.state_of_le hv (by norm_num))).2 (Shop.state_of_le hw (by norm_num))⟩
  exch hv hw := ex.A
    (Shop.state_mem_of_le hv (by norm_num))
    (Shop.state_mem_of_le hw (by norm_num))
  sepL hv := ex.separates_left (Shop.state_mem_of_le hv (by norm_num))
  sepR hw := ex.separates_right (Shop.state_mem_of_le hw (by norm_num))

lemma gap_iff [API] (ex : x.Exchange y) (er : x.rate = y.rate)
    (hx : x.Frozen r) (hy : y.Frozen s) :
    x.gap ↔ y.gap := by
  constructor
  · intro hg
    obtain ⟨_,hs⟩ := (hx.spectral.atGap hg).split
    unfold Return.gap; rw [← er]
    exact (pair ex).gap hs
  · intro hg
    obtain ⟨_,hs⟩ := (hy.spectral.atGap hg).split
    unfold Return.gap; rw [er]
    exact (pair ex).symm.gap hs

lemma perfect (ex : x.Exchange y) (er : x.rate = y.rate)
    (hx : x.AtGap r) (hy : y.AtGap s) :
    x.Perfect y := by
  obtain ⟨_,sx⟩ := hx.split
  obtain ⟨_,sy⟩ := hy.split
  rw [← er] at sy
  have p := pair ex
  have hr : ∀ w ∈ y.past, (∀ v ∈ x.past, x.seam v w = 0) → w = 0 := by
    unfold past; rw [← er]
    exact fun _ => p.perfect sx
  exact {
    proj := by
      intro v w hv hw
      unfold proj; rw [← er, ← p.proj_left sx hv (sy.projects.mem w)]
      exact (p.symm.proj_left sy hw (sx.projects.mem v)).symm
    right := hr _
    left := by
      unfold past; rw [← er]
      exact p.symm.perfect sy
    rank := by
      unfold past; rw [← er]
      exact le_antisymm (p.symm.rank_le sy) (p.rank_le sx)
    scalar := by
      unfold past; rw [← er]
      exact fun c =>
        ⟨fun h _ => p.scalar sx sy c h, fun h _ => p.symm.scalar sy sx c h⟩
  }

lemma rate (p : x.Partners y) : x.rate = y.rate := by
  unfold Return.rate; rw [p.period, p.rate]

public theorem api [RunAPI] [LabelAPI] [StateAPI] [API] : SeamAPI where
  exchange := exchange
  gap_iff p hx hy := gap_iff (exchange p hx.toBase hy.toBase) (rate p) hx hy
  perfect p hx hy hg :=
    let ex := exchange p hx.toBase hy.toBase
    perfect ex (rate p) (hx.spectral.atGap hg)
      (hy.spectral.atGap ((gap_iff ex (rate p) hx hy).mp hg))

end Stabilization.Return.Seam
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Return.Seam.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse
