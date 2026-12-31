module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.TubePlus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Construction of eikonal tubes

We prove the two optical APIs (`TubeAPI`, `TubePlusAPI`) used in the
smooth futures construction; see also the interfaces `Tube`, `Zone`,
`TubePlus`. The role is that of selecting ray tubes for the local rank
arguments (compare An2–3).

Idea and guide to the proof:

* Rather than directly moving a degenerate ray of the boundary, we work
  with plane data for the eikonal equation in a thin slab on the spatial
  torus (more precisely the gradient, not the phase itself, is periodic).
  This gives a particularly simple ray tube: follow a small closed
  neighborhood in label space, leaving room to localize the amplitudes
  and to make the phase periodic. We first show a plane phase gives all
  the required transport properties.
* Next, how to keep the tube on the desired side at the seam? Prepare the
  plane data *at the time of the target event*. The choice of spatial
  momentum at that event is then direct, to select polarizations. We
  want at once that the target can be arbitrarily close to the boundary
  and that there's a whole open set of usable momenta there. The plane
  data give a strict separation at target time; a simple comparison with
  the null sheet carries it back to seam time.
* Finally we supply the plane phase, using the ray calculus. This must
  work uniformly as we vary the metric.

## Ray coordinates and transport

Here a ray coordinate system on a spatially periodic slab is given by a
smooth map `Y` with `Y(t,x)` the spatial point at time `t` on the ray
labelled `x`. Assume that the spatial differential is close to identity,
so that we get a smooth system of inverse coordinates.

For supports saturated under these rays, this reduces transport to an
ODE with smooth parameters.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false

section
namespace Ray
open scoped VacuumCollapse.Extensions.Matrix

open PDE Set Filter
open scoped Topology ContDiff

variable {I : Set ℝ} {s : ℝ} {Y : ℝ × V 3 → V 3}

def point (Y : ℝ × V 3 → V 3) (t : ℝ) (x : V 3) : V 4 :=
  tx t (Y (t, x))

def foot (Y : ℝ × V 3 → V 3) (z : V 4) : V 3 :=
  Classical.epsilon fun x => Y (z 0, x) = sp z

structure Chart (I : Set ℝ) (s : ℝ) (Y : ℝ × V 3 → V 3) : Prop where
  op : IsOpen I
  conn : IsPreconnected I
  mem : s ∈ I
  start (x : V 3) : Y (s, x) = x
  cd : ∀ {t}, t ∈ I → ∀ x, ContDiffAt ℝ ∞ Y (t, x)
  shift : ∀ {t}, t ∈ I → ∀ x n, Y (t, x + latt n) = Y (t, x) + latt n
  close : ∀ {t}, t ∈ I → ∀ x, ‖1 - fderiv ℝ (fun y => Y (t, y)) x‖ ≤ 1 / 2

@[simp] lemma time_point (t : ℝ) (x : V 3) : point Y t x 0 = t := rfl

@[simp] lemma sp_point (t : ℝ) (x : V 3) : sp (point Y t x) = Y (t, x) :=
  sp_tx ..

variable {t : ℝ} {z : V 4}

lemma point_mem (h : t ∈ I) (x : V 3) : point Y t x ∈ slab I := h

lemma cd_time : ContDiffAt ℝ ∞ (fun v : V 4 => v 0) z :=
  ((txCLE 3).symm.contDiff.fst).contDiffAt

namespace Chart

lemma slab_nhds (h : Chart I s Y) (hz : z ∈ slab I) : slab I ∈ 𝓝 z :=
  (isOpen_slab h.op).mem_nhds hz

lemma point_cd (h : Chart I s Y) (ht : t ∈ I) (x : V 3) :
    ContDiffAt ℝ ∞ (fun r : ℝ × V 3 => point Y r.1 r.2) (t, x) :=
  (txCLE 3).contDiff.contDiffAt.comp _ (contDiffAt_fst.prodMk (h.cd ht x))

lemma point_shift (h : Chart I s Y) (ht : t ∈ I) (x : V 3) (n : Freq) :
    point Y t (x + latt n) = point Y t x + latt4 n := by
  rw [point, h.shift ht, tx_add_latt, point]

lemma unique (h : Chart I s Y) (hz : z ∈ slab I) :
    ∃! x, Y (z 0, x) = sp z := by
  let F := fun x => x - Y (z 0, x) + sp z
  have DY : Differentiable ℝ (fun y => Y (z 0, y)) := fun x =>
    ((h.cd hz x).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

  have DF (x) : HasFDerivAt F (1 - fderiv ℝ (fun y => Y (z 0, y)) x) x :=
    ((hasFDerivAt_id x).sub (DY x).hasFDerivAt).add_const _
  have hc : ContractingWith ⟨1 / 2, by norm_num⟩ F := by
    refine ⟨show (1 / 2 : ℝ) < 1 by norm_num, ?_⟩
    refine lipschitzWith_of_nnnorm_fderiv_le (fun x => (DF x).differentiableAt) fun x => ?_
    rw [(DF x).fderiv]
    exact h.close hz x
  have he (x) : Function.IsFixedPt F x ↔ Y (z 0, x) = sp z := by
    simp [F, Function.IsFixedPt, sub_add, sub_eq_zero]
  exact ⟨_, (he _).mp hc.fixedPoint_isFixedPt, fun x hx =>
    hc.fixedPoint_unique ((he _).mpr hx)⟩

lemma eq_foot (h : Chart I s Y) (hz : z ∈ slab I) :
    Y (z 0, foot Y z) = sp z :=
  Classical.epsilon_spec (h.unique hz).exists

lemma foot_eq (h : Chart I s Y) (hz : z ∈ slab I) {x : V 3}
    (he : Y (z 0, x) = sp z) :
    foot Y z = x :=
  (h.unique hz).unique (h.eq_foot hz) he

lemma point_foot (h : Chart I s Y) (hz : z ∈ slab I) :
    point Y (z 0) (foot Y z) = z := by
  rw [point, h.eq_foot hz, tx_sp]

lemma foot_point (h : Chart I s Y) (ht : t ∈ I) (x : V 3) :
    foot Y (point Y t x) = x :=
  h.foot_eq (point_mem ht x) (sp_point t x).symm

lemma foot_shift (h : Chart I s Y) (hz : z ∈ slab I) (n : Freq) :
    foot Y (z + latt4 n) = foot Y z + latt n := by
  apply h.foot_eq ((add_latt4_mem_slab n).mpr hz)
  rw [time_add_latt4, sp_add_latt4, h.shift hz, h.eq_foot hz]

lemma foot_start (h : Chart I s Y) (he : z 0 = s) :
    foot Y z = sp z :=
  h.foot_eq (show z 0 ∈ I by rw [he]; exact h.mem) (by rw [he, h.start])

lemma foot_cd (h : Chart I s Y) (hz : z ∈ slab I) :
    ContDiffAt ℝ ∞ (foot Y) z := by
  let x := foot Y z
  let F := fun u : V 4 × V 3 => Y (u.1 0, u.2) - sp u.1
  have hF : ContDiffAt ℝ ∞ F (z, x) :=
    ((h.cd hz x).comp (z, x) ((cd_time.comp _ contDiffAt_fst).prodMk contDiffAt_snd)).sub
      (((txCLE 3).symm.contDiff.contDiffAt.comp _ contDiffAt_fst).snd)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ F (z, x) ∘L .inr ℝ _ _).IsInvertible := by
    have hd : HasFDerivAt (fun y => F (z, y))
        (fderiv ℝ F (z, x) ∘L .inr ℝ _ _) x :=
      (hF.differentiableAt hn).hasFDerivAt.comp x
        ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))

    rw [← hd.fderiv]
    dsimp only [F]
    rw [fderiv_sub_const]
    have hu := isUnit_one_sub_of_norm_lt_one ((h.close hz x).trans_lt (by norm_num))
    rw [sub_sub_cancel] at hu
    obtain ⟨u, hu⟩ := hu
    exact ⟨.ofUnit u, hu⟩
  apply (hF.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
  have he : F (z, x) = 0 := sub_eq_zero.mpr (h.eq_foot hz)
  filter_upwards [hF.eventually_apply_implicitFunction hn hi, h.slab_nhds hz] with v hv hv'
  exact h.foot_eq hv' (sub_eq_zero.mp (hv.trans he))

end Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set (V 4)}

/-- Smooth solution of an inhomogeneous linear system, with parameters. -/
lemma time_ode [FiniteDimensional ℝ E]
    (hop : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I)
    {A : ℝ × V 3 → E →L[ℝ] E} {b : ℝ × V 3 → E} {d : V 3 → E}
    (hA : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ A (t, x))
    (hb : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ b (t, x))
    (hd : ContDiff ℝ ∞ d) :
    ∃ U : ℝ × V 3 → E,
      (∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ U (t, x)) ∧
      (∀ x, U (s, x) = d x) ∧
      (∀ t ∈ I, ∀ x, HasDerivAt (fun r => U (r, x)) (A (t, x) (U (t, x)) + b (t, x)) t) ∧
      (∀ x (v : ℝ → E), v s = d x →
        (∀ t ∈ I, HasDerivAt v (A (t, x) (v t) + b (t, x)) t) →
        ∀ t ∈ I, v t = U (t, x)) := by
  have a (x) : ContinuousOn (fun t => A (t, x)) I :=
    fun t ht => ((hA t ht x).continuousAt.comp (f := fun t => (t, x))
       (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have c (x) : ContinuousOn (fun t => b (t, x)) I :=
    fun t ht => ((hb t ht x).continuousAt.comp (f := fun t => (t, x))
       (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  choose γ he hγ using fun x => exists_linear_ode hc (a x) (c x) hs (d x)
  refine ⟨fun p => γ p.2 p.1, ?_, he, fun t ht x => (hγ x t ht).hasDerivAt (hop.mem_nhds ht),
    fun x v he' hv t ht =>
      unique_linear_ode hc (a x) (fun r hr => (hv r hr).hasDerivWithinAt) (hγ x) hs
        (he'.trans (he x).symm) ht⟩
  let w := fun z : ℝ × V 3 × E => ((0 : V 3), A (z.1, z.2.1) z.2.2 + b (z.1, z.2.1))
  have hw (z : ℝ × V 3 × E) (hz : z.1 ∈ I) : ContDiffAt ℝ ∞ w z :=
    contDiffAt_const.prodMk
      ((((hA _ hz _).comp z (contDiffAt_fst.prodMk contDiffAt_snd.fst)).clm_apply contDiffAt_snd.snd).add
        ((hb _ hz _).comp z (contDiffAt_fst.prodMk contDiffAt_snd.fst)))
  let P := ode {z | z.1 ∈ I} w
  have H : P.Good := ode_good_of_contDiffOn (hop.preimage continuous_fst)
    (fun z hz => ((hw z hz).of_le (by simp)).contDiffWithinAt)
  have sol (x) : P.Sol (fun t => (x, γ x t)) I :=
    fun t ht => ⟨ht, (hasDerivWithinAt_const t I x).prodMk (hγ x t ht)⟩
  intro t ht x
  have L := H.lives_of_sol hc (sol x) hs ht
  rw [he] at L
  have sm : ContDiffAt ℝ ∞ P.flowMap (s, (x, d x), t) :=
    H.contDiffAt_flowMap L (by simp) (by simp) (fun _ hr => hw _ (hc.ordConnected.uIcc_subset hs ht hr))
  apply ((sm.comp (t, x) (contDiffAt_const.prodMk
    ((contDiffAt_snd.prodMk (hd.contDiffAt.comp _ contDiffAt_snd)).prodMk contDiffAt_fst))).snd).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (hop.mem_nhds ht)] with z hz
  have h := H.eq_of_sol hc (sol z.2) hs hz
  rw [he] at h
  exact congrArg Prod.snd h.symm

structure Saturated (I : Set ℝ) (s : ℝ) (Y : ℝ × V 3 → V 3) (K : Set (V 4)) : Prop
    extends Chart I s Y where
  closed : IsClosed K
  sat : ∀ {t r}, t ∈ I → r ∈ I → ∀ x, (point Y t x ∈ K ↔ point Y r x ∈ K)

structure Along (I : Set ℝ) (s : ℝ) (Y : ℝ × V 3 → V 3)
    (B : V 4 → E →L[ℝ] E) (b d u : V 4 → E) : Prop where
  init : ∀ z, z 0 = s → u z = d z
  ode : ∀ {t}, t ∈ I → ∀ x, HasDerivAt (fun r => u (point Y r x))
    (B (point Y t x) (u (point Y t x)) + b (point Y t x)) t

namespace Saturated

lemma solve [FiniteDimensional ℝ E] (h : Saturated I s Y K)
    {B : V 4 → E →L[ℝ] E} {b d : V 4 → E}
    (hB : S I univ B) (hb : S I K b) (hd : S I K d) :
    ∃ u, S I K u ∧ Along I s Y B b d u ∧
      ∀ v, Along I s Y B b d v → EqOn v u (slab I) := by
  have cdB : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞
      (fun r : ℝ × V 3 => B (point Y r.1 r.2)) (t, x) :=
    fun t ht x => (hB.contDiffAt h.op (point_mem ht x)).comp (t, x) (h.point_cd ht x)
  have cdb : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞
      (fun r : ℝ × V 3 => b (point Y r.1 r.2)) (t, x) :=
    fun t ht x => (hb.contDiffAt h.op (point_mem ht x)).comp (t, x) (h.point_cd ht x)
  have cdd : ContDiff ℝ ∞ (fun x => d (point Y s x)) :=
    contDiff_iff_contDiffAt.mpr fun x => (hd.contDiffAt h.op (point_mem h.mem x)).comp _
      ((h.point_cd h.mem x).comp _ (contDiffAt_const.prodMk contDiffAt_id))
  obtain ⟨U, cdU, init, ode, uniq⟩ := time_ode h.op h.conn h.mem cdB cdb cdd
  dsimp only at init ode uniq
  have per (t) (ht : t ∈ I) x n : U (t, x + latt n) = U (t, x) := by
    refine uniq x (fun r => U (r, x + latt n)) ?_ ?_ t ht
    · rw [init, h.point_shift h.mem, hd.per.add_latt4 (point_mem h.mem x)]
    intro r hr
    have h' := ode r hr (x + latt n)
    rw [h.point_shift hr, hB.per.add_latt4 (point_mem hr x),
      hb.per.add_latt4 (point_mem hr x)] at h'
    exact h'
  have van (t) (ht : t ∈ I) x (hx : point Y t x ∉ K) : U (t, x) = 0 := by
    refine (uniq x (fun _ => 0) ?_ ?_ t ht).symm
    · exact (hd.eq_zero (point_mem h.mem x) (mt (h.sat h.mem ht x).mp hx)).symm
    intro r hr
    rw [hb.eq_zero (point_mem hr x) (mt (h.sat hr ht x).mp hx), map_zero, add_zero]
    exact hasDerivAt_const ..
  let u := fun z : V 4 => U (z 0, foot Y z)
  have eq (t) (ht : t ∈ I) x : u (point Y t x) = U (t, x) := by
    unfold u
    rw [h.foot_point ht, time_point]
  refine ⟨u, ⟨fun z hz => ?_, PerOn.mk (fun z hz n => ?_), fun z hz hz' => ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · exact ((cdU _ hz _).comp z (cd_time.prodMk (h.foot_cd hz))).contDiffWithinAt
  · unfold u
    rw [h.foot_shift hz, time_add_latt4]
    exact per _ hz _ _
  · filter_upwards [h.slab_nhds hz, h.closed.isOpen_compl.mem_nhds hz'] with w hw hw'
    exact van _ hw _ (by rw [h.point_foot hw]; exact hw')
  · intro z he
    subst s
    unfold u
    rw [init, h.point_foot h.mem]
  · intro t ht x
    rw [eq _ ht]
    exact (ode t ht x).congr_of_eventuallyEq
      ((h.op.eventually_mem ht).mono fun _ hr => eq _ hr x)
  · intro v hv z hz
    have he := uniq (foot Y z) (fun t => v (point Y t (foot Y z)))
      (hv.init _ rfl) (fun t ht => hv.ode ht _) (z 0) hz
    rw [h.point_foot hz] at he
    exact he

end Saturated

/-- The curves trace out the transport vector field, up to a scalar.
We include the factor two for the WKB normalization. -/
structure Traces (I : Set ℝ) (s : ℝ) (Y : ℝ × V 3 → V 3) (K : Set (V 4))
    (v : V 4 → V 4) (w : V 4 → ℝ) : Prop extends Saturated I s Y K where
  smooth : S I univ w
  ne : ∀ z ∈ slab I, w z ≠ 0
  traces : ∀ {t}, t ∈ I → ∀ x, point Y t x ∈ K →
    HasDerivAt (fun r => point Y r x)
      (w (point Y t x) • ((2 : ℝ) • v (point Y t x))) t

variable {v : V 4 → V 4} {w : V 4 → ℝ}
  {A : V 4 → E →L[ℝ] E} {b d u : V 4 → E}

namespace Traces

lemma curve_deriv (h : Traces I s Y K v w)
    (hu : S I K u) (ht : t ∈ I) (x : V 3) :
    HasDerivAt (fun r => u (point Y r x))
      (w (point Y t x) • ((2 : ℝ) • fderiv ℝ u (point Y t x) (v (point Y t x)))) t := by
  by_cases hy : point Y t x ∈ K
  · rw [← map_smul, ← map_smul]
    exact ((hu.contDiffAt h.op (point_mem ht x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (h.traces ht x hy)
  · rw [(hu.fderiv h.op).eq_zero (point_mem ht x) hy, zero_apply, smul_zero, smul_zero]

    refine (hasDerivAt_const _ (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [h.op.mem_nhds ht] with r hr
    exact hu.eq_zero (point_mem hr x) (mt (h.sat hr ht x).mp hy)

lemma along_iff (h : Traces I s Y K v w) (hu : S I K u) :
    Along I s Y (fun z => -w z • A z) (fun z => w z • b z) d u ↔
      (∀ z ∈ slab I, (2 : ℝ) • fderiv ℝ u z (v z) + A z (u z) = b z) ∧
      ∀ z, z 0 = s → u z = d z := by
  constructor
  · intro ha
    refine ⟨fun z hz => ?_, ha.init⟩
    have he := (h.curve_deriv hu hz (foot Y z)).unique (ha.ode hz _)
    rw [h.point_foot hz, smul_apply, neg_smul,
      neg_add_eq_sub, eq_sub_iff_add_eq] at he
    exact smul_right_injective _ (h.ne z hz) ((smul_add ..).trans he)
  · rintro ⟨he, hi⟩
    refine ⟨hi, fun ht x => ?_⟩
    rw [← he _ (point_mem ht x), smul_apply, neg_smul,
      smul_add, neg_add_eq_sub, add_sub_cancel_right]
    exact h.curve_deriv hu ht x

variable [FiniteDimensional ℝ E]

lemma transport (h : Traces I s Y K v w) (hA : S I univ A) (hb : S I K b) (hd : S I K d) :
    ∃ u, S I K u ∧
      (∀ z ∈ slab I, (2 : ℝ) • fderiv ℝ u z (v z) + A z (u z) = b z) ∧
      ∀ z, z 0 = s → u z = d z := by
  obtain ⟨u, hu, ha, _⟩ := h.solve (h.smooth.neg.smul hA) (h.smooth.smul hb) hd
  exact ⟨u, hu, (h.along_iff hu).mp ha⟩

lemma unique (h : Traces I s Y K v w) (hA : S I univ A) (hu : S I K u)
    (he : ∀ z ∈ slab I, (2 : ℝ) • fderiv ℝ u z (v z) + A z (u z) = 0)
    (hi : ∀ z, z 0 = s → u z = 0) : ∀ z ∈ slab I, u z = 0 := by
  obtain ⟨a, -, -, hq⟩ := h.solve (h.smooth.neg.smul hA) (h.smooth.smul .zero) .zero
  have hu' := hq u ((h.along_iff hu).mpr ⟨he, hi⟩)
  have h0 := hq (fun _ => 0) ((h.along_iff .zero).mpr
    ⟨fun z _ => by simp, fun _ _ => rfl⟩)
  exact fun _ hz => (hu' hz).trans (h0 hz).symm

end Traces

/-! ## Making the tube from a plane optical phase -/

open scoped Matrix Matrix.Norms.Elementwise

sb_fix_matrix

def track (I : Set ℝ) (Y : ℝ × V 3 → V 3) (L : Set (V 3)) : Set (V 4) :=
  {z | z ∈ slab I → foot Y z ∈ L}

def plane (Y : ℝ × V 3 → V 3) (p : V 3) (z : V 4) :=
  p ⬝ᵥ foot Y z

variable {L : Set (V 3)} {p : V 3} {q : V 4}

lemma dot_cd (p : V 3) : ContDiff ℝ ∞ (fun x => p ⬝ᵥ x) := by
  unfold dotProduct
  fun_prop

lemma mul_cd : ContDiff ℝ ∞ (fun x : Mat 4 4 × V 4 => x.1 *ᵥ x.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold Matrix.mulVec dotProduct
  change ContDiff ℝ ∞ (fun x : (Fin 4 → V 4) × V 4 => ∑ j, x.1 i j * x.2 j)
  fun_prop

lemma grad_add_const (f : V 4 → ℝ) (c : ℝ) (z : V 4) :
    grad (fun w => f w + c) z = grad f z := by
  funext i
  unfold grad pd
  rw [fderiv_add_const]

namespace Chart

lemma sat_track (h : Chart I s Y) (hc : IsClosed L) :
    Saturated I s Y (track I Y L) := by
  have he (t) (ht : t ∈ I) (x) : point Y t x ∈ track I Y L ↔ x ∈ L := by
    rw [track, mem_ofPred, h.foot_point ht]
    exact ⟨fun hx => hx (point_mem ht x), fun hx _ => hx⟩
  refine ⟨h, isClosed_iff_frequently.mpr (fun z hf hz => ?_),
    fun ht hr x => (he _ ht x).trans (he _ hr x).symm⟩
  exact isClosed_iff_frequently.mp hc _
    ((h.foot_cd hz).continuousAt.frequently
      ((hf.and_eventually (h.slab_nhds hz)).mono (fun _ h' => h'.1 h'.2)))

lemma per_track (h : Chart I s Y) (hp : IsPeriodicSet L) :
    IsPeriodicSet4 (track I Y L) := by
  intro z n
  simp only [track, mem_ofPred, add_latt4_mem_slab]
  exact imp_congr_right fun hz => by rw [h.foot_shift hz, hp _ n]

lemma pull_foot (h : Chart I s Y) {f : V 3 → E} (hc : ContDiff ℝ ∞ f) (hp : IsPeriodic f) :
    S I univ (fun z => f (foot Y z)) :=
  .mk_univ (fun _ hz => (hc.contDiffAt.comp _ (h.foot_cd hz)).contDiffWithinAt)
    (.mk fun z hz n => by rw [h.foot_shift hz, hp.add_latt])

lemma bump_track (h : Chart I s Y) (hp : IsPeriodicSet L)
    (hq : foot Y q ∈ interior L) :
    ∃ f : V 4 → ℝ, S I (track I Y L) f ∧ f q = 1 := by
  obtain ⟨f, hfp, hfc, -, h₁, h₀⟩ := exists_contDiff_cutoff_at hp.interior isOpen_interior hq
  refine ⟨_, (h.pull_foot hfc hfp).of_univ (fun z hz hz' => ?_), h₁.self_of_nhds⟩
  have hn : foot Y z ∈ (interior L)ᶜ := fun hx => hz' fun _ => interior_subset hx
  exact (h.foot_cd hz).continuousAt.eventually (h₀.filter_mono (nhds_le_nhdsSet hn))

lemma plane_cd (h : Chart I s Y) (hz : z ∈ slab I) (p : V 3) :
    ContDiffAt ℝ ∞ (plane Y p) z :=
  (dot_cd p).contDiffAt.comp _ (h.foot_cd hz)

lemma plane_grad (h : Chart I s Y) (p : V 3) :
    S I univ (grad (plane Y p)) := by
  refine .mk_univ (fun z hz => ?_) (.mk fun z hz n => ?_)
  · exact (contDiffAt_pi.mpr fun i =>
      ((h.plane_cd hz p).fderiv_right (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  · rw [← grad_translate]
    refine (grad_congr ?_).trans (grad_add_const _ (p ⬝ᵥ latt n) z)
    filter_upwards [h.slab_nhds hz] with w hw
    rw [plane, h.foot_shift hw, dotProduct_add]
    rfl

lemma periodize_plane (h : Chart I s Y) (p : V 3) {L : Set (V 3)}
    (hL : L ∈ 𝓝 (foot Y q)) :
    ∃ R, IsCompact R ∧ R ⊆ L ∧ foot Y q ∈ interior R ∧
    ∃ φ, S I univ φ ∧ φ q = 0 ∧
      ∀ z ∈ slab I, z ∈ track I Y (copies R) → grad φ z = grad (plane Y p) z := by
  obtain ⟨f, hp, hc, -, he⟩ := exists_contDiff_periodic_local_id hL
  have hm : ∀ᶠ x in 𝓝 (foot Y q), x ∈ L ∧ f =ᶠ[𝓝 x] id :=
    (eventually_mem_set.mpr hL).and he.eventuallyEq_nhds
  obtain ⟨R, hRn, hR, hRc⟩ := LocallyCompactSpace.local_compact_nhds _ _ hm
  let c := -(p ⬝ᵥ f (foot Y q))
  refine ⟨R, hRc, fun _ hx => (hR hx).1, mem_interior_iff_mem_nhds.mpr hRn,
    fun z => p ⬝ᵥ f (foot Y z) + c,
    ((h.pull_foot hc hp).comp (fun _ _ => (dot_cd p).contDiffAt)).add (.const c),
    add_neg_cancel _, fun z hz hz' => ?_⟩
  obtain ⟨n, hn⟩ := hz' hz
  refine (grad_congr ?_).trans (grad_add_const _ (p ⬝ᵥ latt n + c) z)
  filter_upwards [((h.foot_cd hz).continuousAt.add_const (latt n)).eventually (hR hn).2]
    with w hw
  rw [← hp.add_latt (foot Y w) n, hw, id_eq, dotProduct_add, add_assoc]
  rfl

end Chart

variable {g : V 4 → Mat 4 4}

/-- Normalize to time speed one. -/
def timed (v : V 4) : V 4 := (v 0)⁻¹ • v

/-- An eikonal phase with parallel plane data and associated ray congruence. -/
structure Front (I : Set ℝ) (s : ℝ) (g : V 4 → Mat 4 4)
    (p : V 3) (Y : ℝ × V 3 → V 3) : Prop extends Chart I s Y where
  null : ∀ z ∈ slab I, grad (plane Y p) z ⬝ᵥ rayVec g (plane Y p) z = 0
  neg : ∀ z ∈ slab I, rayVec g (plane Y p) z 0 < 0
  traced : ∀ {t}, t ∈ I → ∀ x, HasDerivAt (fun r => point Y r x)
    (timed (rayVec g (plane Y p) (point Y t x))) t

lemma smooth_rayVec (hi : S I univ g⁻¹) {φ : V 4 → ℝ}
    (hp : S I univ (grad φ)) : S I univ (rayVec g φ) :=
  (hi.prodMk hp).comp (fun _ _ => mul_cd.contDiffAt)

lemma Front.tube (h : Front I (q 0) g p Y)
    (hg : S I univ g) (hi : S I univ g⁻¹) (hs : ∀ z ∈ slab I, (g z).IsSymm)
    (hd : ∀ z ∈ slab I, (g z).det ≠ 0)
    {L : Set (V 3)} (hL : L ∈ 𝓝 (foot Y q)) :
    ∃ R, IsCompact R ∧ R ⊆ L ∧ ∃ φ, Tube I (track I Y (copies R)) g q φ ∧
      grad φ q = grad (plane Y p) q := by
  obtain ⟨R, hc, hR, hn, φ, hφ, hφq, hgrad⟩ := h.periodize_plane p hL
  have hm := interior_mono (subset_copies R) hn
  have hq : q ∈ track I Y (copies R) := fun _ => interior_subset hm
  let v := rayVec g (plane Y p)
  have hv : S I univ v := smooth_rayVec hi (h.plane_grad p)
  have eq {z} (hz : z ∈ slab I) (hz' : z ∈ track I Y (copies R)) :
      rayVec g φ z = v z := by
    rw [rayVec, hgrad z hz hz']
    rfl
  have hw : S I univ (fun z => (v z 0)⁻¹) :=
    hv.comp (fun z hz => cd_time.inv (h.neg z hz).ne)
  have ht : Traces I (q 0) Y (track I Y (copies R)) (rayVec g φ)
      (fun z => (2 : ℝ)⁻¹ * (v z 0)⁻¹) := by
    refine ⟨h.sat_track (isClosed_copies hc), (S.const _).smul hw,
      fun z hz => mul_ne_zero (by norm_num) (inv_ne_zero (h.neg z hz).ne), ?_⟩
    intro t ht x hx
    rw [eq (point_mem ht x) hx, smul_smul, mul_comm _ (2 : ℝ), ← mul_assoc,
      mul_inv_cancel₀ (by norm_num), one_mul]
    exact h.traced ht x
  refine ⟨R, hc, hR, φ,
    { open_I := h.op
      mem_q := h.mem
      mem_K := hq
      g_S := hg
      g_inv_S := hi
      phi_S := hφ
      rayVec_S := smooth_rayVec hi (hφ.grad h.op)
      g_symm := hs
      g_det := hd
      null := fun z hz hz' => ?_
      phi_q := hφq
      inv := ⟨_, hw, fun z hz hz' => ?_⟩
      bump := h.bump_track (isPeriodicSet_copies _) hm
      transport := ht.transport
      unique := ht.unique },
    hgrad q h.mem hq⟩
  · rw [hgrad z hz hz', eq hz hz']
    exact h.null z hz
  · rw [eq hz hz']
    exact mul_inv_cancel₀ (h.neg z hz).ne

end Ray
end

/-!
## Phase separation on the sheet

Our optical function is prepared on a slice through the target event.
To control its position relative to the pre-side at the earlier seam we
use a simple cone comparison.

Indeed, the phase is increasing (weakly) in future null directions.
It suffices to move forward in a definite causal direction at each
point of a coordinate cone cut by the pre-halfspace. At a point on the
sheet, we choose the generator itself, which doesn't leave the halfspace,
and elsewhere we can use the phase's own ray. No integration needed here.
-/

section
namespace Ray

open PDE Set Filter
open scoped Topology ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A maximum principle using feasible directional derivatives. -/
lemma late_bound {t : E →L[ℝ] ℝ} {K : Set E} (hK : IsCompact K)
    {s c : ℝ} {f : E → ℝ} (hf : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (ht : ∀ x ∈ K, t x ≤ s)
    (hv : ∀ x ∈ K, t x < s → ∃ v, t v = 1 ∧ 0 ≤ fderiv ℝ f x v ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), x + r • v ∈ K)
    (hl : ∀ x ∈ K, t x = s → f x ≤ c)
    {y : E} (hy : y ∈ K) : f y ≤ c := by
  have hm (ε : ℝ) (he : 0 < ε) : f y + ε * t y ≤ c + ε * s := by
    let F := fun x => f x + ε * t x
    have hF : ContinuousOn F K :=
      fun x hx => ((hf x hx).continuousAt.add
        (continuousAt_const.mul t.continuous.continuousAt)).continuousWithinAt
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨_, hy⟩ hF
    rcases (ht x hx).eq_or_lt with heq | hlt
    · exact (hmax hy).trans (add_le_add (hl x hx heq) (le_of_eq (congrArg (ε * ·) heq)))
    obtain ⟨v, hv, hv', hv''⟩ := hv x hx hlt
    have hd : HasFDerivAt F (fderiv ℝ f x + ε • t) x :=
      (hf x hx).hasFDerivAt.add (t.hasFDerivAt.const_smul ε)
    have hp : 0 < (fderiv ℝ f x + ε • t) v := by
      rw [add_apply, smul_apply, hv, smul_eq_mul, mul_one]
      exact add_pos_of_nonneg_of_pos hv' he
    have hn := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
      (mem_posTangentConeAt_of_frequently_mem hv''.frequently)
    exact False.elim (hp.not_ge hn)
  have ht' : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (ht'.mul tendsto_const_nhds))
    (tendsto_const_nhds.add (ht'.mul tendsto_const_nhds))
    (eventually_mem_nhdsWithin.mono fun _ h => hm _ h)

def cone (t d : E →L[ℝ] ℝ) (a s R b : ℝ) : Set E :=
  {x | t x ∈ Icc a s ∧ ‖x‖ ≤ R + 2 * t x ∧ d x ≤ b}

/-- Apply the maximum principle on a truncated cone cut by a halfspace.
At the boundary of that halfspace we require a direction not leaving it. -/
lemma cone_bound [ProperSpace E] {t d : E →L[ℝ] ℝ} {a s R b c : ℝ} {f : E → ℝ}
    (hf : ∀ x ∈ cone t d a s R b, DifferentiableAt ℝ f x)
    (hv : ∀ x ∈ cone t d a s R b, ∃ v, t v = 1 ∧ 0 ≤ fderiv ℝ f x v ∧
      ‖v‖ ≤ 2 ∧ (d x = b → d v ≤ 0))
    (hl : ∀ x ∈ cone t d a s R b, t x = s → f x ≤ c)
    {y : E} (hy : y ∈ cone t d a s R b) : f y ≤ c := by
  refine late_bound ?_ hf (fun _ hx => hx.1.2) ?_ hl hy
  · have hc : IsClosed (cone t d a s R b) :=
      (isClosed_Icc.preimage t.continuous).inter
        ((isClosed_le continuous_norm
          (continuous_const.add (continuous_const.mul t.continuous))).inter
            (isClosed_le d.continuous continuous_const))
    refine (isCompact_closedBall (0 : E) (R + 2 * s)).of_isClosed_subset hc fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.1.2 (by norm_num)))
  intro x hx hlt
  obtain ⟨v, ht, hdf, hn, hd⟩ := hv x hx
  refine ⟨v, ht, hdf, ?_⟩
  have hd' : ∀ᶠ r in 𝓝[>] (0 : ℝ), d (x + r • v) ≤ b := by
    rcases hx.2.2.eq_or_lt with he | he
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [map_add, map_smul, he, add_le_iff_nonpos_right, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (show 0 < r from hr).le (hd he)
    · have hc : ContinuousAt (fun r : ℝ => d (x + r • v)) 0 :=
        (d.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
      exact hc.continuousWithinAt.eventually (ge_mem_nhds (by simpa using he))
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt), hd'] with r hr hdr
  have ht' : t (x + r • v) = t x + r := by rw [map_add, map_smul, ht, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, hdr⟩
  · rw [ht']
    exact ⟨le_add_of_le_of_nonneg hx.1.1 hr.1.le, (lt_sub_iff_add_lt'.mp hr.2).le⟩
  · rw [ht', mul_add, ← add_assoc]
    refine (norm_add_le ..).trans (add_le_add hx.2.1 ?_)
    rw [norm_smul, Real.norm_of_nonneg hr.1.le, mul_comm _ r]
    exact mul_le_mul_of_nonneg_left hn hr.1.le

end

open Zone
open scoped Matrix Matrix.Norms.Elementwise

variable {g : V 4 → Mat 4 4} {p : V 3} {τ b : ℝ} {q : V 4} {Y : ℝ × V 3 → V 3}

def seed : V 3 := Pi.single 0 1

structure Good (G : Mat 4 4) : Prop extends Sliced G where
  speed : ∀ v : V 4, bil G v v ≤ 0 → v 0 = 1 → ‖v‖ ≤ 2
  neg : (G⁻¹ *ᵥ ν) 0 < 0

def Rich (τ : ℝ) (g : V 4 → Mat 4 4) : Prop :=
  ∀ s ∈ window τ, ∀ᶠ p in 𝓝 seed, ∃ Y, Front (window τ) s g p Y

variable {G : Mat 4 4} {k v : V 4}

lemma timed_time (hv : v 0 < 0) : timed v 0 = 1 :=
  inv_mul_cancel₀ hv.ne

lemma Good.speed_timed (h : Good G) (hk : bil G⁻¹ k k = 0)
    (hn : (G⁻¹ *ᵥ k) 0 < 0) : ‖timed (G⁻¹ *ᵥ k)‖ ≤ 2 := by
  apply h.speed _ _ (timed_time hn)
  rw [timed, bil_smul_smul, h.bil_raise, hk, mul_zero]

lemma Good.timed_dot (h : Good G) {k l : V 4} (hk : Bichar.Wav G k) (hl : Bichar.Wav G l) :
    0 ≤ k ⬝ᵥ timed (G⁻¹ *ᵥ l) := by
  rw [timed, dotProduct_smul, smul_eq_mul]
  apply mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hl.neg.le)
  have hker : SpacelikeKer G (Pi.single 0 1) :=
    h.spacelikeKer_iff.mpr (by simpa [bil_single] using h.inv_neg)
  rw [← h.bil_raise_left]
  apply hker.bil_nonpos h.isSymm
  · rw [h.bil_raise, hk.null]
  · rw [h.bil_raise, hl.null]
  · simpa using hk.neg.le
  · simpa using hl.neg.le

lemma Good.feasible (h : Good G) (hk : bil G⁻¹ k k = 0)
    (hn : (G⁻¹ *ᵥ k) 0 < 0) (y : V 4) (hm : depth y = b → bil G⁻¹ ν ν = 0) :
    ∃ v : V 4, v 0 = 1 ∧ 0 ≤ k ⬝ᵥ v ∧ ‖v‖ ≤ 2 ∧ (depth y = b → depth v ≤ 0) := by
  by_cases hy : depth y = b
  · refine ⟨timed (G⁻¹ *ᵥ ν), timed_time h.neg, ?_, h.speed_timed (hm hy) h.neg, fun _ => ?_⟩
    · exact h.timed_dot ⟨hk, hn⟩ ⟨hm hy, h.neg⟩
    · rw [← ν_dotProduct, timed, dotProduct_smul, ← bil, hm hy, smul_zero]
  refine ⟨timed (G⁻¹ *ᵥ k), timed_time hn, ?_, h.speed_timed hk hn, fun h' => (hy h').elim⟩
  rw [timed, dotProduct_smul, ← bil, hk, smul_zero]

/-- Non-vanishing test for transverse polarization. It suffices to avoid
a 2-plane. -/
lemma tt {e : V 4} {φ : V 4 → ℝ}
    (h : Lorentz (g q))
    (hk : bil (g q)⁻¹ (grad φ q) (grad φ q) = 0)
    (hn : ((g q)⁻¹ *ᵥ grad φ q) 0 < 0)
    (hv : bil (g q) v v < 0) (he : 0 < bil (g q) e e)
    (ha : sp (grad φ q) ∉ Submodule.span ℝ {sp (g q *ᵥ v), sp (g q *ᵥ e)}) :
    TT g q φ v e := by
  set k := grad φ q
  let u := (g q)⁻¹ *ᵥ k
  have hu : bil (g q) u u = 0 := (h.bil_raise k k).trans hk
  have hu' : u ≠ 0 := fun eq => hn.ne (congrFun eq 0)
  have hn' : k ⬝ᵥ v ≠ 0 := by
    rw [← h.bil_raise_right]
    exact h.bil_ne hv hu.le hu'
  let b := (k ⬝ᵥ v) • e - (k ⬝ᵥ e) • v
  have hb : b ≠ 0 := by
    intro hz
    have he' : (k ⬝ᵥ v) • e = (k ⬝ᵥ e) • v := sub_eq_zero.mp hz
    have hp : 0 < bil (g q) ((k ⬝ᵥ v) • e) ((k ⬝ᵥ v) • e) :=
      (bil_smul_smul ..).symm ▸ mul_pos (sq_pos_of_ne_zero hn') he
    rw [he', bil_smul_smul] at hp
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv.le)

  have ho : bil (g q) b u = 0 := by
    unfold u b
    rw [h.bil_raise_right, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, sub_eq_zero]
    exact mul_comm ..
  refine ⟨hn', fun (hz : bil (g q) b b = 0) => ha ?_⟩
  obtain ⟨r, hr⟩ := h.collinear hz.le hb hu.le ho
  have hl : k = r • (g q *ᵥ b) := by
    rw [← Matrix.mulVec_smul, ← hr]
    exact (mulVec_inv_mulVec₀ h.det_ne k).symm
  nth_rw 1 [hl]
  unfold b
  rw [sp_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    sp_sub, sp_smul, sp_smul]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

lemma off_span (u v : V 3) : ∃ᶠ p in 𝓝 seed, p ∉ Submodule.span ℝ {u, v} := by
  classical
  rw [← not_eventually]
  intro he
  have ht := (Submodule.span ℝ {u, v}).eq_top_of_nonempty_interior'
    ⟨seed, mem_interior_iff_mem_nhds.mpr he⟩
  have hr : Module.finrank ℝ (Submodule.span ℝ {u, v}) ≤ 2 := by
    refine (finrank_span_le_card {u, v}).trans ?_
    rw [toFinset_insert, toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  rw [ht] at hr
  simp [V] at hr

lemma plane_start (h : Front (window τ) (q 0) g p Y) :
    sp (grad (plane Y p) q) = p := by
  have hc := (h.plane_cd h.mem p).differentiableAt (by simp)
  have he : (fun x => plane Y p (tx (q 0) x)) = (fun x => p ⬝ᵥ x) := by
    funext x
    rw [plane, h.foot_start (tx_zero _ x), sp_tx]
  funext i
  have hc' : DifferentiableAt ℝ (plane Y p) (tx (q 0) (sp q)) := by rw [tx_sp]; exact hc
  have hd : HasFDerivAt (fun x => p ⬝ᵥ x)
      ((dotProductBilin ℝ ℝ p).toContinuousLinearMap) (sp q) :=
    (dotProductBilin ℝ ℝ p).toContinuousLinearMap.hasFDerivAt
  have hh := pd_tx_right hc' i
  rw [tx_sp, he] at hh
  change pd i.succ _ _ = _
  rw [← hh, pd, hd.fderiv]
  exact (dotProduct_single p 1 i).trans (mul_one _)

def cut (b : ℝ) (q : V 4) : ℝ := -(q 0) + (depth q + b) / 2

def Tilt (τ b : ℝ) (q : V 4) (p : V 3) : Prop :=
  cut b q < p ⬝ᵥ sp q ∧
  ∀ y, ‖y‖ ≤ 100 * τ → y 0 = q 0 → depth y ≤ b → p ⬝ᵥ sp y < cut b q

lemma tilt (τ : ℝ) (hq : b < depth q) : ∀ᶠ p in 𝓝 seed, Tilt τ b q p := by
  let K : Set (V 4) := {y | ‖y‖ ≤ 100 * τ ∧ y 0 = q 0 ∧ depth y ≤ b}
  have hc : IsCompact K := by
    have hc : IsClosed K :=
      (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_eq (continuous_apply _) continuous_const).inter
          (isClosed_le continuous_depth continuous_const))
    exact (isCompact_closedBall (0 : V 4) (100 * τ)).of_isClosed_subset hc fun y hy =>
      mem_closedBall_zero_iff.mpr hy.1
  have he (y : V 4) : seed ⬝ᵥ sp y = y 1 := by
    rw [seed, single_dotProduct, one_mul]
    rfl
  have h₁ : cut b q < seed ⬝ᵥ sp q := by
    rw [cut, he]
    unfold depth at *
    linarith only [hq]
  have h₂ : ∀ᶠ p in 𝓝 seed, ∀ y ∈ K, p ⬝ᵥ sp y < cut b q := by
    apply eventually_forall_compact hc
    intro y hy
    have h : Continuous (fun z : V 3 × V 4 => z.1 ⬝ᵥ sp z.2) :=
      continuous_fst.dotProduct (continuous_sp.comp continuous_snd)
    have h₀ : seed ⬝ᵥ sp y < cut b q := by
      rw [cut, he]
      have hy' : y 0 + y 1 ≤ b := hy.2.2
      linarith only [hy.2.1, hy', hq]
    rw [← nhds_prod_eq]
    exact (h.tendsto _).eventually (gt_mem_nhds h₀)
  have h : Continuous (fun p => p ⬝ᵥ sp q) := continuous_id.dotProduct continuous_const
  filter_upwards [(h.tendsto _).eventually (lt_mem_nhds h₁), h₂] with p hp hp'
  exact ⟨hp, fun y hy hy' hy'' => hp' y ⟨hy, hy', hy''⟩⟩

def time : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

def dep : V 4 →L[ℝ] ℝ := time + ContinuousLinearMap.proj 1

lemma seam_bound (h : Front (window τ) (q 0) g p Y)
    (hg : ∀ z ∈ slab (window τ), Good (g z))
    (hs : ∀ z ∈ box 100 τ, 0 ≤ z 0 → depth z = b → bil (g z)⁻¹ ν ν = 0)
    (hq : q ∈ patch τ) (hp : Tilt τ b q p)
    {y : V 4} (hy : ‖y‖ ≤ 10 * τ) (hy0 : y 0 = 0) (hyd : depth y ≤ b) :
    plane Y p y ≤ cut b q := by
  let K := cone time dep 0 (q 0) (10 * τ) b
  have hτ := pos_of_mem_patch hq
  have hb (x) (hx : x ∈ K) : ‖x‖ < 100 * τ := by
    have hx' : time x < 2 * τ := hx.1.2.trans_lt h.mem.2
    linarith only [hx', hx.2.1, hτ]
  have hm (x) (hx : x ∈ K) : x ∈ slab (window τ) :=
    ⟨(zero_mem_window hτ).1.trans_le hx.1.1, hx.1.2.trans_lt h.mem.2⟩
  have hy' : y ∈ K := by
    have hy0' : time y = 0 := hy0
    refine ⟨?_, ?_, hyd⟩
    · rw [hy0']
      exact ⟨le_rfl, (time_pos_of_mem_patch hq).le⟩
    · rwa [hy0', mul_zero, add_zero]
  refine cone_bound (fun x hx => (h.plane_cd (hm x hx) p).differentiableAt (by simp)) ?_ ?_ hy'
  · intro x hx
    have hxm := hm x hx
    have hxb : x ∈ box 100 τ :=
      ⟨hxm, (norm_sp_le x).trans_lt (hb x hx)⟩
    obtain ⟨v, ht, hv, hn, hd⟩ := (hg x hxm).feasible
      (h.null x hxm) (h.neg x hxm) x (hs x hxb hx.1.1)
    rw [grad_dot] at hv
    exact ⟨v, ht, hv, hn, hd⟩
  · intro x hx he
    rw [plane, h.foot_start he]
    exact (hp.2 x (hb x hx).le he hx.2.2).le

lemma small (h : Front (window τ) (q 0) g p Y)
    (hg : ∀ z ∈ slab (window τ), Good (g z))
    {z} (hz : z ∈ slab (window τ)) (hb : ‖foot Y z‖ < 2 * τ) :
    ‖z‖ ≤ 10 * τ := by
  have hd : ‖z - point Y (q 0) (foot Y z)‖ ≤ 2 * ‖z 0 - q 0‖ := by
    nth_rw 1 [← h.point_foot hz]
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (h.traced ht (foot Y z)).hasDerivWithinAt) ?_
      (convex_Ioo ..) h.mem hz
    intro t ht
    have hm := point_mem (Y := Y) ht (foot Y z)
    exact (hg _ hm).speed_timed (h.null _ hm) (h.neg _ hm)
  have ht : ‖z 0 - q 0‖ ≤ 4 * τ := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hz.1, hz.2, h.mem.1, h.mem.2]
  have hs : ‖point Y (q 0) (foot Y z)‖ ≤ 2 * τ := by
    rw [point, h.start, norm_tx, Real.norm_eq_abs]
    refine max_le (abs_le.mpr ⟨?_, h.mem.2.le⟩) hb.le
    linarith only [h.mem.1, h.mem.2]
  linarith only [hd, ht, hs, norm_sub_norm_le z (point Y (q 0) (foot Y z))]

def Deep (τ b : ℝ) (K : Set (V 4)) : Prop :=
  K ∩ {z | z 0 = 0} ⊆ copies4 {z ∈ box 50 τ | b < depth z}

lemma confined (h : Front (window τ) (q 0) g p Y)
    (hg : ∀ z ∈ slab (window τ), Good (g z))
    (hs : ∀ z ∈ box 100 τ, 0 ≤ z 0 → depth z = b → bil (g z)⁻¹ ν ν = 0)
    (hb₀ : 0 ≤ b)
    (hq : q ∈ patch τ) (hp : Tilt τ b q p)
    {R : Set (V 3)} (hc : IsCompact R)
    (hR : R ⊆ {x | ‖x‖ < 2 * τ ∧ cut b q < p ⬝ᵥ x}) :
    Confined τ (track (window τ) Y (copies R)) ∧ Deep τ b (track (window τ) Y (copies R)) := by
  have hτ := pos_of_mem_patch hq
  have aux (z) (hz : z ∈ track (window τ) Y (copies R)) (hm : z ∈ slab (window τ)) :
      ∃ n, z + latt4 n ∈ box 50 τ ∧ (z 0 = 0 → b < depth (z + latt4 n)) := by
    obtain ⟨n, hn⟩ := hz hm
    rw [← h.foot_shift hm n] at hn
    have hm' := (add_latt4_mem_slab n).mpr hm
    have hb := small h hg hm' (hR hn).1
    refine ⟨n, ⟨hm', (norm_sp_le _).trans_lt (hb.trans_lt ?_)⟩, ?_⟩
    · linarith only [hτ]
    intro he
    by_contra! hh
    exact (hR hn).2.not_ge (seam_bound h hg hs hq hp hb
      ((time_add_latt4 ..).trans he) hh)
  have hdeep : Deep τ b (track (window τ) Y (copies R)) := by
    rintro z ⟨hz, he : z 0 = 0⟩
    obtain ⟨n, hn, hd⟩ := aux z hz (show z 0 ∈ window τ from he.symm ▸ zero_mem_window hτ)
    exact ⟨n, hn, hd he⟩
  refine ⟨?_, hdeep⟩
  refine ⟨(h.sat_track (isClosed_copies hc)).closed,
    h.per_track (isPeriodicSet_copies _), ?_, ?_⟩
  · rintro z ⟨hz, hm⟩
    obtain ⟨n, hn, -⟩ := aux z hz hm
    exact ⟨n, hn⟩
  · intro z hz
    obtain ⟨n, hn, hd⟩ := hdeep hz
    exact ⟨n, hn, hb₀.trans_lt hd⟩

lemma deep (ht : τ ≤ 1 / 100) (hw : Wide g)
    (hg : ∀ z ∈ slab (window τ), Good (g z))
    (hr : Rich τ g) (hs : ∀ z ∈ box 100 τ, 0 ≤ z 0 → depth z = b → bil (g z)⁻¹ ν ν = 0)
    (hb : 0 ≤ b) (hq : q ∈ patch τ) (hdeep : b < depth q)
    {B : Set (V 4)} (sub : B ⊆ patch τ) (fin : B.Finite) (apart : ∀ z ∈ B, Apart τ g q z) :
    ∀ᶠ p in 𝓝 seed, ∃ K φ, Confined τ K ∧ Tube (window τ) K g q φ ∧
      Bichar.Wav (g q) (grad φ q) ∧ sp (grad φ q) = p ∧ Deep τ b K ∧ Disjoint B K := by
  have hi := window_subset_wide (ht.trans (by norm_num))
  have hS : S (window τ) univ g :=
    ⟨hw.cd.mono (fun _ hz => hi hz), hw.per.mono hi, by simp⟩
  have hd (z) (hz : z ∈ slab (window τ)) := (hg z hz).det_ne
  have hinv : S (window τ) univ g⁻¹ :=
    hS.comp (g := (·⁻¹)) fun z hz => contDiffAt_matrix_inv (hd z hz)

  have hm := patch_subset_slab hq
  filter_upwards [tilt τ hdeep, hr _ hm] with p hp hh
  obtain ⟨Y, h⟩ := hh
  have hL : {x | ‖x‖ < 2 * τ ∧ cut b q < p ⬝ᵥ x} ∈ 𝓝 (foot Y q) := by
    rw [h.foot_start rfl]
    exact inter_mem
      (continuous_norm.continuousAt.eventually (gt_mem_nhds
        ((norm_sp_le q).trans_lt (norm_lt_of_mem_patch hq))))
      ((continuous_const.dotProduct continuous_id).continuousAt.eventually (lt_mem_nhds hp.1))

  have hA : (foot Y '' B)ᶜ ∈ 𝓝 (foot Y q) := by
    apply (fin.image _).isClosed.isOpen_compl.mem_nhds
    rintro ⟨z, hz, e⟩
    refine apart z hz (plane Y p) (fun x hx => ⟨h.plane_cd hx p, h.null _ hx, ?_⟩) ?_
    · intro h0
      have := h.neg x hx
      simp [rayVec, h0] at this
    · unfold plane; rw [e]
  obtain ⟨R, hc, hR, φ, hφ, hgrad⟩ :=
    h.tube hS hinv (fun z hz => (hg z hz).isSymm) hd (inter_mem hL hA)
  obtain ⟨hc', hd'⟩ := confined h hg hs hb hq hp hc (fun _ hr => (hR hr).1)
  refine ⟨_, _, hc', hφ, ?_, ?_, hd', disjoint_left.mpr ?_⟩
  · rw [hgrad]; exact ⟨h.null q hm, h.neg q hm⟩
  · rw [hgrad, plane_start h]
  · intro z hz hK
    have hm := patch_subset_slab (sub hz)
    obtain ⟨n, hn⟩ := hK hm
    rw [← h.foot_shift hm] at hn
    have h₁ : reduce4 z = z := reduce4_eq ((norm_sp_le z).trans_lt
      ((norm_lt_of_mem_patch (sub hz)).trans (by linarith only [ht])))
    have sm := small h hg ((add_latt4_mem_slab n).mpr hm) (hR hn).1.1
    have h₂ := reduce4_eq ((norm_sp_le _).trans_lt (sm.trans_lt (by linarith only [ht])))
    rw [reduce4_add_latt4, h₁] at h₂
    exact (hR hn).2 ⟨z, hz, congrArg _ h₂⟩

theorem hasTubes (ht : τ ≤ 1 / 100) (hw : Wide g)
    (hg : ∀ z ∈ slab (window τ), Good (g z)) (hr : Rich τ g) :
    (Sheet 100 τ g → HasTubes τ g) ∧
    (Optical 100 τ g → HasDeepTubes τ g) := by
  constructor
  · intro hs q hq hd v e hv he B sub fin apart
    obtain ⟨p, ha, K, φ, hc, hφ, hk, hp, -, disj⟩ :=
      ((off_span (sp (g q *ᵥ v)) (sp (g q *ᵥ e))).and_eventually
        (deep ht hw hg hr hs le_rfl hq hd sub fin apart)).exists
    exact ⟨K, φ, hc, hφ,
      tt (hg q (patch_subset_slab hq)).toLorentz hk.null hk.neg hv he (hp.symm ▸ ha), disj⟩
  · intro hs b hb q hq hd
    filter_upwards [deep ht hw hg hr (fun z hz _ _ => hs z hz) hb hq hd
      (empty_subset _) finite_empty (by simp)] with p hp
    obtain ⟨K, φ, hc, hφ, hk, he, hdeep, _⟩ := hp
    exact ⟨K, φ, hc, hφ, (he ▸ hk.eq (hg q (patch_subset_slab hq)).toSliced), hdeep⟩

/-! ## Local comparison when data agree at time zero

The same comparison argument works also to get an optical function of
the same sign as a straightened null sheet near the origin: we get
two-sided inequalities, using that at a point of the sheet the forward
phase ray doesn't leave the post-halfspace.
-/

def Feasible (t d : V 4 →L[ℝ] ℝ) (f : V 4 → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 0,
    DifferentiableAt ℝ f x ∧ (t x = 0 → f x = d x) ∧
    ∃ v, t v = 1 ∧ 0 ≤ fderiv ℝ f x v ∧ ‖v‖ ≤ 2 ∧ (d x = 0 → d v ≤ 0)

variable {t d : V 4 →L[ℝ] ℝ} {f : V 4 → ℝ}

lemma Feasible.flip (h : Feasible t d f) : Feasible (-t) (-d) (-f) := by
  filter_upwards [h] with x hx
  obtain ⟨hf, hz, v, ht, hv, hn, hd⟩ := hx
  refine ⟨hf.neg, by simpa using hz, -v, by simpa, ?_, by simpa, by simpa⟩
  simpa [fderiv_neg] using hv

lemma Feasible.bound (h : Feasible t d f) :
    ∀ᶠ x in 𝓝 0, t x ≤ 0 → d x ≤ 0 → f x ≤ 0 := by
  obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have H : Continuous (fun x => ‖x‖ - 2 * t x) :=
    continuous_norm.sub (continuous_const.mul t.continuous)
  filter_upwards [H.continuousAt.eventually (ge_mem_nhds (by simpa using hR))]
    with x hx hx' hd
  let K := cone t d (t x) 0 R 0
  have sub : K ⊆ Metric.closedBall 0 R := by
    intro y hy
    apply mem_closedBall_zero_iff.mpr
    linarith only [hy.1.2, hy.2.1]
  have hxK : x ∈ K := ⟨⟨le_rfl, hx'⟩, sub_le_iff_le_add.mp hx, hd⟩
  exact cone_bound (fun _ hy => (h (sub hy)).1) (fun _ hy => (h (sub hy)).2.2)
    (fun _ hy he => ((h (sub hy)).2.1 he).le.trans hy.2.2) hxK

lemma Feasible.both (h : Feasible t d f) (h' : Feasible t (-d) (-f)) :
    ∀ᶠ x in 𝓝 0, d x ≤ 0 → f x ≤ 0 := by
  have hb := h'.flip
  rw [neg_neg, neg_neg] at hb
  filter_upwards [h.bound, hb.bound] with x hx hx'
  exact (le_total (t x) 0).elim hx (fun he => hx' (neg_nonpos.mpr he))

lemma sign_of_feasible (h : Feasible t d f) (h' : Feasible t (-d) (-f))
    (hn : ∀ᶠ x in 𝓝 0, fderiv ℝ f x ≠ 0) :
    ∀ᶠ x in 𝓝 0, Real.sign (f x) = Real.sign (d x) := by
  have hb : ∀ᶠ x in 𝓝 0, 0 ≤ d x → 0 ≤ f x := by simpa using h'.both (by simpa)
  filter_upwards [(h.both h').eventually_nhds, hb.eventually_nhds, hn] with x hl hr hn
  rcases lt_trichotomy (d x) 0 with hx | hx | hx
  · rw [Real.sign_of_neg hx]
    apply Real.sign_of_neg
    by_contra! he
    apply hn
    apply IsLocalMax.fderiv_eq_zero
    filter_upwards [hl, d.continuous.continuousAt.eventually (ge_mem_nhds hx)]
      with y hy hy' using (hy hy').trans he
  · rw [le_antisymm (hl.self_of_nhds hx.le) (hr.self_of_nhds hx.ge), hx]
  · rw [Real.sign_of_pos hx]
    apply Real.sign_of_pos
    by_contra! he
    apply hn
    apply IsLocalMin.fderiv_eq_zero
    filter_upwards [hr, d.continuous.continuousAt.eventually (le_mem_nhds hx)]
      with y hy hy' using he.trans (hy hy')

lemma sign
    (h : ∀ᶠ x in 𝓝 0, Good (g x) ∧ (depth x = 0 → bil (g x)⁻¹ ν ν = 0) ∧
      DifferentiableAt ℝ f x ∧ Bichar.Wav (g x) (grad f x) ∧ (x 0 = 0 → f x = depth x)) :
    ∀ᶠ x in 𝓝 0, Real.sign (f x) = Real.sign (depth x) := by
  apply sign_of_feasible (t := time) (d := dep)
  · filter_upwards [h] with x hx
    obtain ⟨hg, hm, hf, hk, hs⟩ := hx
    obtain ⟨v, ht, hv, hn, hd⟩ := hg.feasible hk.null hk.neg x hm
    rw [grad_dot] at hv
    exact ⟨hf, hs, v, ht, hv, hn, hd⟩
  · filter_upwards [h] with x hx
    obtain ⟨hg, hm, hf, hk, hs⟩ := hx
    refine ⟨hf.neg, fun he => congrArg Neg.neg (hs he), _, timed_time hk.neg, ?_,
      hg.speed_timed hk.null hk.neg, fun hd => neg_nonpos.mpr ?_⟩
    · rw [fderiv_neg, neg_apply, ← grad_dot, timed, dotProduct_smul, ← bil, hk.null,
        smul_zero, neg_zero]
    · exact (ν_dotProduct _).symm.ge.trans' (hg.timed_dot ⟨hm (neg_eq_zero.mp hd), hg.neg⟩ hk)
  · filter_upwards [h] with x hx he
    apply hx.2.2.2.1.ne
    funext i
    change fderiv ℝ f x _ = 0
    rw [he]
    rfl

end Ray
end

/-! ## Plane phases for short times

`Clear` means the ray exists and its endpoint projection is sufficiently
nondegenerate. Specifically, for `x` the spatial label at time `s`,
the derivative in `x` of the spatial endpoint at time `t` is strictly
within 1/2 of identity. Thus, if this holds everywhere (`Block`), the
labels give the global ray coordinates discussed above. We only have to
check on a fundamental domain. This perspective also makes it easy to
work with the precise uniformity we need (`NearFlat`): two successive
applications of openness, starting with the trivial block of zero time
thickness.
-/

section
namespace Ray
open SmoothBranching.Extensions

open PDE _root_.Set _root_.Filter Zone Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable {g : Met} {G : Mat 4 4} {τ s t : ℝ} {p x : V 3}

def loc (g : Met) (s : ℝ) (p : V 3) (a : ℝ × V 3) : V 3 :=
  (ray g s (a.2, p) a.1).1

def Strong (G : Mat 4 4) : Prop :=
  ∀ᶠ H in 𝓝 G, H.IsSymm → Good H

def Clear (g : Met) (s t : ℝ) (x p : V 3) : Prop :=
  s ∈ wide ∧ t ∈ wide ∧ Strong (g (tx s x)) ∧ Lives g s (x, p) t ∧
    ‖1 - fderiv ℝ (fun y => loc g s p (t,y)) x‖ < 1 / 2

lemma strong_eta : Strong (eta 4) := by
  have h := sliced_eta 4
  have hc : ContinuousAt (fun G => (G⁻¹ *ᵥ ν) 0) (eta 4) :=
    (continuous_apply 0).continuousAt.comp (f := fun G : Mat 4 4 => G⁻¹ *ᵥ ν)
      ((contDiffAt_matrix_inv (k := 1) h.det_ne).continuousAt.matrix_mulVec continuousAt_const)
  have hn : ((eta 4)⁻¹ *ᵥ ν) 0 < 0 := by
    simp [inv_eta, eta_mulVec_apply, ν]
  filter_upwards [h.eventually_symm, eventually_eta_speed (show (1 : ℝ) < 2 by norm_num),
    hc.eventually (gt_mem_nhds hn)] with G hg hs hn hsym
  exact ⟨hg hsym, fun v hv he => by simpa [he] using hs v hv, hn⟩

lemma wide_cd (h : Wide g) {z} (hz : z ∈ slab wide) :
    ContDiffAt ℝ ∞ g z :=
  h.cd.contDiffAt ((isOpen_slab isOpen_wide).mem_nhds hz)

lemma wide_regular (h : Wide g) {z} (hz : z ∈ slab wide) (hs : Sliced (g z)) :
    Regular g z := by
  have hc := wide_cd h hz
  refine ⟨hc.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)), ?_⟩
  filter_upwards [(isOpen_slab isOpen_wide).eventually_mem hz,
    hc.continuousAt.eventually hs.eventually_symm] with y hy h' using h' (h.symm y hy)

lemma wide_interval (hs : s ∈ wide) (ht : t ∈ wide) {u : ℝ} (hu : u ∈ uIcc s t) (x : V 3) :
    tx u x ∈ slab wide :=
  ordConnected_Ioo.uIcc_subset hs ht hu

variable {ι : Type} {l : Filter ι} {gi : ι → Met}

lemma Clear.stable (h : Clear g s t x p)
    (hw : ∀ᶠ i in l, Wide (gi i)) (hg : TendsCOn ∞ l gi g (slab wide))
    {si ti : ι → ℝ} {xi pi : ι → V 3}
    (hs : Tendsto si l (𝓝 s)) (ht : Tendsto ti l (𝓝 t))
    (hx : Tendsto xi l (𝓝 x)) (hp : Tendsto pi l (𝓝 p)) :
    ∀ᶠ i in l, Clear (gi i) (si i) (ti i) (xi i) (pi i) := by
  obtain ⟨hs', ht', hn, hl, hd⟩ := h
  have reg (z : V 4) (hz : z ∈ slab wide) (hs : Sliced (g z)) :
      ∀ᶠ y in l ×ˢ 𝓝 z, Regular (gi y.1) y.2 := by
    filter_upwards [tendsto_fst.eventually hw, tendsto_snd.eventually ((isOpen_slab isOpen_wide).mem_nhds hz),
      (hg z hz).tendsto.eventually hs.eventually_symm] with y h hy h'
    exact wide_regular h hy (h' (h.symm _ hy))
  obtain ⟨hc, he⟩ := hl.tends (k := ∞) (by simp) (by simp)
    (fun u hu => hg _ (wide_interval hs' ht' hu _))
    (fun u hu => reg _ (wide_interval hs' ht' hu _) (hl.sub hu).finish.1.sliced)
  have hm : TendsCAt ∞ l (fun i y => loc (gi i) (si i) (pi i) (ti i, y))
      (fun y => loc g s p (t, y)) x :=
    (((tendsCAt_const hs).prodMk
      ((tendsCAt_id.prodMk (tendsCAt_const hp)).prodMk (tendsCAt_const ht))).andThen hc).fst
  have hv := (hm.fderiv_right (m := ∞) le_rfl).tendsto_apply hx
  have ha : Tendsto (fun i => tx (si i) (xi i)) l (𝓝 (tx s x)) :=
    ((txCLE 3).continuous.tendsto _).comp (hs.prodMk_nhds hx)
  have hb := (hg (tx s x) hs').tendsto_apply ha
  filter_upwards [hs.eventually (isOpen_wide.mem_nhds hs'), ht.eventually (isOpen_wide.mem_nhds ht'),
    hb.eventually (eventually_eventually_nhds.mpr hn),
    (tendsto_id.prodMk (hs.prodMk_nhds ((hx.prodMk_nhds hp).prodMk_nhds ht))).eventually he,
    (tendsto_const_nhds.sub hv).norm.eventually (gt_mem_nhds hd)] with i h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

def panel : Set (ℝ × ℝ × V 3) :=
  Icc (-1) 2 ×ˢ Icc (-1) 2 ×ˢ Metric.closedBall 0 (1 / 2)

def Block (g : Met) (τ : ℝ) (p : V 3) : Prop :=
  ∀ z ∈ panel, Clear g (z.1 * τ) (z.2.1 * τ) z.2.2 p

lemma Block.stable (h : Block g τ p)
    (hw : ∀ᶠ i in l, Wide (gi i)) (hg : TendsCOn ∞ l gi g (slab wide))
    {τi : ι → ℝ} {pi : ι → V 3} (ht : Tendsto τi l (𝓝 τ)) (hp : Tendsto pi l (𝓝 p)) :
    ∀ᶠ i in l, Block (gi i) (τi i) (pi i) := by
  have hc : IsCompact panel :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall ..))
  apply eventually_forall_compact hc
  intro z hz
  have b := tendsto_snd (f := l) (g := 𝓝 z)
  exact (h z hz).stable (l := l ×ˢ 𝓝 z) (gi := fun y => gi y.1)
    ((tendsto_fst (f := l)).eventually hw) (fun y hy => (hg y hy).reindex tendsto_fst)
    (b.fst_nhds.mul (ht.comp tendsto_fst)) (b.snd_nhds.fst_nhds.mul (ht.comp tendsto_fst))
    b.snd_nhds.snd_nhds (hp.comp tendsto_fst)

lemma seed_ne : seed ≠ 0 := by simp [seed]

lemma start (hw : Wide g) (hg : ∀ x, Strong (g (tx 0 x))) : Block g 0 seed := by
  intro z _
  rw [mul_zero, mul_zero]
  generalize z.2.2 = x
  have hs : 0 ∈ wide := by norm_num [wide]
  have hh := (hg x).self_of_nhds (hw.symm _ hs)
  refine ⟨hs, hs, hg x, lives_refl ⟨wide_regular hw hs hh.toSliced, seed_ne⟩, ?_⟩
  simp [loc, ContinuousLinearMap.one_def]

lemma Block.clear (h : Block g τ p)
    (hs : s ∈ window τ) (ht : t ∈ window τ) (x : V 3) :
    Clear g s t (reduce x) p := by
  have hτ := pos_of_mem_window hs
  have mem {u} (hu : u ∈ window τ) : u / τ ∈ Icc (-1) 2 :=
    ⟨(le_div_iff₀ hτ).mpr (by simpa using hu.1.le), (div_le_iff₀ hτ).mpr hu.2.le⟩
  simpa only [div_mul_cancel₀ _ hτ.ne'] using
    h (s / τ, t / τ, reduce x) ⟨mem hs, mem ht, mem_closedBall_zero_iff.mpr (norm_reduce_le x)⟩

lemma Block.sub (h : Block g τ p) : window τ ⊆ wide :=
  fun _ hs => (h.clear hs hs 0).1

lemma Block.good (h : Block g τ p) (hw : Wide g) (z : V 4) (hz : z ∈ slab (window τ)) :
    Good (g z) := by
  have hs : Strong (g (reduce4 z)) := (h.clear hz hz (sp z)).2.2.1
  rw [hw.per.reduce4 (h.sub hz)] at hs
  exact hs.self_of_nhds (hw.symm z (h.sub hz))

lemma Block.torus (h : Block g τ p) (hw : Wide g) : Torus (window τ) g :=
  ⟨ordConnected_Ioo, fun hz => wide_regular hw (h.sub hz) (h.good hw _ hz).toSliced, hw.per.mono h.sub⟩

lemma Block.chart (h : Block g τ p) (hw : Wide g)
    (hs : s ∈ window τ) (hp : p ≠ 0) : Chart (window τ) s (loc g s p) := by
  have ht := h.torus hw
  have sh {t} (hu : t ∈ window τ) (x n) :
      loc g s p (t, x + latt n) = loc g s p (t, x) + latt n :=
    congrArg Prod.fst (ht.ray_add hs hu x hp n)
  refine ⟨isOpen_window, isPreconnected_Ioo, hs, by simp [loc], ?_, sh, ?_⟩
  · intro t hu x
    have hl : Lives g s (x, p) t := ht.lives hs hu hp
    have hc := hl.cd (k := ∞) (by simp) (by simp)
      (fun r hr => wide_cd hw (wide_interval (h.sub hs) (h.sub hu) hr _))
    exact (hc.comp (t, x) (contDiffAt_const.prodMk
      ((contDiffAt_snd.prodMk contDiffAt_const).prodMk contDiffAt_fst))).fst
  · intro t hu x
    obtain ⟨n, hn⟩ := exists_reduce x
    have hd := (h.clear hs hu x).2.2.2.2.le
    rw [hn, ← fderiv_comp_add_right, show (fun y => loc g s p (t, y + latt n)) =
      (fun y => loc g s p (t, y) + latt n) from funext (fun _ => sh hu _ n), fderiv_add_const] at hd
    exact hd

/-- By contact, the phase has the ray covector as its gradient. -/
lemma plane_cov (hc : Chart (window τ) s (loc g s p))
    {z : V 4} (hz : z ∈ slab (window τ))
    (hl : Lives g s (foot (loc g s p) z, p) (z 0)) :
    grad (plane (loc g s p) p) z = cov g (z 0) (ray g s (foot (loc g s p) z, p) (z 0)) := by
  let f := foot (loc g s p)
  have hf : DifferentiableAt ℝ f z := (hc.foot_cd hz).differentiableAt (by simp)
  have hi : (fun y => event g s (f y, p) (time y)) =ᶠ[𝓝 z] id :=
    (show ∀ᶠ y in 𝓝 z, y ∈ slab (window τ) from hc.slab_nhds hz).mono fun _ hy => hc.point_foot hy
  let D := (dotProductBilin ℝ ℝ p).toContinuousLinearMap
  have hd : HasFDerivAt (plane (loc g s p) p) (D ∘L fderiv ℝ f z) z :=
    D.hasFDerivAt.comp z hf.hasFDerivAt
  funext i
  let u : V 4 := Pi.single i 1
  have a := Lives.contact_comp (x := z) (s := fun _ => s) (e := fun y => (f y, p)) (t := time) hl
    (differentiableAt_const _) (hf.prodMk (differentiableAt_const _)) time.differentiableAt u
  rw [hi.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, fderiv_fun_const,
    Pi.zero_apply, zero_apply, (hf.hasFDerivAt.prodMk (hasFDerivAt_const ..)).fderiv,
    dot_tx_zero, cov, cov, sp_wav] at a
  change fderiv ℝ _ z u = _
  rw [hd.fderiv]
  exact a.symm.trans ((dotProduct_single _ 1 i).trans (mul_one _))

lemma timed_wav (h : Sliced G) (hp : p ≠ 0) :
    timed (G⁻¹ *ᵥ wav G p) = tang G p := by
  change (aff G p)⁻¹ • _ = _
  rw [raise_wav h hp, inv_smul_smul₀ (aff_neg h hp).ne]

lemma Block.front (h : Block g τ p) (hw : Wide g)
    (hs : s ∈ window τ) (hp : p ≠ 0) : Front (window τ) s g p (loc g s p) := by
  let Y := loc g s p
  have hc := h.chart hw hs hp
  have hl {t} (ht : t ∈ window τ) (x) : Lives g s (x, p) t := (h.torus hw).lives hs ht hp
  have eq (z) (hz : z ∈ slab (window τ)) :
      grad (plane Y p) z = wav (g z) (ray g s (foot Y z, p) (z 0)).2 := by
    refine (plane_cov hc hz (hl hz _)).trans ?_
    change wav (g (point Y (z 0) (foot Y z))) _ = _
    rw [hc.point_foot hz]
  have w (z) (hz : z ∈ slab (window τ)) : Wav (g z) (grad (plane Y p) z) :=
    eq z hz ▸ wav_spec (h.good hw z hz).toSliced (hl hz _).finish.2
  refine ⟨hc, fun z hz => (w z hz).null, fun z hz => (w z hz).neg, ?_⟩
  intro t ht x
  rw [rayVec, eq _ (point_mem ht x), hc.foot_point ht, show point Y t x 0 = t from rfl,
    timed_wav (G := g (point Y t x)) (hl ht x).finish.1.sliced (hl ht x).finish.2]
  exact (hl ht x).base_deriv

lemma Block.vary (h : Block g τ p) (hw : Wide g)
    {τi : ι → ℝ} {pi : ι → V 3} (ht : Tendsto τi l (𝓝 τ)) (hp : Tendsto pi l (𝓝 p)) :
    ∀ᶠ i in l, Block g (τi i) (pi i) :=
  h.stable (.of_forall (fun _ => hw)) (fun _ hz => (wide_cd hw hz).tendsCAt) ht hp

lemma Block.rich (h : Block g τ seed) (hw : Wide g) : Rich τ g := by
  intro s hs
  filter_upwards [h.vary hw tendsto_const_nhds tendsto_id, eventually_ne_nhds seed_ne]
    with p hp hn using ⟨_, hp.front hw hs hn⟩

lemma small_time (hw : Wide g) (hg : ∀ x, Strong (g (tx 0 x))) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), Block g τ seed :=
  (start hw hg).vary hw (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds

lemma final_tubes : ∀ᶠ τ in 𝓝[>] (0 : ℝ), NearFlat
    (fun g => (Sheet 100 τ g → HasTubes τ g) ∧ (Zone.Optical 100 τ g → HasDeepTubes τ g)) := by
  have hm : Wide mink := ⟨contDiffOn_const, PerOn.const _, fun _ _ => isSymm_eta _⟩
  have he : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ≤ 1 / 100 := nhdsWithin_le_nhds (ge_mem_nhds (by norm_num))
  filter_upwards [small_time hm (fun _ => strong_eta), he] with τ h ht
  intro ι l gi hw hg
  filter_upwards [h.stable hw hg tendsto_const_nhds tendsto_const_nhds, hw]
    with i h hw using hasTubes ht hw (h.good hw) (h.rich hw)

lemma sp_ν : sp ν = seed := by
  ext i
  fin_cases i <;> simp [sp_apply, ν, seed]

lemma slice (z : V 4) (hz : z 0 = 0) : seed ⬝ᵥ sp z = depth z := by
  rw [depth, hz, zero_add, seed, single_dotProduct, one_mul]
  rfl

lemma local_eikonal (hg0 : g 0 = eta 4)
    (hg : ∀ᶠ z in 𝓝 0, Sliced (g z) ∧ ContDiffAt ℝ ∞ g z ∧
      (depth z = 0 → bil (g z)⁻¹ ν ν = 0)) :
    ∃ φ : V 4 → ℝ, grad φ 0 = ν ∧ ∀ᶠ z in 𝓝 0,
      ContDiffAt ℝ ∞ φ z ∧ bil (g z)⁻¹ (grad φ z) (grad φ z) = 0 ∧
        Real.sign (φ z) = Real.sign (depth z) := by
  -- Extend periodically and prepare a plane phase with data depth.
  have hs : ∀ᶠ z in 𝓝 0, Strong (g z) :=
    hg.self_of_nhds.2.1.continuousAt.eventually
      (eventually_eventually_nhds.mpr (hg0.symm ▸ strong_eta))
  obtain ⟨f, hp, hc, hf, he⟩ := exists_contDiff_periodic_local_id4 (hg.and hs)
  let m := g ∘ f
  have hm : Wide m :=
    ⟨fun z _ => ((hf z).1.2.1.comp z hc.contDiffAt).contDiffWithinAt,
      (hp.comp g).mono (subset_univ _), fun z _ => (hf z).1.1.isSymm⟩
  have eq : m =ᶠ[𝓝 0] g := he.mono (fun _ => congrArg g)
  obtain ⟨τ, hb, ht⟩ := ((small_time hm (fun x => (hf _).2)).and eventually_mem_nhdsWithin).exists
  have h := hb.front hm (zero_mem_window ht) seed_ne
  let Y := loc m 0 seed
  let φ := plane Y seed
  have hz : (0 : V 4) ∈ slab (window τ) := h.mem
  have w (z) (hz : z ∈ slab (window τ)) : Wav (m z) (grad φ z) :=
    ⟨h.null z hz, h.neg z hz⟩
  -- Compare with the null sheet.
  have hsheet : ∀ᶠ z in 𝓝 0, depth z = 0 → bil (m z)⁻¹ ν ν = 0 := by
    filter_upwards [eq, hg] with z e hg
    rw [e]; exact hg.2.2
  have hsign : ∀ᶠ z in 𝓝 0, Real.sign (φ z) = Real.sign (depth z) := by
    apply sign (g := m)
    filter_upwards [hsheet, h.slab_nhds hz] with z hs hz
    refine ⟨hb.good hm z hz, hs, (h.plane_cd hz seed).differentiableAt (by simp), w z hz, fun e => ?_⟩
    rw [← slice z e, ← h.foot_start e]
    rfl
  refine ⟨φ, ?_, ?_⟩
  · have ha := hb.good hm 0 hz
    have hv : Wav (m 0) ν := ⟨hsheet.self_of_nhds (zero_add _), ha.neg⟩
    have hp : sp (grad φ 0) = seed := plane_start h
    exact ((w 0 hz).eq ha.toSliced).trans
      ((congrArg _ (hp.trans sp_ν.symm)).trans (hv.eq ha.toSliced).symm)
  filter_upwards [h.slab_nhds hz, hsign, eq] with z hz hs e
  rw [← e]
  exact ⟨h.plane_cd hz seed, (w z hz).null, hs⟩

end Ray
end

public section

namespace Zone

theorem provideTubeAPI : TubeAPI where
  tubes := Ray.final_tubes.mono fun _ h _ _ _ hw hg => (h hw hg).mono fun _ => And.left

theorem provideTubePlusAPI : TubePlusAPI where
  deep := Ray.final_tubes.mono fun _ h _ _ _ hw hg => (h hw hg).mono fun _ => And.right
  eikonal := Ray.local_eikonal

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.Zone.provideTubeAPI SmoothBranching.Future.Zone.provideTubePlusAPI

end Zone

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
