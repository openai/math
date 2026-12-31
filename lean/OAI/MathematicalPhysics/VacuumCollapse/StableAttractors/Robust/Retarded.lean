module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Route
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Retarded.Ratio -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import Mathlib.MeasureTheory.Function.Jacobian -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec.Result -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustDelay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra

-- internal

/-!
# Stabilization energies by retarded estimates

[V] L: polynomial wave estimates for stabilization.
`route_gains` packages both the period and the long-strip estimates
(`BothGains`). Inputs:
* `Presented` (output of K under the stabilization geometry).
* The surgery route: short nonvertex patches and supported long-strip
  pieces have access to packet mending. Also periodicity, crude
  coefficient bounds (possibly polynomial), and metric compactness.

We work with the wave equation in pulled coordinates (`Pinned.eqn`).
`Robust.Costs` and `Robust.Stitch` provide basic energy, switch to/from estimates
with lab tensor components and handle stitching (a "first bad time"
argument). Thus we may work with a retarded estimate on a short patch
(with good estimates strictly before), or on a long strip where the
support restriction applies.

`Robust.Ratio` poses the retarded problem on an opening, on completely
arbitrary trial fields. Is its propagation cost polynomial? If not,
extract a dual witness (the same device used for nodes will also
handle the surgery argument, which provides an approximate inverse
rather than estimates on propagated solutions). Smooth interior
sources suffice for testing this witness; estimates can be weighted.
In mending cases, surgery against such a smooth test excludes the
witness. Thus `Ratio` reduces stabilization to a local criterion around
nodes only.

Here we pay for node patches:

1. Abstractly transfer a would-be dual to axis coordinates on a
   small window with standard lead time. We can use any weights
   with polynomial variation, so choose the exact pullback weight
   giving the norm `D` on the image (the norm on full axis spacetime
   pays for this; tests supported in the image pay exactly this).
   To turn the dual into a `Witness`,
   we also have to handle its testing on *tame* sources. Introduce
   a `Proxy`: for such tests we get a retarded trial with moderate
   cost solving up to negligible errors. Thus if witnesses are
   excluded and we have the proxy, we can pay.
   See `Through.Chart.witness`, `Through.Chart.patch`.
2. At each node of the job in the first period (so a vertex),
   use the L4–6 analysis via the lens interface to exclude witnesses
   for the relevant node operator. Check agreement with our operator
   on a sufficiently small patch (stay in the core; no feedback,
   coordinate shift is identity). On this patch, in addition,
   our operator coincides with the lab operator of K. Also prepare a
   cutoff here for transferring tests. See `test`, `Clear.base_op`,
   `Clear.lab_op`, `Spot`.
3. For the proxy, the key input is the pins from K: on tame targets
   with certain support restrictions, we have approximate solutions
   of moderate cost (`pins`, `Reply`; for transferring tests see
   `Soft`, `Spot.cut`, `target`). They need not vanish through our
   standard lead time: we show how to ramp them.
   In fact they are negligible through a very short buffer after that
   lead (`Reply.early`):
   * the lead still precedes the possible first bad time, giving
     polynomial costs up to that buffer;
   * the source is still negligible there by flatness (`Soft.flat`);
   * the cited estimate `through_negl` handles the FIR terms and gives
     the pointwise negligible first jet.

   Thus after cutting off the past (ramping in that buffer at moderate
   cost), we have the required trial with negligible error on the node
   patch. See `Reply.bridge`, `proxy`.

Throughout, “axis” coordinates are the local coordinates of the
node analysis, via `a.localize` for the node's `Axis`. Be aware of
terminology: in part 1 we call our energy-estimate coordinates “lab”
to contrast with the axis ones. In the application these are pulled
coordinates; on the node patch these agree with actual lab coordinates
(used by the pins in part 3).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

-- begin internal

section
namespace Retarded
open scoped Dominance Source.Config
open Set Filter
open scoped Topology

open Wave Wave.Energy Aug ER Focus MeasureTheory
open scoped Accelerate FastAdditive

/-! ## 1. Abstract criterion to pay for a patch -/

namespace Through

section Ordinary
variable {k : ℝ}

/-- Lab-to-axis L² density factor. -/
def jac (a : Axis) (x : Space) :=
  Real.sqrt |(fderiv ℝ a.localize x).det|

def cost (k : ℝ) (x : Space) := Real.sqrt (R k x)

/-- Weight giving exactly the pullback of the axis force cost. -/
def lab (a : Axis) (k : ℝ) (x : Space) := jac a x * cost k (a.localize x)

lemma cost_cts : Continuous (cost k) := by
  unfold cost R
  dsimp only
  fun_prop (disch := intro; positivity)

lemma cost_bounds (hk : 1 < k) (x : Space) : k⁻¹ ≤ cost k x ∧ cost k x ≤ 1 := by
  let s := ∑ i, (X.tail x i)^2
  have hs : 0 ≤ s := by unfold s; positivity
  have h := inv_pos.mpr (zero_lt_one.trans hk)
  have q := inv_lt_one_of_one_lt₀ hk
  have le : k⁻¹^2 ≤ k⁻¹ := by rw [pow_two]; exact mul_le_of_le_one_left h.le q.le
  have sq := le.trans q.le
  have p := add_pos_of_pos_of_nonneg one_pos hs
  have lo : k⁻¹^2 ≤ (s+k⁻¹^2)/(1+s) := by
    rw [le_div_iff₀ p, mul_add, mul_one, add_comm]
    exact add_le_add_left (mul_le_of_le_one_left hs sq) _
  have hi : (s+k⁻¹^2)/(1+s) ≤ 1 :=
    (div_le_one p).mpr ((add_le_add le_rfl sq).trans_eq (add_comm ..))
  exact ⟨Real.le_sqrt_of_sq_le (le.trans (Real.le_sqrt_of_sq_le lo)),
    Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hi)⟩

structure Chart (a : Axis) (G : Space → Mat 4) (S : Set Space) : Prop where
  compact : IsCompact S
  good : ∀ x ∈ S, a.GoodAt G (x 0)

variable {a : Axis} {G : Space → Mat 4} {S W : Set Space} {x : Space}

lemma jac_cts (h : a.GoodAt G (x 0)) : ContinuousAt (jac a) x :=
  ((ContinuousLinearMap.continuous_det.continuousAt.comp
    ((h.localize_reg.fderiv_right (m := 0) (by simp)).continuousAt)).abs).sqrt

lemma jac_pos (h : a.GoodAt G (x 0)) : 0 < jac a x := by
  apply Real.sqrt_pos_of_pos
  rw [abs_pos, fderiv_det_eq]
  exact Mat.det_ne_of_left_inv h.jac_pair

namespace Chart

variable (h : Chart a G S)
include h

lemma cts : ContinuousOn a.localize S :=
  fun _ hx => (h.good _ hx).localize_reg.continuousAt.continuousWithinAt

lemma jacBound : ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ k, 1 < k → ∀ x ∈ S,
    lab a k x ∈ Icc (A * k⁻¹) B := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · exact ⟨1, 0, one_pos, le_rfl, by simp⟩
  have c : ContinuousOn (jac a) S := fun _ hx =>
    (jac_cts (h.good _ hx)).continuousWithinAt
  obtain ⟨y, hy, hlo⟩ := h.compact.exists_isMinOn hn c
  obtain ⟨z, hz, hhi⟩ := h.compact.exists_isMaxOn hn c
  refine ⟨_, _, jac_pos (h.good _ hy), (jac_pos (h.good _ hz)).le, fun k hk x hx => ?_⟩
  have p := (jac_pos (h.good _ hx)).le
  obtain ⟨lo, hi⟩ := cost_bounds hk (a.localize x)
  exact ⟨mul_le_mul (hlo hx) lo (by positivity) p,
    le_trans (mul_le_of_le_one_right p hi) (hhi hx)⟩

lemma charge (hw : Area W) (hs : closure W ⊆ S) (hk : 1 < k) : Charge (lab a k) W :=
  ⟨hw, (show ContinuousOn (jac a) (closure W) from fun _ hx =>
    (jac_cts (h.good _ (hs hx))).continuousWithinAt).mul
    (cost_cts.comp_continuousOn (h.cts.mono hs)), fun _ hx =>
    mul_pos (jac_pos (h.good _ (hs hx))) ((show 0 < k⁻¹ by positivity).trans_le (cost_bounds hk _).1)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hw : Area W) (hs : closure W ⊆ S)
include hw hs

/-- Exact pullback. No integrability caveats needed for this equality. -/
lemma weight (f : Space → E) : wn (lab a k) W (f ∘ a.localize) =
    wn (cost k) (a.localize '' W) f := by
  have b : ∀ x ∈ W, a.GoodAt G (x 0) := fun x hx => h.good x (hs (subset_closure hx))
  have l : LeftInvOn a.lab a.localize W := fun _ hx => (b _ hx).lab_localize
  unfold wn norm2
  congr 1
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hw.meas
    (fun x hx => ((b x hx).localize_reg.diff le_top).hasFDerivAt.hasFDerivWithinAt) l.injOn]
  simp [lab, jac, norm_smul, mul_pow, mul_assoc]

variable {f : Space → E}

lemma waveCost (hc : Continuous f) (hp : HasCompactSupport f) :
    wn (lab a k) W (f ∘ a.localize) ≤ D k f := by
  rw [h.weight hw hs]
  exact norm2_restrict_le ((cost_cts.smul hc).memLp_of_hasCompactSupport (hp.smul_left)) _

lemma waveRaw (hc : Continuous f) (hp : HasCompactSupport f) (hk : 1 < k) :
    wn (lab a k) W (f ∘ a.localize) ≤ n2 f :=
  (h.waveCost hw hs hc hp).trans (norm2_mono (hc.memLp_of_hasCompactSupport hp) fun x => by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cost_bounds hk x).2)

/-- Transfer back the other way: construct an axis test pulling back to
a chosen lab test. Time preservation makes this easy; no cutoff needed. -/
lemma back {r : ℝ} (hf : Cpt f) (hp : tsupport f ⊆ W)
    (ht : ∀ x ∈ tsupport f, r < x 0) :
    ∃ g, Cpt g ∧ RP r g ∧ EqOn (g ∘ a.localize) f (closure W) ∧
      D k g = wn (lab a k) W f := by
  let U := a.localize '' tsupport f
  have hs' : tsupport f ⊆ S := hp.trans (subset_closure.trans hs)
  have compact : IsCompact U := hf.supp.image_of_continuousOn (h.cts.mono hs')
  let g := f ∘ a.lab
  have sup : Function.support g ⊆ U := by
    intro x hx
    have hy : a.lab x ∈ tsupport f := subset_tsupport f hx
    have ha := h.good _ (hs' hy)
    rw [a.lab_time] at ha
    exact ⟨_, hy, ha.localize_lab⟩
  have sub : tsupport g ⊆ U := closure_minimal sup compact.isClosed
  have eq : EqOn (g ∘ a.localize) f (closure W) := fun _ hx =>
    congrArg f (h.good _ (hs hx)).lab_localize
  refine ⟨g, ⟨contDiff_of_tsupport ?_, compact.of_isClosed_subset
    (isClosed_tsupport _) sub⟩, ?_, eq, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := sub hx
    have ha : a.GoodAt G (a.localize y 0) := by
      rw [a.localize_time]; exact h.good _ (hs' hy)
    exact hf.smooth.contDiffAt.comp _ ha.lab_reg
  · intro x hx; by_contra hne
    exact hx.not_gt (by simpa [a.lab_time] using ht _ (subset_tsupport f hne))
  · rw [← wn_congr hw.meas (eq.mono subset_closure), h.weight hw hs]
    symm
    unfold wn D n2 norm2
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hz : g x = 0 := by
        by_contra hne
        exact hx (image_mono hp (sup hne))
      simp [hz])

omit hw hs

def total (f : Space → E) (x : Space) := ‖f x‖ + ∑ i, ‖pd i f x‖

omit h in
lemma total_n (hf : Cpt f) :
    Continuous (total f) ∧ HasCompactSupport (total f) ∧ n2 (total f) ≤ nH1 f := by
  have pc (i) : Continuous (pd i f) := continuous_iff_continuousAt.mpr fun _ =>
    (CAt.pd (k := ⊤) (l := ⊤) hf.smooth.contDiffAt i le_top).continuousAt
  have ps (i) : HasCompactSupport (pd i f) := hf.supp.fderiv_apply ℝ _
  have sc : Continuous (fun x => ∑ i, ‖pd i f x‖) :=
    continuous_finsetSum _ (fun _ _ => (pc _).norm)
  have ss : HasCompactSupport (fun x => ∑ i, ‖pd i f x‖) := by
    rw [← Finset.sum_fn]
    exact HasCompactSupport.finset_sum fun i _ => (ps i).norm
  refine ⟨hf.smooth.continuous.norm.add sc, hf.supp.norm.add ss, ?_⟩
  exact (norm2_add_le' (hf.smooth.continuous.memLp_of_hasCompactSupport hf.supp).norm
    (sc.memLp_of_hasCompactSupport ss)).trans (add_le_add norm2_norm.le (by
      simpa using (norm2_sum_le' (μ := volume) (s := Finset.univ) fun i _ =>
        ((pc i).memLp_of_hasCompactSupport (ps i)).norm)))

/-- For the dual Wave test we need the first jet of the pullback. The
axis H¹ norm controls our local weighted energy uniformly. -/
lemma first_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (W : Set Space), Area W → closure W ⊆ S →
    ∀ k, 1 < k → ∀ u : TenF, Cpt u →
      wn (lab a k) W (first (u ∘ a.localize)) ≤ M * nH1 u := by
  let A (x) (i j : Fin 4) := Axes.coord j (pd i a.localize x)
  obtain ⟨B, b⟩ := h.compact.exists_bound_of_continuousOn (f := A)
    (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (Axes.coord j).continuous.comp_continuousOn (fun _ hx =>
        ((h.good _ hx).localize_reg.pd (l := ⊤) i le_top).continuousAt.continuousWithinAt))
  let M := max 1 B
  have mp : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  refine ⟨M, mp, fun W hw hs k hk u hu => ?_⟩
  obtain ⟨c, s, n⟩ := total_n hu
  apply le_trans _ (mul_le_mul_of_nonneg_left ((h.waveRaw hw hs c s hk).trans n) mp)
  refine (h.charge hw hs hk).scale (c.comp_continuousOn (h.cts.mono hs)) mp ?_
  intro x hx
  have hx' := hs (subset_closure hx)
  have hs : 0 ≤ ∑ j, ‖pd j u (a.localize x)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have htot := add_nonneg (norm_nonneg (u (a.localize x))) hs
  rw [Function.comp_apply, total, Real.norm_of_nonneg htot,
    pi_norm_le_iff_of_nonneg (mul_nonneg mp htot), mul_add]
  rintro (_ | i)
  · exact le_add_of_le_of_nonneg
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)) (mul_nonneg mp hs)
  · apply le_add_of_nonneg_of_le (mul_nonneg mp (norm_nonneg _))
    rw [first_some, Function.comp_def,
      pd_comp i (hu.smooth.differentiable (by simp) _)
        ((h.good _ hx').localize_reg.diff le_top), Finset.mul_sum]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_le_pi_norm (A x i) j).trans ((norm_le_pi_norm (A x) i).trans
      ((b x hx').trans (le_max_right ..)))

variable {r : ℝ}

omit h in
lemma earlier (ht : x 0 ≤ r) : ∃ᶠ y in 𝓝 x, y 0 < r := by
  have m : x ∈ closure {y : Space | y 0 < r} :=
    (isOpenMap_eval (X := fun _ : Fin 4 => ℝ) 0).preimage_closure_subset_closure_preimage (s := Iio r)
      (show x 0 ∈ closure (Iio r) by rwa [closure_Iio])
  exact mem_closure_iff_frequently.mp m

omit h in
lemma rp_jet {f : TenF} (hz : RP r f) (hf : CAt 2 f x) (ht : x 0 ≤ r) :
    first f x = 0 := by
  apply tendsto_nhds_unique_of_frequently_eq (first_reg (n := 1) hf).continuousAt tendsto_const_nhds
  refine (earlier ht).mono fun y hy => ?_
  have h : f =ᶠ[𝓝 y] 0 := ((continuous_apply 0).continuousAt.eventually
    (gt_mem_nhds hy)).mono fun _ h => hz _ h.le
  exact (first_congr h).trans (first_zero _)

include hs in
lemma start {u : TenF} (hu : Cpt u) (hz : RP r u) : Start r W (u ∘ a.localize) := by
  have reg : COn 2 (u ∘ a.localize) (closure W) := fun _ hx =>
    (hu.smooth.contDiffAt.comp _ (h.good _ (hs hx)).localize_reg).of_le (WithTop.coe_le_coe.mpr le_top)
  have rp : RP r (u ∘ a.localize) := fun _ ht => hz _ (by rwa [a.localize_time])
  exact ⟨reg, fun _ hx ht => rp_jet rp (reg _ hx) ht.le⟩

/-- Push the functional to axis forces (by testing pullbacks). -/
def shift (a : Axis) (φ : Functional) : Functional where
  toFun g := φ (g ∘ a.localize)
  map_add' _ _ := φ.map_add _ _
  map_smul' _ _ := φ.map_smul _ _

include hs in
lemma attest {φ : Functional} {p : Eqn} {t ε : ℝ}
    (hok : DeskOK p r t W (lab a k))
    (hd : Dual p r W (lab a k) ε φ) :
    ∃ g, Cpt g ∧ RP r g ∧ D k g ≤ 1 ∧ 1/2 ≤ shift a φ g := by
  obtain ⟨f, hf, hp, hn, ha⟩ := hd.attest
  have ht (x) (hx : x ∈ tsupport f) : r < x 0 := by
    by_contra! hx'
    obtain ⟨y, hy, hw⟩ := ((earlier hx').and_eventually
      (mem_interior_iff_mem_nhds.mp (hp hx))).exists
    exact hy.not_ge (closure_strip hok.opening.window (subset_closure hw)).1
  obtain ⟨g, hg, hr, eq, he⟩ := h.back (k := k) hok.charge.toArea hs hf
    (hp.trans interior_subset) ht
  exact ⟨g, hg, hr, he.le.trans hn,
    ha.trans (hd.localize hok.charge.meas eq.symm).le⟩

omit h in
lemma nonempty {φ : Functional} {p : Eqn} {w ε} (hd : Dual p r W w ε φ) :
    (closure W).Nonempty := by
  obtain ⟨g, -, s, -, l⟩ := hd.attest
  have : g ≠ 0 := by rintro rfl; rw [map_zero] at l; norm_num at l
  obtain ⟨x, hx⟩ := Function.support_nonempty_iff.mpr this
  exact ⟨x, subset_closure (interior_subset (s (subset_tsupport g hx)))⟩

include hs in
lemma peak (hk : 1 < k) (hw : Area W) (hn : (closure W).Nonempty)
    {B : ℝ} (hb : 0 ≤ B) (hh : ∀ x ∈ S, lab a k x ≤ B)
    (hf : ContinuousOn f (closure W)) :
    ∃ x ∈ closure W, wn (lab a k) W f ≤
      (B * norm2 (volume.restrict S) (fun _ => (1 : ℝ))) * ‖f x‖ := by
  obtain ⟨x, hx, xm⟩ := hw.compact.exists_isMaxOn hn hf.norm
  refine ⟨x, hx, ?_⟩
  have c := h.charge hw hs hk
  apply (c.bounds hf hb (a := 0) (fun y hy =>
    ⟨(c.pos _ (subset_closure hy)).le, hh _ (hs (subset_closure hy))⟩)).2.trans
  rw [mul_assoc, mul_comm (norm2 _ _) ‖f x‖]
  gcongr
  have ar : Area S := ⟨h.compact.measurableSet, h.compact.closure⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (norm2_mono_measure
    (Measure.restrict_mono (subset_closure.trans hs) le_rfl)
    (ar.mem continuousOn_const)) (norm_nonneg _))
  exact norm2_le_mul_ae (norm_nonneg _) (hw.mem continuousOn_const)
    ((ae_restrict_mem hw.meas).mono fun _ hy => by simpa using xm (subset_closure hy))

end Chart

end Ordinary

variable {K : Scale} {p : ℋ Eqn} {a : Axis} {r : ℝ}
  {G : Space → Mat 4} {S : Set Space} {t : ℋ ℝ} {W : ℋ (Set Space)}
  {ε : ℋ ℝ} {φ : ℋ Functional}

/-- Can produce a lab-coordinate retarded solution, up to negligible
error, for all tame sources in the axis chart. -/
def Proxy (K : Scale) (p : ℋ Eqn) (a : Axis) (r : ℝ) (S : Set Space) : Prop :=
  ∀ f : ℋ TenF, Ev (Cpt f) → Ev (RP r f) →
    (∀ w, ∀ x : ℋ Space, K.Bd 0 (pds w f x)) →
    ∃ v : ℋ TenF, Ev (∀ W, Start r W v) ∧
      ∀ x : ℋ Space, Ev (x ∈ S) →
        K.Modt (first v x) ∧ K.Negl (residual p v x - f (a.localize x))

namespace Chart

variable (h : Chart a G S)
  (hok : Ev (DeskOK p r t W (lab a K.val)))
  (hs : Ev (closure W ⊆ S))
  (he : K.Negl ε) (hd : Ev (Dual p r W (lab a K.val) ε φ))

include h hok hs he hd

/-- Testing a proxy response is cheap and its error doesn't matter. -/
lemma tame {f v : ℋ TenF} (hf : Ev (Cpt f)) (hv : Ev (Start r W v))
    (herr : ∀ x : ℋ Space, Ev (x ∈ closure W) →
      K.Modt (first v x) ∧ K.Negl (residual p v x - f (a.localize x))) :
    K.Negl (shift a φ f) := by
  obtain ⟨A, B, -, hb, hbnd⟩ := h.jacBound
  let M := B * norm2 (volume.restrict S) (fun _ => (1 : ℝ))
  have ineq : Ev (∃ x y, x ∈ closure W ∧ y ∈ closure W ∧
      ‖shift a φ f‖ ≤ ‖ε‖ * (M * ‖first v x‖) +
        M * ‖residual p v y - f (a.localize y)‖) := by
    evt [hok, hs, hd, hf, hv] with hok hs hd hf hv
    have hsub := (hv.res hok.cts).sub
      (hf.smooth.continuous.comp_continuousOn (h.cts.mono hs))
    have bnd := fun x hx => (hbnd _ K.one_lt x hx).2
    obtain ⟨x, hx, bx⟩ := h.peak hs K.one_lt hok.charge.toArea (nonempty hd) hb bnd hv.fst
    obtain ⟨y, hy, by'⟩ := h.peak hs K.one_lt hok.charge.toArea (nonempty hd) hb bnd hsub
    refine ⟨x, y, hx, hy, ?_⟩
    change |φ (f ∘ a.localize)| ≤ _
    rw [← sub_sub_self (φ (residual p v)) (φ (f ∘ a.localize)), ← map_sub]
    exact (abs_sub _ _).trans (add_le_add ((hd.wave v hv).trans
      (mul_le_mul (le_abs_self _) bx (wn_nn ..) (abs_nonneg _)))
      ((hd.bound _ hsub).trans by'))
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp ineq
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp hx
  have hx := (herr x (hy.mono And.left)).1
  have hz := (herr y (hy.mono fun h => h.2.1)).2
  have high := hy.mono (fun h => h.2.2)
  dominance only [he, high, hx, hz]

variable {P : ℋ (TenF → TenF)}

/-- A bad dual would push to a forbidden witness. Here `S` is the
chart patch, `W` the window, `T` the focus test neighborhood in axis coordinates. -/
lemma witness {T : Set Space} (hm : Ev (MapsTo a.localize (closure W) T))
    (hop : Ev (∀ u, Cpt u → EqOn (P u ∘ a.localize)
      (residual p (u ∘ a.localize)) S))
    (proxy : Proxy K p a r S) :
    Witness K P r T (shift a φ) := by
  constructor
  · evt [hok, hd, hm] with hok hd hm
    exact fun f g he => hd.localize hok.charge.meas (he.comp_right hm)
  · evt [hok, hs, hd] with hok hs hd
    exact fun f hc hp => (hd.bound _ (hc.comp_continuousOn (h.cts.mono hs))).trans
      (h.waveCost hok.charge.toArea hs hc hp)
  · simp only [← Ev.and_iff]
    apply (Ev.exists_iff (r := fun f => Cpt f ∧ RP r f ∧ D K.val f ≤ 1 ∧ 1/2 ≤ shift a φ f)).mp
    evt [hok, hs, hd] with hok hs hd
    exact h.attest hs hok hd
  · intro u hu hz hn
    obtain ⟨M, -, hM⟩ := h.first_bound
    have hw := he.norm.mul_modt ((K.const_bd M).modt.mul hn)
    refine fun b => (hw b).mono_left ?_
    evt [hu, hz, hok, hs, hd, hop] with hu hz hok hs hd hop
    change |φ (P u ∘ a.localize)| ≤ _
    rw [hd.localize hok.charge.meas ((hop _ hu).mono hs)]
    apply le_trans _ (le_abs_self _)
    exact (hd.wave _ (h.start hs hu hz)).trans (mul_le_mul (le_abs_self _)
      (hM _ hok.charge.toArea hs _ K.one_lt _ hu) (wn_nn ..) (abs_nonneg _))
  · intro f hf hz hn
    obtain ⟨v, hv, herr⟩ := proxy _ hf hz hn
    refine h.tame hok hs he hd hf (hv.mono fun hv => hv _) (fun x hx => herr x ?_)
    evt [hx, hs] with hx hs
    exact hs hx

omit hok hs he hd

/-- Pay for a patch if we have the proxy and witnesses are locally excluded. -/
lemma patch {s : Stage} {z : Space} (hz : S ∈ 𝓝 z) (ht : 0 < z 0)
    (hc : Charged K s p)
    (hn : NoWitnessNear K P (a.localize z))
    (hop : Ev (∀ u, Cpt u → EqOn (P u ∘ a.localize)
      (residual p (u ∘ a.localize)) S))
    (proxy : ∀ r ∈ Ioo 0 (z 0), Proxy K p a r S) :
    Patch K s p z := by
  obtain ⟨b, hb, nw⟩ := hn
  let T := Metric.closedBall (a.localize z) b
  have hpre : a.localize ⁻¹' T ∈ 𝓝 z :=
    (h.good _ (mem_of_mem_nhds hz)).localize_reg.continuousAt
      (Metric.closedBall_mem_nhds _ hb)
  obtain ⟨d, hd, hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hz hpre)
  let δ := min (z 0) (min b d)
  let D := Metric.closedBall z δ
  have hδ : δ ≤ z 0 ∧ δ ≤ b ∧ δ ≤ d := by simp only [← le_min_iff]; exact le_rfl
  have hin : D ⊆ S ∩ (a.localize ⁻¹' T) :=
    (Metric.closedBall_subset_closedBall hδ.2.2).trans hd'
  refine ⟨δ, lt_min ht (lt_min hb hd), fun r t _ hr hlow ht' W ho hw u hu => ?_⟩
  have rp : 0 < r := (sub_nonneg.mpr hδ.1).trans_lt hlow
  have rq := hr.resolve_left rp.ne'
  have ws := hw.mono fun hw => (hw.trans inter_subset_right).trans (hin.trans inter_subset_left)
  rw [a.localize_time] at nw
  specialize nw r ((sub_le_sub_left hδ.2.1 _).trans_lt hlow) rq
  have hok : Ev (DeskOK p r t W (lab a K.val)) := by
    obtain ⟨M, -, hi⟩ := hc
    evt [hi, ho, ht', hw, ws] with hi ho ht hw ws
    exact ⟨ht.1, ho, ⟨M, hi.toBudget.mono (hw.trans inter_subset_left)⟩,
      h.charge (area_of_window ho.window) ws K.one_lt⟩
  obtain ⟨A, B, hA, hB, bd⟩ := h.jacBound
  refine wins (a := A * K.val⁻¹) (b := B) hok ?_ ?_ ?_ hu
  · evt [ws] with ws
    exact ⟨mul_pos hA (inv_pos.mpr K.pos), hB,
      fun x hx => bd _ K.one_lt _ (ws (subset_closure hx))⟩
  · exact ((K.const_bd (B/A)).modt.mul K.val_mag.1.modt).congr
      (Ev.all (by intro; simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc]))
  · rintro ⟨ε, φ, he, hd⟩
    refine nw _ (h.witness hok ws he hd ?_ hop (proxy _ ⟨rp, rq⟩))
    evt [hw] with hw
    exact fun x hx => (hin (hw hx).2).2

end Chart

end Through

variable {c : Source.Config}

/-! ## 2. The node patch -/

section Local

variable [c.Ready] {p b : Play c} {x : Space}

/-- Points where the coordinates are unchanged and lab channel feedback
is off (via `Mist`). Here `p` is the perturbed and `b` the base play. -/
structure Clear (b p : Play c) (x : Space) : Prop where
  stage : p.toStage = b.toStage
  good : Rechart p
  domain : x ∈ p.D
  phi : p.phi =ᶠ[𝓝 x] id
  base : b.phi =ᶠ[𝓝 x] id
  mist : b.law.Mist x

namespace Clear

variable (h : Clear b p x)
include h

omit [c.Ready] in
lemma quiet : p.law.Mist x := by
  rw [h.stage]; exact h.mist

omit [c.Ready] in
lemma data : p.ice.data x = b.ice.data x := by
  have he : p.frozen.data =ᶠ[𝓝 x] b.frozen.data := by
    filter_upwards [h.quiet.ev, h.mist.ev] with y h1 h2
    rw [Play.frozen, Play.frozen, h1.data, h2.data, h.stage]
  have eq : p.frozen.data ∘ p.phi =ᶠ[𝓝 x] b.frozen.data ∘ p.phi := by
    filter_upwards [he, h.phi] with y he' hy
    simp only [Function.comp_apply, hy]; exact he'
  have e := h.phi.trans h.base.symm
  have ea : p.ice.a =ᶠ[𝓝 x] b.ice.a := by
    filter_upwards [eq, e.eventuallyEq_nhds] with y hy ey
    have ay : p.frozen.a (p.phi y) = b.frozen.a (p.phi y) := congrArg Data.a hy
    change pullAux _ _ _ = pullAux _ _ _
    exact congr(Raw.aux
      $(pullCov_congr ey (congrArg Raw.z ay))
      $(pullConn_congr ey (congrArg Raw.conn ay))
      $(pullVec_congr ey (congrArg Raw.T ay))
      $(pullCov_congr ey (congrArg Raw.b ay)))
  have lam : p.frozen.lam (p.phi x) = b.frozen.lam (p.phi x) :=
    congrArg Data.lam eq.self_of_nhds
  exact Frozen.data_congr_at ea
    (lam.trans (congrArg _ e.self_of_nhds)) (pullTen_congr e (congrArg Data.f eq.self_of_nhds))

lemma base_op (u) (hu : CAt 2 u x) :
    b.ice.linF p.pull u x = residual (Pinned.eqn p) u x :=
  (Frozen.linF_congr_at .rfl h.data.symm .rfl).trans (p.ice.linF_eq_acc (h.good.pulledTime h.domain) hu)

omit [c.Ready] in
lemma fixed : p.phi x = x := h.phi.self_of_nhds

omit [c.Ready] in
lemma lab {I : Set ℝ} (ht : x 0 ∈ I) : x ∈ p.lab I :=
  ⟨_, ⟨h.domain, ht⟩, h.fixed⟩

lemma lab_op (u) (hu : CAt 2 u x) :
    p.law.linF p.g u x = residual (Pinned.eqn p) u x := by
  have act_id : ∀ᶠ y in 𝓝 x, ∀ w, act (jacP p y) w = w := by
    filter_upwards [h.phi.eventuallyEq_nhds] with y e w
    rw [act, ← pullSym_apply, jacP]
    rw [jac_congr e, jac_id, pullSym_one]
  have hv : mulAct (jacP p) (u ∘ p.phi) =ᶠ[𝓝 x] u := by
    filter_upwards [act_id, h.phi] with y eq e
    rw [mulAct, eq, Function.comp_apply, e, id_eq]
  have hu' : CAt 2 u (p.phi x) := by rwa [h.fixed]
  rw [← residual_congr _ hv, h.good.forward_lab h.domain hu',
    act_id.self_of_nhds, h.fixed, h.quiet.linF]
  exact Frozen.linF_congr_at .rfl (h.quiet.data _).symm .rfl

end Clear
end Local

variable {j : Job c} {v : j.Venue} {K : Scale} {p : ℋ (Play c)} {i : j.Id}

section Presentation

variable (h : Presented v K p)
include h

lemma clock (i : j.Id) : j.tv i ∈ Ioo 0 j.root.L := by
  have p := h.guard.toSound
  have ht : 0 < v.T := by linarith only [p.pos, p.narrow]
  exact ⟨ht.trans (h.guard.inside i),
    (lt_add_of_pos_right _ ht).trans ((h.guard.hi i).trans (h.guard.end_hi i))⟩

lemma is_vertex {z : Space} (hz : z ∈ j.nodes) (ht : z 0 ∈ Icc 0 j.root.L) :
    ∃ i, z = j.vertex i := by
  obtain ⟨i, n, hn⟩ := Presented.node_echo hz
  have he := j.echo_time n z
  rw [hn, Job.vertex, Axis.pos_time] at he
  obtain ⟨h0, h1⟩ := clock h i
  have hp := h0.trans h1
  have hn1 : (-1 : ℝ) < n :=
    (mul_lt_mul_iff_left₀ hp).mp (by linarith only [he, h0, ht.2])
  have hn2 : (n : ℝ) < 1 :=
    (mul_lt_mul_iff_left₀ hp).mp (by linarith only [he, h1, ht.1])
  norm_cast at hn1 hn2
  exact ⟨i, by rwa [show n = 0 by omega, j.echo_zero] at hn⟩

/-- The node operator in the axis coordinates, for the witness test. -/
def op (j : Job c) (p : Play c) (i : j.Id) (u : TenF) : TenF :=
  j.base.ice.linF p.pull (u ∘ (j.beam i).a.localize) ∘ (j.beam i).a.lab

variable [c.Ready] (ho : j.order = 1)
include ho

lemma test (i : j.Id) :
    NoWitnessNear K (op j p i) ((j.beam i).a.localize (j.vertex i)) := by
  obtain ⟨U, r, hx, hs⟩ := h.lens ho i
  rw [Job.vertex, Axis.localize_pos]
  apply hs.noWitnessNear hx (h.vertex_good i)
  filter_upwards [mem_interior_iff_mem_nhds.mp
    (h.nodes_inside (Presented.vertex_node i))] with y hy
  have ice := CAt.pi_iff.mp (h.base_ice_reg hy)
  exact ⟨CAt.pi_iff.mpr (fun i => ice (.a i)), ice .lam, CAt.pi_iff.mpr (fun i => ice (.f i))⟩

lemma mist {x} (hx : x ∈ v.cores) : j.base.law.Mist x := by
  obtain ⟨d, -, hc⟩ := h.guard.channels
  apply hc.mist_repeated h.house.settings.noScale
  intro n
  have hy := (v.echo_cores n).mpr hx
  exact not_not_intro ⟨_, hy, h.phi_core ho h.baseCharts hy⟩

lemma clear :
    Ev (∀ x ∈ j.D.wedge ∩ interior v.cores, Clear j.base p x) := by
  evt [rechart h.polyBase, h.polyBase.stage] with rc stage
  intro x hx
  exact ⟨stage, rc, stage.symm ▸ hx.1, h.phi_core_germ ho rc.solves.charts hx.2,
    h.phi_core_germ ho h.baseCharts hx.2, mist h ho (interior_subset hx.2)⟩

omit [c.Ready] in
lemma ray_ne {x} (hx : x ∈ v.cores) : x ≠ j.base.ray (x 0) := by
  intro e
  have e' : x = X.cons (x 0) Cyl.focus := by
    apply Function.LeftInverse.injective h.baseCharts.psi_phi
    rw [h.phi_core ho h.baseCharts hx]
    exact e
  have ht : X.tail x = Cyl.focus := by rw [e', X.tail_cons]
  have small : ‖Cyl.focus‖ ≤ 0.01 := by
    rw [← ht]
    exact (norm_le_len _).trans (h.core_small ho hx)
  have big : 0.25 ≤ ‖Cyl.focus‖ := (le_abs_self _).trans (norm_le_pi_norm Cyl.focus 0)
  exact (by norm_num : (0.01:ℝ) < 0.25).not_ge (big.trans small)

/-- Setup at a vertex: a good small patch `S`, and a cutoff supported
in a slightly larger region and staying away from the protected ray. -/
structure Spot (i : j.Id) (p : ℋ (Play c)) (S : Set Space) (χ : Space → ℝ) : Prop where
  chart : Through.Chart (j.beam i).a j.G S
  time : ∀ x ∈ S, x 0 ∈ Ioo 0 j.root.L
  near : S ∈ 𝓝 (j.vertex i)
  clear : Ev (∀ x ∈ S, Clear j.base p x)
  smooth : Cpt χ
  full : EqOn χ 1 S
  chart' : ∀ x ∈ tsupport χ, (j.beam i).a.GoodAt j.G (x 0)
  ray : ∃ d > 0, ∀ x ∈ tsupport χ, d < dist x (j.base.ray (x 0))

lemma spot (i : j.Id) : ∃ S χ, Spot i p S χ := by
  let z := j.vertex i
  have hz : z ∈ j.nodes := Presented.vertex_node i
  have ht : z 0 = j.tv i := (j.beam i).a.pos_time _
  let g (x : Space) := dist x (j.base.ray (x 0))
  have gc : Continuous g := continuous_id.dist
    ((continuous_iff_continuousAt.mpr (fun t => (h.baseCharts.ray_reg t).continuousAt)).comp
      (continuous_apply _))
  obtain ⟨d, d0, hd⟩ := exists_between (show 0 < g z from
    dist_pos.mpr (ray_ne h ho (interior_subset (h.nodes_core hz))))
  have time := (continuous_apply 0).continuousAt (x := z)
  rw [ContinuousAt, ht] at time
  have nh : ∀ᶠ x in 𝓝 z, x ∈ j.D.wedge ∩ interior v.cores ∧ x 0 ∈ Ioo 0 j.root.L ∧
      (j.beam i).a.GoodAt j.G (x 0) ∧ d < g x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (h.nodes_inside hz),
      isOpen_interior.mem_nhds (h.nodes_core hz), time (isOpen_Ioo.mem_nhds (clock h i)),
      time.eventually (h.vertex_good i).near, gc.continuousAt (Ioi_mem_nhds hd)]
      with x x1 x2 xt xg xd
    exact ⟨⟨x1, x2⟩, xt, xg, xd⟩
  obtain ⟨r, r0, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nh
  let b : ContDiffBump z := ⟨r/2, r, half_pos r0, half_lt_self r0⟩
  let S := Metric.closedBall z (r/2)
  have sub : S ⊆ _ := Metric.closedBall_subset_closedBall (half_le_self r0.le)
  have ts : tsupport (⇑b) ⊆ Metric.closedBall z r := by rw [b.tsupport_eq]
  exact ⟨S, b, ⟨isCompact_closedBall .., fun _ hx => (hs (sub hx)).2.2.1⟩,
    fun _ hx => (hs (sub hx)).2.1, Metric.closedBall_mem_nhds z (half_pos r0),
    (clear h ho).mono (fun hc x hx => hc x (hs (sub hx)).1),
    ⟨b.contDiff, b.hasCompactSupport⟩, fun _ hx => b.one_of_mem_closedBall hx,
    fun _ hx => (hs (ts hx)).2.2.1, d, d0, fun _ hx => (hs (ts hx)).2.2.2⟩

end Presentation

/-! ## 3. Flat targets and the pinned response -/

variable {S : Set Space} {χ : Space → ℝ} {r : ℝ} {f : ℋ TenF}

/-- A tame source with standard lead time. -/
structure Soft (K : Scale) (r : ℝ) (f : ℋ TenF) : Prop where
  reg : Ev (COn ⊤ f univ)
  rp : Ev (RP r f)
  sym : ∀ x : ℋ Space, K.g.Sym ⊤ f x 1 1

namespace Soft
open StableAttractors.Extensions
variable (h : Soft K r f)
include h

lemma diff : Soft K r (pd 0 f) := by
  refine ⟨h.reg.mono (fun hr x hx => (hr x hx).pd _ le_top), ?_, fun x => ?_⟩
  · evt [h.reg, h.rp] with hr hz
    intro x ht
    have jet := Through.Chart.rp_jet hz ((hr x trivial).lower le_top) ht
    rw [← first_some, jet]
    rfl
  · simpa using (h.sym x).pd (l := ⊤) 0 le_top

omit h in
lemma mvt {g : TenF} (hr : COn ⊤ g univ) (hz : RP r g)
    {x : Space} {d : ℝ} (hd : 0 ≤ d) (hx : x 0 ≤ r + d) :
    ∃ y : Space, y 0 ≤ r + d ∧ ‖g x‖ ≤ ‖pd 0 g y‖ * d := by
  let a := fun t => X.cons t (X.tail x)
  have hv (t) : HasDerivAt (g ∘ a) (pd 0 g (a t)) t :=
    ((hr _ trivial).diff le_top).along_time
  obtain ⟨t, ht, hm⟩ := mvt_uIcc_norm (a := x 0 - d) (b := x 0)
    (fun t _ => (hv t).hasDerivWithinAt)
  rw [uIcc_of_le (sub_le_self _ hd)] at ht
  have ez := hz (a (x 0 - d)) (by simpa [a] using sub_le_iff_le_add.mpr hx)
  rw [Function.comp_apply, Function.comp_apply, ez] at hm
  refine ⟨a t, by simpa [a] using ht.2.trans hx, ?_⟩
  rw [mul_comm]
  simpa [a, abs_of_nonneg hd] using hm

lemma decay (n : ℕ) {x : ℋ Space} (hx : Ev (x 0 ≤ r + K.val⁻¹)) :
    K.Bd (-n) (f x) := by
  induction n generalizing f x with
  | zero =>
    simp only [Nat.cast_zero, neg_zero]
    exact Scale.Bd.zero_iff.mpr (h.sym x).val
  | succ n ih =>
    have hi : Ev (∃ y : Space, y 0 ≤ r + K.val⁻¹ ∧ ‖f x‖ ≤ ‖pd 0 f y‖ * K.val⁻¹) := by
      evt [h.reg, h.rp, hx] with hr hz hx
      exact mvt hr hz (inv_nonneg.mpr K.pos.le) hx
    obtain ⟨y, hy⟩ := Ev.exists_iff.mp hi
    rw [Nat.cast_succ, neg_add]
    exact ((ih h.diff (hy.mono And.left)).norm.mul K.val_mag.inv.1).mono_left
      (hy.mono fun hy => hy.2.trans (le_abs_self _))

/-- Negligible also in the buffer, from vanishing and subpower smoothness
(by repeated MVT). -/
lemma flat {x : ℋ Space} (hx : Ev (x 0 ≤ r + K.val⁻¹)) : K.Negl (f x) := by
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  exact (h.decay n hx).mono (neg_le.mp hn.le)

omit h in
lemma test (hf : Ev (Cpt f)) (hz : Ev (RP r f))
    (hbd : ∀ w, ∀ x : ℋ Space, K.Bd 0 (pds w f x)) : Soft K r f := by
  refine ⟨hf.mono (fun hf _ _ => hf.smooth.contDiffAt), hz, fun x => ⟨?_, ?_⟩⟩
  · exact fun n _ => hf.mono fun hf => CAt.lower (k := ⊤) hf.smooth.contDiffAt le_top
  · intro w _ _
    simpa [Pi.one_def] using Scale.Bd.zero_iff.mp (hbd w x)

end Soft

namespace Spot

/-- Turn an axis test into a target data field agreeing on our patch. -/
def cut (i : j.Id) (χ : Space → ℝ) (f : TenF) : TenF :=
  fun x => χ x • f ((j.beam i).a.localize x)

lemma off {x : Space} (hx : x ∉ tsupport χ) (i : j.Id) (f : TenF) :
    cut i χ f =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  rw [cut, hy, Pi.zero_apply, zero_smul]

variable (h : Spot i p S χ)
include h

lemma soft (hf : Soft K r f) : Soft K r (cut i χ f) := by
  constructor
  · evt [hf.reg] with hr
    intro x _
    exact contDiffAt_smul_of_tsupport h.smooth.smooth.contDiffAt fun hx =>
      (hr _ trivial).comp _ (h.chart' _ hx).localize_reg
  · evt [hf.rp] with hz
    intro x hx
    rw [cut, hz _ (by rwa [Axis.localize_time]), smul_zero]
  · intro x
    by_cases hx : Ev (x ∈ tsupport χ)
    · obtain ⟨z, hz, hc⟩ := exists_cv_mem h.smooth.supp hx
      have h1 : K.g.Sym ⊤ χ x 1 1 :=
        (CvJet.fixed h.smooth.smooth.contDiffAt hc).sym.of_ordinary
      have h2 : K.g.Sym ⊤ (j.beam i).a.localize x 1 1 :=
        (CvJet.fixed (h.chart' _ hz).localize_reg hc).sym.of_ordinary
      simpa only [mul_one] using! h1.smul ((hf.sym _).comp h2.drift.fits_one)
    exact Gauge.Sym.zero.congr ((Ev.not_iff.mpr hx).mono fun hx => off hx i f)

lemma cut_eq (f : TenF) : EqOn (cut i χ f) (f ∘ (j.beam i).a.localize) S := by
  intro x hx
  simp [cut, h.full hx]

lemma safe :
    ∃ d > 0, ∀ (x : Space) (_ : dist x (j.base.ray (x 0)) ≤ d) (f : TenF),
      cut i χ f x = 0 := by
  obtain ⟨d, d0, hd⟩ := h.ray
  exact ⟨d, d0, fun x hx f => (off (fun hy => (hd x hy).not_ge hx) i f).self_of_nhds⟩

end Spot

def target (f : TenF) : Target := ⟨f, 0⟩

lemma target_force {q : Play c} (h : q.Solves) (f : TenF) :
    EqOn ((target f).force q) f (q.lab univ) := by
  intro x hx
  have ht := h.sol.ok.temporal x hx
  change f x + q.frozen.linF q.g 0 x = _
  rw [q.frozen.linF_eq_acc (h := 0) ht contDiffAt_const]
  change f x + residual (q.frozen.eWave q.g) 0 x = _
  rw [residual_zero, add_zero]

namespace Soft

lemma admissible (hf : Soft K r f) (hr : 0 ≤ r)
    (hs : ∃ d > 0, Ev (∀ x : Space, dist x (j.base.ray (x 0)) ≤ d → f x = 0)) :
    Admissible j K (target f) := by
  obtain ⟨d, d0, hd⟩ := hs
  refine ⟨?_, fun x => (hf.sym x).prodMk (Gauge.Sym.fixed 0), ?_, d, d0, ?_⟩
  · exact hf.reg.mono fun hr _ hx => (hr _ hx).prodMk (contDiffAt_const (c := 0))
  · exact hf.rp.mono fun hz x hx => Prod.ext (hz x (hx.trans hr)) rfl
  · exact hd.mono fun he x hx => Prod.ext (he x hx) rfl

end Soft

/-! ## The pinned response and early uniqueness -/

/-- Smooth enough and moderate; zero to the past; lab residual negligible. -/
structure Reply (K : Scale) (p : ℋ (Play c)) (f u : ℋ TenF) : Prop where
  reg : Ev (COn 2 u univ)
  mod_ : ∀ x : ℋ Space, CMod K 2 u x
  rp : Ev (RP 0 u)
  lab : ∀ x : ℋ Space, Ev (x ∈ p.lab univ) → K.Negl (p.law.linF p.g u x - f x)

lemma pins [c.Ready] (h : Presented v K p) (ha : Admissible j K (target f)) :
    ∃ u, Reply K p f u := by
  obtain ⟨y, hy⟩ := h.pins _ ha
  have hm : 2 ≤ 99*c.r/100 := by budget c []
  obtain ⟨e, ⟨b, hb, he⟩, hl⟩ := hy.lin
  refine ⟨y.g, ?_, fun x => ?_, hy.past.mono And.right, fun x hx a => ?_⟩
  · obtain ⟨_, -, hu⟩ := hy.metric
    evt [hu] with hu
    intro x _
    exact CAt.lower (k := ↑(99*c.r/100)) hu.reg.contDiffAt (by exact_mod_cast hm)
  · exact (mod_tail hy.metric x).lower hm
  · refine (hb a).mono_left ?_
    evt [hx, he, hl, h.approx.solves] with hx he hl hs
    have eq : p.law.linF p.g y.g x = (target f).force p x + e x := hl.1.wave hx
    rw [eq, target_force hs f hx, add_sub_cancel_left]
    exact (he.bound [] (Nat.zero_le _) x).trans (le_abs_self _)

variable {s : Stage} {q : ℝ}

/-- An earlier leading time has a standard margin before the node. -/
lemma energy_prefix [c.Ready] (hp : PolyBase K s p)
    (he : Earlier K s (Pinned.eqn p) q) (hq : q ≤ s.L)
    (hr : r < q) (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 r)) :
    ∃ C : ℋ ℝ, K.Modt C ∧ Ev (Estimate s.slice p.alignedEqn 0 t C) := by
  obtain ⟨b, hb, hc⟩ := exists_cv_mem isCompact_Icc ht
  have h0 := ht.mono And.left
  have hg := he t (ht.mono fun ht => ⟨ht.1, ht.2.trans (hr.le.trans hq)⟩)
    b (hb.2.trans_lt hr) hc 0 (h0.mono fun h0 => ⟨le_rfl, h0⟩)
  obtain ⟨C, hc, hw⟩ := ((change_gain hp h0).mpr hg).cost
  exact ⟨C, hc, hw.mono univ_cost.mp⟩

namespace Reply

variable {u : ℋ TenF} (h : Reply K p f u)
include h

/-- With earlier gains, a reply also has negligible jet through the buffer. -/
lemma early [c.Ready] (hp : PolyBase K s p)
    (he : Earlier K s (Pinned.eqn p) q) (hq : q ≤ s.L)
    (hr : r ∈ Ioo 0 q) (hf : Soft K r f) :
    ∀ x : ℋ Space, Ev (x ∈ p.lab (Icc 0 (r + K.val⁻¹))) → K.Negl (first u x) := by
  obtain ⟨r', hl, hm⟩ := exists_between hr.2
  have high : Ev (r + K.val⁻¹ ≤ r') := by
    evt [K.large (r'-r)⁻¹] with hk
    rw [← le_sub_iff_add_le', inv_le_comm₀ K.pos (sub_pos.mpr hl)]
    exact hk
  have low := Ev.all (p := 0 ≤ r + K.val⁻¹) (add_nonneg hr.1.le (inv_nonneg.mpr K.pos.le))
  refine through_negl (free := false) hp low ?_ (Amendment.refl ..) ?_
    (h.reg.mono fun hu x _ => hu x trivial) (fun x _ => (h.mod_ x).bound) ?_ ?_
  · evt [high, hp.stage] with ht eq
    constructor
    · rw [zero_add, eq]
      exact ht.trans (hm.le.trans hq)
    · exact fun _ => rfl
  · intro t ht
    apply energy_prefix hp he hq hm
    evt [ht, high] with ht hw
    exact ⟨ht.1, ht.2.trans hw⟩
  · intro x hx
    have hx := hx.mono fun hx => (Play.Charts.lab _).mp hx
    have lab := h.lab x (hx.mono fun hx => (Play.Charts.lab _).mpr ⟨hx.1, trivial⟩)
    exact (lab.add (hf.flat (hx.mono fun hx => hx.2.2))).congr (Ev.all (sub_add_cancel ..))
  · intro x hx
    apply Scale.Negl.zero.congr
    evt [h.reg, h.rp, hx] with hr hz hx
    exact (Through.Chart.rp_jet hz (hr x trivial)
      (le_of_eq ((Play.Charts.lab _).mp hx).2)).symm

omit h in
lemma ramp_price {L : Scale} (hl : L.Bd 0 K.val) (r : ℝ) (x : ℋ Space) :
    L.g.Sym 2 (ramp r K.val⁻¹) x 1 1 :=
  ramp_sym (by simp only [inv_inv]; exact Scale.Bd.zero_iff.mp hl) _ _ _

lemma ramp_mod (r : ℝ) (x : ℋ Space) :
    K.Modt (first (ramp r K.val⁻¹ • u) x) := by
  refine Scale.modt_iff.mpr fun L hl => Scale.Bd.zero_iff.mpr (first_dom ?_)
  have hm := (h.mod_ x).sym (Scale.Bd.zero_iff.mp hl)
  have hs := ((ramp_price hl r x).lower (show (1:ℕ∞) ≤ 2 by decide)).smul
    (hm.lower (by decide))
  simpa only [mul_one] using! hs

lemma ramp_res {x : ℋ Space} (r : ℝ) {a : ℋ Eqn}
    (ha : K.Modt (a x)) (hz : K.Negl (residual a u x))
    (hi : K.Negl (first u x)) :
    K.Negl (residual a (ramp r K.val⁻¹ • u) x) := by
  suffices hs : K.Negl (‖residual a (ramp r K.val⁻¹ • u) x‖ ^ 2) by
    dominance only [hs]
  have hh : K.Negl (‖residual a u x‖ ^ 2 + ‖first u x‖ ^ 2) := by dominance only [hz, hi]
  refine negl_lift hh fun L hl => ?_
  have e (a b : ℝ) : ‖a^2+b^2‖ = a^2+b^2 := Real.norm_of_nonneg (by positivity)
  simp only [e]
  exact mul_res_dom (ramp_price hl r x) (Scale.Bd.zero_iff.mp (ha.boost hl))
    (h.reg.mono fun hr => hr x trivial)

lemma ramp_start (r : ℝ) : Ev (∀ W, Start r W (ramp r K.val⁻¹ • u)) := by
  evt [h.reg] with hu
  intro W
  refine ⟨fun x _ => (ramp_reg _ _ 2).contDiffAt.smul (hu x trivial),
    fun x _ hx => ?_⟩
  have eq : (ramp r K.val⁻¹ • u) =ᶠ[𝓝 x] 0 := by
    filter_upwards [ramp_zero (inv_pos.mpr K.pos) hx.le] with y hy
    rw [Pi.smul_apply', hy, zero_smul, Pi.zero_apply]
  rw [first_congr eq, first_zero]

/-- Ramp such a reply to make it retarded, preserving negligible error
on the patch. While the ramp is active use that the jet is negligible:
the cutoff commutator only uses that jet. -/
lemma bridge [c.Ready] (hp : PolyBase K s p)
    (he : Earlier K s (Pinned.eqn p) q) (hq : q ≤ s.L)
    (hr : r ∈ Ioo 0 q) (hf : Soft K r f) {x : ℋ Space} {b : Play c}
    (hc : Ev (Clear b p x)) (ht : Ev (0 ≤ x 0))
    (ha : K.Modt (Pinned.eqn p x)) :
    K.Negl (residual (Pinned.eqn p) (ramp r K.val⁻¹ • u) x - f x) := by
  have hu : K.Negl (residual (Pinned.eqn p) u x - f x) := by
    apply (h.lab x (hc.mono fun hc => hc.lab trivial)).congr
    evt [hc, h.reg] with hc hu
    rw [hc.lab_op u (hu x trivial)]
  by_cases hx : Ev (x 0 ≤ r + K.val⁻¹)
  · have flat := hf.flat hx
    refine (h.ramp_res r ha ((hu.add flat).congr (Ev.all (sub_add_cancel ..)))
      (h.early hp he hq hr hf x ?_)).sub flat
    evt [hc, ht, hx] with hc ht hx
    exact hc.lab ⟨ht, hx⟩
  · apply hu.congr
    evt [Ev.not_iff.mpr hx] with hx
    have eq : (ramp r K.val⁻¹ • u) =ᶠ[𝓝 x] u := by
      filter_upwards [ramp_one (inv_pos.mpr K.pos) (le_of_not_ge hx)] with y hy
      rw [Pi.smul_apply', hy, one_smul]
    rw [residual_congr _ eq]

end Reply

lemma proxy [c.Ready] (h : Presented v K p) (hs : Spot i p S χ)
    (he : Earlier K j.base.toStage (Pinned.eqn p) (j.tv i))
    (hr : r ∈ Ioo 0 (j.tv i)) :
    Through.Proxy K (Pinned.eqn p) (j.beam i).a r S := by
  intro f hf hz hb
  have hf := hs.soft (Soft.test hf hz hb)
  obtain ⟨d, d0, hd⟩ := hs.safe
  obtain ⟨u, hu⟩ := pins h (hf.admissible hr.1.le
    ⟨d, d0, Ev.all (fun x hx => hd x hx f)⟩)
  refine ⟨_, hu.ramp_start r, fun x hx => ⟨hu.ramp_mod r x, ?_⟩⟩
  have hc : Ev (Clear j.base p x) := by
    evt [hs.clear, hx] with hc hx
    exact hc _ hx
  have hw : Ev (x ∈ j.base.D) := hc.mono fun hc => hc.stage ▸ hc.domain
  exact (hu.bridge h.polyBase he (clock h i).2.le hr hf hc
    (hx.mono fun hx => (hs.time _ hx).1.le)
    ((h.pin_mod hw).bound [] (Nat.zero_le _))).congr
    (hx.mono fun hx => congrArg (_ - ·) (hs.cut_eq f hx))

end Retarded
end

-- end internal

open Focus Aug

/-- Stabilization: both period and long-strip gains from access to surgery
and a presented order-one job. See the file docstring. -/
public theorem route_gains {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
    {K : Scale} {p : ℋ (Play c)}
    (h : Presented v K p) (ho : j.order = 1) (hr : Route j K (Pinned.eqn p)) :
    BothGains j K (Pinned.eqn p) := /-impl-/ open Retarded in by
  apply Routes.close hr
  intro z hz ht he
  obtain ⟨i, rfl⟩ := is_vertex h hz ht
  have hv : j.vertex i 0 = j.tv i := (j.beam i).a.pos_time _
  have h0 : 0 < j.vertex i 0 := hv.symm ▸ (clock h i).1
  obtain ⟨S, χ, hs⟩ := spot h ho i
  apply hs.chart.patch hs.near h0 hr.charged (test h ho i)
  · evt [hs.clear] with hc
    intro u hu x hx
    have ha := hs.chart.good x hx
    rw [op, Function.comp_apply, Function.comp_apply, ha.lab_localize]
    refine (hc x hx).base_op _ ?_
    exact CAt.lower (k := ⊤) (hu.smooth.contDiffAt.comp _ ha.localize_reg) le_top
  · rw [hv] at he ⊢
    exact fun _ => proxy h hs he

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
