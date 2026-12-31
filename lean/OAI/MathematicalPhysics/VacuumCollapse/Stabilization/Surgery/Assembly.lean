module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PRank
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Mc
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.MixedAPI
import Mathlib.Analysis.Convex.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.CycDensity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRenderFace
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Activation surgery at illuminated poles

We work throughout the surgery in the forward orientation.
The reverse dossier already gives our robust gain obstruction
(up to time reflection).

Around any success, the East setup now gives smooth charts for
the expanding-side obstruction and its quadratic response. The
illumination test there detects any matrix functional on some
phase/stress dyad; the Trial result therefore supplies our probes.

We can activate by `Gain.activate` and convert its output into
the form of the expanding spectral marker.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching

/-!
## Robust zeros and regular designs, including exact rows

The gain disk gives a continuous family of retraction inputs with
(a) a continuous obstruction near identity on that disk, and
(b) additional smooth readings ("marks") held exactly fixed, jointly
submersive among themselves but not yet with the obstruction.

Here we obtain a zero for both outputs after a regular perturbation.
We use `Rig.Probe.Regular` as in the mark surgery. We enlarge the design
disk by the mark directions, using approximate right inverses to get
robustness, so no derivative in the disk variables is required.
-/

section
open Stabilization.Branching
open Filter Set Metric
open scoped Topology NNReal SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {X M E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Data along the unperturbed gain disk. -/
structure Design (r : ℝ) (b : X → E) (f : E → M)
    (g : E → X) : Prop where
  pos : 0 < r
  continuous : ContinuousOn b (closedBall 0 r)
  exact_mark : ∀ x ∈ closedBall 0 r, f (b x) = 0
  smooth : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 f (b x)
  rank : ∀ x ∈ closedBall 0 r, Function.Surjective (fderiv ℝ f (b x))
  near : ∀ x ∈ closedBall 0 r, ‖x - g (b x)‖ < r
  continuous_g : ∀ x ∈ closedBall 0 r,
    ∀ᶠ e in 𝓝 (b x), ContinuousAt g e

namespace Design
open scoped SmoothBranching.RealLinear

variable {r : ℝ} {b : X → E} {f : E → M} {g : E → X}
variable (h : Design r b f g)

include h

private theorem lifts : ∃ L : X → M →L[ℝ] E, Continuous L ∧
    ∀ x ∈ closedBall 0 r, dist ((fderiv ℝ f (b x)).comp (L x)) (.id ℝ M) < 1/2 := by
  let K : Set X := closedBall 0 r
  let U := ball (ContinuousLinearMap.id ℝ M) (1/2)
  let T (x : X) := fderiv ℝ f (b x)
  let s (x : X) := {t : M →L[ℝ] E | x ∈ K → (T x).comp t ∈ U}
  have hs (x : X) : Convex ℝ (s x) := by
    intro a ha b hb c d hc hd e hx
    exact ((convex_ball ..).linear_preimage
      (ContinuousLinearMap.compL ℝ M E M (T x)).toLinearMap) (ha hx) (hb hx) hc hd e
  have hl (x : X) : ∃ t, ∀ᶠ y in 𝓝 x, t ∈ s y := by
    by_cases hx : x ∈ K
    · obtain ⟨t, ht⟩ := (T x).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (h.rank x hx))
      have hc : ContinuousWithinAt T K x :=
        ((h.smooth x hx).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt
          (h.continuous x hx)
      have hc' : ContinuousWithinAt (fun y => (T y).comp t) K x :=
        hc.clm_comp continuousWithinAt_const
      exact ⟨t, eventually_nhdsWithin_iff.mp
        (hc'.eventually (isOpen_ball.eventually_mem (ht ▸ mem_ball_self (by rlinear))))⟩
    · exact ⟨0, (isClosed_closedBall.isOpen_compl.eventually_mem hx).mono
        fun _ hy hm => (hy hm).elim⟩
  obtain ⟨L, hL⟩ := exists_continuous_forall_mem_convex_of_local_const hs hl
  exact ⟨L, L.continuous, hL⟩

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ M] in
private theorem mark_bound {x : X} (hx : x ∈ closedBall 0 r) {L : X → M →L[ℝ] E}
    (hc : Continuous L) (hl : dist ((fderiv ℝ f (b x)).comp (L x)) (.id ℝ M) < 1/2) :
    ∀ᶠ z in 𝓝[Prod.fst ⁻¹' closedBall 0 r] (x, 0),
      ‖z.2 - f (b z.1 + L z.1 z.2)‖ ≤ 3/4 * ‖z.2‖ := by
  let l := 𝓝[Prod.fst ⁻¹' closedBall 0 r] (x, (0 : M))
  have hx' : Tendsto Prod.fst l (𝓝[closedBall 0 r] x) :=
    continuous_fst.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ h' => h')
  have hb := (h.continuous x hx).tendsto.comp hx'
  have hd : Tendsto (fun z => b z.1 + L z.1 z.2) l (𝓝 (b x)) := by
    have hL : Tendsto (fun z => L z.1 z.2) l (𝓝 (L x 0)) :=
      ((hc.comp continuous_fst).clm_apply continuous_snd).continuousAt.continuousWithinAt
    simpa only [map_zero, add_zero, Function.comp_apply] using hb.add hL
  let T := fderiv ℝ f (b x)
  have ht : ∀ᶠ y in 𝓝 x, ‖T.comp (L y) - .id ℝ M‖ < 1/2 := by
    have c : Continuous (fun y => T.comp (L y)) := continuous_const.clm_comp hc
    exact ((c.sub continuous_const).norm.continuousAt).eventually
      (gt_mem_nhds (show ‖T.comp (L x) - .id ℝ M‖ < 1/2 by rwa [← dist_eq_norm]))
  let C := ‖L x‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have he : 0 < 1/4 / C := div_pos (by rlinear) hC
  have hc' : ∀ᶠ y in 𝓝 x, ‖L y‖ < C :=
    hc.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [((hd.prodMk_nhds hb).eventually
      (((h.smooth x hx).hasStrictFDerivAt one_ne_zero).isLittleO.bound he)),
    (hx'.mono_right nhdsWithin_le_nhds).eventually (ht.and hc'),
    hx'.eventually self_mem_nhdsWithin] with z hz hz' hz''
  let y := L z.1 z.2
  change ‖f (b z.1 + y) - f (b z.1) - T (b z.1 + y - b z.1)‖ ≤
    1/4/C * ‖b z.1 + y - b z.1‖ at hz
  rw [h.exact_mark _ hz'', sub_zero, add_sub_cancel_left] at hz
  have h₁ : ‖f (b z.1 + y) - T y‖ ≤ 1/4 * ‖z.2‖ := calc
    _ ≤ 1/4/C * ‖y‖ := hz
    _ ≤ 1/4/C * (C * ‖z.2‖) := mul_le_mul_of_nonneg_left
      ((L z.1).le_of_opNorm_le hz'.2.le _) he.le
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  have h₂ : ‖T y - z.2‖ ≤ 1/2 * ‖z.2‖ :=
    (T.comp (L z.1) - ContinuousLinearMap.id ℝ M).le_of_opNorm_le hz'.1.le _
  rw [norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (T y) _).trans
  exact (add_le_add h₁ h₂).trans (by rw [← add_mul, show (1:ℝ)/4+1/2=3/4 by rlinear])

omit h in
private theorem spread {Y : Type} [TopologicalSpace Y] {l : Filter Y} {p : Y → Prop}
    {y : Y} (hp : ∀ᶠ z in l ⊓ 𝓝 y, p z) :
    ∀ᶠ y' in 𝓝 y, ∀ᶠ z in l ⊓ 𝓝 y', p z := by
  obtain ⟨t, ht, u, hu, e⟩ := mem_inf_iff.mp hp
  exact (eventually_mem_nhds_iff.mpr hu).mono fun _ hu' =>
    mem_inf_iff.mpr ⟨t, ht, u, hu', e⟩

open SmoothBranching.Rig.Probe

/-- Enlarge to a product disk and preserve any local regular condition. -/
private theorem enlarge {P : (X × M) × E → Prop}
    (hp : ∀ x ∈ closedBall 0 r, ∀ᶠ z in Regular (X × M) E ⊓ 𝓝 ((x, 0), b x), P z) :
    ∃ s > 0, ∃ a : X × M → E,
      ContinuousOn a (closedBall 0 r ×ˢ closedBall 0 s) ∧
      ∀ w ∈ closedBall 0 r ×ˢ closedBall 0 s,
      ∀ᶠ z in Regular (X × M) E ⊓ 𝓝 (w, a w), P z ∧ ‖z.1.2 - f z.2‖ < s := by
  obtain ⟨L, hc, hL⟩ := h.lifts
  let K := closedBall (0 : X) r
  let S : Set (X × M) := Prod.fst ⁻¹' K
  let a (w : X × M) := b w.1 + L w.1 w.2
  have ha : ContinuousOn a S :=
    (h.continuous.comp continuous_fst.continuousOn (fun _ hw => hw)).add
      (((hc.comp continuous_fst).clm_apply continuous_snd).continuousOn)
  let Q (w : X × M) :=
    (∀ᶠ z in Regular (X × M) E ⊓ 𝓝 (w, a w), P z) ∧
    ContinuousAt f (a w) ∧ ‖w.2 - f (a w)‖ ≤ 3/4 * ‖w.2‖
  have hq (x) (hx : x ∈ K) : ∀ᶠ w in 𝓝[S] (x, 0), Q w := by
    have ha' : Tendsto a (𝓝[S] (x, 0)) (𝓝 (b x)) := by
      have eq : a (x, 0) = b x := by simp [a]
      rw [← eq]
      exact ha _ (show (x, 0) ∈ S from hx)
    have ht := (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ha'
    exact (ht.eventually (spread (hp x hx))).and
      ((ha'.eventually ((h.smooth x hx).eventually (by decide))).mono
        (fun _ hh => hh.continuousAt) |>.and (h.mark_bound hx hc (hL x hx)))
  have hq' : ∀ᶠ y in 𝓝 0, ∀ x ∈ K, (x, y) ∈ S → Q (x, y) :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun x hx =>
      continuous_swap.continuousAt.eventually (eventually_nhdsWithin_iff.mp (hq x hx))
  obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hq'
  refine ⟨s, hs, a, ha.mono (fun _ hw => hw.1), fun w hw => ?_⟩
  obtain ⟨hz, hc', hm⟩ : Q w := hsub hw.2 _ hw.1 hw.1
  have hn : ‖w.2‖ ≤ s := (dist_zero_right w.2) ▸ hw.2
  have hcont : ContinuousAt (fun z : (X × M) × E => ‖z.1.2 - f z.2‖) (w, a w) :=
    ((continuous_fst.snd).continuousAt.sub (hc'.comp (f := Prod.snd) continuous_snd.continuousAt)).norm
  exact hz.and ((hcont.eventually
    (gt_mem_nhds (show ‖w.2 - f (a w)‖ < s by rlinear [hm, hs, hn]))).filter_mono inf_le_right)

/-- Simultaneous zeros at regular designs, arbitrarily close to
some fixed root of the original obstruction. -/
theorem solve : ∃ x ∈ closedBall 0 r,
    g (b x) = 0 ∧
    ∃ᶠ z in Regular (X × M) E ⊓ 𝓝 ((x, 0), b x), (g z.2, f z.2) = 0 := by
  by_contra! hf
  let K := closedBall (0 : X) r
  let q e := (g e, f e)
  let P (z : (X × M) × E) := ContinuousAt q z.2 ∧ ‖z.1.1 - g z.2‖ < r ∧ q z.2 ≠ 0
  have hp (x) (hx : x ∈ K) :
      ∀ᶠ z in Regular (X × M) E ⊓ 𝓝 ((x, 0), b x), P z := by
    have cg := h.continuous_g x hx
    have cq : ∀ᶠ e in 𝓝 (b x), ContinuousAt q e :=
      (cg.and ((h.smooth x hx).eventually (by decide))).mono
        fun _ hh => hh.1.prodMk hh.2.continuousAt
    have cn : ContinuousAt (fun z : (X × M) × E => ‖z.1.1 - g z.2‖) ((x, 0), b x) :=
      (continuous_fst.fst.continuousAt.sub
        (cg.self_of_nhds.comp (f := Prod.snd) continuous_snd.continuousAt)).norm
    have ts : Tendsto Prod.snd (Regular (X × M) E ⊓ 𝓝 ((x, 0), b x)) (𝓝 (b x)) :=
      continuous_snd.continuousAt.mono_left inf_le_right
    refine (ts.eventually cq).and
      (((cn.eventually (gt_mem_nhds (h.near x hx))).filter_mono inf_le_right).and ?_)
    by_cases hz : g (b x) = 0
    · exact hf x hx hz
    · have ne : q (b x) ≠ 0 := fun he => hz (congrArg Prod.fst he)
      exact ts.eventually (cq.self_of_nhds.eventually (eventually_ne_nhds ne))
  obtain ⟨s, hs, a, ha, hP⟩ := h.enlarge hp
  let D : Set (X × M) := K ×ˢ closedBall 0 s
  have hc : IsCompact D := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  have hd : DenseRange (ContinuousLinearMap.id ℝ E) := denseRange_id
  obtain ⟨v, cv, hv⟩ := Regular.perturb hc ha hd
    (P := fun w t => P (w,t) ∧ ‖w.2 - f t‖ < s) hP
  have hq : ContinuousOn (q ∘ v) D := fun w hw =>
    ((hv w hw).1.1.comp (f := v) cv.continuousAt).continuousWithinAt
  have hm : MapsTo (fun w => w - q (v w)) D D := fun w hw =>
    ⟨mem_closedBall_zero_iff.mpr (hv w hw).1.2.1.le, mem_closedBall_zero_iff.mpr (hv w hw).2.le⟩
  obtain ⟨w, hw, he⟩ := schauder (s := D)
    ⟨(0,0), mem_closedBall_self h.pos.le, mem_closedBall_self hs.le⟩
    ((convex_closedBall ..).prod (convex_closedBall ..)) hc
    (continuousOn_id.sub hq) hm
  exact (hv w hw).1.2.2 (sub_eq_self.mp he)

end Design
end

section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching
open SmoothBranching.Render SmoothBranching.Cyl Filter Set
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## Pull back readings to retraction inputs

Translate between physical vacuum tangents and readings on an
open set, via the common retraction.
-/

section

variable {A M : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

open Retraction
variable {p n k : ℕ} {f : Tensor → A → M}
  {R : Tensor → Tensor} {F : Tensor × Tensor → Tensor}

def lower (h : n ≤ k) : Space p k × A →L[ℝ] Space p n × A :=
  (Cyc.lower h).prodMap (.id ℝ A)

theorem lower_pair (h : n ≤ k) (z : Space p k × A) :
    lower h z = (Cyc.lower h z.1, z.2) := rfl

theorem denseRange_lower (hp : 0 < p) (h : n ≤ k) :
    DenseRange (lower h (p := p) (A := A)) :=
  (Cyc.denseRange_lower hp h).prodMap denseRange_id

abbrev pull (R : Tensor → Tensor) (f : Tensor → A → M) (z : Space p n × A) : M :=
  f (R z.1.val) z.2

omit [NormedAddCommGroup M] [NormedSpace ℝ M] in
theorem pull_lower (h : n ≤ k) (z : Space p k × A) :
    pull R f (lower h z) = pull R f z := by
  rw [lower_pair]
  exact congrArg (fun t => f (R t) z.2) (Cyc.val_lower _ _)

theorem cd_read {e : Space p k × A} (h : n ≤ k)
    (hf : ContDiffAt ℝ 4 (cellRead f) (Cyc.lift p n e.1.val, e.2)) :
    ContDiffAt ℝ 4 (cellRead f) e := by
  have hf' : ContDiffAt ℝ 4 (cellRead f) (lower h e) := by
    rw [lower_pair, ← Cyc.lift_val (Cyc.lower h _), Cyc.val_lower]
    exact hf
  exact (hf'.comp e (lower (p := p) (A := A) h).contDiff.contDiffAt).congr_of_eventuallyEq
    (Eventually.of_forall fun z => congrArg (fun t => f t z.2) (Cyc.val_lower _ _).symm)

abbrev drop (R : Tensor → Tensor) (z : Space p (input n) × A) : Space p n × A :=
  (out p n R z.1, z.2)

namespace Retraction

variable {e : Space p (input n) × A}
variable (h : Retraction p n R F e.1.val)
include h

theorem cd_drop : ContDiffAt ℝ 4 (drop R) e :=
  (((h.near_space.self_of_nhds.through (show 4 < depth by decide)
    (Nat.add_sub_cancel ..).ge).1).comp e contDiffAt_fst).prodMk contDiffAt_snd

omit [NormedSpace ℝ A] in
theorem good : ∀ᶠ z in 𝓝 e,
    (drop R z).1.val = R z.1.val ∧ Render.Reg 2 p (drop R z).1.val :=
  continuous_fst.continuousAt.eventually h.near_out

omit [NormedSpace ℝ A] [NormedAddCommGroup M] [NormedSpace ℝ M] in
theorem agrees :
    pull R f =ᶠ[𝓝 e] cellRead f ∘ drop R :=
  h.good.mono fun z hz => congrArg (fun t => f t z.2) hz.1.symm

theorem cd_pull (hf : ContDiffAt ℝ 4 (cellRead f) (drop R e)) :
    ContDiffAt ℝ 4 (pull R f) e :=
  (hf.comp e h.cd_drop).congr_of_eventuallyEq h.agrees

omit [NormedSpace ℝ A] in
theorem value : (drop R e).1.val = e.1.val :=
  h.good.self_of_nhds.1.trans h.fixes

private theorem fixes_deriv (hn : 2 ≤ n) (v : Space p (input n) × A)
    (ht : CapTangent 2 p (input n) e.1.val v.1.val) :
    fderiv ℝ (drop R) e v = (Cyc.lower le_input v.1, v.2) := by
  let g (t : ℝ) := e + t • v
  have he : g 0 = e := by simp [g]
  have he' : (g 0).1.val = e.1.val := by rw [he]
  have hd : HasDerivAt g v 0 := by
    simpa only [g, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add e
  have hf : HasFDerivAt (drop R) (fderiv ℝ (drop R) e) (g 0) := by
    rw [he]
    exact (h.cd_drop.differentiableAt (by decide)).hasFDerivAt
  have hg : Tendsto (fun t => (g t).1) (𝓝 0) (𝓝 e.1) :=
    he ▸ hd.continuousAt.fst
  exact (hf.comp_hasDerivAt 0 hd).unique
    ((fixes_tangent (hn.trans le_input) (by decide) (Nat.add_sub_cancel ..).ge hd.fst
      (hg.eventually h.near_space) (he'.symm ▸ h.reg) (he'.symm ▸ ht)).prodMk hd.snd)

theorem surj_pull (hn : 2 ≤ n)
    (hf : ContDiffAt ℝ 4 (cellRead f) (drop R e))
    (hs : Spans p (input n) f e.1.val e.2) :
    Function.Surjective (fderiv ℝ (pull R f) e) := by
  have hd := hf.differentiableAt (by decide)
  rw [(h.agrees (f := f)).fderiv_eq, fderiv_comp e hd
    (h.cd_drop.differentiableAt (by decide))]
  intro y
  obtain ⟨v, u, ht, hy⟩ := hs y
  let v' := Cyc.of h.reg.hp ht.echo ht.isCd
  have hv : v'.val = v := Cyc.val_of ..
  refine ⟨(v', u), ?_⟩
  rw [ContinuousLinearMap.comp_apply, h.fixes_deriv hn (v', u) (hv.symm ▸ ht)]
  apply (read_line hd (Cyc.lower le_input v', u)).unique
  simp only [h.value, Cyc.val_lower, hv]
  exact hy

theorem cd_mark (hl : k ≤ n)
    (hf : ContDiffAt ℝ 4 (cellRead f) (Cyc.lift p k e.1.val, e.2)) :
    ContDiffAt ℝ 4 (cellRead f) (drop R e) :=
  cd_read hl (by rw [h.value]; exact hf)

theorem near_spans (hn : 2 ≤ n)
    (hf : ContDiffAt ℝ 4 (cellRead f) (drop R e)) :
    ∀ᶠ z in 𝓝 e, ∀ d : M → Space p (input n) × A,
      d 0 = z → DifferentiableAt ℝ d 0 →
      (∀ᶠ t in 𝓝 0, pull R f (d t) = t) →
      Spans p n f (drop R z).1.val z.2 := by
  filter_upwards [h.cd_drop.eventually (by decide),
    h.cd_drop.continuousAt.eventually (hf.eventually (by decide)),
    h.good.eventually_nhds] with z hz hf' hg
  rintro d rfl hd he
  refine span_disk (c := 0) (D := drop R ∘ d) hn (hf'.differentiableAt (by decide))
    ((hz.differentiableAt (by decide)).comp _ hd) ?_
  filter_upwards [he, hd.continuousAt.eventually hg] with t he hg
  rw [zero_add]
  exact ⟨(congrArg (fun x => f x (d t).2) hg.1).trans he, hg.2⟩

end Retraction

end

/-!
## Global surgery

A disk of regular vacua has submersive mark readings held exactly
fixed, and a continuous obstruction `G` with robust degree. At the
successful points of the disk we may have *local* obstruction and
quadratic measurements, smoother than `G`, with diagonal probes.

We combine:

* the common spacetime retraction (throughout the disk and across
  regularity levels);
* robust zeros (`Design`);
* regular-design surgery (`PRank`).

We get a successful point such that for **any** such local chart
we can move arbitrarily little, among high regularity vacua,
keeping the mark and local obstruction exact and achieving both
submersivity and room to prescribe the quadratic term.
-/

section

variable {A M : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

open SmoothBranching.Damping Stabilization.PRank Retraction Metric

variable {X : Type} [NormedAddCommGroup X]

/-- Gain design before the surgery. `f` is the vector of mark
readings. -/
structure Gain (p lo hi : ℕ) (b : X → Tensor) (a : X → A)
    (G : Tensor → X) (f : Tensor → A → M) : Prop where
  period : 0 < p
  low : coreLevel ≤ lo
  high : lo ≤ hi
  reg : ∀ x ∈ closedBall 0 1, Render.Reg 2 p (b x)
  cd : ∀ x ∈ closedBall 0 1, IsCd (input hi) (b x)
  damped : ∀ x ∈ closedBall 0 1, Damped (input hi) (b x)
  continuous : ContinuousOn (fun x => Cyc.lift p (input hi) (b x)) (closedBall 0 1)
  knobs : ContinuousOn a (closedBall 0 1)
  marked : ∀ x ∈ closedBall 0 1, Marked p lo hi f (b x) (a x)
  near : ∀ x ∈ closedBall 0 1, ‖x - G (b x)‖ < 1
  continuous_G : ∀ x ∈ closedBall 0 1,
    ∀ᶠ g in (Cyc.gauge p hi).around (b x),
      Tendsto G ((Cyc.gauge p hi).around g) (𝓝 (G g))

variable {p lo hi n d : ℕ}

/-- Local obstruction chart at one successful point, with probe property. -/
structure Chart (p lo hi n : ℕ) (G : Tensor → X) (f : Tensor → A → M)
    (D : Tensor → Lin d) (Q : Tensor → Quad d) (g : Tensor) (a : A) : Prop where
  smooth_D : Gauge.SmoothNear (Cyc.gauge p lo) Gauge.ofNorm 5 D g
  smooth_Q : Gauge.SmoothNear (Cyc.gauge p lo) Gauge.ofNorm 5 Q g
  symm : ∀ᶠ g' in (Cyc.gauge p lo).around g,
    ∀ x y, Q g' x y = Q g' y x
  zero : ∀ᶠ g' in (Cyc.gauge p hi).around g,
    Render.Reg 2 p g' → G g' = 0 → D g' = 0
  test {R F} : Retraction p lo R F g → ∀ r : Lin d →L[ℝ] ℝ, r ≠ 0 →
    ∃ y : V d →L[ℝ] ℝ, ∃ z : V d, r (y.smulRight z) ≠ 0 ∧
      ∀ m : M →L[ℝ] ℝ, Trial.Wins n (Cyc.gauge p (input lo)) g
        (fun e => m (f (R e) a)) (fun e => D (R e)) (fun e v => Q (R e) v v) y z

/-- Desired output in a local chart. -/
structure Achieved (p hi k : ℕ) (f : Tensor → A → M)
    (D : Tensor → Lin d) (Q : Tensor → Quad d) (g : Tensor) (a : A) : Prop where
  reg : Render.Reg 2 p g
  cd : IsCd hi g
  exact_marks : f g a = 0
  exact_D : D g = 0
  armed : Armed k (Q g)
  rank : Spans p hi (fun g' a' => (f g' a', D g')) g a

variable {G : Tensor → X} {f : Tensor → A → M}
  {R : Tensor → Tensor} {F : Tensor × Tensor → Tensor}

private theorem val_tendsto (g : Space p n) :
    Tendsto Cyc.val (𝓝 g) ((Cyc.gauge p n).around g.val) := by
  rw [← map_nhds]; exact le_rfl

private theorem low_two (hl : coreLevel ≤ lo) : 2 ≤ lo :=
  le_trans (by rw [coreLevel_eq, baseLevel_eq]; decide) hl

namespace Chart

variable {D : Tensor → Lin d} {Q : Tensor → Quad d}

private theorem read_chart {e : Space p lo × A}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : Tensor → E} (h : Gauge.SmoothNear (Cyc.gauge p lo) Gauge.ofNorm 5 d e.1.val) :
    ContDiffAt ℝ 4 (cellRead (fun g _ => d g)) e := by
  let L : Space p lo →ₗ[ℝ] Tensor := {
    toFun := Cyc.val
    map_add' := Cyc.val_add
    map_smul' := fun a v => v.val_smul a
  }
  have hs := h.pre (z := e.1) L Gauge.ofNorm_valid ⟨_, le_rfl⟩
    ⟨1, zero_le_one, fun y r hy => by rw [one_mul]; exact ⟨y.echo, y.norm_le.mp hy⟩⟩
  exact (hs.contDiffAt (k := 4) (by decide)).comp e contDiffAt_fst

private theorem rep {b : Trial.Space n → Tensor} (h : (Cyc.gauge p lo).CdAt 4 b 0) :
    ∃ c : Trial.Space n → Space p lo, ContDiffAt ℝ 4 c 0 ∧
      ∀ᶠ t in 𝓝 0, (c t).val = b t := by
  let := h.strong.normed
  let L : Space p lo ≃ₗᵢ[ℝ] h.strong.valid.Space := Cyc.spaceEquiv
  refine ⟨L.symm ∘ (h.strong.valid.up ∘ b),
    L.symm.contDiff.contDiffAt.comp 0 h.cd, ?_⟩
  filter_upwards [h.around] with t ht
  change (Cyc.spaceEquiv.symm (h.strong.valid.up (b t))).val = b t
  erw [Cyc.val_spaceEquiv_symm, Gauge.Valid.up, dite_eq_left ht]
  rfl

end Chart

private theorem tendsto_drop {e : Space p (input n) × A}
    (h : Retraction p n R F e.1.val) :
    Tendsto (fun z => R z.1.val) (𝓝 e) ((Cyc.gauge p n).around e.1.val) := by
  have ht := (val_tendsto _).comp h.cd_drop.continuousAt.fst.tendsto
  rw [h.value] at ht
  exact ht.congr' (h.good.mono fun _ => And.left)

namespace Chart

variable {D : Tensor → Lin d} {Q : Tensor → Quad d}

private theorem full {e : Space p (input lo) × A}
    (h : Chart p lo hi n G f D Q e.1.val e.2)
    (hm : Marked p lo hi f e.1.val e.2)
    (hl : coreLevel ≤ lo) (hh : lo ≤ hi)
    (hr : Retraction p lo R F e.1.val) :
    Full n (pull R f) (pull R (fun g _ => D g)) (pull R (fun g _ => Q g)) e := by
  have hc := hr.cd_mark (le_refl lo) (hm.smooth.of_le (by decide))
  have hd : ContDiffAt ℝ 4 (pull R (fun g _ => D g)) e :=
    hr.cd_pull (read_chart (hr.value.symm ▸ h.smooth_D))
  have hq : ContDiffAt ℝ 4 (pull R (fun g _ => Q g)) e :=
    hr.cd_pull (read_chart (hr.value.symm ▸ h.smooth_Q))
  refine ⟨hr.cd_pull hc, hr.surj_pull (low_two hl) hc (hm.rank.of_le (input_mono hh)),
    hd, hq, fun r hr' => ?_⟩
  obtain ⟨y, z, hz, test⟩ := h.test hr r hr'
  refine ⟨y, z, hz, fun m => PRank.test
    (m.contDiff.contDiffAt.comp e (hr.cd_pull hc)) hd hq
    ((tendsto_drop hr).eventually h.symm) (test m) ?_⟩
  intro b hb hcd
  obtain ⟨c, hc, he⟩ := rep hcd
  refine ⟨fun t => (c t, e.2), Prod.ext (Cyc.ext (he.self_of_nhds.trans hb)) rfl,
    hc.prodMk contDiffAt_const, ?_⟩
  filter_upwards [he] with t ht
  rw [← ht]
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

private theorem disk {e : Space p (input hi) × A}
    (h : Chart p lo hi n G f D Q e.1.val e.2)
    (hm : Marked p lo hi f e.1.val e.2)
    (hl : coreLevel ≤ lo) (hh : lo ≤ hi)
    (hr : Retraction p hi R F e.1.val) (k : ℕ) :
    ∀ᶠ z in 𝓝 e, Armed k (Q (R z.1.val)) →
      ∀ d' : M × Lin d → Space p (input hi) × A, d' 0 = z →
      DifferentiableAt ℝ d' 0 →
      (∀ᶠ t in 𝓝 0, pull R (fun g a => (f g a, D g)) (d' t) = t) →
      Achieved p hi k f D Q (R z.1.val) z.2 := by
  have hc : ContDiffAt ℝ 4 (cellRead (fun g a => (f g a, D g))) (drop R e) :=
    (hr.cd_mark hh (hm.smooth.of_le (by decide))).prodMk
      (hr.cd_mark hh (read_chart (by
        have eq : (Cyc.lift p lo e.1.val).val = e.1.val := by
          let v := Cyc.lower (hh.trans le_input) e.1
          rw [← show v.val = _ from Cyc.val_lower .., Cyc.lift_val]
        exact eq.symm ▸ h.smooth_D)))
  filter_upwards [hr.good, hr.near_spans ((low_two hl).trans hh) hc]
    with z hz hs hq d' e' hd he
  have he0 := he.self_of_nhds
  rw [e'] at he0
  exact ⟨hz.1 ▸ hz.2, hz.1 ▸ (drop R z).1.isCd,
    congrArg Prod.fst he0, congrArg Prod.snd he0, hq, hz.1 ▸ hs d' e' hd he⟩

open SmoothBranching.Rig.Probe (Regular)
open Module

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ M]

private theorem activate {e : Space p (input hi) × A}
    (h : Chart p lo hi n G f D Q e.1.val e.2)
    (hm : Marked p lo hi f e.1.val e.2)
    (hl : coreLevel ≤ lo) (hh : lo ≤ hi)
    (hr : Retraction p hi R F e.1.val) (hs : Retraction p lo R F e.1.val)
    {x : X × M}
    (hf : ∃ᶠ z in Regular (X × M) (Space p (input hi) × A) ⊓ 𝓝 (x, e),
      (G (R z.2.1.val), pull R f z.2) = 0)
    (hn : copies d (finrank ℝ (X × M)) (finrank ℝ M) ≤ n)
    {k : ℕ} (hk : Fintype.card (pairs k) ^ 2 ≤ d) :
    ∃ᶠ z in (Cyc.gauge p hi).around e.1.val ×ˢ 𝓝 e.2,
      Achieved p hi k f D Q z.1 z.2 := by
  have hmove : Tendsto (fun z => (R z.1.val, z.2)) (𝓝 e)
      ((Cyc.gauge p hi).around e.1.val ×ˢ 𝓝 e.2) :=
    (tendsto_drop hr).prodMk continuous_snd.continuousAt
  intro hbad
  have hs' := (hmove.eventually hbad).and (h.disk hm hl hh hr k)
  let L := lower (p := p) (A := A) (input_mono hh)
  have he : (L e).1.val = e.1.val := Cyc.val_lower ..
  have hu := PRank.surgery (x := x) hn hk
    (i := L) (denseRange_lower hr.reg.hp _) (j := .id ℝ _) denseRange_id
    (full (e := L e) (he.symm ▸ h) (he.symm ▸ hm) hl hh (he.symm ▸ hs)) hs'
  have hz : ∀ᶠ z in 𝓝 e, G (R z.1.val) = 0 → D (R z.1.val) = 0 := by
    filter_upwards [hr.good, (tendsto_drop hr).eventually h.zero] with z hp hd
    exact hd (hp.1 ▸ hp.2)
  refine hf (hu.and
    (((continuous_snd.continuousAt (x := (x, e))).eventually hz).filter_mono inf_le_right)
    |>.mono ?_)
  rintro z ⟨disk, hz⟩ hz'
  obtain ⟨v, hv, ha, hd, hid⟩ := disk ⟨_, rfl⟩
    ((pull_lower _ _).trans (congrArg Prod.snd hz'))
    ((pull_lower _ _).trans (hz (congrArg Prod.fst hz')))
  rw [pull_lower] at ha
  refine hv.1 (hv.2 ha v rfl (hd.differentiableAt one_ne_zero) ?_)
  exact hid.mono fun t ht => (pull_lower (input_mono hh) (v t)).symm.trans ht

end Chart

private theorem cont_pull {e : Space p (input n) × A}
    (h : Retraction p n R F e.1.val)
    (hc : ∀ᶠ g in (Cyc.gauge p n).around e.1.val,
      Tendsto G ((Cyc.gauge p n).around g) (𝓝 (G g))) :
    ∀ᶠ z in 𝓝 e, ContinuousAt (fun w => G (R w.1.val)) z := by
  filter_upwards [(tendsto_drop h).eventually hc, h.good.eventually_nhds,
    h.cd_drop.eventually (by decide)] with z hz hg hd
  have ht := (val_tendsto _).comp hd.continuousAt.fst.tendsto
  rw [hg.self_of_nhds.1] at ht
  exact hz.comp (ht.congr' (hg.mono fun _ => And.left))

namespace Gain

variable {b : X → Tensor} {a : X → A} (h : Gain p lo hi b a G f)
include h

open Module

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ M]

/-- Local surgery enhanced to a gain disk. One successful point
suffices for all local charts satisfying the probe condition. -/
theorem activate [RetractAPI]
    (hn : copies d (finrank ℝ (X × M)) (finrank ℝ M) ≤ n)
    {k : ℕ} (hk : Fintype.card (pairs k) ^ 2 ≤ d) :
    ∃ x ∈ closedBall 0 1, G (b x) = 0 ∧ ∀ D : Tensor → Lin d, ∀ Q,
      Chart p lo hi n G f D Q (b x) (a x) →
      ∃ᶠ z in (Cyc.gauge p hi).around (b x) ×ˢ 𝓝 (a x),
        Achieved p hi k f D Q z.1 z.2 := by
  let e x := (Cyc.lift p (input hi) (b x), a x)
  have eq x hx : (e x).1.val = b x := Cyc.val_lift h.period (h.reg x hx).echo (h.cd x hx)
  obtain ⟨R, F, hh⟩ := common (isCompact_closedBall ..) h.period h.low h.high h.continuous
    (fun x hx => (eq x hx).symm ▸ h.reg x hx)
    (fun x hx => (eq x hx).symm ▸ h.damped x hx)
  have hr x hx : Retraction p hi R F (e x).1.val := hh x hx hi ⟨h.high, le_rfl⟩
  have hmark x hx : Marked p lo hi f (e x).1.val (e x).2 :=
    (eq x hx).symm ▸ h.marked x hx
  have hc x hx := (hr x hx).cd_mark h.high ((hmark x hx).smooth.of_le (by decide))
  have id x hx := ((hr x hx).fixes).trans (eq x hx)
  have hd : Design 1 e (pull R f) (fun z => G (R z.1.val)) := {
    pos := zero_lt_one
    continuous := h.continuous.prodMk h.knobs
    exact_mark := fun x hx => by rw [pull, id x hx]; exact (h.marked x hx).exact_marks
    smooth := fun x hx => ((hr x hx).cd_pull (hc x hx)).of_le (by decide)
    rank := fun x hx => (hr x hx).surj_pull ((low_two h.low).trans h.high)
      (hc x hx) (hmark x hx).rank
    near := fun x hx => by rw [id x hx]; exact h.near x hx
    continuous_g := fun x hx => cont_pull (hr x hx)
      (by rw [eq x hx]; exact h.continuous_G x hx) }
  obtain ⟨x, hx, h0, hf⟩ := hd.solve
  refine ⟨x, hx, id x hx ▸ h0, fun D Q => ?_⟩
  rw [← eq x hx]
  exact fun g => g.activate (hmark x hx) h.low h.high (hr x hx)
    (hh x hx lo ⟨le_rfl, h.high⟩) hf hn hk

end Gain

end

/-! ## Conclusion -/

open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.PRank

/-! ### Time reversal and gauges -/

variable {p i j : ℕ} {g : Tensor}

private theorem lift_tends (h : (Cyc.gauge p i).mem g) :
    Tendsto (Cyc.lift p i) ((Cyc.gauge p i).around g) (𝓝 (Cyc.lift p i g)) := by
  rw [← Cyc.val_lift_of_mem h, ← Retraction.map_nhds, Cyc.lift_val, tendsto_map'_iff]
  have eq : Cyc.lift p i ∘ (Cyc.val : Space p i → _) = id :=
    funext Cyc.lift_val
  rw [eq]
  exact tendsto_id

private theorem flip_gauge (hp : 0 < p) (hij : j ≤ i) (h : (Cyc.gauge p i).mem g) :
    (Cyc.gauge p j).mem (PRS.face true g) ∧
    Tendsto (PRS.face true) ((Cyc.gauge p i).around g)
      ((Cyc.gauge p j).around (PRS.face true g)) := by
  let f (x : Space p i) : Space p j :=
    Cyc.of hp (x.echo.face true) ((x.ball.lower hij).isCd.face true)
  have eq x : (f x).val = PRS.face true x.val := Cyc.val_of ..
  rw [← Cyc.val_lift_of_mem h]
  generalize Cyc.lift p i g = x
  rw [← eq x, ← Retraction.map_nhds, ← Retraction.map_nhds]
  refine ⟨(f x).mem, tendsto_map'_iff.mpr ?_⟩
  have ht : Tendsto f (𝓝 x) (𝓝 (f x)) := by
    rw [Cyc.tendsto_iff hp]
    simp only [eq]
    have ht := Cyc.tends ((Cyc.lower hij).continuous.continuousAt (x := x))
    simp only [Cyc.val_lower] at ht
    exact PRS.tendsCOn_face (WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top)) ht true
  have e : Cyc.val ∘ f = PRS.face true ∘ Cyc.val := funext eq
  rw [← e]
  exact (show Tendsto _ _ _ from le_rfl).comp ht

/-! ### Size parameters -/

private structure Size (lo S : ℕ) : Prop where
  low : coreLevel ≤ lo
  lowTrial : Trial.minLevel ≤ lo
  highLo : lo ≤ high S
  highPole : 90 * S / 100 ≤ high S
  highTrial : 7 * S / 10 ≤ high S
  highBridge : 700000 ≤ high S
  trialFloor : 600000 ≤ 7 * S / 10
  fine : input (high S) ≤ 98 * S / 100

private theorem trial_floor : Trial.minLevel ≤ coreLevel := by
  rw [coreLevel_eq, baseLevel_eq]
  decide

private theorem size {lo : ℕ} (hl : coreLevel ≤ lo) :
    ∀ᶠ S in atTop, Size lo S := by
  filter_upwards [eventually_ge_atTop (100 * (lo + Render.loss depth))] with S hS
  constructor
  · exact hl
  all_goals
    simp only [coreLevel_eq, baseLevel_eq, high, Trial.minLevel, input] at *
    omega

/-! ### The gain design -/

variable [SiteCore] {A M : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {k d n lo : ℕ} {φ : Farm} {D : Pole.Dossier d}
    {f : Tensor → A → M} {a : Pole.Mat d → A}

private structure Program (φ : Farm) (D : Pole.Dossier d)
    (lo : ℕ) (f : Tensor → A → M) (a : Pole.Mat d → A) : Prop where
  dossier : D.Valid φ.θ
  lit : D.Lit φ
  knobs : ContinuousOn a Pole.disk
  prep : ∀ x ∈ Pole.disk, Prepared φ lo f (D.shell x).rev (a x)
  size : Size lo φ.θ.S

private abbrev base (D : Pole.Dossier d) (x : Pole.Mat d) :=
  (D.shell x).rev

private abbrev G (D : Pole.Dossier d) (g : Tensor) :=
  D.G (PRS.face true g)

omit [SiteCore] in
private theorem G_base (D : Pole.Dossier d) (x : Pole.Mat d) :
    G D (base D x).g = D.G (D.g x) :=
  congrArg D.G (PRS.face_face ..)

namespace Program

variable (h : Program φ D lo f a)
include h
variable {x : Pole.Mat d}

private theorem period (hx : x ∈ Pole.disk) : (base D x).p = D.p :=
  (h.dossier.point x hx).period

private theorem period' (hx : x ∈ Pole.disk) : (base D x).P = D.P :=
  congrArg (fun n : ℕ => shift n) (h.period hx)

private theorem period_pos : 0 < D.p :=
  have hx : (0 : Pole.Mat d) ∈ Pole.disk := Metric.mem_closedBall_self zero_le_one
  (h.period hx) ▸ (h.prep 0 hx).reg.hp

private theorem mem (hx : x ∈ Pole.disk) {j : ℕ} (hj : j ≤ input (high φ.θ.S)) :
    (Cyc.gauge D.p j).mem (base D x).g :=
  (flip_gauge h.period_pos (hj.trans h.size.fine) (h.dossier.point x hx).reg).1

private theorem cd (hx : x ∈ Pole.disk) {j : ℕ} (hj : j ≤ input (high φ.θ.S)) :
    IsCd j (base D x).g :=
  let ⟨_, _, hb⟩ := h.mem hx hj
  hb.isCd

private theorem near (hx : x ∈ Pole.disk) :
    ∀ᶠ g in (Cyc.gauge D.p (high φ.θ.S)).around (base D x).g,
      Tendsto (G D) ((Cyc.gauge D.p (high φ.θ.S)).around g) (𝓝 (G D g)) ∧
      (G D g = 0 → ∃ w : West.Witness d,
        w.Perfect φ.θ (base D x).P (PRS.face true g)) := by
  have hm := h.mem hx Retraction.le_input
  have ht := (flip_gauge h.period_pos h.size.highPole hm).2
  rw [show PRS.face true (base D x).g = D.g x from PRS.face_face ..] at ht
  rw [h.period' hx]
  filter_upwards [ht.eventually (h.dossier.point x hx).near,
    (Cyc.valid ..).around_mem hm] with g hg hm
  exact ⟨hg.1.comp (flip_gauge h.period_pos h.size.highPole hm).2, hg.2⟩

private theorem gain :
    Gain D.p lo (high φ.θ.S) (fun x => (base D x).g) a (G D) f where
  period := h.period_pos
  low := h.size.low
  high := h.size.highLo
  reg x hx := h.period hx ▸ (h.prep x hx).reg
  cd x hx := h.cd hx le_rfl
  damped x hx := (h.prep x hx).damped
  knobs := h.knobs
  marked x hx := h.period hx ▸ (h.prep x hx).marked
  near x hx := by
    rw [G_base, norm_sub_rev]
    exact (h.dossier.point x hx).close.trans_lt (by norm_num)
  continuous_G _ hx := (h.near hx).mono fun _ => And.left
  continuous x hx := (lift_tends (h.mem hx le_rfl)).comp
    ((flip_gauge h.period_pos h.size.fine (h.dossier.point x hx).reg).2.comp
      (h.dossier.point x hx).continuous)

private theorem start [East.McAPI] (hx : x ∈ Pole.disk) (hz : D.G (D.g x) = 0) :
    ∃ c : East.Config d, ∃ t o, East.Mc.SetPre c t o φ (base D x) := by
  obtain ⟨b, hb, hl⟩ := h.lit x hx hz
  refine East.McAPI.start (b := b) (h.prep x hx).heart
    (h.cd hx (h.size.highPole.trans Retraction.le_input)) ?_ ?_
  · rw [h.period' hx, base, Shell.rev_rev]
    exact hb
  · rw [h.period' hx, base, Shell.rev_rev]
    exact hl

end Program

/-! ### The obstruction chart -/
private def cov : V d →ₗ[ℝ] V d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ)

omit [SiteCore] in
/-- Detection of a matrix functional on a dyad issued from
phase/stress testing. -/
private theorem detect {s : Set (V d × V d)}
    (h : ∀ B : V d →ₗ[ℝ] V d →ₗ[ℝ] ℝ, (∀ y z, (y, z) ∈ s → B y z = 0) → B = 0)
    {r : Lin d →L[ℝ] ℝ} (hr : r ≠ 0) :
    ∃ y z, (y, z) ∈ s ∧ r ((cov y).smulRight z) ≠ 0 := by
  let L : V d →ₗ[ℝ] V d →L[ℝ] Lin d :=
    (ContinuousLinearMap.smulRightL ℝ (V d) (V d)).toLinearMap.comp cov
  let B : V d →ₗ[ℝ] V d →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun y z => r (L y z))
    (fun _ _ _ => by rw [map_add, add_apply, map_add])
    (fun _ _ _ => by rw [map_smul, smul_apply, map_smul])
    (fun _ _ _ => by rw [map_add, map_add])
    (fun _ _ _ => by rw [map_smul, map_smul])
  by_contra! hbad
  have hz (y z) : r (L y z) = 0 := by
    change B y z = 0
    rw [h B hbad]
    rfl
  refine hr (ContinuousLinearMap.ext fun T => ?_)
  let e (i : Fin d) : V d := Pi.single i 1
  have he : ∑ i, L (e i) (T (e i)) = T := by
    refine ContinuousLinearMap.ext fun v => ?_
    have he (i) : L (e i) (T (e i)) v = T (Pi.single i (v i)) := by
      change (Pi.single i 1 ⬝ᵥ v) • T (Pi.single i 1) = _
      rw [single_one_dotProduct, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [sum_apply]
    simp_rw [he]
    rw [← map_sum, Finset.univ_sum_single]
  change r T = 0
  rw [← he, map_sum]
  exact Finset.sum_eq_zero (fun _ _ => hz ..)

private theorem Prepared.scalar {s : Shell} {u : A}
    (h : Prepared φ lo f s u) (m : M →L[ℝ] ℝ) :
    Trial.Mark lo s (fun g => m (f g u)) where
  smooth :=
    m.contDiff.contDiffAt.comp _
      (h.marked.smooth.comp (f := fun g => (g, u)) _ (contDiffAt_id.prodMk contDiffAt_const))
  privateRead := h.privacy.mono fun _ hh he => congrArg m (hh he)

namespace Program

open Stabilization.East.Mc
variable (h : Program φ D lo f a)
include h
variable {x : Pole.Mat d} {c : East.Config d} {t : Trim d} {o : Ha.Shop}

private theorem bridge (hx : x ∈ Pole.disk) (hs : SetPre c t o φ (base D x)) :
    ∀ᶠ g in (Cyc.gauge D.p (high φ.θ.S)).around (base D x).g,
      Bridge c t φ.θ (base D x).p (high φ.θ.S) g := by
  have hm := h.mem hx Retraction.le_input
  rw [← h.period hx] at hm ⊢
  exact hs.bridge _ h.size.highBridge hm

private theorem chart [Trial.API] {s : Stencil}
    (test : Trial.AtLevel s d n lo φ.θ.S)
    (hx : x ∈ Pole.disk) (hs : SetPre c t o φ (base D x)) :
    Chart D.p lo (high φ.θ.S) n (G D) f
      (East.Mc.A c t (base D x).p) (Q c t (base D x).p)
      (base D x).g (a x) := by
  have hm := h.mem hx (h.size.highLo.trans Retraction.le_input)
  rw [← h.period hx] at hm ⊢
  have resp := Trial.API.responds h.size.lowTrial hm hs.live.sound
    hs.live.frame.toStable.toBase (hs.backed _ le_rfl h.size.trialFloor).toPrimed
  refine ⟨resp.defect, resp.quadratic, resp.symm, ?_, ?_⟩
  · have hb := h.bridge hx hs
    have hn := h.near hx
    rw [← h.period hx] at hb hn
    filter_upwards [hb, hn] with g hg hn
    intro hv hz
    obtain ⟨_, hw⟩ := hn.2 hz
    exact hg.success hv.base hv.vac hw
  intro R F hr r nr
  obtain ⟨y, z, ⟨chord, eligible, he⟩, hd⟩ := detect (hs.lit s) nr
  cases he
  refine ⟨_, _, hd, fun m => ?_⟩
  have bed : Trial.Testbed φ (base D x) c.toSpec t o :=
    ⟨⟨_, (h.prep x hx).heart.header⟩,
      h.cd hx (h.size.highTrial.trans Retraction.le_input),
      hs.live.sound, hs.live.clear, hs.live.frame.toStable, hs.backed _⟩
  exact test rfl bed hr ((h.prep x hx).scalar m) eligible

end Program

open Stabilization.East.Mc

omit [SiteCore] in
private theorem active {u : A} {c : East.Config d} {t : Trim d}
    (hb : Bridge c t φ.θ p (high φ.θ.S) g)
    (h : Achieved p (high φ.θ.S) k f (East.Mc.A c t p) (Q c t p) g u) :
    Active φ k c f p g u := by
  refine ⟨h.reg, h.cd, hb.live, hb.mat h.exact_D, hb.armed h.exact_D k h.armed,
    h.exact_marks, ?_⟩
  rintro ⟨m, target⟩
  obtain ⟨y, hy⟩ := hb.transfer h.exact_D target
  obtain ⟨v, du, ht, hd⟩ := h.rank (m, y)
  exact ⟨v, du, ht, HasDerivAt.prodMk hd.fst
    (hy v (Cyc.mem_of_echo h.reg.hp ht.echo ht.isCd) hd.snd)⟩

open Module

private theorem run [East.McAPI] [Trial.API] [RetractAPI]
    [FiniteDimensional ℝ M]
    {s : Stencil}
    (test : Trial.AtLevel s d n lo φ.θ.S)
    (h : Program φ D lo f a)
    (hn : copies d (finrank ℝ (Pole.Mat d × M)) (finrank ℝ M) ≤ n)
    (hk : Fintype.card (pairs k) ^ 2 ≤ d) :
    ∃ x ∈ Pole.disk, D.G (D.g x) = 0 ∧
      ∃ c : East.Config d, Launch φ k c f (D.shell x).rev (a x) := by
  obtain ⟨x, hx, hz, go⟩ := h.gain.activate hn hk
  rw [G_base] at hz
  obtain ⟨c, t, o, hs⟩ := h.start hx hz
  refine ⟨x, hx, hz, c, hs.inside, hs.live, ?_⟩
  have hb := h.bridge hx hs
  have hf := go _ _ (h.chart test hx hs)
  rw [← h.period hx] at hb hf
  exact (hf.and_eventually (tendsto_fst.eventually hb)).mono
    (fun _ hh => active hh.2 hh.1)

public theorem assembly [East.McAPI] [Trial.API]
    [RetractAPI] : API where
  threshold k d markDim lo hd hl := by
    let n := copies d (finrank ℝ (Pole.Mat d) + markDim) markDim
    obtain ⟨_, ht⟩ := Trial.API.test
    have hl' : Trial.minLevel ≤ lo := trial_floor.trans hl
    filter_upwards [size hl, ht d n lo (Nat.succ_pos _) hl'] with S hS test
    intro A M _ _ _ _ _ φ D f a he hm hv hL hk hp
    subst S markDim
    exact run test ⟨hv, hL, hk, hp, hS⟩ (by rw [finrank_prod]) hd

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Surgery.assembly

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery
