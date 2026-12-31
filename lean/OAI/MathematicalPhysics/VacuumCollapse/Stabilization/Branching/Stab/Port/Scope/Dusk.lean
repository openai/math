module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Strip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wavefront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import Mathlib.MeasureTheory.Function.Jacobian
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# A vertical nonstationarity test

Use the sweeping charts at compactified moments to get arbitrary
demodulation gains with only momentum regularity of sampled amplitudes.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Port.Beat SmoothBranching.Generic SmoothBranching.Distr MeasureTheory
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped _root_.ContDiff

variable {θ : Turf} {e : Env} {n : ℕ} {b : Scope e n}

abbrev sunspot : Laser.Scale := ⟨K,huge_K⟩

lemma flash_int {X : Type} [MeasureSpace X] {s : Set X} (fin : MeasureTheory.volume s < ⊤)
    {f : Hy (X → ℂ)} (supp : Ev (Function.support f ⊆ s))
    (h : ∀ x : Hy X, Rapid sunspot (f x)) :
    Rapid sunspot (∫ x, f x) := by
  refine .of_inv fun j => ?_
  refine Budget.Bound.norm_integral (.of_forall fin)
    (supp.mono fun g _ n => by_contra fun m => n (g m)) fun x _ => ?_
  ugrow [(h x).bound_inv j]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {y : Hy E}

lemma tc_all {f : Hy (E → F)} {g} (h : TC ∞ f g x) (n : Near (𝓝 x) y) :
    AllJetAt .base 1 f y := fun k => (h.of_le (WithTop.coe_le_coe.mpr (show (k:ℕ∞) ≤ ⊤ from le_top))).jetAt n
end

section
variable {E : Type} [MetricSpace E] {x : E} {a : Hy (E → ℂ)}

def Spark (a : Hy (E → ℂ)) (x : E) : Prop :=
  ∀ y : Hy E, Ev (a y ≠ 0) → Near (𝓝 x) y

lemma Spark.supp (h : Spark a x) {s} (hs : s ∈ 𝓝 x) :
    Ev (Function.support a ⊆ s) :=
  ev_forall.mpr (fun y => ev_imp.mpr fun m => (h y m).mem hs)

lemma Spark.near (h : Spark a x) {y : Hy E} (m : Ev (y ∈ tsupport a)) : Near (𝓝 x) y := by
  intro s hs
  obtain ⟨u,hu,c,sub⟩ := exists_mem_nhds_isClosed_subset hs
  exact ((h.supp hu).and m).mono fun g => sub (closure_minimal g.1 c g.2)

end

def Vert {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Hy (Sky → F)) (z : Sky) : Prop :=
  ∀ y : Hy Sky, Near (𝓝 z) y →
    AllJetAt .base 1 (fun t => a (y.1,t)) y.2

lemma vert_slice {φ : Hy (Sky → ℝ)} {g} {z : Sky} {a : Hy (Sky → ℂ)}
    (h : TC ∞ φ g z) (v : VerticalTest g z)
    (s : Spark a z) (t : Vert a z) (x : Hy (V 4)) :
    Rapid sunspot (∫ y, wave K (-φ (x,y)) • a (x,y)) := by
  have sv : Spark (fun y => a (x,y)) z.2 := fun y m => (s _ m).snd
  obtain ⟨w,c,n⟩ := exists_compact_mem_nhds z.2
  refine .of_abs_pow fun k => Budget.bound_base.mp
    (nonstationary MeasureTheory.volume (φ := fun y => -φ (x,y)) K k c (sv.supp n) ?_)
  intro y m
  have n : Near (𝓝 z) (x,y) := s.near <| m.mono fun e => by
    by_contra h
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) e
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (notMem_tsupport_iff_eventuallyEq.mp h)
  have q : TC ∞ (fun y => -φ (x,y)) (fun y => -g (z.1,y)) z.2 :=
    ((tendsCAt_const n.fst.tendsto).prodMk contDiffAt_id.tendsCAt).andThen h.neg
  refine ⟨tc_all q n.snd,Budget.bound_base.mpr (bound_near_ne
    ((q.fderiv_right (m := ∞) (by simp)).near n.snd).norm (norm_ne_zero_iff.mpr ?_)), t _ n⟩
  have i := (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2 (𝕜 := ℝ))
  have eq := ((h.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp z.2 i).neg.fderiv
  refine eq.trans_ne ?_
  obtain ⟨u,ne⟩ := v
  rw [neg_ne_zero]
  exact fun e => ne (congrArg (fun L : V 3 →L[ℝ] ℝ => L u) e)

lemma vert_flash {φ : Hy (Sky → ℝ)} {g} {z : Sky} {a : Hy (Sky → ℂ)}
    (h : TC ∞ φ g z) (v : VerticalTest g z)
    (s : Spark a z) (t : Vert a z) :
    Rapid sunspot (∫ y, osc (K * φ y) * a y) := by
  simp only [osc_wave]
  let d : Hy (Sky → ℂ) := fun y => wave K (-φ y) * a y
  by_cases i : Ev (Integrable d)
  · refine Rapid.of_eq (i.mono fun h => integral_prod _ h) ?_
    obtain ⟨w,c,n⟩ := exists_compact_mem_nhds z.1
    refine flash_int c.measure_lt_top ?_ (vert_slice h v s t)
    refine (s.supp (continuous_fst.continuousAt.preimage_mem_nhds n)).mono fun e x m => ?_
    by_contra l
    have dz : ∀ y, d (x,y) = 0 := fun y => mul_eq_zero_of_right _ (by_contra fun h => l (e h))
    dsimp only [d] at dz
    exact m (by simp only [dz,integral_zero])
  · exact Rapid.of_eq ((ev_not.mpr i).mono integral_undef) Rapid.zero

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma det_cd : ContDiff ℝ ∞ (fun L : E →L[ℝ] E => L.det) := by
  let b := Module.finBasis ℝ E
  let lin := (LinearMap.toMatrix b b).toLinearMap.comp
    (ContinuousLinearMap.coeLM ℝ)
  rw [show (fun L : E →L[ℝ] E => L.det) = fun L => (lin L).det from
    funext fun L => (LinearMap.det_toMatrix b L.toLinearMap).symm]
  exact lin.toContinuousLinearMap.contDiff.matrix_det

lemma abs_cd {x : ℝ} (ne : x ≠ 0) : ContDiffAt ℝ ∞ (fun t => |t|) x := by
  rcases ne.lt_or_gt with n|p
  · exact contDiffAt_id.neg.congr_of_eventuallyEq ((gt_mem_nhds n).mono fun _ => abs_of_neg)
  · exact contDiffAt_id.congr_of_eventuallyEq ((lt_mem_nhds p).mono fun _ => abs_of_pos)

def jac (f : E → E) (x : E) := |(fderiv ℝ f x).det|

lemma jac_tc {f : Hy (E → E)} {g x} (h : TC ∞ f g x) {r : E → E}
    (d : DifferentiableAt ℝ r (g x)) (m : ∀ᶠ y in 𝓝 x, r (g y) = y) :
    TC ∞ (jac f) (jac g) x := by
  have eq := ((d.hasFDerivAt.comp x (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt)
    |>.congr_of_eventuallyEq (show id =ᶠ[𝓝 x] r ∘ g from m.mono fun _ => Eq.symm)).unique (hasFDerivAt_id _)
  refine (((h.fderiv_right (by simp)).andThen det_cd.contDiffAt.tendsCAt).andThen
    (abs_cd ?_).tendsCAt :)
  exact right_ne_zero_of_mul (((LinearMap.det_comp (fderiv ℝ r (g x)).toLinearMap
    (fderiv ℝ g x).toLinearMap).symm.trans
    ((congrArg ContinuousLinearMap.det eq).trans LinearMap.det_id)).trans_ne one_ne_zero)
end

local instance sky_haar : Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure Sky) :=
  Measure.prod.instIsAddHaarMeasure MeasureTheory.volume MeasureTheory.volume

/-- Unconjugated scalar demodulation. -/
def stipple [UIdx] (ψ : V 4 → ℝ) (a : Sky → ℂ) (y : Sky) :=
  a y * osc (K * ψ y.1)

def tapout [UIdx] (ψ : V 4 → ℝ) (a : Sky → ℂ) (b : Sky → ℝ) :=
  ∫ y, b y • stipple ψ a y

def reweight (s : Set Sky) (f : Sky → Sky) (a : Sky → ℂ) (A : Sky → ℝ) :=
  s.indicator (fun y => A y • (jac f y • a (f y)))

lemma reshape [UIdx] {s : Set Sky} {f g : Sky → Sky} (ms : MeasurableSet s)
    (h : ∀ y ∈ s, DifferentiableAt ℝ f y ∧ g (f y) = y)
    {a} (supp : Function.support a ⊆ f '' s) (ψ A) :
    tapout ψ a (A ∘ g) = ∫ y, osc (K * ψ (f y).1) * reweight s f a A y := by
  unfold tapout
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := f '' s),
    integral_image_eq_integral_abs_det_fderiv_smul (MeasureTheory.volume : Measure Sky) ms
      (fun y m => (h y m).1.hasFDerivAt.hasFDerivWithinAt)
      (LeftInvOn.injOn (fun y m => (h y m).2)),
    ← integral_indicator ms]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases m : y ∈ s
    · simp [stipple,reweight,m,(h y m).2,jac,Complex.real_smul]
      ring
    · simp [reweight,m]
  · intro y m
    have : a y = 0 := by_contra fun ne => m (supp ne)
    simp [stipple,this]

lemma vert_reweight {f : Hy (Sky → Sky)} {g y} (hf : TC ∞ f g y)
    (j : TC ∞ (jac f) (jac g) y) {a : Hy (Sky → ℂ)} (t : HaloTest a (g y))
    {s} (m : s ∈ 𝓝 y) {A : Hy (Sky → ℝ)} (v : Vert A y) :
    Vert (reweight s f a A) y := by
  intro x n
  have l : TC ∞ (fun t => (x.1,t)) (fun t => (y.1,t)) y.2 :=
    (tendsCAt_const n.fst.tendsto).prodMk contDiffAt_id.tendsCAt
  refine ((v _ n).smul ((tc_all (l.andThen j) n.snd).smul
    ((tc_all (l.andThen hf) n.snd).comp_left ((t.cb _).jet (hf.near n))))).mono
      (by ugrow []) |>.congr ?_
  filter_upwards [n.mem (interior_mem_nhds.mpr m)] with _ e
  have d : ∀ᶠ r in 𝓝 x.2, (x.1,r) ∈ s :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (mem_interior_iff_mem_nhds.mp e)
  exact d.mono fun _ r => indicator_of_mem r _

variable [SiteCore] [Tracks] [Cusp.Engine]
namespace Canvas

variable {z : Sky} {T r : ℝ} (h : Canvas b T r z)
include h

variable {c : ℝ} (mc : c ∈ unitSeg) {d : Hy ℝ} (nd : Near (𝓝 c) d)
include mc nd

lemma slide_near {y : Hy Sky} (ny : Near (𝓝 z) y) :
    Near (𝓝 (b.slide T r c z)) (b.slide T r d y) :=
  ((nd.prodMk ny).map (h.slide_cd mc).continuousAt :)

lemma rewind_tc :
    TC ∞ (b.rewind T r d) (b.rewind T r c) (b.slide T r c z) :=
  (((tendsCAt_const nd.tendsto).prodMk contDiffAt_id.tendsCAt).andThen
    (h.rewind_cd mc).tendsCAt :)

lemma jac_rewind :
    TC ∞ (jac (b.rewind T r d)) (jac (b.rewind T r c)) (b.slide T r c z) := by
  refine jac_tc (r := b.slide T r c) (h.rewind_tc mc nd) ?_ ?_
  · rw [h.left mc]
    exact ((via (contDiffAt_const.prodMk contDiffAt_id) (h.slide_cd mc)).differentiableAt
      (by simp) :)
  · exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.right mc)

variable {a : Hy (Sky → ℂ)} (t : HaloTest a z)
include t

lemma vert_slide [ZoomAPI] (md : Ev (d ∈ unitSeg))
    {ψ : V 4 → ℝ} (sweep : b.Sweeps ψ z r)
    {A : Hy (Sky → ℝ)} (v : Vert A (b.slide T r c z)) :
    Rapid sunspot (tapout ψ a (A ∘ b.slide T r d)) := by
  let y := b.slide T r c z
  let g : Hy (Sky → Sky) := b.slide T r d
  let f : Hy (Sky → Sky) := b.rewind T r d
  obtain ⟨s,m,good⟩ := exists_set_of_near (l := 𝓝 y)
    (fun y => DifferentiableAt ℝ f y ∧ g (f y) = y)
    (fun _ n => (((h.rewind_tc mc nd).of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).ev_contDiffAt n
      (by simp)).mono (fun e => e.differentiableAt (by simp)) |>.and
        ((nd.prodMk n).ev (h.right mc)))
  have cover := t.ev_on (p := fun x => x ∈ f '' interior s) (fun x n => by
    filter_upwards [n.ev h.localize,md,(h.slide_near mc nd n).mem (interior_mem_nhds.mpr m)]
      with _ e d s using ⟨_,s,e.left d⟩)
  have eq : Ev (tapout ψ a (A ∘ b.slide T r d) = ∫ x, osc (K * ψ (f x).1)
      * reweight (interior s) f a A x) := by
    filter_upwards [cover,good] with _ c k
    exact reshape isOpen_interior.measurableSet (fun y e => k y (interior_subset e))
      (fun _ e => c _ (subset_tsupport _ e)) _ _
  refine Rapid.of_eq eq (vert_flash ?_ (h.vertical sweep mc) ?_
    (vert_reweight (h.rewind_tc mc nd) (h.jac_rewind mc nd) (by simpa only [h.left mc])
      (interior_mem_nhds.mpr m) v))
  · exact ((tendsCAt_const nd.tendsto).prodMk contDiffAt_id.tendsCAt).andThen
      (h.through_cd sweep mc).tendsCAt
  intro x ne
  have k : Ev (f x ∈ tsupport a ∧ g (f x) = x) := by
    filter_upwards [ne,good] with _ n k
    by_cases m : x ∈ interior s
    · refine ⟨subset_tsupport _ (show a (f x) ≠ 0 from ?_), (k _ (interior_subset m)).2⟩
      exact fun e => n (by simp [reweight,m,e])
    · exact (n (indicator_of_notMem m _)).elim
  exact (h.slide_near mc nd (t.near_of_mem (k.mono And.left))).congr (k.mono And.right)

end Canvas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
