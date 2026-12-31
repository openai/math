module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.CompareLocal
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.FarVelocityAndGraphAdmission
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.WeakMomentTests
import OAI.Analysis.Calculus.JetBounds.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FrameAnalysis

/-!
# Deep comparison — the nonlocal estimate

To close comparison (`CompareLocal`) we need a gain from state
agreement to far velocity agreement in the common frame, with
quadratic allowance for values, linear for first variations.

1. State agreement at a time gives matched impulses via registration
   (`Reg.Match`). Not at fixed positions — there are two changes of
   variables of the periodic cell, and it is on corresponding points
   that we have agreement.
2. This buys weak agreement by changing variables — for a kernel
   of controlled mass and smooth on scale $1/R$, with good allowance
   in the rates.
3. Apply to moments and to tails (outer Biot–Savart) at fixed
   positions. Steps 1–3 work with actual first variations.
4. This gives tail agreement for the secant too. Include the incident;
   interpolate to gain derivatives of the physical far differences.
5. Transfer to the label frame and get the far agreement even
   at observation points perturbed with the parameter. Hence
   `Reflect`, closing comparison.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Z

open Set Filter VortexLayer Phys
open scoped ContDiff Topology FastVector

open _root_.MeasureTheory

/-- The raw ingredients for weak estimates: a comparison of two curls,
using their potentials. -/
structure Coupling (d : Rigging) (t δ : ℝ) (f g : R3 → R3) where
  Δ : ℝ
  σ : R3 → R3
  τ : R3 → R3
  m : R3 → R3
  n : R3 → R3
  ok : d.OK
  deep : t ∈ d.plan.deep
  pos : 0 < δ
  allowance : Δ^2 ≤ d.p.tierBudget 179001 * δ
  left : Prim d.L f m
  right : Prim d.L g n
  maps : Reg.CloseMap d (d.R t) Δ σ τ
  move : Reg.Move d (d.R t) δ σ τ m n

namespace Meet

variable {d : Rigging} {k : ℕ} {v : Tape} {e : Rival} {s s' : Scan} {ε : ℝ}
    (h : Meet d k v e s s' ε)
include h

lemma couplings {Δ} (lo : ε ^ 8 ≤ Δ) (hi : Δ ≤ d.p.tierBudget 179000)
    {t} (ht : t ∈ d.plan.deep) (m : Reg.Match d v e t Δ) :
    Nonempty (Coupling d t (Δ^2) (v.w 0 t) (e.w 0 t)) ∧
      Nonempty (Coupling d t Δ (dParam v.w 0 t) (dParam e.w 0 t)) := by
  obtain ⟨σ, τ, maps, mv, π, reg, val, mv'⟩ := m
  constructor
  · exact ⟨⟨_, _, _, _, _, h.ok, ht, by payfund [lo, h.rate], by payfund [lo, h.rate],
      h.visc.prim_pair ht false, h.euler.prim_pair ht false, maps, mv⟩⟩
  · exact ⟨⟨_, _, _, _, _, h.ok, ht, by payfund [lo, h.rate], by payfund [lo, h.rate, hi],
      ⟨reg.of_le (by decide), val⟩, h.euler.prim_pot ht (h.rival.spool _ ht), maps, mv'⟩⟩

end Meet

/-! ## Weak comparison -/

section
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fair kernel: has an integrable envelope paying for movement on the
inverse-depth scale. -/
structure Fair (d : Rigging) (t : ℝ) (K : R3 → R3 →L[ℝ] E) where
  w : R3 → ℝ
  integrable : IntegrableOn w (perBox d.L) volume
  mass : (∫ x in perBox d.L, w x) ≤ d.p.tierBudget 179993
  localJet (x) :
    JetBoundOn 1 2 ((d.p.tierBudget 179993 * d.R t)⁻¹) K (closedBall x (Reg.cost d / d.R t)) (w x)

namespace Coupling

variable {d : Rigging} {t δ : ℝ} {f g : R3 → R3}
  (s : Coupling d t δ f g) {K : R3 → R3 →L[ℝ] E} (h : Fair d t K)

def shifted (j : R3 → R3) (F : R3 → E) (x : R3) :=
  |(fderiv ℝ j x).det| • F (j x)

lemma shift {R j} (hj : Reg.Map d R j) {F : R3 → E} (cf : Continuous F) :
    (∫ x in perBox d.L, F x) = (∫ x in perBox d.L, shifted j F x) ∧
      IntegrableOn (shifted j F) (perBox d.L) volume := by
  have diff x (_ : x ∈ perBox d.L) :=
    (hj.smooth.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt (s := perBox d.L)
  have int := integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_perBox _)
    diff hj.bij.injOn F
  rw [hj.bij.image_eq] at int
  refine ⟨int, continuous_integrableOn_perBox _ ?_⟩
  exact (ContinuousLinearMap.continuous_det.comp (hj.smooth.continuous_fderiv one_ne_zero)).abs.smul
    (cf.comp hj.smooth.continuous)

lemma trilinear (A B : R3 →L[ℝ] E) (p q : ℝ) (a b : R3) :
    p • A a - q • B b = p • (A (a-b) + (A-B) b) + (p-q) • B b := by
  rw [map_sub, sub_apply, sub_add_sub_cancel, smul_sub, sub_smul, sub_add_sub_cancel]

lemma pointwise (x : R3) :
    ‖shifted s.σ (fun y => K y (s.m y)) x - shifted s.τ (fun y => K y (s.n y)) x‖ ≤
      (δ / d.R t ^ (1.66:ℝ)) * h.w x := by
  have dep := s.ok.r_deep s.deep
  have a := mem_closedBall.mpr ((dist_eq_norm ..).le.trans (s.maps.left.shift x))
  have b := mem_closedBall.mpr ((dist_eq_norm ..).le.trans (s.maps.right.shift x))
  have lip := (h.localJet x).norm_sub_le (by payfund [dep]) le_rfl (convex_closedBall ..) a b
  have kd : ‖K (s.σ x) - K (s.τ x)‖ ≤ d.p.tierBudget 179994 * δ * h.w x :=
    lip.trans (by payfund [s.maps.pos x, dep, s.pos, s.allowance, (h.localJet _ _ a).nonneg])
  unfold shifted
  rw [trilinear]
  payfund [kd, (h.localJet _ _ a).norm_le, (h.localJet _ _ b).norm_le, s.maps.left.det x,
    (abs_abs_sub_abs_le_abs_sub ..).trans (s.maps.det x),
    s.move.value x, s.move.size (s.τ x), dep, s.pos, s.allowance]

include h in
/-- Coupling bound for weak measurements against fair kernels. -/
lemma diff :
    ‖(∫ y in perBox d.L, K y (s.m y)) - (∫ y in perBox d.L, K y (s.n y))‖ ≤
      δ / d.R t ^ (1.65:ℝ) := by
  have cont : Continuous K := continuous_iff_continuousAt.mpr fun x =>
    (h.localJet x x (mem_closedBall_self (by payfund [s.ok.r_deep s.deep]))).smooth.continuousAt
  have a := shift s.maps.left (cont.clm_apply s.left.reg.smooth.continuous)
  have b := shift s.maps.right (cont.clm_apply s.right.reg.smooth.continuous)
  rw [a.1, b.1, ← integral_sub a.2 b.2]
  apply (norm_integral_le_of_norm_le (h.integrable.integrable.const_mul _)
    (Eventually.of_forall (s.pointwise h))).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h.mass (by payfund [s.ok.r_deep s.deep, s.pos])).trans
    (by payfund [s.ok.r_deep s.deep, s.pos])

end Coupling
end

/-! ## Moment tests -/

namespace Coupling

def test (φ : R3 → R3) (y : R3) : R3 →L[ℝ] ℝ :=
  (dotCLM ℝ).flip (φ y)

variable {d : Rigging} {t δ : ℝ} {f g : R3 → R3}
  (s : Coupling d t δ f g) {φ : R3 → R3}

def friendly (hd : d.OK) (ht : t ∈ d.plan.deep)
    (hφ : JetBoundOn 2 1 1 φ univ 1000) : Fair d t (test φ) where
  w _ := 1000
  integrable := continuous_integrableOn_perBox (hf := continuous_const) _
  mass := by
    rw [setIntegral_const, real_volume_perBox (by payfund [hd.length_lower]), smul_eq_mul]
    payfund [hd.lengthShort, hd.length_lower]
  localJet _ y _ := by
    have h := (hφ y trivial).map (dotCLM ℝ).flip
    refine (h.mono (by decide) (by norm_num) (by payfund [hd.r_deep ht])).weaken ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_of_le_one_left (by norm_num) norm_dotCLM_le

include s

lemma small : MomentSmall d.L g (d.R t ^ (-1.999:ℝ)) := by
  rw [← s.right.eqn]
  exact (MomentSmall.of_curl (by payfund [s.ok.length_lower]) s.right.reg
    (fun x => (le_max_right ..).trans (s.move.size x))).mono
      (by payfund [s.ok.r_deep s.deep, s.ok.length_lower, s.ok.lengthShort])

lemma close {ε} (le : δ ≤ ε) :
    MomentSmall d.L (f-g) (ε * d.R t ^ (-1.3:ℝ)) := by
  rw [← (s.left.sub s.right).eqn]
  apply Quiet.curl_small (by payfund [s.ok.length_lower]) _ le_rfl (s.left.sub s.right).reg
  intro φ _ jet
  rw [samplePair.sub _ s.left.reg.smooth.continuous s.right.reg.smooth.continuous
    jet.contDiff.continuous]
  exact (s.diff (friendly s.ok s.deep jet)).trans (by payfund [le, s.pos, s.ok.r_deep s.deep])

end Coupling

lemma Meet.moments {d : Rigging} {k : ℕ} {v : Tape} {e : Rival} {s s' : Scan} {ε : ℝ}
    (h : Meet d k v e s s' ε) (agree : ∀ t ∈ d.plan.deep, Reg.Match d v e t (ε^8)) :
    DeepMoments d.plan ε v.viscous.base e.deep.ω ∧
    DeepMoments d.plan ε v.viscous.δ e.deep.tangent := by
  have get t (ht : t ∈ d.plan.deep) :=
    h.couplings le_rfl (by payfund [h.rate]) ht (agree t ht)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    intro t ht
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := get t ht
    simp only [deep_eq h.rival ht]
  · exact a.small
  · exact a.close (by payfund [h.rate])
  · exact b.small
  · exact b.close (by payfund [h.rate])

/-! ## Tail comparison -/

section
open Arena

abbrev tail (d : Rigging) (t : ℝ) := Split.tail d.L (splitRadius d t)

variable {d : Rigging} {t : ℝ} (hd : d.OK) (ht : t ∈ d.plan.deep)

lemma deep_radius (hd : d.OK) (ht : t ∈ d.plan.deep) :
    0 < splitRadius d t ∧ splitRadius d t ≤ d.L :=
  (compare_ok hd true).radius_le hd ht

variable [KernelTheory] (fee : KernelCost d.p)
include hd ht fee

/-- Far kernel is fair: integrable radial envelope even on moving the input. -/
def fair (o : R3) (ho : ‖o‖ ≤ d.L / 10) :
    Fair d t (fun y => kernelTail (lerayKernel (𝕜 := ℝ)) d.L (splitRadius d t) (o-y)) := by
  have dep := hd.r_deep ht
  obtain ⟨hr, hL⟩ := deep_radius hd ht
  obtain ⟨int, mass⟩ := weight_integral hr hL ho
  refine ⟨fun x => d.p.tierBudget 179992 * weight (splitRadius d t) o x, int.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    have ll : Real.log (2 * d.L / splitRadius d t) ≤ d.p.tierBudget 0 := by
      apply log_tierBudget (by payfund [hr, hL]); unfold splitRadius nearScale
      payfund [dep, hd.length_lower, hd.lengthShort]
    apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans mass) (by payfund [])).trans
    push_cast
    payfund [ll, fee.shell, shellC_pos (d := 3)]
  · intro x y le
    rw [Metric.mem_closedBall, dist_eq_norm] at le
    let L := -(ContinuousLinearMap.id ℝ R3)
    simp only [sub_eq_add_neg]
    have jet := (lerayKernel_bound (𝕜 := ℝ)).tail_jetNorm (.inr hL) (o-y) 1
    rw [sub_eq_add_neg] at jet
    refine (jet.pull (a := o) (L := L) ?_).weaken ?_
    · dsimp only [L]
      rw [norm_neg]
      unfold splitRadius nearScale
      payfund [dep, fee.kernel, newtonC_pos, ContinuousLinearMap.norm_id_le (E := R3) (𝕜 := ℝ)]
    · have dist : dist o x ≤ ‖o + -y‖ + ‖y - x‖ := by
        simpa only [dist_eq_norm, sub_eq_add_neg] using dist_triangle o y x
      push_cast
      unfold Arena.weight splitRadius nearScale
      payfund [le, dist, dep, fee.kernel, newtonC_pos]

omit hd ht in
lemma Coupling.tail_diff {δ f g} (s : Coupling d t δ f g) {o : R3} (ho : ‖o‖ ≤ d.L / 10) :
    ‖tail d t f o - tail d t g o‖ ≤ δ / d.R t ^ (1.65:ℝ) := by
  obtain ⟨hr, hL⟩ := deep_radius s.ok s.deep
  have eq {m u} (hm : Prim d.L u m) :
      tail d t u o =
        ∫ y in perBox d.L, kernelTail lerayKernel d.L (splitRadius d t) (o-y) (m y) := by
    rw [← hm.eqn, tail, Split.tail, TailBS.tail_eq hr (hr.trans_le hL) hm.reg.smooth,
      restrictCell lerayKernel_bound hr hL m ho]
  rw [eq s.left, eq s.right]
  exact s.diff (fair s.ok s.deep fee o ho)

/-- For crude excesses already tiny in vorticity. -/
lemma tail_bound {f g} (cf : Continuous f) (cg : Continuous g) {A : ℝ}
    (le : ∀ y, ‖(f y : R3) - g y‖ ≤ A) (o : R3) :
    ‖tail d t f o - tail d t g o‖ ≤ d.p.tierBudget 130000 * A := by
  obtain ⟨hr, hL⟩ := deep_radius hd ht
  have hl := hr.trans_le hL
  rw [← Pi.sub_apply, ← Split.tail_sub hl hr cf cg, Split.tail, Pi.sub_apply]
  have both : ∀ {L}, 0 < L → ‖biotSavart L (f - g) o‖ ≤ TailBS.C * L * A :=
    fun pos => TailBS.near_le pos (fun y _ => le y)
  exact (norm_sub_le ..).trans ((add_le_add (both hl) (both hr)).trans
    (by payfund [hd.lengthShort, hr, hL, fee.tail, TailBS.one_le, le o]))

end

/-! ## Physical far discrepancy through scaled steps -/

/-- Base comparison to accuracy Δ², secant to accuracy Δ. -/
def Eye.loss (i : Eye) (Δ : ℝ) : ℝ :=
  match i with
  | .side _ => Δ^2
  | .sec => Δ

/-- Approximation to each eye: use actual base (both sides) and tangent. -/
def Eye.key (i : Eye) (f : Pool) (t : ℝ) :=
  match i with
  | .side _ => f.w 0 t
  | .sec => dParam f.w 0 t

def Eye.vort (i : Eye) (p : TierBudgets) (f : Pool) (t : ℝ) :=
  i.see p (fun b => f.w (p.pair 0 b) t)

variable [KernelTheory]

/-- That approximation survives applying the tail operator, globally. -/
lemma Play.tail_key {d : Rigging} {k s c f g}
    (h : Play d k .T (compareLeg d) c 0 s f g)
    (hd : d.OK) (fee : KernelCost d.p)
    {t} (ht : t ∈ d.plan.deep) (o : R3) (i : Eye) :
    ‖tail d t (i.vort d.p f t) o - tail d t (i.key f t) o‖ ≤ (d.p.bond 144000)⁻¹ := by
  have shot := h.flows.vort.shot t ht
  have jet := h.access.jet shot
  have ck : Continuous (i.key f t) := by
    cases i with
    | side _ => exact (jet (.side false)).contDiff.continuous
    | sec => exact (shot.tan _ h.access.turns).contDiff.continuous
  refine (tail_bound hd ht fee (jet i).contDiff.continuous ck
    (A := (d.p.bond 144500)⁻¹) (fun y => ?_) o).trans (by payfund [])
  cases i with
  | sec => exact (h.access.error shot y trivial).norm_le
  | side b =>
    cases b
    · change ‖f.w 0 t y - f.w 0 t y‖ ≤ _
      rw [sub_self, norm_zero]; payfund []
    · change ‖f.w (d.p.pair 0 true) t y - f.w (d.p.pair 0 false) t y‖ ≤ _
      rw [step_diff d.p (fun b => f.w (d.p.pair 0 b) t y), norm_smul,
        ← step_apply, Real.norm_eq_abs, abs_of_pos (by payfund [])]
      exact (mul_le_mul_of_nonneg_left (jet .sec y trivial).norm_le (by payfund [])).trans
        (by payfund [h.access.cost.1, h.access.cost.2])

/-- Context: state agreement suffices to couple at this time. -/
structure Return (d : Rigging) (k : ℕ) (v : Tape) (e : Rival) (s s' : Scan)
    (ε t Δ : ℝ) extends Meet d k v e s s' ε where
  time : t ∈ d.plan.deep
  fee : KernelCost d.p
  lo : ε ^ 8 ≤ Δ
  hi : Δ ≤ d.p.tierBudget 179000
  agree : Reg.Match d v e t Δ

namespace Return

variable {d : Rigging} {k : ℕ} {v : Tape} {e : Rival} {s s' : Scan} {ε t Δ : ℝ}
    (h : Return d k v e s s' ε t Δ)
include h

omit [KernelTheory] in
lemma price (i : Eye) : ε ^ 20 ≤ i.loss Δ := by
  cases i <;> dsimp [Eye.loss] <;> payfund [h.rate, h.lo]

lemma tail_gap {o : R3} (ho : ‖o‖ ≤ d.L / 10) (i : Eye) :
    ‖tail d t (i.vort d.p v.toPool t) o - tail d t (i.vort d.p e.toPool t) o‖ ≤
      i.loss Δ / d.R t ^ (1.6:ℝ) := by
  obtain ⟨a, b⟩ := h.couplings h.lo h.hi h.time h.agree
  have sealed : Nonempty (Coupling d t (i.loss Δ) (i.key v.toPool t) (i.key e.toPool t)) := by
    cases i
    · exact a
    · exact b
  obtain ⟨coupling⟩ := sealed
  have av := h.visc.tail_key h.ok h.fee h.time o i
  have be := h.euler.tail_key h.ok h.fee h.time o i
  rw [norm_sub_rev] at be
  exact (triangle4 av (coupling.tail_diff h.fee ho) be).trans
    (by payfund [h.price i, h.rate, h.ok.r_deep h.time])

omit [KernelTheory] in
lemma inc_gap (o : R3) (i : Eye) :
    ‖i.see d.p (fun b => (s.pt (d.p.pair 0 b)).w t) o -
      i.see d.p (fun b => (s'.pt (d.p.pair 0 b)).w t) o‖ ≤
        2 * (ε ^ 100 * d.R t ^ (-1.3:ℝ)) := by
  have gap x (hx : |x| ≤ 1) : ‖(s.pt x).w t o - (s'.pt x).w t o‖ ≤
      ε ^ 100 * d.R t ^ (-1.3:ℝ) :=
    (h.echo.drift _ hx _ h.time o trivial).norm_le
  cases i with
  | side b => exact (gap _ (h.visc.access.one b)).trans (by payfund [h.rate, h.ok.r_deep h.time])
  | sec =>
    simp only [Eye.see, Play.inc_step, Pi.sub_apply]
    rw [sub_sub_sub_comm, two_mul]
    exact (norm_sub_le ..).trans (add_le_add (gap _ (by norm_num)) (gap _ (by norm_num)))

lemma far_gap {o : R3} (ho : ‖o‖ ≤ d.L / 10) (i : Eye) :
    ‖i.see d.p (fun b => far d s v.toPool (d.p.pair 0 b) t) o -
      i.see d.p (fun b => far d s' e.toPool (d.p.pair 0 b) t) o‖ ≤
        i.loss Δ / d.R t ^ (1.29:ℝ) := by
  rw [h.visc.far_split h.ok h.time, h.euler.far_split h.ok h.time, Pi.add_apply, Pi.add_apply,
    add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (h.inc_gap o i) (h.tail_gap ho i)).trans
    (by payfund [h.price i, h.rate, h.ok.r_deep h.time]))

/-- Far agreement in Gevrey jets, by logarithmic interpolation. -/
lemma gap (q : ℕ) (i : Eye) {o : R3} (ho : ‖o‖ ≤ d.p.seat) :
    JetBoundAt q 2 (innerRadius d t)
      (i.see d.p (fun b => far d s v.toPool (d.p.pair 0 b) t) -
       i.see d.p (fun b => far d s' e.toPool (d.p.pair 0 b) t))
      o (i.loss Δ / d.R t ^ (1.28:ℝ)) := by
  have dep := h.ok.r_deep h.time
  have sub (y) (hy : y ∈ Metric.closedBall o (2 * farRadius d t)) : ‖y‖ ≤ d.L / 10 := by
    apply (norm_le_norm_add_norm_sub o y).trans
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
    payfund [ho, hy, dep, h.ok.length_lower]
  have jet := interp_log (v := d.p.tierBudget 0) (k := q)
    (fun j => ((h.visc.far_jet h.ok h.time h.fee i j).sub
      (h.euler.far_jet h.ok h.time h.fee i j)).subset (subset_univ _))
    (by payfund [dep]) (by payfund []) (by
      rw [← d.p.bond_eq]
      dsimp [Leg.fee, compareLeg, lateLeg]
      payfund [dep, h.price i, h.rate]) (fun y hy => h.far_gap (sub y hy) i)
  exact (jet.shrink (by payfund [dep])).weaken (by payfund [dep, h.price i, h.rate])

end Return

/-! ## Transfer to chart frame at common (feedback-shifted) point -/

open Z.Part Metric

omit [KernelTheory] in
/-- The secant of a perturbation-dependent function at perturbed
observation points. We just pay the Lipschitz constant and the
fixed-position secant. -/
lemma perturb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : TierBudgets) (f : Bool → R3 → E) (z : Bool → R3) (hz : ‖step p z‖ ≤ 1)
    {A B : ℝ} (ha : 0 ≤ A)
    (lip : ‖f true (z true) - f true (z false)‖ ≤ A * ‖z true - z false‖)
    (val : ‖step p f (z false)‖ ≤ B) :
    ‖step p (fun b => f b (z b))‖ ≤ A + B := by
  have eq : step p (fun b => f b (z b)) =
      p.factor • (f true (z true) - f true (z false)) + step p f (z false) := by
    rw [step_apply, step, step, ← smul_add, sub_add_sub_cancel]
  rw [eq]
  refine (norm_add_le ..).trans (add_le_add ?_ val)
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_left lip (norm_nonneg _)).trans
  rw [mul_left_comm, ← norm_smul]
  exact mul_le_of_le_one_right ha hz

namespace Return

variable {d : Rigging} {k : ℕ} {v : Tape} {e : Rival} {s s' : Scan} {ε t Δ : ℝ}
    (h : Return d k v e s s' ε t Δ)

abbrev scale (d : Rigging) (t : ℝ) := d.R t ^ (0.05:ℝ)

def field (_ : Return d k v e s s' ε t Δ) (b : Bool) : R3 → Graph.Vel :=
  (input d .T (compareLeg d) true 0 s v.toPool).far t b -
    (input d .T (compareLeg d) false 0 s' e.toPool).far t b

include h

lemma here (i : Eye) {x} (hx : x ∈ (T.chart d).dom) :
    JetBoundAt 1 2 (frameRadius d)
      (fun y => i.see d.p h.field (x + axes d t y)) 0
      (i.loss Δ / d.R t ^ (0.20:ℝ)) := by
  have av := (h.visc.far_jet h.ok h.time h.fee i 1).contDiff.differentiable (by simp)
  have be := (h.euler.far_jet h.ok h.time h.fee i 1).contDiff.differentiable (by simp)
  unfold field
  erw [Eye.see_sub, h.visc.far_beta h.ok h.time, h.euler.far_beta h.ok h.time]
  simp_rw [Pi.sub_apply, ← Frame.beta_sub _ _ _ (av _) (be _)]
  have near := (T.deck h.ok).near _ (h.visc.ok.sub h.time) _ hx
  refine (h.visc.ok.transfer h.ok h.time hx (h.gap _ i near)).weaken ?_
  dsimp [compareLeg, lateLeg, Leg.fee]
  payfund [h.ok.r_deep h.time, h.price i, h.rate]

variable {x : R3} (hx : x ∈ T.hearth d 0.76)
include hx

lemma disk (i : Eye) :
    JetBoundOn 1 2 (frameRadius d) (fun y => i.see d.p h.field (x + axes d t y))
      (closedBall 0 1) (i.loss Δ / d.R t ^ (0.20:ℝ)) := by
  intro y hy
  have lit : x + axes d t y ∈ T.lit d :=
    T.shift h.ok hx (r := 1) (by norm_num) (h.visc.ok.axes_box h.ok h.time x
      (mem_closedBall_zero_iff.mp hy))
  exact recenter (h.here i (T.lit_chart h.ok lit))

/-- Frame agreement survives movement of observation point. -/
lemma moves (z : Bool → R3) (small : ∀ i : Eye, ‖i.see d.p z‖ ≤ 1) :
    Graph.Both d.p.factor (fun b => h.field b (x + axes d t (z b)))
      (Δ^2 / (scale d t * d.p.tierBudget 179500^20))
      (Δ / (scale d t * d.p.tierBudget 179500^20)) := by
  have dep := h.ok.r_deep h.time
  have inside (b) : z b ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr (small (.side b))
  have side b : JetBoundOn 1 2 (frameRadius d) (fun y => h.field b (x + axes d t y))
      (closedBall 0 1) (Δ^2 / d.R t ^ (0.20:ℝ)) := h.disk hx (.side b)
  have lip := (side true).norm_sub_le (by payfund []) le_rfl (convex_closedBall ..)
    (inside true) (inside false)
  have val := (h.disk hx .sec _ (inside false)).norm_le
  dsimp only [Eye.loss] at val
  exact ⟨fun b => (side b _ (inside b)).norm_le.trans (by payfund [h.rate, h.lo, dep]),
    (perturb d.p (fun b y => h.field b (x + axes d t y)) z (small .sec)
      (by payfund [h.rate, h.lo, dep]) lip val).trans (by payfund [h.rate, h.lo, h.hi, dep])⟩

/-- Use Euler state for the movement, as required by `FarDiff`. -/
lemma observe (center : R3) :
    let S := stage (compareLeg d) d center
    Graph.Both S.s (fun b => h.field b (S.flat t x (hist d.p e.plot 0 t b x)))
      (Δ^2 / (S.c t * S.M^20)) (Δ / (S.c t * S.M^20)) := by
  intro S
  let L := -(scale d t)⁻¹ • GS.s.smulRight ez
  have eq (u) : S.flat t x u = x + axes d t (L u) := by
    change x - (_ • ez) = x + axes d t (-(scale d t)⁻¹ • (GS.s u • ez))
    rw [map_smul, map_smul, axes, vertScale_ez, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    change -((d.R t^3)⁻¹ / scale d t * GS.s u) = _
    ring
  simp_rw [eq]
  refine h.moves hx (fun b => L (hist d.p e.plot 0 t b x)) (fun i => ?_)
  rw [Eye.see_map]
  let u := i.see d.p fun b => hist d.p e.plot 0 t b x
  have hu : ‖u‖ ≤ d.p.tierBudget 178000 := by
    unfold u
    rw [← Eye.see_apply]
    exact (h.sharp'.pair t h.time i x (T.sub (by norm_num) hx)).norm_le
  have su : ‖GS.s u‖ ≤ ‖u‖ := PiLp.norm_apply_le u 6
  change ‖-(scale d t)⁻¹ • (GS.s u • ez)‖ ≤ 1
  rw [norm_smul, norm_smul, norm_neg, norm_ez]
  payfund [hu, su, h.ok.r_deep h.time]

end Return

lemma reflect (k) : AllReady fun d => Reflect d k := by
  filter_upwards [kernelCost] with p fee
  rintro d rfl ok
  refine ⟨?_, fun h => h.moments⟩
  intro v e s s' ε h Δ lo hi agree center warm t ht x hx
  have hot : x ∈ T.hearth d 0.76 :=
    T.shift ok (a := 0.80) warm (by norm_num) hx
  let rt : Return d k v e s s' ε t Δ := ⟨h, ht, fee, lo, hi, agree _ ht⟩
  exact rt.observe hot center

public theorem comparisonTheory [Graph.Law] [AdmissionTheory] [Reg.Theory] :
    ComparisonTheory :=
  race_of_reflect reflect

end VorticityPreparation.LayerGeneration.Z

end

end OAI.MathematicalPhysics.NavierStokes
