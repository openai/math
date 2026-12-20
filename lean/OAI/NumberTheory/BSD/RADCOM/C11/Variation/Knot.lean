module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Plan
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Endgame
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Grid
import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivPull
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Evaluation at the homogeneity center

After limiting divergence has isolated the smooth terms, pull the
remaining fields to the 2-plane (dilation, width). At dilation 1
and strictly negative width close to zero, chosen at differentiability
points, the directional contribution minus the order-zero contribution
is nonnegative by homogeneity and monotonicity. Hence isolate the smooth terms
and pass back to width zero.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

universe u
variable {L : Type u} [RankLat L] {D : Type}

open MeasureTheory
open DivBound

namespace Plan
variable (s : Plan L D)

abbrev Plane := ℝ × ℝ

def line : Plane →L[ℝ] Position D :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight s.x).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma line_eq (p) : s.line p = (p.1 • s.x, p.2) := rfl

def arrow (i : s.Bin) (j : s.Edge) : Plane := ((2:ℝ)⁻¹, -s.z i j)

def E (i : s.Bin) (j : s.Edge) (p : Position D) :=
  s.k.jump j * s.hard p i j

lemma line_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x} (h : DifferentiableAt ℝ f x) (v) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have k : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul (hasDerivAt_const _ v)).const_add x
  exact HasFDerivAt.comp_hasDerivAt _ (by simpa using h.hasFDerivAt) k

lemma smooth_ct (i) : ContDiff ℝ 1 (fun p => s.smooth p i) := by
  simp only [smooth, HMat.quad_eq_inner]
  refine ContDiff.add (ContDiff.inner ℝ contDiff_fst ?_) (by fun_prop)
  exact (QMat.mulL _).contDiff.comp contDiff_fst

def differential (p) (i) := fderiv ℝ (fun r => s.smooth r i) p (s.flow i 0)

/-- Smooth part of (F4) after width limit. -/
def bulk (p) :=
  s.due p + ∑ i, (s.differential p i - s.smooth p i * s.rent i 0)

lemma differential_eq (p i) :
    s.differential p i =
      2 * ⟪(s.flow i 0).1, (s.inc i).mat * p.1⟫ + (s.flow i 0).2 * s.mass i := by
  apply (line_deriv ((s.smooth_ct i).differentiable one_ne_zero p) _).unique
  have d := hasDerivAt_id' (0:ℝ)
  let v := s.flow i 0
  have e (t : ℝ) : s.smooth (p+t • v) i =
      t^2 * (s.inc i).quad v.1 +
      t * (2 * ⟪v.1, (s.inc i).mat * p.1⟫ + v.2 * s.mass i) + s.smooth p i := by
    simp only [smooth, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [add_comm p.1, HMat.quad_add, HMat.quad_smul, real_inner_smul_left]
    ring
  rw [show (fun t : ℝ => s.smooth (p+t • s.flow i 0) i) = _ from funext e]
  simpa using ((((d.pow 2).mul_const ((s.inc i).quad v.1)).add
    (d.mul_const (2 * ⟪v.1, (s.inc i).mat * p.1⟫ + v.2 * s.mass i))).add_const (s.smooth p i))

/-- Boundary terms with homogeneous scaling. -/
lemma euler {F : Plane → ℝ} {z : ℝ} {f : ℝ → ℝ}
    (hm : Monotone f)
    (he : ∀ w : Plane, 0 < w.1 → F w = w.1^2 * f ((w.2-z)/w.1^2 + z)) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ F (1,t) ∧
      (t ≤ 0 → F (1,t) ≤ fderiv ℝ F (1,t) ((2:ℝ)⁻¹,-z)) := by
  let g (w : Plane) := (w.2-z)/w.1^2 + z
  filter_upwards [hm.ae_differentiableAt] with t ht
  have eg : g (1,t) = t := by simp [g]
  have hf : DifferentiableAt ℝ F (1,t) := by
    have h₁ : DifferentiableAt ℝ g (1,t) := by unfold g; fun_prop (disch := simp)
    apply DifferentiableAt.congr_of_eventuallyEq (f := fun w => w.1^2 * f (g w))
    · exact DifferentiableAt.mul (by fun_prop) ((eg.symm ▸ ht).comp _ h₁)
    · filter_upwards [(continuous_fst.tendsto ((1:ℝ),t)).eventually (lt_mem_nhds zero_lt_one)]
        with w hw using he w hw
  refine ⟨hf, fun ht0 => ?_⟩
  let v : Plane := ((2:ℝ)⁻¹,-z)
  let q (r : ℝ) := ((1:ℝ),t) + r • v
  have d := hasDerivAt_id' (0:ℝ)
  have da : HasDerivAt (fun r => (q r).1^2) 1 0 := by
    convert! ((d.mul_const (2:ℝ)⁻¹).const_add 1).pow 2 using 1
    norm_num
  have db : HasDerivAt (fun r => (q r).2 - z) (-z) 0 := by
    simpa only [one_mul] using! ((d.mul_const (-z)).const_add t).sub_const z
  have dg : HasDerivAt (fun r => g (q r)) (-t) 0 := by
    convert! (db.div da (by simp [q])).add_const z using 1
    simp [q]; ring
  have e : g (q 0) = t := by simpa [q] using eg
  have dt : HasDerivAt f (deriv f t) (g (q 0)) := by rw [e]; exact ht.hasDerivAt
  have dh : HasDerivAt (fun r => F (q r)) (f t + deriv f t * (-t)) 0 := by
    have hd := da.mul (dt.comp 0 dg)
    have hq : Continuous (fun r => (q r).1) := by unfold q; fun_prop
    apply HasDerivAt.congr_of_eventuallyEq
    · simpa only [Function.comp_apply, e, one_mul, q, zero_smul, add_zero,
        one_pow, eg] using hd
    · filter_upwards [(hq.tendsto 0).eventually (lt_mem_nhds
        (show (0:ℝ) < (q 0).1 from by simp [q]))] with r hr using he _ hr
  have eq := (line_deriv hf v).unique dh
  rw [eq, he _ zero_lt_one, show ((1,t) : Plane).fst = 1 from rfl,
      one_pow, one_mul, div_one, sub_add_cancel]
  exact le_add_of_nonneg_right (mul_nonneg hm.deriv_nonneg (neg_nonneg.mpr ht0))

namespace Valid
variable {s} (h : s.Valid)
include h

lemma continuous_E (i j) : Continuous (s.E i j) :=
  continuous_const.mul
    ((h.base.continuous_hard (h.winner _) (h.winner _) (s.ordered i)).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)))

lemma evaluation (i j) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ (s.E i j ∘ s.line) (1,t) ∧
      (t ≤ 0 →
        s.E i j (s.line (1,t)) ≤ fderiv ℝ (s.E i j ∘ s.line) (1,t) (s.arrow i j)) := by
  apply euler (z := s.z i j) (f := fun t => s.E i j (s.x,t))
  · intro a b le
    exact mul_le_mul_of_nonneg_left
      (h.base.mono_hard (h.winner _) (s.ordered i) _ (sub_le_sub le le_rfl))
      (s.k.jump_pos _).le
  · intro p hp
    simp only [Function.comp_apply, line_eq, E, hard, add_sub_cancel_right]
    have e := h.base.scale_hard (A := s.A i) (B := s.B i) (h.winner _) (h.winner _) (s.ordered i) s.x
      ((p.2 - s.z i j)/p.1^2) hp
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')] at e
    rw [e]
    ring

variable [Finite D]

omit [Finite D] in
lemma continuous_bulk : Continuous s.bulk := by
  have := h.cont
  unfold bulk
  simp_rw [differential_eq]
  unfold due smooth
  fun_prop

lemma plane (fin : FiniteBalance.{u}) :
    ∃ Ω, ((1,0) : Plane) ∈ interior Ω ∧ DivBound Ω
      (fun p => ∑ i, ∑ j, s.E i j (s.line p) • s.arrow i j)
      (fun p => (∑ i, ∑ j, s.E i j (s.line p)) - s.bulk (s.line p)) := by
  obtain ⟨Ω,hΩ,d⟩ := h.domain fin
  have clean : DivBound Ω
      (fun p => ∑ i, ∑ j, s.E i j p • s.interiorDir i j)
      (fun p => (∑ i, ∑ j, s.E i j p) - s.bulk p) := by
    apply (d.add (DivBound.sum (s := Finset.univ) (fun i _ =>
      DivBound.rankOne (s.smooth_ct i) (-s.flow i 0)))).congr
    · intro p _
      simp only [E, smul_neg, Finset.sum_neg_distrib]
      abel
    · intro p _
      simp only [E, bulk, differential, map_neg, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib]
      abel
  refine ⟨s.line ⁻¹' interior Ω, ?_, ?_⟩
  · rw [(isOpen_interior.preimage s.line.continuous).interior_eq,
      Set.mem_preimage, line_eq]
    simpa using hΩ
  · have g : Continuous (fun p => ∑ i, ∑ j, s.E i j p • s.arrow i j) :=
      continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
        (h.continuous_E i j).smul continuous_const))
    have gm : ∀ p ∈ Ω, s.line (∑ i, ∑ j, s.E i j p • s.arrow i j) =
        ∑ i, ∑ j, s.E i j p • s.interiorDir i j := by
      intro p _
      simp only [map_sum, map_smul]; rfl
    have maps : Set.MapsTo (fun p => 0 + s.line p) (s.line ⁻¹' interior Ω) (interior Ω) :=
      fun p hp => by simpa using (show s.line p ∈ interior Ω from hp)
    simpa only [zero_add] using clean.pull 0 s.line g.continuousOn gm maps

lemma bulk_nonpos (fin : FiniteBalance.{u}) : s.bulk (s.x,0) ≤ 0 := by
  by_contra! hp
  obtain ⟨Ω,hΩ,d⟩ := h.plane fin
  let U := {t : ℝ | ((1,t) : Plane) ∈ interior Ω ∧ 0 < s.bulk (s.line (1,t))}
  have hu : IsOpen U :=
    (isOpen_interior.preimage (continuous_const.prodMk continuous_id)).inter
      (isOpen_lt continuous_const (h.continuous_bulk.comp
        (s.line.continuous.comp (continuous_const.prodMk continuous_id))))
  have hu0 : 0 ∈ U := ⟨hΩ, by simpa [line_eq] using hp⟩
  have hn : (U ∩ Set.Iio 0).Nonempty :=
    mem_closure_iff.mp (show (0:ℝ) ∈ closure (Set.Iio 0) by simp) U hu hu0
  have dense := Measure.dense_of_ae
    (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h.evaluation i j)
  obtain ⟨t, ⟨⟨ht,pos⟩,neg⟩, ev⟩ :=
    dense.inter_open_nonempty _ (hu.inter isOpen_Iio) hn
  have bound := d.le ht (HasDivAt.sum fun i _ => HasDivAt.sum fun j _ =>
    HasDivAt.rankOne (ev i j).1.hasFDerivAt (s.arrow i j))
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => (ev i j).2 (Set.mem_Iio.mp neg).le
  linarith only [pos, le, bound]

lemma estimate (fin : FiniteBalance.{u}) : s.Estimate := by
  have bin (i) :
      s.differential (s.x,0) i - s.smooth (s.x,0) i * s.rent i 0 =
      (s.mix i - s.fee i * s.mass i) - s.curve * s.k.lo^2 * s.mass i -
      s.score i * (s.inc i).quad s.x := by
    rw [differential_eq, h.flow₁, h.flow₀, smooth, rent, mix]
    rw [inner_add_left, real_inner_comm (s.offset i),
      real_inner_smul_left, real_inner_smul_left, HMat.quad_eq_inner,
      Levels.lo]
    ring
  have k := h.bulk_nonpos fin
  rw [bulk, due] at k
  simp_rw [bin] at k
  rw [Finset.sum_sub_distrib, h.sum_score, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h.total_mass] at k
  unfold Estimate
  linarith only [k]

end Valid
end Plan

public theorem knotTheorem (fin : FiniteBalance.{u}) : KnotTheorem.{u} :=
  fun _ h => h.estimate fin

end OAI.NumberTheory.BSD.RADCOM.Variation
