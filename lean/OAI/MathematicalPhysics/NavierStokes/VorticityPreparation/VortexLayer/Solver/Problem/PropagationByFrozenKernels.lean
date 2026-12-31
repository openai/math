module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Solver.FrozenGaussianKernel
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates

import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.Analysis.VectorCalculus.PartialDerivatives
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Vertical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Propagation by frozen kernels

Qualitative regularity of the linear parametrix applied to loads in
the strong gauge. We work on vertical lines until projecting onto
horizontal bands, because the source may lack horizontal regularity.
We check integrability of each convolution and source-time integral,
and give the calculus rules in the output parameters.

In the second part we project horizontally to solve the
one-step problem, modulo estimates for a single pair of times.
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer.Solver.Problem

open Spec Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastVector

variable {Q : ℕ} {vis : Bool} (p : Problem Q vis)

/-! ## The linear parametrix (before horizontal projection) -/

section Dynamics

abbrev Column := Bool × R2

def point (X : Column) (z : ℝ) := (X.1, put X.2 z)

theorem point_surj (x : Bool × R3) : ∃ X z, point X z = x :=
  ⟨(x.1, hor x.2), x.2 2, Prod.ext rfl (put_hor _)⟩

/-- Minimal cylinder regularity for convolution. -/
def Fits (f : Path) : Prop :=
  ∀ X, IsSource (fun s z => f s (point X z))

def clip (t : ℝ) := max p.t₀ (min p.t₁ t)

def body (F : Load) (t : ℝ) := F.2 (p.clip t)

/-- Action of the kernel from a fixed input time. -/
def send (K : Kernel) (t s : ℝ) (f : State) : State := fun (b, x) =>
  ∫ y, K (t, x 2) s y • f (b, put (hor x) y)

/-- Propagate initial datum and source with damping. The source is extended
by time-clipping so regularity rules apply across the endpoints. -/
def propagate (K : Kernel) (F : Load) (t : ℝ) : State := fun x =>
  p.damp.pos t
    (p.damp.neg p.t₀ (send K t p.t₀ F.1 x) +
      ∫ s in p.t₀..t, p.damp.neg s (send K t s (p.body F s) x))

/-- A vertical derivative in d units. -/
def HasVert (d : ℝ) (f g : State) : Prop :=
  ∀ X z, HasDerivAt (fun y => f (point X y)) (d⁻¹ • g (point X z)) z

theorem send_point (K : Kernel) (t s) (f : State) (X z) :
    send K t s f (point X z) = ∫ y, K (t, z) s y • f (point X y) := by
  simp [send, point]

variable {p} {F : Load} {A : ℝ}

lemma body_eq {t : ℝ} (ht : t ∈ p.I) : p.body F t = F.2 t := by
  rw [body, clip, min_eq_right ht.2, max_eq_right ht.1]

lemma Good.one_rhs (h : p.Good) : 1 ≤ rhsOrder Q vis := by
  have := h.order
  unfold rhsOrder
  split <;> omega

/-! ### Input regularity -/

def shift (f : State) (u : ℝ) : State := fun x => f (x.1, x.2 + u • ez)

lemma shift_point (f : State) (u : ℝ) (X z) :
    shift f u (point X z) = f (point X (z + u)) := by
  simp [point, shift, put_add_right]

namespace Good
variable {f : State} {q : ℕ} {t : ℝ} (h : p.Good)
include h

lemma shift_sub (hf : (p.gauge q t).Bounds f A) (hq : 1 ≤ q) (u : ℝ) :
    (p.gauge 0 t).Bounds (shift f u - f) (|u| / p.d t * A) := by
  have aux {g : R3 → GS} (hg : (Vert p.w (p.d t) q).Bounds g A) :
      (Vert p.w (p.d t) 0).Bounds (fun x => g (x + u • ez) - g x) (|u| / p.d t * A) := by
    have hd := h.d_pos t
    rw [show |u| / p.d t = |u / p.d t| by rw [abs_div, abs_of_pos hd]]
    refine (((hg.vert_le hq).vert_diff u).csmul _).congr fun x => ?_
    rw [vdiff_apply]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    rw [← inv_div, inv_smul_smul₀ (div_ne_zero hd.ne' hu)]
  refine Gauge.pair_iff.mpr ⟨fun b => aux (hf.face b), (aux hf.delta).congr fun x => ?_⟩
  rw [← smul_sub, sub_sub_sub_comm]
  rfl

lemma point_cont (hf : (p.gauge q t).Bounds f A) (hq : 1 ≤ q) (X) :
    Continuous (fun z => f (point X z)) := by
  let B : NNReal := ⟨A / p.d t, div_nonneg hf.nonneg (h.d_pos t).le⟩
  refine (LipschitzWith.of_dist_le_mul (K := B) (fun z y => ?_)).continuous
  have hb := (h.shift_sub hf hq (z - y)).norm_le (point X y)
  rw [Pi.sub_apply, shift_point, add_sub_cancel] at hb
  rw [dist_eq_norm, Real.dist_eq]
  exact hb.trans_eq (show _ = A / p.d t * |z - y| by ring)

lemma fits_const (hf : (p.gauge q t).Bounds f A) (hq : 1 ≤ q) :
    Fits (fun _ => f) :=
  fun X => ⟨fun _ => h.point_cont hf hq X, fun _ _ => continuousWithinAt_const,
    A, fun _ _ => hf.norm_le _⟩

end Good

lemma Strong.fits_init (hf : p.Strong F A) (h : p.Good) : Fits (fun _ => F.1) :=
  h.fits_const hf.initial (le_trans (by decide) h.order)

lemma Strong.fits_body (hf : p.Strong F A) (h : p.Good) : Fits (p.body F) := by
  have hm (t) : p.clip t ∈ p.I := (projIcc _ _ h.time t).property
  have hc : Continuous p.clip := continuous_const.max (continuous_const.min continuous_id)
  have hmono : Monotone p.clip := fun _ _ hl => monotone_projIcc h.time hl
  refine fun X => ⟨fun s => h.point_cont (hf.bounds _ (hm s)) h.one_rhs X, ?_,
    A, fun s _ => (hf.bounds _ (hm s)).norm_le _⟩
  intro s z
  rcases (hm s).2.eq_or_lt with he | hs
  · refine continuousWithinAt_const.congr ?_ (Eq.refl _)
    intro t ht
    unfold body
    rw [le_antisymm ((hm t).2.trans_eq he.symm) (hmono ht)]
  exact (hf.right _ ⟨(hm s).1, hs⟩ (point X z)).comp hc.continuousWithinAt
    (fun _ ht => hmono ht)

/-! ### Output differentiation at fixed input time -/

variable {g : Path} {K L : Kernel}

lemma Fits.regular (hg : Fits g) (hK : CompactKernel K) (X : Column) :
    Regular (fun x : ℝ × ℝ => fun s => send K x.1 s (g s) (point X x.2)) := by
  simp_rw [send_point]
  exact hK.regular (hg X)

lemma Fits.send_deriv (hg : Fits g) (hK : CompactKernel K) (hL : CompactKernel L)
    {w : ℝ → ℝ × ℝ} (hw : Continuous w)
    (hd : ∀ s r y, HasDerivAt (fun t => K (w t) s y) (L (w r) s y) r)
    (X s r) :
    HasDerivAt (fun t => send K (w t).1 s (g s) (point X (w t).2))
      (send L (w r).1 s (g s) (point X (w r).2)) r := by
  simp_rw [send_point]
  exact (hK.comp hw).deriv (hL.comp hw) (hg X) s (hd s) r

lemma Fits.send_add (hg : Fits g) (hK : CompactKernel K) (hL : CompactKernel L)
    (t s X z) :
    send (fun x s y => K x s y + L x s y) t s (g s) (point X z) =
      send K t s (g s) (point X z) + send L t s (g s) (point X z) := by
  simp only [send_point, add_smul]
  exact integral_add (hK.integrable (hg X) ..) (hL.integrable (hg X) ..)

private def weighted (w : ℝ × ℝ → ℝ) (K : Kernel) : Kernel :=
  fun x s y => w x * K x s y

private lemma weighted_compact {w : ℝ × ℝ → ℝ} (hw : Continuous w)
    (hK : CompactKernel K) : CompactKernel (weighted w K) :=
  hK.mul (hw.comp continuous_fst.fst)

private lemma send_weighted (w K t s f X z) :
    send (weighted w K) t s f (point X z) =
      w (t, z) • send K t s f (point X z) := by
  simp [weighted, send_point, mul_smul, integral_smul]

namespace Good

variable (h : p.Good)
include h

private def shrinkKernel (p : Problem Q vis) (K : Kernel) :=
  weighted (fun x => (p.d x.1)⁻¹) K

private lemma shrink_compact (hK : CompactKernel K) :
    CompactKernel (shrinkKernel p K) :=
  weighted_compact ((h.d_cont.comp continuous_fst).inv₀ (fun _ => (h.d_pos _).ne')) hK

lemma kernel_vert (hg : Fits g) (j t s) :
    HasVert (p.d t) (send (p.kernel j) t s (g s)) (send (p.kernel (j + 1)) t s (g s)) :=
  fun X z => (hg.send_deriv (h.kernel_compact _) (h.shrink_compact (h.kernel_compact _))
    (continuous_const.prodMk continuous_id)
    (fun s z y => h.kernel_deriv j t z s y) X s z).congr_deriv (send_weighted ..)

lemma comm_vert (hg : Fits g) (j t s) :
    HasVert (p.d t) (send (p.comm j) t s (g s))
      (fun x =>
        send (p.comm (j + 1)) t s (g s) x -
          (p.d t * deriv (p.a t) (x.2 2)) • send (p.kernel j) t s (g s) x) := by
  have hc := (contDiff_infty_iff_deriv.mp (h.a_contDiff t)).2.continuous
  intro X z
  have hK := h.shrink_compact (h.comm_compact (j + 1))
  have hL := weighted_compact ((hc.comp continuous_snd).neg) (h.kernel_compact j)
  refine (hg.send_deriv (h.comm_compact _) (hK.add hL)
    (continuous_const.prodMk continuous_id)
    (fun s z y => h.comm_deriv j t z s y) X s z).congr_deriv ?_
  rw [hg.send_add hK hL, shrinkKernel, send_weighted, send_weighted, smul_sub,
    smul_smul, inv_mul_cancel_left₀ (h.d_pos t).ne']
  simp [point, sub_eq_add_neg]

/-! ### Full propagation -/

private def feed (p : Problem Q vis) (g : Path) (K : Kernel)
    (X : Column) (x : ℝ × ℝ) (s : ℝ) :=
  p.damp.neg s (send K x.1 s (g s) (point X x.2))

omit h in
private lemma propagate_point (K : Kernel) (F : Load) (X : Column) (t z : ℝ) :
    p.propagate K F t (point X z) = p.damp.pos t
      (feed p (fun _ => F.1) K X (t, z) p.t₀ + ∫ s in p.t₀..t, feed p (p.body F) K X (t, z) s) :=
  rfl

private lemma feed_regular (hg : Fits g) (hK : CompactKernel K) (X) :
    Regular (feed p g K X) :=
  (hg.regular hK X).clm_apply h.neg_cont

omit h in
private lemma feed_deriv (hg : Fits g) (hK : CompactKernel K) (hL : CompactKernel L)
    {w : ℝ → ℝ × ℝ} (hw : Continuous w)
    (hd : ∀ s r y, HasDerivAt (fun t => K (w t) s y) (L (w r) s y) r)
    (X r s) :
    HasDerivAt (fun t => feed p g K X (w t) s) (feed p g L X (w r) s) r :=
  (p.damp.neg s).hasFDerivAt.comp_hasDerivAt r (hg.send_deriv hK hL hw hd X s r)

omit h in
private lemma propagate_weighted (w K t X z) :
    p.propagate (weighted w K) F t (point X z) =
      w (t, z) • p.propagate K F t (point X z) := by
  simp only [propagate, send_weighted, map_smul, intervalIntegral.integral_smul,
    ← smul_add]

variable (hf : p.Strong F A)
include hf

lemma propagate_cont (hK : CompactKernel K) (X) :
    Continuous (fun x : ℝ × ℝ => p.propagate K F x.1 (point X x.2)) :=
  (h.pos_cont.comp continuous_fst).clm_apply
    (((h.feed_regular (hf.fits_init h) hK X).param _).add
      ((h.feed_regular (hf.fits_body h) hK X).primitive.comp₂ continuous_id continuous_fst))

private lemma propagate_add (hK : CompactKernel K) (hL : CompactKernel L) (t X z) :
    p.propagate (fun x s y => K x s y + L x s y) F t (point X z) =
      p.propagate K F t (point X z) + p.propagate L F t (point X z) := by
  have hadd {g : Path} (hg : Fits g) (s) :
      feed p g (fun x s y => K x s y + L x s y) X (t, z) s =
        feed p g K X (t, z) s + feed p g L X (t, z) s := by
    rw [feed, hg.send_add hK hL, map_add]
    rfl
  simp only [propagate_point, hadd (hf.fits_init h), hadd (hf.fits_body h)]
  rw [intervalIntegral.integral_add (h.feed_regular (hf.fits_body h) hK X).integrable
    (h.feed_regular (hf.fits_body h) hL X).integrable, add_add_add_comm, map_add]

lemma propagate_vert (j t X z) :
    HasDerivAt (fun y => p.propagate (p.kernel j) F t (point X y))
      ((p.d t)⁻¹ • p.propagate (p.kernel (j + 1)) F t (point X z)) z := by
  have hw : Continuous (fun y : ℝ => (t, y)) := continuous_const.prodMk continuous_id
  have hK := h.kernel_compact j
  have hL := h.shrink_compact (h.kernel_compact (j + 1))
  have h0 := feed_deriv (p := p) (hf.fits_init h) hK hL hw
    (fun s z y => h.kernel_deriv j t z s y) X z p.t₀
  have h1 := ((h.feed_regular (hf.fits_body h) hK X).comp hw).deriv_integral
    (a := p.t₀) (b := t) ((h.feed_regular (hf.fits_body h) hL X).comp hw)
    (feed_deriv (hf.fits_body h) hK hL hw (fun s z y => h.kernel_deriv j t z s y) X) z
  exact ((p.damp.pos t).hasFDerivAt.comp_hasDerivAt z (h0.add h1)).congr_deriv
    (propagate_weighted ..)

private lemma propagate_time_aux (hK : CompactKernel K) (hL : CompactKernel L)
    (hd : ∀ t z s y, HasDerivAt (fun r => K (r, z) s y) (L (t, z) s y) t)
    {t} (ht : t ∈ Ico p.t₀ p.t₁) (X z) :
    HasDerivWithinAt (fun r => p.propagate K F r (point X z))
      (-p.D t (p.propagate K F t (point X z)) +
        (send K t t (F.2 t) (point X z) + p.propagate L F t (point X z))) (Ici t) t := by
  have hw : Continuous (fun r : ℝ => (r, z)) := continuous_id.prodMk continuous_const
  have h0 := feed_deriv (p := p) (hf.fits_init h) hK hL hw
    (fun s r y => hd r z s y) X t p.t₀
  have h1 := ((h.feed_regular (hf.fits_body h) hK X).comp hw).deriv_moving
    (a := p.t₀) ((h.feed_regular (hf.fits_body h) hL X).comp hw)
    (feed_deriv (hf.fits_body h) hK hL hw (fun s r y => hd r z s y) X) t
  have he : p.damp.pos t (feed p (p.body F) K X (t, z) t) =
      send K t t (F.2 t) (point X z) := by
    rw [feed, body_eq (Ico_subset_Icc_self ht)]
    exact DFunLike.congr_fun (h.same t) _
  refine ((h.deriv _ ht).clm_apply (h0.hasDerivWithinAt.add h1)).congr_deriv ?_
  refine congrArg₂ (· + ·) rfl ?_
  rw [add_left_comm, map_add, he]
  rfl

/-- Dynamics of propagation: leading equation, with a (vertical)
mollification on the source and a correction from the commutator. -/
lemma propagate_time {t} (ht : t ∈ Ico p.t₀ p.t₁) (x) :
    HasDerivWithinAt (fun r => p.propagate (p.kernel 0) F r x)
      (p.a t (x.2 2) • p.propagate (p.kernel 2) F t x
        - p.D t (p.propagate (p.kernel 0) F t x)
        + send (p.kernel 0) t t (F.2 t) x + p.propagate (p.comm 2) F t x)
      (Ici t) t := by
  obtain ⟨X, z, rfl⟩ := point_surj x
  have hK := weighted_compact h.a_cont (h.kernel_compact 2)
  refine (h.propagate_time_aux hf (h.kernel_compact _) (hK.add (h.comm_compact _))
    h.kernel_time ht X z).congr_deriv ?_
  rw [h.propagate_add hf hK (h.comm_compact _), propagate_weighted]
  simp only [Function.uncurry_apply_pair, point, put_2]
  abel

omit hf in
lemma propagate_initial (K : Kernel) (F : Load) :
    p.propagate K F p.t₀ = send K p.t₀ p.t₀ F.1 := by
  funext x
  rw [propagate, intervalIntegral.integral_same, add_zero]
  exact DFunLike.congr_fun (h.same p.t₀) _

lemma propagate_bounds (hK : CompactKernel K) {t C : ℝ} (ht : t ∈ p.I)
    (g : Gauge (Bool × R3)) {W : ℝ → ℝ} (hw : IntervalIntegrable W volume p.t₀ t)
    (h0 : g.Bounds (send K t p.t₀ F.1) C)
    (h1 : ∀ s ∈ Icc p.t₀ t, g.Bounds (send K t s (F.2 s)) (W s)) :
    g.Bounds (p.propagate K F t) (C + ∫ s in p.t₀..t, W s) := by
  let out (s : ℝ) (x : Bool × R3) := p.damp.neg s (send K t s (p.body F s) x)
  have hi (x) : IntegrableOn (out · x) (Ioc p.t₀ t) := by
    obtain ⟨X, z, rfl⟩ := point_surj x
    exact ((h.feed_regular (hf.fits_body h) hK X).integrable (x := (t, z))).1
  rw [intervalIntegral.integral_of_le ht.1]
  refine ((h0.map_one _ (h.contract _ _ ht.1)).add
    (g.integral ?_ (fun x => (p.damp.pos t).integrable_comp (hi x)) hw.1)).congr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hb : g.Bounds (send K t s (p.body F s)) (W s) := by
      rw [body_eq ⟨hs.1.le, hs.2.trans ht.2⟩]
      exact h1 s ⟨hs.1.le, hs.2⟩
    exact hb.map_one _ (h.contract _ _ hs.2)
  · intro x
    rw [propagate, intervalIntegral.integral_of_le ht.1, map_add,
      (p.damp.pos t).integral_comp_comm (hi x)]
    rfl

end Good

/-! ### Offsets and gauges -/

/-- Integrand with offset measured from the output. -/
def piece (K : Kernel) (t s : ℝ) (f : State) (u : ℝ) : State := fun x =>
  K (t, x.2 2) s (x.2 2 - u) • shift f (-u) x

lemma Fits.pieces (hg : Fits g) (hK : CompactKernel K) (t s x) :
    Integrable (piece K t s (g s) · x) ∧
    (∫ u, piece K t s (g s) u x) = send K t s (g s) x := by
  obtain ⟨X, z, rfl⟩ := point_surj x
  simp only [piece, shift_point, send_point, ← sub_eq_add_neg]
  exact ⟨(hK.integrable (hg X) (t, z) s).comp_sub_left z,
    integral_sub_left_eq_self (fun y => K (t, z) s y • g s (point X y)) volume z⟩

lemma Fits.send_bounds (hg : Fits g) (hK : CompactKernel K) {t s R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ z u, R < |u| → K (t, z) s (z - u) = 0)
    {γ : Gauge (Bool × R3)} (hb : ∀ u, |u| ≤ R → γ.Bounds (piece K t s (g s) u) A) :
    γ.Bounds (send K t s (g s)) (2 * R * A) := by
  have e : 2 * R * A = ∫ u, (Icc (-R) R).indicator (fun _ => A) u := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    simp [two_mul, hR]
  rw [e]
  have hp := hg.pieces hK t s
  refine (γ.integral (.of_forall ?_) (fun x => (hp x).1) ?_).congr fun x => (hp x).2
  · intro u
    by_cases hu : u ∈ Icc (-R) R
    · rw [indicator_of_mem hu]
      exact hb u (abs_le.mpr hu)
    rw [indicator_of_notMem hu]
    exact γ.zero.congr fun x => by rw [piece, hsupp _ _ (lt_of_not_ge (fun hl => hu (abs_le.mp hl))),
      zero_smul]
  · exact (continuousOn_const.integrableOn_compact
      isCompact_Icc).integrable_indicator measurableSet_Icc

/-- Error from vertical mollification. -/
lemma Good.send_same (h : p.Good) {t : ℝ} {f : State} {q : ℕ}
    (hq : 1 ≤ q) (hf : (p.gauge q t).Bounds f A) :
    (p.gauge 0 t).Bounds (send (p.kernel 0) t t f - f) (2 * p.K * p.seed / p.d t * A) := by
  have hp := (h.fits_const hf hq).pieces (h.kernel_compact 0) t t
  have hi (x) := h.integrable_spot.smul_const (f x)
  set B := 2 * p.K * p.seed / p.d t * A
  rw [show B = ∫ u, p.spot u * B by rw [integral_mul_const, h.integral_spot, one_mul]]
  refine ((p.gauge 0 t).integral (.of_forall ?_) (fun x => (hp x).1.sub (hi x))
    (h.integrable_spot.mul_const B)).congr ?_
  · intro u
    refine (((h.shift_sub hf hq (-u)).csmul (p.spot u)).congr ?_).mono ?_
    · intro x
      simp only [piece, kernel_same, sub_sub_cancel, Pi.sub_apply, smul_sub]
    · rcases le_or_gt |u| (2 * p.K * p.seed) with hu | hu
      · rw [abs_neg, abs_of_nonneg (p.spot_nonneg _)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hu (h.d_pos t).le) hf.nonneg) (p.spot_nonneg _)
      simp [h.spot_vanish hu]
  · intro x
    simp only [Pi.sub_apply]
    rw [integral_sub (hp x).1 (hi x), integral_smul_const, h.integral_spot, one_smul, (hp x).2]

end Dynamics

/-! ## End of the longitudes parametrix modulo kernel estimates

We propagate the given load once, then horizontally project.
This gives exactly the required step:

* The propagated state has two more vertical derivatives than
  required of the source (no loss or gain in the inviscid case),
  up to a modest cost. Projection preserves these estimates
  and also makes the result smooth horizontally.
* The error from commutator kernels (also projected) is controlled
  in the strong gauge, so put into the residual to be corrected at
  the next step.
* We suffer one other error, on the diagonal, from projection and
  the tiny seed in the Gaussian variance. It is exponentially small
  in the weak gauge, paid once and for all.

For both kernels we explicitly allow the borderline singularity
`1/(seed²+t-s)` when propagating source. After time integration this
costs a logarithm, at most polynomial in K. This reduces the task to
`Rows`, an estimate for a fixed pair of times.
-/

/-- A margin covering time integration, projection and diagonal errors. -/
def price := p.K ^ 12

/-- Allowed singularity, for the initial input (`src = false`) or source. -/
def loss (src : Bool) (τ : ℝ) := if src then (p.seed ^ 2 + τ)⁻¹ else 1

/-- Estimate to be proved, involving no source-time integral. -/
def Rows (src : Bool) : Prop :=
  ∀ t s : ℝ, t - s ∈ Icc 0 p.K → ∀ X, 0 < X → ∀ f : State,
    (p.gauge (if src then rhsOrder Q vis else Q) s).Bounds f (X / p.M) →
    (p.gauge Q t).Bounds (send (p.kernel 0) t s f)
      (X / p.price * p.loss src (t - s)) ∧
    (p.gauge (rhsOrder Q vis) t).Bounds (send (p.comm 2) t s f)
      (X / p.M / p.price * p.loss src (t - s))

def proj (f : State) : State := fun (b, x) =>
  lowpass p.w (fun y => f (b, y)) x

def wave (K : Kernel) (F : Load) (t : ℝ) : State :=
  p.proj (p.propagate K F t)

/-- Proposed approximate solution to the linear problem. -/
def solution (F : Load) : Path := p.wave (p.kernel 0) F

/-- On the right of equation for solution; the price of having frozen.
Projection and mollification errors on the diagonal handled separately. -/
def correction (F : Load) : Path := p.wave (p.comm 2) F

/-- Diagonal operator (vertical mollification followed by horizontal projection). -/
def diag (t : ℝ) (f : State) : State := p.proj (send (p.kernel 0) t t f)

variable {p} {F : Load} {A : ℝ}

/-! ### Projected dynamics -/

section Regularity

private lemma smooth_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → ℝ → ℝ → E) {d : ℝ → ℝ} (hd : Continuous d)
    (hc : ∀ j, Continuous (Function.uncurry (u j)))
    (hs : ∀ j t z, HasDerivAt (u j t) (d t • u (j + 1) t z) z) (j) :
    SpatialContDiffOn ∞ (u j) univ := by
  let L : E →L[ℝ] ℝ →L[ℝ] E := ContinuousLinearMap.smulRightL ℝ ℝ E (.id ℝ ℝ)
  rw [cxOn_infty_iff]
  intro n
  have hopen (t : ℝ) : IsOpen {x : ℝ | (t, x) ∈ univ} := isOpen_univ
  induction n generalizing j with
  | zero => rw [Nat.cast_zero]; exact (cxOn_zero_iff hopen).mpr (hc j).continuousOn
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    refine (cxOn_succ_iff hopen ?_).mpr ?_
    · exact (WithTop.coe_lt_top (n : ℕ∞)).ne
    refine ⟨(hc j).continuousOn, fun t z _ => (hs j t z).differentiableAt, ?_⟩
    rw [show (fun t => fderiv ℝ (u j t)) = fun t z => L (d t • u (j + 1) t z) from
      funext fun t => funext fun z => (hs j t z).hasFDerivAt.fderiv]
    exact ((cxOn_param (hd.comp continuous_fst).continuousOn).smul (ih _)).postcomp L L.contDiff

variable (h : p.Good) (hf : p.Strong F A)
include h hf

lemma Good.wave_smooth (b : Bool) (j : ℕ) :
    SpatialContDiffOn ∞ (fun t x => p.wave (p.kernel j) F t (b, x)) ((univ : Set ℝ) ×ˢ univ) := by
  refine lowpass_cxOn (f := fun t x => p.propagate (p.kernel j) F t (b, x)) _ (fun X => ?_)
  exact (smooth_chain
    (fun j t z => p.propagate (p.kernel j) F t (point (b, X) z))
    (h.d_cont.inv₀ (fun t => (h.d_pos t).ne'))
    (fun j => h.propagate_cont hf (h.kernel_compact j) (b, X))
    (fun j t z => h.propagate_vert hf j t (b, X) z)
    j).mono (subset_univ _)

private lemma Good.wave_vert (b : Bool) (j : ℕ) (t X z) :
    HasDerivAt (fun y => p.wave (p.kernel j) F t (b, put X y))
      ((p.d t)⁻¹ • p.wave (p.kernel (j + 1)) F t (b, put X z)) z := by
  have hd := lowpass_hasDerivAt p.w
    (f := fun x => p.propagate (p.kernel j) F t (b, x))
    (f' := fun x => (p.d t)⁻¹ • p.propagate (p.kernel (j + 1)) F t (b, x))
    (fun X => h.propagate_vert hf j t (b, X) z) X
  rw [lowpass_smul] at hd
  exact hd

/-- Identify the diffusion term as a second vertical derivative. -/
lemma Good.linear_solution (t : ℝ) (b : Bool) (x : R3) :
    p.linear t (p.solution F t) (b, x) =
      p.a t (x 2) • p.wave (p.kernel 2) F t (b, x) - p.D t (p.solution F t (b, x)) := by
  let f (j : ℕ) (x : R3) := p.wave (p.kernel j) F t (b, x)
  have hc j : ContDiff ℝ 2 (f j) :=
    ((h.wave_smooth hf b j).contDiff (mem_univ t)).of_le (by decide)
  have he j : partialDeriv 2 (f j) = (p.d t)⁻¹ • f (j + 1) := by
    funext y
    rw [← put_hor y]
    generalize hor y = X, y 2 = z
    have hp : HasDerivAt (put X) ez z := by
      rw [show put X = fun z => put X 0 + z • ez from
        funext fun z => by rw [← put_add_right, zero_add]]
      simpa using ((hasDerivAt_id' z).smul_const ez).const_add (put X 0)
    exact (((hc j).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt z hp).unique
      (h.wave_vert hf b j t X z)
  change (p.a t (x 2) * p.d t ^ 2) • vert₂ (f 0) x - _ = p.a t (x 2) • f 2 x - _
  have e : vert₂ (f 0) x = _ := (partialDeriv_partialDeriv_eq_fderiv 2 2 (hc 0).contDiffAt).symm
  rw [e, he, partialDeriv_const_smul_pi, he]
  simp only [Pi.smul_apply, smul_smul]
  field_simp [(h.d_pos _).ne']

omit h hf in
private lemma lowpass_vertical (w : Weight) (a : ℝ → ℝ) (f : R3 → GS) (x) :
    lowpass w (fun y => a (y 2) • f y) x = a (x 2) • lowpass w f x := by
  simp only [lowpass_kernel, put_2, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => smul_comm ..)

lemma Good.solution_deriv {t : ℝ} (ht : t ∈ Ico p.t₀ p.t₁) (x) :
    HasDerivWithinAt (p.solution F · x)
      (p.linear t (p.solution F t) x + p.diag t (F.2 t) x + p.correction F t x) (Ici t) t := by
  rcases x with ⟨b, x⟩
  rw [h.linear_solution hf]
  have hd := lowpass_timeDeriv p.w
    (g := fun t x => p.propagate (p.kernel 0) F t (b, x))
    (fun x => h.propagate_time hf ht (b, x)) x
  simp only [lowpass_add, lowpass_sub, lowpass_map, lowpass_vertical] at hd
  exact hd

omit hf in
lemma Good.solution_initial : p.solution F p.t₀ = p.diag p.t₀ F.1 :=
  congrArg p.proj (h.propagate_initial _ F)

lemma Good.correction_cont (x) : Continuous (p.correction F · x) := by
  have hc (x) : Continuous (p.propagate (p.comm 2) F · x) := by
    obtain ⟨X, z, rfl⟩ := point_surj x
    exact (h.propagate_cont hf (h.comm_compact 2) X).comp₂ continuous_id continuous_const
  exact continuous_iff_continuousAt.mpr fun t =>
    tendsto_lowpass p.w (fun y => (hc (x.1, y)).continuousAt (x := t)) x.2

end Regularity

/-! ### Costs -/

lemma proj_sub (p : Problem Q vis) (f g : State) :
    p.proj (f - g) = p.proj f - p.proj g := by
  funext x
  exact congrFun (lowpass_sub p.w (fun y => f (x.1, y)) (fun y => g (x.1, y))) _

private lemma proj_delta (p : Problem Q vis) (f : State) (x) :
    p.factor • (p.proj f (true, x) - p.proj f (false, x)) =
      lowpass p.w (fun y => p.factor • (f (true, y) - f (false, y))) x := by
  rw [lowpass_smul, lowpass_sub]
  rfl

variable {q : ℕ} {t : ℝ} {f : State}

lemma proj_bound (hf : (p.gauge q t).Bounds f A) :
    (p.gauge q t).Bounds (p.proj f) (2 * p.w.size * A) :=
  Gauge.pair_iff.mpr ⟨fun b => (hf.face b).vert_lowpass,
    hf.delta.vert_lowpass.congr fun x => (p.proj_delta f x).symm⟩

lemma proj_error (hf : (p.gauge q t).Bounds f A) :
    p.weak.Bounds (f - p.proj f) (p.w.size * Real.exp (-p.w.cap) * A) := by
  refine Gauge.pair_iff.mpr
    ⟨fun b => vert_trivial.mpr (hf.face b).vert_residual, vert_trivial.mpr fun x => ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, smul_sub, proj_delta]
  exact hf.delta.vert_residual x

namespace Good
variable (h : p.Good)
include h

lemma diag_error (hq : 1 ≤ q) (hM : p.price ≤ p.M)
    {X : ℝ} (hf : (p.gauge q t).Bounds f (X / p.M)) :
    p.weak.Bounds (p.diag t f - f) (X * p.tolerance / 4) := by
  have hz := to_weak (proj_bound (h.send_same hq hf))
  rw [proj_sub] at hz
  have he := hz.sub (proj_error hf)
  refine (he.congr (fun _ => sub_sub_sub_cancel_right ..)).mono ?_
  unfold price at hM
  unfold seed tolerance
  pay [h.two_K, h.size, p.w.size_pos, hM, Real.one_le_exp p.w.cap_nonneg, (h.d_range t).1,
    show 0 ≤ X from by simpa using (le_div_iff₀ h.M_pos).mp hf.nonneg]

/-- Split the residual into weak and strong parts.

Keep the propagation of the load by the commutator kernel as a strong
residual (to be corrected again). The diagonal errors are just estimated
in the weak gauge; they will not be corrected. -/
lemma solution_target (hM : p.price ≤ p.M) {X : ℝ} (hf : p.Strong F (X / p.M)) :
    p.Target (p.solution F) (F - (0, -p.correction F)) (X * p.tolerance / 4) := by
  constructor
  · rw [h.solution_initial, Prod.fst_sub, sub_zero]
    exact h.diag_error (le_trans (by decide) h.order) hM hf.initial
  · intro t ht
    refine ⟨_, h.diag_error h.one_rhs hM (hf.bounds t (Ico_subset_Icc_self ht)),
      fun x => (h.solution_deriv hf ht x).congr_deriv ?_⟩
    simp only [Prod.snd_sub, Pi.sub_apply, Pi.neg_apply]
    abel

lemma loss_sum (ht : t ∈ p.I) :
    IntervalIntegrable (fun s => p.loss true (t - s)) volume p.t₀ t ∧
    (∫ s in p.t₀..t, p.loss true (t - s)) ≤ 10 * p.K := by
  have he (s) (hs : s ∈ uIcc p.t₀ t) : 0 < p.seed ^ 2 + (t - s) :=
    add_pos_of_pos_of_nonneg (pow_pos p.seed_pos _)
      (sub_nonneg.mpr ((uIcc_of_le ht.1 ▸ hs : s ∈ Icc p.t₀ t)).2)
  have hi : IntervalIntegrable (fun s => p.loss true (t - s)) volume p.t₀ t :=
    ContinuousOn.intervalIntegrable
      ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).inv₀
        (fun s hs => (he s hs).ne'))
  have hd (s) (hs : s ∈ uIcc p.t₀ t) :
      HasDerivAt (fun s => -Real.log (p.seed ^ 2 + (t - s))) (p.loss true (t - s)) s := by
    refine ((((hasDerivAt_id' s).const_sub t).const_add (p.seed ^ 2)).log
      (he s hs).ne').neg.congr_deriv ?_
    simp [loss, neg_div]
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, sub_self, add_zero,
    Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos (he _ left_mem_uIcc)
  have hs : p.seed ^ 2 ≤ 1 :=
    pow_le_one₀ p.seed_pos.le (Real.exp_le_one_iff.mpr (by linarith [p.w.cap_nonneg]))
  have hel : Real.log p.seed = -4 * p.w.cap := Real.log_exp _
  rw [hel, Nat.cast_ofNat]
  linarith [ht.2, h.duration, h.cap, h.K_pos]

lemma price_pos : 0 < p.price := pow_pos h.K_pos _

private lemma wave_budget (hf : p.Strong F A) {K : Kernel} (hK : CompactKernel K)
    (ht : t ∈ p.I) {Y : ℝ} (hY : 0 < Y)
    (h0 : (p.gauge q t).Bounds (send K t p.t₀ F.1) (Y / p.price * p.loss false (t - p.t₀)))
    (h1 : ∀ s ∈ Icc p.t₀ t, (p.gauge q t).Bounds (send K t s (F.2 s))
      (Y / p.price * p.loss true (t - s))) :
    (p.gauge q t).Bounds (p.wave K F t) (Y / 4) := by
  obtain ⟨hi, hl⟩ := h.loss_sum ht
  refine (proj_bound (h.propagate_bounds hf hK ht _ (hi.const_mul _) h0 h1)).mono ?_
  rw [intervalIntegral.integral_const_mul, ← mul_add]
  have hone : p.loss false (t - p.t₀) = 1 := rfl
  rw [hone]
  unfold price
  pay [h.two_K, h.size, p.w.size_pos, hl, hY]

lemma step_of_rows (hm : p.price ≤ p.M) (hr : ∀ src, p.Rows src) : p.Step := by
  intro X hX F hf
  have hXM := div_pos hX h.M_pos
  have hb (t) (ht : t ∈ p.I) :
      (p.gauge Q t).Bounds (p.solution F t) (X / 4) ∧
      (p.gauge (rhsOrder Q vis) t).Bounds (p.correction F t) (X / p.M / 4) := by
    have ht' {s} (hs : s ∈ Icc p.t₀ t) : t - s ∈ Icc 0 p.K :=
      ⟨sub_nonneg.mpr hs.2, (sub_le_sub ht.2 hs.1).trans h.duration⟩
    obtain ⟨h0, g0⟩ := hr false t p.t₀ (ht' ⟨le_rfl, ht.1⟩) X hX _ hf.initial
    have hs := fun s (hs : s ∈ Icc p.t₀ t) =>
      hr true t s (ht' hs) X hX _ (hf.bounds s ⟨hs.1, hs.2.trans ht.2⟩)
    exact ⟨h.wave_budget hf (h.kernel_compact _) ht hX h0 (fun _ he => (hs _ he).1),
      h.wave_budget hf (h.comm_compact _) ht hXM g0 (fun _ he => (hs _ he).2)⟩
  refine ⟨_, _, ?_, ?_, h.solution_target hm hf⟩
  · exact ⟨fun b => (h.wave_smooth hf b 0).mono (prod_mono (subset_univ _) le_rfl),
      fun _ _ _ => low_lowpass .., fun _ ht => (hb _ ht).1⟩
  · exact ⟨(Gauge.zero _).mono (by positivity), fun _ ht => (hb _ ht).2.neg,
      fun _ _ x => (h.correction_cont hf x).neg.continuousWithinAt⟩

end Good
end VorticityPreparation.VortexLayer.Solver.Problem

end

end OAI.MathematicalPhysics.NavierStokes
