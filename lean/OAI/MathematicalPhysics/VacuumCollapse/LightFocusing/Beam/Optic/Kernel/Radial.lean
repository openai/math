module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Color
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Negative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A local Hessian identity with transverse kernels

We prove a formula for a smoothed Hessian entry in terms of the
Laplacian on a range of scales, plus a low-frequency piece. This is a
standard type of truncated Riesz transform. We present a convenience
version in physical space (compactly supported smooth kernels at all
scales, integrated in a logarithmic parameter).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel

set_option genSizeOf false
set_option genInjectivity false
noncomputable section
set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.Ultra _root_.Set _root_.Filter MeasureTheory
open SmoothBranching.Geometry.Kernel (Palette Color Ω Tap ceiling ceiling_little)
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed _root_.ContDiff

/-!
## Compact integrals

A rule of integration on a compact set in a Euclidean space. We
extend linearly off the subspace of integrable functions; this saves
us regularity bookkeeping in estimates and algebraic manipulations,
especially during integration by parts (many times, with geometric
parameters). The optical argument could equally well use ordinary
integration throughout; all integrands there are smooth.
-/

structure Rule (X : Type) [TopologicalSpace X] where
  set : Set X
  cpt : IsCompact set

namespace Rule
open scoped SmoothBranching.Ultra.Grow

variable {X : Type} [TopologicalSpace X] [MeasureSpace X]
  (R : Rule X)

open SmoothBranching.ADS.ZoomCalc

private def lin : (X → ℝ) →ₗ[ℝ] ℝ :=
  Render.scalar (volume.restrict R.set)

def Q (f : X → ℝ) : ℝ := R.lin f

variable {f g : X → ℝ}

lemma add : R.Q (fun x => f x + g x) = R.Q f + R.Q g :=
  R.lin.map_add f g

lemma sub : R.Q (fun x => f x - g x) = R.Q f - R.Q g :=
  R.lin.map_sub f g

lemma neg : R.Q (fun x => -f x) = -R.Q f :=
  R.lin.map_neg f

lemma mul {c : ℝ} : R.Q (fun x => c * f x) = c * R.Q f :=
  R.lin.map_smul c f

lemma mul' {c : ℝ} : R.Q (fun x => f x * c) = R.Q f * c := by
  simp only [mul_comm _ c, R.mul]

lemma sum {ι : Type} {s : Finset ι} {f : ι → X → ℝ} :
    R.Q (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, R.Q (f i) := by
  simp only [← Finset.sum_apply]
  exact map_sum R.lin ..

private lemma tap (f : Ω → X → ℝ) (t : Tap) :
    t.act (fun i => R.Q (f i)) =
      R.Q (fun x => t.act (fun i => f i x)) := by
  simp only [Tap.act, smul_eq_mul, R.sum, R.mul]

variable [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume (α := X))]

private lemma usual (h : ContinuousOn f R.set) :
    R.Q f = ∫ x in R.set, f x :=
  Render.scalar_eq (h.integrableOn_compact R.cpt)

private lemma bound {C : ℝ} (h : ∀ x ∈ R.set, |f x| ≤ C) :
    |R.Q f| ≤ volume.real R.set * C := by
  have he := ae_restrict_mem (μ := volume) R.cpt.measurableSet
  have hi (c : ℝ) : IntegrableOn (fun _ => c) R.set :=
    continuousOn_const.integrableOn_compact R.cpt
  have hs : Render.Sandwich (volume.restrict R.set) f (fun _ => -C) (fun _ => C) :=
    ⟨hi _, hi _, he.mono fun x hx => (abs_le.mp (h x hx)).1,
      he.mono fun x hx => (abs_le.mp (h x hx)).2⟩
  have h' := Render.scalar_law _ hs
  simp only [setIntegral_const, smul_eq_mul, mul_neg] at h'
  exact abs_le.mpr h'

lemma congr (h : ∀ x ∈ R.set, f x = g x) : R.Q f = R.Q g := by
  have h' := R.bound (f := fun x => f x - g x) (C := 0) (fun x hx => by rw [h x hx, sub_self, abs_zero])
  rw [R.sub, mul_zero] at h'
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h')

variable [Nonempty X] {B : Budget} {a : Hy ℝ} {f : Hy (X → ℝ)}

private lemma big (h : ∀ x : Hy X, Ev (x ∈ R.set) → ‖f x‖ ≲[B] a) :
    ‖R.Q f‖ ≲[B] a := by
  obtain ⟨C, hC, -, he⟩ := ceiling (· ∈ R.set) (fun x => ‖f x‖) h
  have hle : Ev (‖R.Q f‖ ≤ volume.real R.set * C) := he.mono fun h => R.bound h
  ugrow [hle, hC]

private lemma little (h : ∀ x : Hy X, Ev (x ∈ R.set) → ‖f x‖ ≺₀[B] a) :
    ‖R.Q f‖ ≺₀[B] a := by
  obtain ⟨C, hC, -, he⟩ := ceiling_little (· ∈ R.set) (fun x => ‖f x‖) h
  have hle : Ev (‖R.Q f‖ ≤ volume.real R.set * C) := he.mono fun h => R.bound h
  ugrow [hle, hC]

lemma color {P : Palette} {c : Geometry.Kernel.Hue} {f : Hy (Ω → X → ℝ)}
    (h : ∀ x : Hy X, Ev (x ∈ R.set) → Color P c a (fun i => f i x)) :
    Color P c a (fun i => R.Q (f i)) where
  bound i := R.big fun x hx => (h x hx).bound i
  test ht := by
    simp only [R.tap]
    exact R.little fun x hx => (h x hx).test ht

end Rule

namespace Rule

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume (α := X))]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : Rule X)

variable {f : E → X → ℝ} {z : E}

variable (h : ∀ x ∈ R.set, ContDiffAt ℝ 1 (fun p : E × X => f p.1 p.2) (z, x))
include h

private lemma ev :
    (fun y => R.Q (f y)) =ᶠ[𝓝 z] fun y => ∫ x in R.set, f y x := by
  have he : ∀ᶠ y in 𝓝 z, ∀ x ∈ R.set, ContDiffAt ℝ 1 (fun p : E × X => f p.1 p.2) (y, x) :=
    R.cpt.eventually_forall_of_forall_eventually fun x hx => (h x hx).eventually (by simp)
  exact he.mono fun _ h => R.usual fun x hx =>
    ((h x hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma cd : ContDiffAt ℝ 1 (fun y => R.Q (f y)) z :=
  (contDiffAt_setIntegral_compact R.cpt h (by simp)).congr_of_eventuallyEq (R.ev h)

lemma diff (v : E) :
    fderiv ℝ (fun y => R.Q (f y)) z v =
      R.Q (fun x => fderiv ℝ (fun y => f y x) z v) := by
  have hc : ContinuousOn (fun x => fderiv ℝ (fun y => f y x) z) R.set := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    refine (ContDiffAt.fderiv (f := fun x y => f y x) ?_ contDiffAt_const (m := 0)
      (n := 1) ?_).continuousAt
    · exact (h x hx).comp (x, z) (contDiffAt_snd.prodMk contDiffAt_fst)
    · simp
  rw [((hasFDerivAt_setIntegral_compact R.cpt h).congr_of_eventuallyEq (R.ev h)).fderiv,
    ContinuousLinearMap.integral_apply (hc.integrableOn_compact R.cpt),
    R.usual (hc.clm_apply continuousOn_const)]

end Rule

/-! ## Plane kernels and integration by parts -/

abbrev Plane := Fin 2 → ℝ

@[expose] def disk : Rule Plane where
  set := Metric.closedBall 0 1
  cpt := isCompact_closedBall ..

structure Stamp (f : Plane → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  van {z : Plane} : z ∉ disk.set → f z = 0

private lemma infOrder : ∞ + 1 ≤ ∞ := by simp
private lemma toOne : 1 ≤ ∞ := by simp
private lemma infNZ : ∞ ≠ 0 := by simp

namespace Stamp

variable {f g : Plane → ℝ}

lemma mul (hf : Stamp f) (hg : ContDiff ℝ ∞ g) : Stamp (fun z => f z * g z) :=
  ⟨hf.cd.mul hg, fun h => by rw [hf.van h, zero_mul]⟩

lemma D (hf : Stamp f) (i : Fin 2) : Stamp (pd i f) := by
  refine ⟨hf.cd.pd i infOrder, fun {z} h => ?_⟩
  have he : f =ᶠ[𝓝 z] fun _ => 0 :=
    (disk.cpt.isClosed.isOpen_compl.eventually_mem h).mono fun _ hz => hf.van hz
  rw [pd, he.fderiv_eq, fderiv_fun_const]
  rfl

private lemma ibp (hf : Stamp f) (hg : ∀ z ∈ disk.set, ContDiffAt ℝ ∞ g z) (i : Fin 2) :
    disk.Q (fun z => f z * pd i g z) = -disk.Q (fun z => pd i f z * g z) := by
  rw [disk.usual, disk.usual]
  · exact Geometry.Kernel.ibp (fun _ hz => hf.van hz)
      (fun _ _ => (hf.cd.of_le toOne).contDiffAt)
      (fun z hz => (hg z hz).of_le toOne) (Pi.single i 1)
  · exact (hf.D i).cd.continuous.continuousOn.mul fun z hz =>
      (hg z hz).continuousAt.continuousWithinAt
  · exact hf.cd.continuous.continuousOn.mul fun z hz =>
      ((hg z hz).pd i infOrder).continuousAt.continuousWithinAt

end Stamp

/-! ## Coordinate embedding of the plane -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def insertPlane (j : Fin 2 → ι) : Plane →L[ℝ] (ι → ℝ) :=
  ∑ a, (ContinuousLinearMap.proj a).smulRight (Pi.single (j a) 1)

lemma insertPlane_apply (j : Fin 2 → ι) (w : Plane) :
    insertPlane j w = ∑ a, w a • Pi.single (j a) 1 := by
  rw [insertPlane, sum_apply]
  rfl

lemma insertPlane_single (j : Fin 2 → ι) (a : Fin 2) :
    insertPlane j (Pi.single a 1) = Pi.single (j a) 1 := by
  simp only [insertPlane_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma insertPlane_slot {j : Fin 2 → ι} (hj : Function.Injective j)
    (w : Plane) (a : Fin 2) : insertPlane j w (j a) = w a := by
  simp only [insertPlane_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    hj.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ## Unit mass bump with a radial primitive -/

namespace Radial

-- Slice the bump and radial primitive from SmoothBranching's
-- eight-dimensional version, then re-normalize.

section

open SmoothBranching.Geometry.Kernel (cube)
open SmoothBranching.Geometry.Kernel.Radial

private def slot (i : Fin 2) : Slot := (true, i.succ.succ)

private lemma slot_inj : Function.Injective slot :=
  fun _ _ h => Fin.succ_inj.mp (Fin.succ_inj.mp (congrArg Prod.snd h))

private def slice (n : ℕ) := weight n ∘ insertPlane slot

private lemma slice_stamp (n : ℕ) : Stamp (slice n) where
  cd := (weight_cd n).comp (insertPlane slot).contDiff
  van {z} hz := weight_zero n _ fun h => hz (by
    change z ∈ Metric.closedBall 0 1
    rw [cube] at h
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at h ⊢
    exact fun i => insertPlane_slot slot_inj z i ▸ h (slot i))

private lemma slice_pd (z : Plane) (i : Fin 2) :
    pd i (slice 1) z = slice 0 z * z i := by
  rw [slice, pd_comp ((weight_cd 1).differentiable infNZ _) (insertPlane slot).differentiableAt,
    pd, (insertPlane slot).fderiv, insertPlane_single, ← pd,
    weight_pd 0, insertPlane_slot slot_inj]
  rfl

private lemma slice_mass_pos : 0 < disk.Q (slice 0) := by
  have hc := (slice_stamp 0).cd.continuous
  have hz (z : Plane) (hz : z ∉ disk.set) := (slice_stamp 0).van hz
  rw [disk.usual hc.continuousOn, setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (.of_support_subset_isCompact disk.cpt (fun z hn => by_contra fun h => hn (hz z h)))
    (fun _ => mul_nonneg (inv_nonneg.mpr mass_pos.le) ?_) ?_
  · rw [profile]
    exact expNegInvGlue.nonneg _
  · rw [slice, Function.comp_apply, map_zero, weight, profile]
    exact (mul_pos (inv_pos.mpr mass_pos) (expNegInvGlue.pos_of_pos (by simp [defining]))).ne'

end

private lemma stamp_rescale (n : ℕ) (c : ℝ) : Stamp (fun z => c * slice n z) :=
  ⟨contDiff_const.mul (slice_stamp n).cd, fun h => by rw [(slice_stamp n).van h, mul_zero]⟩

def ρ (z : Plane) := (disk.Q (slice 0))⁻¹ * slice 0 z

lemma ρ_stamp : Stamp ρ := stamp_rescale 0 _

lemma mass : disk.Q ρ = 1 := by
  unfold ρ
  rw [Rule.mul, inv_mul_cancel₀ slice_mass_pos.ne']

private def κ (z : Plane) := -(disk.Q (slice 0))⁻¹ * slice 1 z

private lemma κ_stamp : Stamp κ := stamp_rescale 1 _

private lemma κ_pd (z : Plane) (i : Fin 2) : pd i κ z = - (ρ z * z i) := by
  unfold κ ρ
  rw [pd_const_mul, slice_pd, neg_mul, mul_assoc]

/-! ## Smoothing at radius r -/

@[expose] def SmoothOnDisk (r : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ z ∈ disk.set, ContDiffAt ℝ ∞ f (r • z)

variable {r : ℝ} {f g k : Plane → ℝ}

private lemma SmoothOnDisk.D (hf : SmoothOnDisk r f) (i : Fin 2) : SmoothOnDisk r (pd i f) :=
  fun z hz => (hf z hz).pd i infOrder

@[expose] def smooth (k f : Plane → ℝ) (r : ℝ) :=
  disk.Q (fun z => k z * f (r • z))

private lemma cong (h : ∀ z ∈ disk.set, f (r • z) = g (r • z)) :
    smooth k f r = smooth k g r :=
  disk.congr fun z hz => congrArg _ (h z hz)

lemma ibp (hk : Stamp k) (hf : SmoothOnDisk r f) (i : Fin 2) :
    r * smooth k (pd i f) r = - smooth (pd i k) f r := by
  have hs : ∀ z ∈ disk.set, ContDiffAt ℝ ∞ (f ∘ (r • ·)) z :=
    fun z hz => (hf z hz).comp z (contDiffAt_id.const_smul r)
  refine Eq.trans ?_ (hk.ibp hs i)
  rw [smooth, ← Rule.mul]
  refine disk.congr fun z hz => ?_
  rw [pd_comp ((hf z hz).differentiableAt infNZ)
      (differentiableAt_id.const_smul r)]
  change _ = _ * fderiv ℝ f _ (pd i (r • (id : Plane → Plane)) z)
  rw [pd_const_smul, pd_id, map_smul]
  exact mul_left_comm ..

/-- Hessian entry. -/
@[expose] def hess (a b : Fin 2) (f : Plane → ℝ) := pd a (pd b f)

private lemma SmoothOnDisk.H (hf : SmoothOnDisk r f) (a b : Fin 2) : SmoothOnDisk r (hess a b f) :=
  (hf.D b).D a

private lemma twice (hk : Stamp k) (hf : SmoothOnDisk r f) (a b : Fin 2) :
    r ^ 2 * smooth k (hess a b f) r = smooth (hess b a k) f r := by
  rw [hess, hess, sq, mul_assoc, ibp hk (hf.D b), mul_neg, ibp (hk.D a) hf, neg_neg]

private lemma joint (hk : Stamp k) (hf : SmoothOnDisk r f) (z : Plane) (hz : z ∈ disk.set) :
    ContDiffAt ℝ 1 (fun p : ℝ × Plane => k p.2 * f (p.1 • p.2)) (r, z) :=
  ((hk.cd.comp contDiff_snd).contDiffAt.mul ((hf z hz).comp (r, z)
    (contDiffAt_fst.smul contDiffAt_snd))).of_le toOne

private lemma cd (hk : Stamp k) (hf : SmoothOnDisk r f) :
    ContDiffAt ℝ 1 (smooth k f) r :=
  disk.cd (joint hk hf)

private lemma derive (hf : SmoothOnDisk r f) :
    HasDerivAt (smooth ρ f)
      (∑ i, r * smooth κ (hess i i f) r) r := by
  convert! ((cd ρ_stamp hf).differentiableAt one_ne_zero).hasDerivAt using 1
  simp only [hess, ibp κ_stamp (hf.D _)]
  unfold smooth
  rw [deriv, disk.diff (joint ρ_stamp hf)]
  simp only [← Rule.neg, ← Rule.sum]
  refine disk.congr fun z hz => ?_
  have hcomp := ((hf z hz).differentiableAt infNZ).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).smul_const z) (f := fun t => t • z)
  have hz' : HasDerivAt (fun r => ρ z * f (r • z))
      (ρ z * fderiv ℝ f (r • z) ((1 : ℝ) • z)) r := hcomp.const_mul _
  rw [← deriv, hz'.deriv, one_smul, fderiv_apply_eq_sum_pd, Finset.mul_sum]
  simp only [κ_pd, neg_mul, neg_neg, mul_assoc, smul_eq_mul]

private lemma swap (hf : SmoothOnDisk r f) (a b i : Fin 2) :
    r ^ 2 * smooth κ (hess i i (hess a b f)) r =
    smooth (hess b a κ) (hess i i f) r := by
  rw [← twice κ_stamp (hf.H i i)]
  exact congrArg (_ * ·) (cong fun z hz =>
    pds_perm (List.perm_append_comm (l₁ := [i, i]) (l₂ := [a, b]))
      ((hf z hz).of_le (by exact_mod_cast le_top (α := ℕ∞))))

variable {s : ℝ → ℝ} {L t : ℝ}

private lemma chain (hs : HasDerivAt s (-L * s t) t)
    (hf : SmoothOnDisk (s t) f) (a b : Fin 2) :
    HasDerivAt (fun t => smooth ρ (hess a b f) (s t))
      (-L * ∑ i, smooth (hess b a κ) (hess i i f) (s t)) t := by
  convert! (derive (hf.H a b)).comp t hs using 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← swap hf, sq]
  ac_rfl

@[expose] def scales : Rule ℝ := ⟨Icc 0 1, isCompact_Icc⟩

lemma ftc {f g : ℝ → ℝ} (hc : ContinuousOn g scales.set)
    (hd : ∀ t ∈ scales.set, HasDerivAt f (g t) t) :
    scales.Q g = f 1 - f 0 := by
  rw [scales.usual hc]
  change ∫ t in Icc 0 1, g t = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
    (ContinuousOn.intervalIntegrable ?_) <;> rw [uIcc_of_le zero_le_one]
  · exact hd
  · exact hc

private lemma fundamental (hs : ∀ t ∈ scales.set, HasDerivAt s (-L * s t) t)
    (hf : ∀ t ∈ scales.set, SmoothOnDisk (s t) f) (a b : Fin 2) :
    -L * scales.Q (fun t => ∑ i, smooth (hess b a κ) (hess i i f) (s t)) =
      smooth ρ (hess a b f) (s 1) - smooth ρ (hess a b f) (s 0) := by
  rw [← Rule.mul]
  refine ftc ?_ fun t ht => chain (hs t ht) (hf t ht) a b
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ t ht => ?_)
  apply ContinuousAt.continuousWithinAt
  exact (cd ((κ_stamp.D a).D b) ((hf t ht).H i i)).continuousAt.comp
    (hs t ht).continuousAt

def wave (a b : Fin 2) := hess b a κ

lemma wave_stamp (a b : Fin 2) : Stamp (wave a b) :=
  (κ_stamp.D a).D b

def low (a b : Fin 2) := hess b a ρ

lemma low_stamp (a b : Fin 2) : Stamp (low a b) :=
  (ρ_stamp.D a).D b

/-- Reconstruct a fine-scale average of a Hessian entry from
a coarse-scale low pass of f and a range of band passes of Δf.
Here s(t) is the scale, logarithmically parametrized (decreasing). -/
theorem reconstruct (hs : ∀ t ∈ scales.set, HasDerivAt s (-L * s t) t)
    (h0 : s 0 ≠ 0)
    (hf : ∀ t ∈ scales.set, ∀ z ∈ disk.set, ContDiffAt ℝ ∞ f (s t • z))
    (a b : Fin 2) :
    disk.Q (fun z => ρ z * hess a b f (s 1 • z)) +
      L * scales.Q (fun t => disk.Q (fun z =>
        wave a b z * ∑ i, hess i i f (s t • z))) =
    (s 0 ^ 2)⁻¹ * disk.Q (fun z => low a b z * f (s 0 • z)) := by
  simp only [Finset.mul_sum, disk.sum]
  change _ = _ * smooth (hess b a ρ) f _
  rw [← twice ρ_stamp (hf 0 ⟨le_rfl, zero_le_one⟩),
    inv_mul_cancel_left₀ (pow_ne_zero _ h0)]
  have h := fundamental hs hf a b
  rw [neg_mul, neg_eq_iff_eq_neg, neg_sub] at h
  exact add_comm .. |>.trans (eq_sub_iff_add_eq.mp h)

end Radial

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel
