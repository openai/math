module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Radial
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Crossing
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Local
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Reading the returned profile by a transported test amplitude

The homogeneous action on a test amplitude keeps the matrix transport of
the incident wave but takes the **negative** scalar rate. Consequently
the TT pairing with that wave, weighted by `weight²`, is constant. Pairing
instead with the returned wave, only the forcing term survives, which by
the collinear identity reads that same constant times a scalar observation
on the test field driving the return.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced Stabilization.Branching.Stab.Laser
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section
open SmoothBranching.Extensions
local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "Z" => Ten ℂ
local notation "J" => Param × Jet1 G

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : Set ℝ} {t : ℝ}

def actL : Matrix ι κ ℝ →L[ℝ] (κ → ℂ) →L[ℝ] (ι → ℂ) :=
  (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp cmulL

theorem d_cmul {F : ℝ → Matrix ι κ ℝ} {v : ℝ → κ → ℂ} {dF dv}
    (hf : HasDerivWithinAt F dF S t)
    (hv : HasDerivWithinAt v dv S t) :
    HasDerivWithinAt (fun t => cmul (F t) (v t))
      (cmul dF (v t) + cmul (F t) dv) S t :=
  (actL.hasFDerivAt.comp_hasDerivWithinAt t hf).clm_apply hv

theorem d_dot {u v : ℝ → ι → ℂ} {du dv}
    (hu : HasDerivWithinAt u du S t)
    (hv : HasDerivWithinAt v dv S t) :
    HasDerivWithinAt (fun t => u t ⬝ᵥ v t)
      (du ⬝ᵥ v t + u t ⬝ᵥ dv) S t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum (fun i _ =>
    (hasDerivWithinAt_pi.mp hu i).mul (hasDerivWithinAt_pi.mp hv i))

/-- Test transport generator: same matrix part but opposite scalar. -/
def test (R : Matrix ι ι ℝ) (D : ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  actL R - D • ContinuousLinearMap.id ℝ _

theorem test_apply (R : Matrix ι ι ℝ) (D : ℂ) (v) :
    test R D v = cmul R v - D • v := rfl

theorem test_cont {R : ℝ → Matrix ι ι ℝ} {D}
    (hr : ContinuousOn R S) (hd : ContinuousOn D S) :
    ContinuousOn (fun t => test (R t) (D t)) S :=
  (actL.continuous.comp_continuousOn hr).sub (hd.smul continuousOn_const)

end

variable {z : ℝ → J} {e : ℝ → Jet1 Energies} {ζ : ℝ → X}
    {t : ℝ} {D : ℝ → ℂ} {S : Set ℝ} {A V B : ℝ → Z}

section
variable [RateAPI]

local notation "j" => z t
local notation "p" => ζ t
local notation "u" => Prod.fst (Prod.snd (z t))

theorem constraint_test (ha : Arc (-1) 0 z e ζ t)
    (hv : HasDerivWithinAt V (test (rayGen j p) (D t) (V t)) S t) :
    HasDerivWithinAt (fun r => cmul (sC (z r).2.1 (ζ r)) (V r))
      (test (rayGenCW j p) (D t) (cmul (sC u p) (V t))) S t := by
  have hk := ha.dk
  rw [zero_smul, add_zero] at hk
  have hu := ha.du.prodMk hk
  have hc := ((sC_cd (x := (u,p)) (n := 1) contDiffAt_fst contDiffAt_snd
    ha.null.good).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hu
  refine (d_cmul hc.hasDerivWithinAt hv).congr_deriv ?_

  rw [test_apply, test_apply, map_sub, map_smul, ← cmul_mul,
    ← cmul_mul (rayGenCW j p), ← rate_sC ha.null,
    cmul_add, _root_.add_apply, ← add_sub_assoc]
  rfl

theorem test_exists {s : ℝ} {x : Z} (hc : IsPreconnected S)
    (ha : ∀ t ∈ S, Arc (-1) 0 z e ζ t) (hd : ContinuousOn D S)
    (hs : s ∈ S) (hx : lorOK (z s).2.1 (ζ s) x) :
    ∃ V : ℝ → Z, V s = x ∧ ∀ t ∈ S,
      HasDerivWithinAt V (test (rayGen (z t) (ζ t)) (D t) (V t)) S t ∧
      lorOK (z t).2.1 (ζ t) (V t) := by
  obtain ⟨V,hx',hv⟩ := exists_homogeneous_ode hc
    (test_cont (fun t ht => (ha t ht).gen_cont.continuousWithinAt) hd) hs x
  refine ⟨V,hx',fun t ht => ⟨hv t ht, ?_⟩⟩
  exact unique_homogeneous_ode (δ := fun _ => 0) hc
    (test_cont (fun t ht => (ha t ht).genCW_cont.continuousWithinAt) hd)
    (fun t ht => constraint_test (ha t ht) (hv t ht))
    (fun t _ => by rw [map_zero]; exact hasDerivWithinAt_const ..)
    hs (by rw [hx']; exact hx) ht

theorem complex_rate {g : J} {k : X} (h : RayNull g.2.1 k)
    {x y} (hx : lorOK g.2.1 k x) (hy : lorOK g.2.1 k y) :
    let R := rayGen g k
    let T := tt g.2.1
    let dT := fderiv ℝ tt g.2.1 (rayDU g k)
    x ⬝ᵥ cmul (dT + Rᵀ * T + T * R + (2*drift g k) • T) y = 0 := by
  obtain ⟨rx,ix⟩ := lorOK_parts_iff.mp hx
  obtain ⟨ry,iy⟩ := lorOK_parts_iff.mp hy
  apply Complex.ext
  · rw [re_dot, reVec_cmul, imVec_cmul, rate_tt h rx ry, rate_tt h ix iy,
      sub_self, Complex.zero_re]
  · rw [im_dot, reVec_cmul, imVec_cmul, rate_tt h rx iy, rate_tt h ix ry,
      add_zero, Complex.zero_im]

theorem d_pair (ha : Arc (-1) 0 z e ζ t)
    (hA : HasDerivWithinAt A (cmul (rayGen j p) (A t) + D t • A t) S t)
    (hV : HasDerivWithinAt V (test (rayGen j p) (D t) (V t)) S t)
    (hla : lorOK u p (A t)) (hlv : lorOK u p (V t)) :
    HasDerivWithinAt (fun r => ttPair (z r).2.1 (A r) (V r))
      (-(2*drift j p) * ttPair u (A t) (V t)) S t := by
  have hd : DifferentiableAt ℝ tt u :=
    (tt_cd (n := 1) contDiffAt_id ha.null.good).differentiableAt one_ne_zero
  have ht : HasDerivAt (fun r => tt (z r).2.1)
      (fderiv ℝ tt u (rayDU j p)) t := by
    have h := hd.hasFDerivAt.comp_hasDerivAt t ha.du
    exact h
  refine (d_dot hA (d_cmul ht.hasDerivWithinAt hV)).congr_deriv ?_
  have h := complex_rate ha.null hla hlv
  dsimp only at h
  simp only [cmul_add, cmul_smul, _root_.add_apply, _root_.smul_apply,
    cmul_mul, dotProduct_add, dotProduct_smul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  rw [test_apply, add_dotProduct, cmul_dot, smul_dotProduct, dotProduct_add,
    map_sub, dotProduct_sub, map_smul, dotProduct_smul, ttPair]
  simp only [smul_eq_mul]
  linear_combination h

theorem d_weighted (ha : Arc (-1) 0 z e ζ t) (s)
    (hA : HasDerivWithinAt A (cmul (rayGen j p) (A t) + D t • A t) S t)
    (hV : HasDerivWithinAt V (test (rayGen j p) (D t) (V t)) S t)
    (hla : lorOK u p (A t)) (hlv : lorOK u p (V t)) :
    HasDerivWithinAt
      (fun r => (weight (-1) z s r : ℂ)^2 * ttPair (z r).2.1 (A r) (V r)) 0 S t := by
  refine ((((ha.weight_deriv s).hasDerivWithinAt.ofReal_comp).pow 2).mul
    (d_pair ha hA hV hla hlv)).congr_deriv ?_
  push_cast
  rw [Pi.pow_apply]
  ring
end

variable {w : ℝ → G}

theorem readout_cont (s : ℝ) (ha : Arc (-1) 0 z e ζ t)
    (hw : ContinuousWithinAt w S t) :
    ContinuousWithinAt (fun r => readout (z r).2.1 (ζ r) (w r) (r-s)) S t := by
  have hu := ha.du.continuousAt
  have hk := ha.dk.continuousAt
  have hf := ((flux_cd (n := 1) contDiffAt_id ha.null.good).continuousAt.comp
    (f := fun t => (z t).2.1) (x := t) hu)
  have hp := ((psym_cd (n := 1) contDiffAt_id ha.null.good).continuousAt.comp
    (f := fun t => (z t).2.1) (x := t) hu)
  have he := ((emit_cd (n := 1) (x := ((z t).2.1, ζ t)) contDiffAt_fst contDiffAt_snd
    ha.null.good).continuousAt.comp
      (f := fun t => ((z t).2.1, ζ t)) (x := t) (hu.prodMk_nhds hk))
  refine (hw.dotProduct he.continuousWithinAt).div
    (ContinuousAt.continuousWithinAt ((continuousAt_const.mul ?_).mul
      ((hf.mul ((continuousAt_id.sub continuousAt_const).rexp)).pow 2))) ?_
  · exact continuousAt_pi.mp (hp.matrix_mulVec hk) 0
  · exact mul_ne_zero (mul_ne_zero two_ne_zero ha.null.time)
      (pow_ne_zero _ (mul_ne_zero (flux_pos ha.null.good).ne' (Real.exp_pos _).ne'))

def returnRate (g : J) (k : X) (d : ℂ) (a b : Z) (v : G) : Z :=
  -cmul (rayGen g k)ᵀ b + d • b +
    (Complex.I / (2 * (psym g.2.1 *ᵥ k) 0)) • Bsource g.2.1 k a (cVec v)

theorem cVec_dot (u v : G) :
    cVec u ⬝ᵥ cVec v = Complex.ofReal (u ⬝ᵥ v) := by simp [dotProduct]

theorem dual_pair [ReducedAPI] {g : J} {k : X} (d : ℂ) (τ : ℝ) (b : Z) (v : G)
    (h : RayNull g.2.1 k) {a y} (ha : lorOK g.2.1 k a) (hy : lorOK g.2.1 k y) :
    returnRate g k d a b v ⬝ᵥ y + b ⬝ᵥ test (rayGen g k) d y =
      Complex.I * (((flux g.2.1 * Real.exp τ : ℝ) : ℂ)^2 * ttPair g.2.1 a y) *
        readout g.2.1 k v τ := by
  rw [returnRate, add_dotProduct, add_dotProduct, neg_dotProduct, cmul_dot,
    Matrix.transpose_transpose, smul_dotProduct, smul_dotProduct,
    Bsource_dot h.good h.null ha hy, cVec_dot,
    test_apply, dotProduct_sub, dotProduct_smul, readout, Complex.ofReal_div,
    Complex.ofReal_mul (_ * _) (_ ^ _), Complex.ofReal_pow,
    Complex.ofReal_mul 2, Complex.ofReal_ofNat]
  simp only [smul_eq_mul]
  have hq := Complex.ofReal_ne_zero.mpr h.time
  have hf := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (flux_pos h.good).ne' (Real.exp_pos τ).ne')
  field_simp
  ring

theorem const_of_d {s T : ℝ} (hs : s ≤ T) {f : ℝ → ℂ}
    (h : ∀ t ∈ Icc s T, HasDerivWithinAt f 0 (Icc s T) t)
    (ht : t ∈ Icc s T) : f t = f s := by
  have he := (convex_Icc s T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) h (fun _ _ => (norm_zero).le) (left_mem_Icc.mpr hs) ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using he

/-- Test of the returned profile at the event. `D` is any continuous
scalar rate shared by forward and backward equations. -/
theorem pair_ray [RateAPI] [ReducedAPI] {s T : ℝ} (hs : s ≤ T)
    (ha : ∀ t ∈ Icc s T, Arc (-1) 0 z e ζ t)
    (hd : ContinuousOn D (Icc s T)) (hw : ContinuousOn w (Icc s T))
    (hA : ∀ t ∈ Icc s T, HasDerivAt A
      (cmul (rayGen (z t) (ζ t)) (A t) + D t • A t) t)
    (hl : ∀ t ∈ Icc s T, lorOK (z t).2.1 (ζ t) (A t))
    (hB : ∀ t ∈ Icc s T, HasDerivAt B
      (-cmul (rayGen (z t) (ζ t))ᵀ (B t) + D t • B t +
        (Complex.I / (2 * (psym (z t).2.1 *ᵥ ζ t) 0)) •
          Bsource (z t).2.1 (ζ t) (A t) (cVec (w t))) t)
    (hend : B T = 0) {x} (hx : lorOK (z s).2.1 (ζ s) x) :
    B s ⬝ᵥ x = -Complex.I * (flux (z s).2.1 : ℂ)^2 *
      ttPair (z s).2.1 (A s) x *
      Complex.ofReal (∫ t in s..T, readout (z t).2.1 (ζ t) (w t) (t-s)) := by
  obtain ⟨V,hx',hv⟩ := test_exists isPreconnected_Icc ha hd (left_mem_Icc.mpr hs) hx
  let c (t : ℝ) := (weight (-1) z s t : ℂ)^2 * ttPair (z t).2.1 (A t) (V t)
  have hc (t) (ht : t ∈ Icc s T) : c t = c s :=
    const_of_d hs (fun r hr => d_weighted (ha r hr) s
      (hA r hr).hasDerivWithinAt (hv r hr).1 (hl r hr) (hv r hr).2) ht
  let f (t : ℝ) := readout (z t).2.1 (ζ t) (w t) (t-s)
  have hf : ContinuousOn f (Icc s T) := fun t ht => readout_cont s (ha t ht) (hw t ht)
  have he (t) (ht : t ∈ Icc s T) : HasDerivWithinAt
      (fun r => B r ⬝ᵥ V r) (Complex.I * c s * f t) (Icc s T) t := by
    rw [← hc t ht]
    refine (d_dot (hB t ht).hasDerivWithinAt (hv t ht).1).congr_deriv ?_
    simp only [c, weight, neg_neg, one_mul]
    exact dual_pair _ _ _ _ (ha t ht).null (hl t ht) (hv t ht).2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (fun t ht => (he t ht).continuousWithinAt)
    (fun t ht => (he t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf))
      |>.intervalIntegrable_of_Icc hs)
  have cs : c s = (flux (z s).2.1 : ℂ)^2 * ttPair (z s).2.1 (A s) x := by
    simp [c, weight, hx']
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    cs, hx', hend, zero_dotProduct, zero_sub] at hi
  rw [neg_mul, neg_mul, neg_mul, mul_assoc Complex.I _ (ttPair _ _ _)]
  exact neg_eq_iff_eq_neg.mp hi.symm

end

/-! ## Application to the beam profiles -/

open Stabilization.Beam SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom

local notation "G" => Ten ℝ
local notation "H" => Ten ℂ
local notation "P4" => V 4

variable [Zoom] [Depth] [Early] [Slow]
    {b : Hy BackgroundE} {l : Hy Lane} {k : Hy H}
    {φ : Hy (P4 → ℂ)} {L : Hy (P4 → LC SymIx ℝ)}
    {Δ : Hy (P4 → Mat 4 4)} {a β : Hy (ℝ → H)} {Z : Hy (P4 → G)}

theorem pair_segment (h : Timing l) :
    Ev (l.event ≤ 2 * T ∧
        Icc l.event (2 * T) ⊆ l.interval ∧
        Icc l.event (2 * T) ⊆ Ico l.event l.hi) := by
  filter_upwards [h.times, h.event_mem] with i times ev
  obtain ⟨_,_,_,_,e,t,g⟩ := times
  exact ⟨(e.trans t).le, fun _ hx => ⟨ev.1.trans_le hx.1, hx.2.trans_lt g⟩,
    fun _ hx => ⟨hx.1, hx.2.trans_lt g⟩⟩

public theorem forcing_cont (hb : Base b l) (ha : Profile b l k φ Δ a)
    (hZ : Ev (Continuous Z)) :
    Ev (ContinuousOn (forcing b l a Z) (Icc l.event (2 * T))) := by
  filter_upwards [pair_segment hb.toTiming, hb.arc, hb.ray, ha.transport, hZ]
    with i hs hr he ht hz t h
  have ray := hr t (hs.2.1 h)
  have transport := ht t (hs.2.2 h)
  unfold BackgroundE.Transport at transport
  let f (s : ℝ) := (b.u (l.z s), l.ξ s, a s, cVec (Z (l.z s)))
  have hf : ContinuousAt f t := by
    have hpos := (he t (hs.2.1 h)).pos.continuousAt
    exact ray.du.continuousAt.prodMk_nhds (ray.dk.continuousAt.prodMk_nhds
      (transport.continuousAt.prodMk_nhds ((cVec.continuous.comp hz).continuousAt.comp hpos)))
  exact ((Bsource_cd (x := f t) contDiffAt_fst ray.null.good contDiffAt_snd.fst
    contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd).continuousAt.comp hf).continuousWithinAt

public theorem pair_profile [RateAPI] [ReducedAPI]
    (hb : Base b l) (hφ : Beam.Phase b l φ) (hs : Shift b l L Δ)
    (ha : Profile b l k φ Δ a) (hZ : Ev (Continuous Z))
    (hB : Ev (β (2 * T) = 0 ∧ ∀ t ∈ Icc l.event (2 * T),
      b.Backward l φ Δ (forcing b l a Z) β t)) :
    Ev (∀ x, lorOK (b.u (l.z l.event)) (l.ξ l.event) x →
      β l.event ⬝ᵥ x = -Complex.I * (flux (b.u (l.z l.event)) : ℂ)^2 *
        ttPair (b.u (l.z l.event)) (a l.event) x *
        Complex.ofReal (radialZ b l Z (2 * T))) := by
  filter_upwards [pair_segment hb.toTiming, hb.arc, hb.ray, hb.cont_scalar hφ hs.leading,
    ha.transport, ha.lorenz, hZ, hB] with i seg arc ray d tr lor hz back x hx
  exact pair_ray (A := a) (B := β) (w := Z ∘ l.z) seg.1
    (fun t h => arc t (seg.2.1 h))
    (fun t h => (d t (seg.2.1 h)).continuousWithinAt)
    (fun t h => (hz.continuousAt.comp (ray t (seg.2.1 h)).pos.continuousAt).continuousWithinAt)
    (fun t h => tr t (seg.2.2 h)) (fun t h => lor t (seg.2.2 h)) back.2 back.1 hx

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross
