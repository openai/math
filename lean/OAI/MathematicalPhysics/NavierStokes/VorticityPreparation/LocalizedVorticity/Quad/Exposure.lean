module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Optics
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PackingEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
public import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Flight
public import OAI.Analysis.Calculus.JetBounds.Integral
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Contract
import OAI.Analysis.VectorCalculus.FrechetDerivative
import OAI.Analysis.Fourier.RectangularTorus.Integral

/-! # Exposure: proxy, comparison and calibration

## Checking passive residuals in a cell

A packaging lemma for the proxy comparison. Compact comparison
fields can certify their residual in local cell coordinates.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Function Filter Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Quad
open Lens LocalizedVorticity.Passive Quadratic
open scoped FastVector StrokePay PocketPay

section

def column (p : Cell) (F : Motion) (t : ℝ) (j : Fin 3) : VF :=
  asC (fun x => noise p.V F t x (unitVec j))

lemma generator_eq (p : Cell) (F v κ t U x) :
    generator p.V F v κ t U x =
      act (κ t) (column p F t) (drift F v t) U x := by
  have he : column p F t = fun j x => ofRealVec ℂ (noise p.V F t x (unitVec j)) := rfl
  simp only [generator, lieBracket_skew (drift F v t), sub_neg_eq_add, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, act, quench, he]

variable {p : Cell} {F : Motion} {v : ℝ → VF} {κ : ℝ → ℂ}
  {a b q K : ℝ} {U U' : ℝ → VF} {R : ℝ} {c : R3}

private lemma pack_cx (hf : p.Fits c R)
    (h : ContDiff ℝ ∞ (uncurry U)) (hc : ∀ t, Confined R (U t)) (I : Set ℝ) :
    CxPer ∞ p.L (fun t => p.pack c (U t)) I := by
  have hr := h.comp (contDiff_fst.prodMk ((contDiff_const (c := p.h⁻¹)).smul
    (contDiff_snd.sub (contDiff_const (c := c)))))
  have hx : SpatialContDiffOn ∞ (fun t => (p.port c).raw (U t)) (I ×ˢ univ) :=
    cxOn_of_contDiffAt fun _ _ => hr.contDiffAt
  exact ⟨SpatialContDiffOn.periodize hx hf.L_pos hf.small (fun _ _ => hf.raw_support (hc _)),
    fun _ _ => p.pack_per c _⟩

private lemma pack_dt (hf : p.Fits c R)
    (hd : ∀ t x, HasDerivAt (fun s => U s x) (U' t x) t)
    (hc : ∀ t, Confined R (U t)) (hc' : ∀ t, Confined R (U' t)) (I) :
    HasDtR (fun t => p.pack c (U t)) (fun t => p.pack c (U' t)) I := by
  have h : HasDtR (fun t => (p.port c).raw (U t)) (fun t => (p.port c).raw (U' t)) I :=
    fun _ => ⟨fun t _ => (hd t _).continuousAt.continuousWithinAt,
      fun t _ => (hd t _).hasDerivWithinAt⟩
  exact HasDtR.periodize h hf.L_pos hf.small (fun _ _ => hf.raw_support (hc _))
    (fun _ _ => hf.raw_support (hc' _))

private lemma act_per {L} (μ) {Y : Fin 3 → VF} {D U : VF}
    (hy : ∀ j, IsPer L (Y j)) (hd : IsPer L D) (hu : IsPer L U) :
    IsPer L (act μ Y D U) := by
  have br {a b : VF} (ha : IsPer L a) (hb : IsPer L b) :
      IsPer L (lieBracket a b) := (ha.advect hb).sub (hb.advect ha)
  exact ((IsPer.const μ).smul (.sum fun _ _ => br (hy _) (br (hy _) hu))).add (br hu hd)

private lemma generator_per {t u}
    (h : Setup p.L p.V F v κ a b q K)
    (ht : t ∈ Ioo a b) (hu : IsPer p.L u) :
    IsPer p.L (generator p.V F v κ t u) := by
  rw [funext (generator_eq p F v κ t u)]
  refine act_per _ ?_ ?_ hu
  · intro j
    exact (isPer_noise _ _ h.periodic t).comp fun A => ofRealVec ℂ (A (unitVec j))
  · exact h.periodic.pullVec _ ((h.reg.slice _ (Ioo_subset_Icc_self ht)).per.sub
      ((h.periodic.velocity t).comp (ofRealVec ℂ)))

/-- Residual in one cell yields the global approximate solution,
because both proxy and its time derivative are compactly supported. -/
lemma from_cell_residual [Cash p] {ε}
    (h : Setup p.L p.V F v κ a b q K)
    (hf : p.Fits c R)
    (hU : ContDiff ℝ ∞ (uncurry U)) (hU' : ContDiff ℝ ∞ (uncurry U'))
    (hd : ∀ t x, HasDerivAt (fun s => U s x) (U' t x) t)
    (hc : ∀ t, Confined R (U t)) (hc' : ∀ t, Confined R (U' t))
    (hr : ∀ t ∈ Ioo a b, ∀ x,
      ‖U' t x - act (κ t) (fun j => here p c (column p F t j)) (here p c (drift F v t))
        (U t) x‖ ≤ ε * transient (t - a)) :
    Approx p.L p.V F v κ a b (fun t => p.pack c (U t)) ε := by
  refine ⟨(pack_cx hf hU hc _).of_le (nat_le_infty 2), _,
    ((pack_cx hf hU' hc' _).of_le (by simp)).cxRPer hf.L_pos isCompact_Icc,
    pack_dt hf hd hc hc' _, ?_⟩
  intro t ht y
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hf.L_pos y
  let x := p.h⁻¹ • (y + perShift p.L k - c)
  have hx : cell p c x = y + perShift p.L k := Cell.point_coord hf.h_pos ..
  have hg : p.pack c (U t) =ᶠ[𝓝 (y + perShift p.L k)] (p.port c).raw (U t) :=
    periodize_eventuallyEq hf.L_pos hf.small (hf.raw_support (hc t)) hk
  have hraw : (p.port c).raw (U t) ∘ cell p c = U t := by
    funext z
    exact congrArg (U t) (Cell.coord_point hf.h_pos c z)
  rw [← (generator_per h ht (p.pack_per _ _)).perShift y k,
    ← (p.pack_per c (U' t)).perShift y k,
    hf.pack_box (hc' t) hk,
    generator_eq p, act_germ _ (fun _ => EventuallyEq.refl ..) (EventuallyEq.refl ..) hg]
  change ‖U' t x - _‖ ≤ _
  rw [← hx, act_cell, hraw]
  exact hr t ht x

end

/-! ## A proxy packet

Part of quadratic stroke construction. At a receptor use the
proxy consisting of the stationary profile plus integrated
diffusion model and interaction with the source (beam). Also
usable for coarser comparison, with no source, e.g. at heavy
sites.

We work on the cell in **label coordinates** throughout this file.
We prove regularity and size estimates. Estimation of the actual
passenger via this proxy requires physical and chamber results,
and comes afterward.
-/

section

/-! ### Elementary smooth calculus -/

section
variable {f : ℝ → R3 → R3}

private lemma smooth_acc (a : ℝ) (h : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (uncurry (fun t x => ∫ u in a..t, f u x)) := by
  let g (s : ℝ) (w : ℝ × R3) := f ((w.1 - a) * s + a) w.2
  have he : uncurry (fun t x => ∫ u in a..t, f u x) =
      fun w => (w.1 - a) • ∫ s in (0 : ℝ)..1, g s w := by
    funext w
    simpa only [mul_one, mul_zero, zero_add, sub_add_cancel] using!
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun u => f u w.2) (w.1 - a) a).symm
  rw [he]
  have hg : ContDiff ℝ ∞ (uncurry g) :=
    h.comp ((((contDiff_snd.fst.sub contDiff_const).mul contDiff_fst).add
      contDiff_const).prodMk contDiff_snd.snd)
  exact (contDiff_fst.sub contDiff_const).smul (contDiff_interval le_rfl hg)

private lemma dt_acc (a : ℝ) (h : ContDiff ℝ ∞ (uncurry f)) (s x) :
    HasDerivAt (fun t => ∫ u in a..t, f u x) (f s x) s := by
  have hc : Continuous (fun t => f t x) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    (hc.stronglyMeasurableAtFilter ..) hc.continuousAt

private lemma dt_lie (h : ContDiff ℝ ∞ (uncurry f)) {g : ℝ → R3 → R3}
    (hd : ∀ s x, HasDerivAt (fun t => f t x) (g s x) s)
    (W s x) :
    HasDerivAt (fun t => lieBracket W (f t) x) (lieBracket W (g s) x) s := by
  simp only [lieBracket, advect_eq_fderiv]
  exact (hasDerivAt_fderiv_apply (h.of_le (nat_le_infty 2)).contDiffAt
      (.of_forall (hd s)) (W x)).sub
    ((fderiv ℝ W x).hasFDerivAt.comp_hasDerivAt _ (hd s x))

private lemma jet_acc {a t : ℝ} {k : ℕ} {ρ A : ℝ} {x}
    (h : ContDiff ℝ ∞ (uncurry f)) (ht : |t - a| ≤ 1)
    (hj : ∀ u, JetBoundAt k 1 ρ (f u) x A) :
    JetBoundAt k 1 ρ (fun y => ∫ u in a..t, f u y) x A :=
  (jetAt_interval (f := f) (fun _ _ => (h.of_le (nat_le_infty _)).contDiffAt)
    (fun u _ => hj u)).weaken (mul_le_of_le_one_left (hj t).nonneg ht)

end

/-! ### Formula -/

/-- The proxy in cell coordinates, referring to a source of signal s.
Along with nominal W, we include integrated leading-order changes
due to diffusion (`scatter`) and the source's velocity (bracket
with `shine`, times signal). All scaled by the passenger's
scalar z. This is still compactly supported in these coordinates. -/
def printout (p : Cell) (S : Stroke) (P : ℝ) (W : R3 → R3) (c : R3) (z s : ℂ)
    (t : ℝ) : VF :=
  z • (asC W + asC (scatter p S W c t) +
    s • asC (lieBracket W (shine p S P W c t)))

/-- Rate of change of `printout`. -/
def printing (p : Cell) (S : Stroke) (P : ℝ) (W : R3 → R3) (c : R3) (z s : ℂ)
    (t : ℝ) : VF :=
  z • (asC (smear p W c S.F t) +
    s • asC (lieBracket W (beam p P W c S.F t)))

structure Rolling (W : R3 → R3) (U D : ℝ → VF) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry U)
  smooth_dt : ContDiff ℝ ∞ (uncurry D)
  dt (t x) : HasDerivAt (fun v => U v x) (D t x) t
  off {x} : x ∉ tsupport W → ∀ t, U t x = 0 ∧ D t x = 0

variable {W : R3 → R3}

private lemma rolling_aux {f g : ℝ → R3 → R3}
    (hW : ContDiff ℝ ∞ W)
    (hf : ContDiff ℝ ∞ (uncurry f)) (hg : ContDiff ℝ ∞ (uncurry g))
    (ho : ∀ x ∉ tsupport W, ∀ t, f t x = 0)
    (a : ℝ) (z s : ℂ) :
    let F t x := ∫ v in a..t, f v x
    let G t x := ∫ v in a..t, g v x
    Rolling W (fun t => z • (asC W + asC (F t) + s • asC (lieBracket W (G t))))
      (fun t => z • (asC (f t) + s • asC (lieBracket W (g t)))) := by
  intro F G
  have hw : ContDiff ℝ ∞ (uncurry (fun _ : ℝ => W)) := hW.comp contDiff_snd
  have hG : ContDiff ℝ ∞ (uncurry G) := smooth_acc a hg
  have hF : ContDiff ℝ ∞ (uncurry F) := smooth_acc a hf
  have co := (ofRealVec (d := 3) ℂ).contDiff (n := ∞)
  have sz : ContDiff ℝ ∞ (fun _ : ℝ × R3 => z) := contDiff_const
  have ss : ContDiff ℝ ∞ (fun _ : ℝ × R3 => s) := contDiff_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hL := contDiff_uncurry_trAdv (hu := hw) lieBracket_op hG (k := ∞) (by simp)
    have hu := sz.smul (((co.comp hw).add (co.comp hF)).add (ss.smul (co.comp hL)))
    exact hu
  · have hL := contDiff_uncurry_trAdv (hu := hw) lieBracket_op hg (k := ∞) (by simp)
    have hu := sz.smul ((co.comp hf).add (ss.smul (co.comp hL)))
    exact hu
  · intro t x
    have L := dt_lie hG (dt_acc a hg) W t x
    have A := (ofRealVec ℂ).hasFDerivAt.comp_hasDerivAt _ (dt_acc a hf t x)
    have B := (ofRealVec ℂ).hasFDerivAt.comp_hasDerivAt _ L
    have H := ((A.const_add (asC W x)).add (B.const_smul s)).const_smul z
    exact H
  · intro x hx t
    have hL b : lieBracket W b x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (lieBracket_op.tsupport_left h))
    simp [F, asC_apply, image_eq_zero_of_notMem_tsupport hx, hL, ho x hx]

lemma rolling (p S P) (h : ContDiff ℝ ∞ W) (c z s) :
    Rolling W (printout p S P W c z s) (printing p S P W c z s) := by
  have hi := rolling_aux h (smooth_smear p c S.F h) (smooth_beam p P h c S.F)
    (fun _ hx t => smear_zero hx p c S.F t) S.a z s
  exact hi

lemma printout_start (p S P W c z s) :
    printout p S P W c z s S.a = z • asC W := by
  have e : scatter p S W c S.a = 0 := funext (fun _ => intervalIntegral.integral_same)
  have e' : shine p S P W c S.a = 0 := funext (fun _ => intervalIntegral.integral_same)
  rw [printout, e, e', lieBracket_op.zero_right, map_zero, smul_zero, add_zero, add_zero]

/-! ### Estimates -/

namespace Flight

variable {p : Cell} [Cash p] {r : Rig} {S : Stroke} (h : Flight p r S)
  {P : ℝ} {w : Register} (hw : Chart p.N P W w)
  {c x : R3} (hc : Site r.aperture c) {t : ℝ} (ht : t ∈ Icc S.a S.b)

include h hw hc

lemma beam_jet (t) (hx : ‖x‖ ≤ 2 * spanN p.N) :
    JetBoundAt 6 1 (scale p) (beam p P W c S.F t) x (p.E ^ (-2.848 : ℝ)) := by
  obtain ⟨q, g, _⟩ := h.picture t
  exact (g.beam_jet hw.pitch hw.toShape hc hx).weaken (by pay [g.coupling])

include ht

lemma shine_jet (hx : ‖x‖ ≤ 2 * spanN p.N) :
    JetBoundAt 6 1 (scale p) (shine p S P W c t) x (p.E ^ (-2.848 : ℝ)) := by
  have hj := jet_acc (smooth_beam p P hw.smooth c S.F) (h.span ht)
    (fun t => h.beam_jet hw hc t hx)
  exact hj

lemma scatter_jet (x) :
    JetBoundAt 4 1 (scale p) (scatter p S W c t) x (p.E ^ (-2.28 : ℝ)) := by
  have hj t : JetBoundAt 4 1 (scale p) (smear p W c S.F t) x (p.E ^ (-2.28 : ℝ)) := by
    obtain ⟨_, g, _⟩ := h.picture t
    exact g.smear_jet hw.toShape hc x trivial
  have hi := jet_acc (smooth_smear p c S.F hw.smooth) (h.span ht) hj
  exact hi

lemma change_jet {z s : ℂ} (hz : ‖z‖ ≤ p.E ^ (0.001 : ℝ))
    (hs : ‖s‖ ≤ p.E ^ (0.001 : ℝ)) (x) :
    JetBoundAt 2 1 (scale p) (printout p S P W c z s t - z • asC W) x
      (p.E ^ (-2.27 : ℝ)) := by
  by_cases hx : x ∈ tsupport W
  · have hx' := mem_closedBall_zero_iff.mp (hw.support hx)
    rw [printout, ← smul_sub, add_assoc, add_sub_cancel_left]
    have hl := ((hw.jet x trivial).shrink (s := scale p) (by pay)).lieBracket
      (h.shine_jet hw hc ht (by pay)) (by pay)
    exact ((((asC_jet (h.scatter_jet hw hc ht x)).order (by decide)).add
      (((asC_jet hl).order (by decide)).const_smul s)).const_smul z).weaken (by pay)
  · refine (JetBoundAt.zero.congr ?_).weaken (by pay)
    filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hx] with y hy
    rw [Pi.sub_apply, ((rolling p S P hw.smooth c z s).off hy t).1,
      Pi.smul_apply, asC_apply, image_eq_zero_of_notMem_tsupport hy, map_zero, smul_zero, sub_zero]

end Flight
end

/-! ## Quadratic stroke proxy comparison

On a single passenger, compare against the compact proxy, in
labels. The assumptions are passive hypotheses and a local
estimate of drift by a multiple of the beam. We keep the drift
tolerance flexible, to use the same comparison twice:

* coarse comparison, only knowing some drift bound;
* finer comparison on a receptor using actual predicted drift.
-/

section

private def columns (p : Cell) (c : R3) (F : Motion) (t : ℝ) (j : Fin 3) :=
  asC (mist p c F j t)

private lemma act_nominal (p : Cell) (S : Stroke) (P : ℝ) (W : R3 → R3)
    (c : R3) (z s : ℂ) (t x) :
    printing p S P W c z s t x =
      act 1 (columns p c S.F t) (s • asC (beam p P W c S.F t)) (z • asC W) x := by
  have he : asC (smear p W c S.F t) x = quench (columns p c S.F t) (asC W) x := by
    rw [asC_apply, smear, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← asC_apply, asC_lie, asC_lie]
    rfl
  rw [printing, act, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, he, asC_lie,
    lieBracket_op.const_smul_left_pi, lieBracket_op.const_smul_right_pi]
  simp only [quench, lieBracket_op.const_smul_right_pi, Pi.smul_apply,
    ← Finset.smul_sum, one_smul, smul_add]

namespace Photo
variable {p : Cell} [Cash p] {R : ℝ} {q : Depth} {F : Motion} {t : ℝ} {c x : R3}

private lemma col_error (h : Photo p R q F t)
    (hc : Site R c) (hx : ‖x‖ ≤ p.E ^ 99) (j) :
    JetBoundAt 2 1 (scale p) (here p c (column p F t j) - columns p c F t j)
      x (p.E ^ (-40 : ℝ)) := by
  let D := exactFrame p c q F t - modelFrame p c q F t
  let Y y := θ p q • D y (unitVec j)
  have he : here p c (column p F t j) - columns p c F t j = asC Y := by
    funext y
    rw [Pi.sub_apply, here, column, asC_apply, noise_eq, smul_apply, ← map_smul,
      columns, h.mist_eq, asC_apply, ← map_sub, asC_apply]
    congr 1
    unfold Y D
    rw [Pi.sub_apply, sub_apply, smul_sub, exactFrame, smul_apply, smul_smul, smul_smul,
      θ, mul_inv (p.V * p.h), mul_assoc, inv_mul_cancel₀ h.pos.ne', mul_one,
      mul_inv_rev]
  rw [he]
  suffices hj : JetBoundAt 2 1 (scale p) Y x (p.E ^ (-40 : ℝ)) from asC_jet hj
  have aux {A} (hd : JetBoundAt 2 1 (res p) D x A) :
      JetBoundAt 2 1 (scale p) Y x (θ p q * A) :=
    (((hd.map_of_le_one _ (norm_apply_unitVec_le ℝ R3 j)).shrink (by pay)).const_smul _).weaken
      (by rw [Real.norm_of_nonneg h.diffusion.1.le])
  by_cases hd : deep p q
  · exact (aux ((h.error hd hc hx).order (by decide))).weaken (by pay [h.diffusion])
  have hx' : ‖x‖ ≤ p.E ^ 100 := by pay
  exact (aux (((h.exact_jet hc hx').sub (h.model_jet hc hx')).order (by decide))).weaken
    (by pay [h.diffusion, h.shallow hd])

end Photo

/-- Accuracy of local drift prediction on a packet. -/
structure Peek (p : Cell) (S : Stroke) (P : ℝ) (W : R3 → R3) (c : R3)
    (v : ℝ → VF) (s : ℂ) (ε : ℝ) : Prop where
  size : ‖s‖ ≤ p.E ^ (0.001 : ℝ)
  slack : p.E ^ (-4 : ℝ) ≤ ε
  guess : ∀ t ∈ Ioo S.a S.b, ∀ x ∈ tsupport W,
    JetBoundAt 1 1 (scale p)
      (here p c (drift S.F v t) - s • asC (beam p P W c S.F t)) x
      (ε * transient (t - S.a))

/-- A passive trajectory from near the nominal start. -/
structure Passenger (p : Cell) (r : Rig) (S : Stroke) (W : R3 → R3) (c : R3)
    (v : ℝ → VF) (κ : ℝ → ℂ) (z : ℂ) (u : ℝ → VF) : Prop where
  site : Site r.aperture c
  sharp : S.Sharp p .quad (fieldZone r) v κ
  evolves : Evolves p.L p.V S.F v κ S.a S.b u
  bounded : ‖z‖ ≤ p.E ^ (0.001 : ℝ)
  start : SupLe (u S.a - p.pack c (z • asC W)) (p.E ^ (-2.91 : ℝ))

variable {p : Cell} {r : Rig} {S : Stroke} {P : ℝ} {W : R3 → R3} {w : Register}
  {c : R3} {v : ℝ → VF} {κ : ℝ → ℂ} {z s : ℂ} {u : ℝ → VF} {ε : ℝ}

section
variable [Cash p]

lemma Flight.seatFits (g : Flight p r S) (hc : Site r.aperture c) :
    p.Fits c p.regRad :=
  ⟨by pay, by pay, by unfold Cell.regRad; unfold Site at hc; pay [hc, g.room]⟩

lemma Shape.in_reg (hw : Shape p.N W) {x} (hx : p.regRad < ‖x‖) :
    x ∉ tsupport W := by
  intro hy
  unfold Cell.regRad at hx
  pay [mem_closedBall_zero_iff.mp (hw.support hy), hx]

lemma confined_out (hw : Shape p.N W) (S P c z s t) :
    Confined p.regRad (printout p S P W c z s t) :=
  fun _ hx => ((rolling p S P hw.smooth c z s).off (hw.in_reg hx) t).1

lemma Shape.confined (hw : Shape p.N W) (z : ℂ) :
    Confined p.regRad (z • asC W) := by
  intro x hx
  simp [asC_apply, image_eq_zero_of_notMem_tsupport (hw.in_reg hx)]

omit [Cash p] in
lemma Flight.one_transient {t} (g : Flight p r S) (ht : t ∈ Ioo S.a S.b) :
    1 ≤ Passive.transient (t - S.a) :=
  one_le_transient (sub_pos.mpr ht.1)
    ((sub_le_sub_right ht.2.le _).trans g.dur.2)

end

namespace Passenger

variable [Cash p] (h : Passenger p r S W c v κ z u)
  (g : Flight p r S) (hw : Chart p.N P W w)
  (hp : Peek p S P W c v s ε)

include h g hw hp

lemma approx :
    Approx p.L p.V S.F v κ S.a S.b
      (fun t => p.pack c (printout p S P W c z s t)) (p.E ^ (0.28 : ℝ) * ε) := by
  have hr := rolling p S P hw.smooth c z s
  refine from_cell_residual h.sharp.setup (g.seatFits h.site) hr.smooth hr.smooth_dt hr.dt
    (confined_out hw.toShape S P c z s)
    (fun t _ hx => (hr.off (hw.toShape.in_reg hx) t).2) ?_
  intro t ht x
  by_cases hx : x ∈ tsupport W
  · rw [act_nominal, norm_sub_rev, mul_assoc]
    obtain ⟨q, f, -⟩ := g.picture t
    have h0 := mem_closedBall_zero_iff.mp (hw.support hx)
    refine act_compare (h.sharp.viscosity t) ?_
      (f.col_error h.site (by pay)) ?_
      (g.change_jet hw h.site (Ioo_subset_Icc_self ht) h.bounded hp.size x)
      ?_ (hp.guess t ht x hx) (by pay [hp.slack, g.one_transient ht])
    · intro j
      exact ((asC_jet (f.mist_jet h.site (by pay) j)).order (by decide)).weaken
        (by pay [f.diffusion])
    · exact ((((asC_jet (hw.jet x trivial)).order (by decide)).shrink
        (by pay)).const_smul z).weaken (by pay [h.bounded])
    · exact (((asC_jet (g.beam_jet hw h.site t (by pay))).order
        (by decide)).const_smul s).weaken (by pay [hp.size])
  · rw [(hr.off hx t).2, act_blank]
    · rw [sub_zero, norm_zero]
      pay [hp.slack, g.one_transient ht]
    · filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hx] with y hy
      exact (hr.off hy t).1

variable (passive : Law (Stroke.q0 p) (p.V ^ 20))
include passive

/-- Accuracy of passenger in terms of local drift prediction error. -/
lemma compare {t} (ht : t ∈ Icc S.a S.b) :
    SupLe (u t - p.pack c (printout p S P W c z s t))
      (p.E ^ (-2.909 : ℝ) + p.E ^ (0.29 : ℝ) * ε) := by
  have he := passive (h.sharp.setup.shrink ht) (h.evolves.shrink ht.2)
  intro x
  refine (he.approx (A := p.E ^ (-2.91 : ℝ)) (by pay [hp.slack])
    ((h.approx g hw hp).shrink ht.2) ?_ x).trans ?_
  · rw [printout_start]
    exact h.start
  · unfold Stroke.q0
    exact add_le_add (by pay) (by pay [hp.slack])

end Passenger
end

/-! ## Readout calibration for quadratic stroke

At the end, the reading of a proxy packet is close to
the appropriate expression using base and gain. These
calibrations are suitable before picking the layout.
-/

/-- Linear and quadratic coefficients of the output reading.
Model averages give calibration against a reference site (base)
and a round beam (gain). `printout_read` verifies it on the proxy. -/
def calibration (p : Cell) (S : Stroke) (P : ℝ) (W : R3 → R3) (w : Register) : Calibration where
  base := 1 + tone w (scatter p S W 0 S.b)
  gain := light p S * tone w (response p.N P W)

namespace Flight

variable {p : Cell} [Cash p] {r : Rig} {S : Stroke} (h : Flight p r S)
  {P : ℝ} {W : R3 → R3} {w : Register} (hw : Chart p.N P W w)
  {c x : R3} (hc : Site r.aperture c)

include h hw

lemma calibration_good : (calibration p S P W w).Good p := by
  refine ⟨?_, ?_⟩
  · rw [calibration, add_sub_cancel_left]
    exact (tone_bound hw.good (fun x =>
      (h.scatter_jet hw h.zero_site ⟨h.lt.le, le_rfl⟩ x).norm_le)).trans (by pay [hw.cost])
  · change light p S * tone w _ ∈ _
    constructor <;> pay [hw.rise.1, hw.rise.2, h.flux.1, h.flux.2]

include hc

private lemma shine_far (hx : x ∈ tsupport W) :
    JetBoundAt 1 1 (scale p) (shine p S P W c S.b - light p S • far p.N P W) x
      (p.E ^ (-19 : ℝ)) := by
  have he : ∀ y ∈ closedBall x (scale p), ‖y‖ ≤ 2 * spanN p.N := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    pay [mem_closedBall_zero_iff.mp (hw.support hx), norm_le_norm_sub_add y x, hy]
  have hj : JetBoundOn (2 * 1) 1 (scale p) (shine p S P W c S.b - light p S • far p.N P W)
      (closedBall x (scale p)) 1 := by
    intro y hy
    have hv := hw.velocity y (mem_closedBall_zero_iff.mpr (he y hy))
    exact (((h.shine_jet hw hc ⟨h.lt.le, le_rfl⟩ (he y hy)).order (show 2 * 1 ≤ _ by decide)).sub
      (((hv.order (by decide)).shrink (by pay)).const_smul (light p S))).weaken
        (by pay [h.flux.1, h.flux.2])
  exact (hj.interp_half (by pay) (fun y hy => h.round hw hc (he y hy))).weaken
    (by pay [Cash.interp (p := p)])

private lemma gain_close :
    |tone w (lieBracket W (shine p S P W c S.b)) - (calibration p S P W w).gain| ≤
      p.E ^ (-17 : ℝ) := by
  let V := light p S • far p.N P W
  have he : (calibration p S P W w).gain = tone w (lieBracket W V) := by
    rw [lieBracket_op.const_smul_right_pi, map_smul]
    rfl
  rw [he, ← map_sub]
  refine (tone_bound hw.good (M := p.E ^ (-18 : ℝ)) ?_).trans (by pay [hw.cost])
  intro x
  by_cases hx : x ∈ tsupport W
  · have hv := hw.velocity x (mem_closedBall_zero_iff.mpr
      (by pay [mem_closedBall_zero_iff.mp (hw.support hx)]))
    have hj := JetAt.lie_error (((hw.jet x trivial).order (show 0 + 1 ≤ _ by decide)).shrink (by pay))
      (((hv.order (by decide)).shrink (by pay)).const_smul (light p S))
      (ε₁ := 0) (by rw [sub_self]; exact JetBoundAt.zero)
      (h.shine_far hw hc hx) (by pay)
    exact hj.norm_le.trans (by pay)
  · have hz U : lieBracket W U x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hx (lieBracket_op.tsupport_left hh))
    rw [Pi.sub_apply, hz, hz, sub_zero, norm_zero]
    pay

private lemma base_close :
    |tone w (scatter p S W c S.b) - tone w (scatter p S W 0 S.b)| ≤ p.E ^ (-17 : ℝ) := by
  rw [← map_sub]
  refine (tone_bound hw.good (M := p.E ^ (-40 : ℝ)) ?_).trans (by pay [hw.cost])
  intro x
  by_cases hx : x ∈ tsupport W
  · exact h.even hw.toShape hc (by pay [mem_closedBall_zero_iff.mp (hw.support hx)])
  · have hz c' : scatter p S W c' S.b x = 0 := by simp [scatter, smear_zero hx]
    rw [Pi.sub_apply, hz, hz, sub_zero, norm_zero]; pay

lemma printout_read {z s : ℂ}
    (hz : ‖z‖ ≤ p.E ^ (0.001 : ℝ)) (hs : ‖s‖ ≤ p.E ^ (0.001 : ℝ)) :
    let k := calibration p S P W w
    ‖w.read (printout p S P W c z s S.b) - z * (k.base + k.gain * s)‖ ≤ p.E ^ (-16 : ℝ) := by
  intro k
  rw [printout, map_smul, map_add, map_add, map_smul,
    read_asC hw.good, read_asC hw.good, read_asC hw.good,
    hw.read_profile, smul_eq_mul, smul_eq_mul,
    ← mul_sub, add_sub_add_comm, mul_comm _ s, ← mul_sub,
    show k.base = 1 + tone w (scatter p S W 0 S.b) from rfl,
    Complex.ofReal_add, add_sub_add_left_eq_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  pay [hz, hs, h.gain_close hw hc, h.base_close hw hc]

end Flight
end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
