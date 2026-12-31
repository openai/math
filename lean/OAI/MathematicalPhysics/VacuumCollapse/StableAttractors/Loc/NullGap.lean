module
public import Mathlib.Basic.Sign.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCoord
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff -- internal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition -- internal
import Mathlib.Analysis.Calculus.Deriv.MeanValue -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Support -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Local barriers and uniqueness of the null edge

Use for exact seams in [V] Q. If a C² hypersurface (d=0) is null through
a time interval, with outflow orientation from d≥0, then:

* In a neighborhood there is a C¹ causal barrier detecting the full
  sign of d through that interval.
* Through every point nearby there is a null curve preserving the sign.
* Hence the signs satisfy local comparison from data on a spacelike slice.

We follow the null direction maximizing d' on the slice-normalized
future cone (a regular ODE across the hypersurface). The maximum equals
the defect in the graph eikonal/Hamilton-Jacobi equation; thus, vanishing
on the hypersurface, it is O(|d|). We build the barrier via exponential
weights compensating that error. Opposite weights work for the reverse
inequality along the flow, giving the sign-preserving curves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology
open SignType (sign)

/-- Outflow null defining function at an edge point. Only assume nullity
at the edge and on the indicated time interval, e.g. in the future. -/
structure NullGap (g : Field4) (d : X 4 → ℝ) (I : Set ℝ) (p : X 4) : Prop where
  mem : p 0 ∈ I
  zero : d p = 0
  reg : CAt 2 d p
  null : ∀ᶠ q in 𝓝 p, q 0 ∈ I → d q = 0 →
    Lightlike (g q) dtCov ((g q).inv.mv (fun i => pd i d q))

namespace NullGap

variable {g : Field4} {d : X 4 → ℝ} {p : X 4} {I : Set ℝ}

-- begin internal

/-- Linear vanishing on a spatially nondegenerate cut, for any set of times. -/
private lemma vanish (hd : CAt 1 d p) (hz : d p = 0)
    (v : X 4) (hv : v 0 = 0) (hv' : fderiv ℝ d p v = 1)
    {f : X 4 → ℝ} (hf : CAt 1 f p)
    (h : ∀ᶠ q in 𝓝 p, q 0 ∈ I → d q = 0 → f q = 0) :
    ∃ C, ∀ᶠ q in 𝓝 p, q 0 ∈ I → |f q| ≤ C * |d q| := by
  -- IFT on A: straighten d into a linear coordinate L, preserving time.
  let L := fderiv ℝ d p
  let A (q) := q + (d q - L q) • v
  have ha : CAt 1 A p :=
    contDiffAt_id.add ((hd.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have l (q) : L (A q) = d q := by simp [A, L, hv']
  have t (q) : A q 0 = q 0 := by simp [A, hv]
  have a' : HasFDerivAt A (ContinuousLinearEquiv.refl ℝ (X 4) : _ →L[ℝ] _) p := by
    have h0 : HasFDerivAt (fun q => d q - L q) (0 : _ →L[ℝ] _) p := by
      simpa only [L, sub_self] using! hd.diff1.hasFDerivAt.sub L.hasFDerivAt
    simpa only [ContinuousLinearMap.zero_smulRight, add_zero] using!
      (hasFDerivAt_id p).add (h0.smul_const v)
  have sa := ha.hasStrictFDerivAt' a' (by decide)
  let B := ha.localInverse a' (by decide)
  have hb : CAt 1 B (A p) := ha.to_localInverse a' (by decide)
  have left : ∀ᶠ q in 𝓝 p, B (A q) = q := sa.eventually_left_inverse
  have right : ∀ᶠ y in 𝓝 (A p), A (B y) = y := sa.eventually_right_inverse
  have bp := left.self_of_nhds
  have bt : Tendsto B (𝓝 (A p)) (𝓝 p) := by simpa only [bp] using hb.continuousAt.tendsto
  have hfb : CAt 1 (f ∘ B) (A p) := (show CAt 1 f (B (A p)) by rwa [bp]).comp _ hb
  obtain ⟨K, s, hs, lip⟩ := hfb.exists_lipschitzOnWith
  -- Shift onto {L = 0} at cost |d|, staying at fixed time.
  let P q := A q - d q • v
  have ht : Tendsto P (𝓝 p) (𝓝 (A p)) := by
    simpa only [hz, zero_smul, sub_zero] using
      ha.continuousAt.tendsto.sub (hd.continuousAt.tendsto.smul (tendsto_const_nhds (x := v)))
  use K * ‖v‖
  filter_upwards [left, ht.eventually right, ht.eventually (bt.eventually h),
    ht hs, ha.continuousAt hs] with q hl hr z hP hA hq
  have h0 : f (B (P q)) = 0 := by
    apply z
    · rw [← t (B (P q)), hr]
      simpa [P, hv, t] using hq
    · rw [← l, hr]
      simp [P, l, show L v = 1 from hv']
  have le := lip.dist_le_mul (A q) hA (P q) hP
  rw [Function.comp_apply, Function.comp_apply, hl, h0, dist_zero_right] at le
  simp only [dist_eq_norm, Real.norm_eq_abs,
    P, sub_sub_cancel, norm_smul] at le
  exact le.trans_eq (by rw [← mul_assoc, mul_right_comm])

private def cov (d : X 4 → ℝ) (p : X 4) : X 4 :=
  fun i => pd i d p

private lemma dot_eq (v : X 4) : fderiv ℝ d p v = cov d p ⬝ᵥ v := by
  rw [fderiv_eq_sum, dotProduct_comm]
  rfl

-- end internal

theorem spatial (h : NullGap g d I p) (hg : Temporal (g p)) :
    ∃ v : X 4, v 0 = 0 ∧ fderiv ℝ d p v = 1 := /-impl-/ by
  have hn := h.null.self_of_nhds h.mem h.zero
  have hz := (Ray.ham_zero (q := cov d p) hg hn).1
  let V := X.cons 0 (cov d p).tail
  have hp : fderiv ℝ d p V ≠ 0 := by
    dsimp [V]
    rw [dot_eq, X.dot_tail, X.cons_zero, X.tail_cons, mul_zero, zero_add, ← len_sq_dot]
    exact pow_ne_zero _ (len_ne_zero.mpr hz)
  refine ⟨(fderiv ℝ d p V)⁻¹ • V, by simp [V], ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp]

-- begin internal

private def drive (g : Field4) (d : X 4 → ℝ) (q : X 4) : X 4 :=
  Ray.clock (g q) 0 (cov d q).tail • Ray.vel (g q) 0 (cov d q).tail

private structure Driven (g : Field4) (d : X 4 → ℝ) (q : X 4)
    (V : X 4) (K : ℝ) : Prop where
  time : V 0 = 1
  light : Lightlike (g q) dtCov V
  upper : ∀ v, Future (g q) dtCov v → fderiv ℝ d q v ≤ K * v 0
  attained : fderiv ℝ d q V = K

private def maxDer (g : Field4) (d : X 4 → ℝ) (q : X 4) : ℝ :=
  cov d q 0 + Ray.ham (g q) 0 (cov d q).tail

private lemma driven (hg : Temporal (g p)) (hn : (cov d p).tail ≠ 0) :
    Driven g d p (drive g d p) (maxDer g d p) := by
  obtain ⟨ht, hl, he⟩ := Ray.ham_max hg hn
  refine ⟨ht, hl, fun v hv => ?_, ?_⟩
  · rw [dot_eq]; exact Ray.ham_bound hg _ hv
  · rw [dot_eq]; exact he

private lemma drift (h : NullGap g d I p) (hg : TemporalAt 1 g p) :
    CAt 1 (drive g d) p ∧ ∃ C, ∀ᶠ q in 𝓝 p,
      Driven g d q (drive g d q) (maxDer g d q) ∧
      (q 0 ∈ I → |maxDer g d q| ≤ C * |d q|) := by
  have gp := hg.eventually_temporal.self_of_nhds
  have hn := (Ray.ham_zero (q := cov d p) gp (h.null.self_of_nhds h.mem h.zero)).1
  have rad := (Ray.radicand_zero_pos gp).mpr hn
  have hc : CAt 1 (cov d) p := CAt.pi_iff.mpr fun i => h.reg.pd i le_rfl
  have ht : CAt 1 (fun q => (cov d q).tail) p := hc.clm (X.tailL 3)
  have hp : CAt 1 (fun q => (g q, (0 : ℝ), (cov d q).tail)) p :=
    hg.smooth.prodMk (contDiffAt_const.prodMk ht)
  constructor
  · exact (((Ray.clock_reg gp rad).lower le_top).comp p hp).smul
      (((Ray.vel_reg gp rad).lower le_top).comp p hp)
  have hm' := ((Ray.ham_reg gp rad).lower le_top).comp p hp
  have hm : CAt 1 (maxDer g d) p :=
    (CAt.pi_iff.mp hc 0).add hm'
  obtain ⟨v, hv, hv'⟩ := h.spatial gp
  obtain ⟨C, hC⟩ := vanish (h.reg.lower (by decide)) h.zero v hv hv' hm (by
    filter_upwards [hg.eventually_temporal, h.null] with q gq null iht iz
    exact (Ray.ham_zero (q := cov d q) gq (null iht iz)).2)
  use C
  filter_upwards [hg.eventually_temporal, ht.continuousAt.eventually_ne hn, hC]
    with q gq dn hq using ⟨driven gq dn, hq⟩

-- Detect sign while compensating growth of d on one side.
-- Use opposite exponentials on the two sides of d = 0.

private def ramp (C : ℝ) (d : X 4 → ℝ) (q : X 4) : ℝ :=
  Real.smoothTransition (Real.exp (-C * q 0) * d q)

private lemma ramp_reg (C : ℝ) (hd : CAt 1 d p) : CAt 1 (ramp C d) p :=
  Real.smoothTransition.contDiffAt.comp p
    ((contDiffAt_const.mul (contDiff_apply ℝ ℝ _).contDiffAt).exp.mul hd)

private lemma ramp_zero (C : ℝ) (hd : d p ≤ 0) : ramp C d p = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hd)

private lemma ramp_pos (C : ℝ) (hd : 0 < d p) : 0 < ramp C d p :=
  Real.smoothTransition.pos_of_pos (mul_pos (Real.exp_pos _) hd)

private lemma ramp_nonpos {C : ℝ} {v : X 4} (hd : CAt 1 d p)
    (hv : 0 ≤ d p → fderiv ℝ d p v ≤ C * d p * v 0) :
    fderiv ℝ (ramp C d) p v ≤ 0 := by
  let L := (-C) • (ContinuousLinearMap.proj (R := ℝ) 0 : X 4 →L[ℝ] ℝ)
  rcases lt_or_ge (d p) 0 with h | h
  · have he : ramp C d =ᶠ[𝓝 p] (fun _ => 0) :=
      (hd.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hy => ramp_zero C hy.le
    rw [he.fderiv_eq, fderiv_const_apply]
    exact le_rfl
  have ht (x) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (Real.smoothTransition.contDiffAt (n := 1) |>.differentiableAt (by decide)).hasDerivAt
  have hi := (ht _).comp_hasFDerivAt p (L.hasFDerivAt.exp.mul hd.diff1.hasFDerivAt)
  change HasFDerivAt (ramp C d) _ p at hi
  rw [hi.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
  rw [show L v = -C * v 0 from rfl]
  linarith only [mul_le_mul_of_nonneg_left (hv h) (Real.exp_pos (L p)).le]

private def weight (C : ℝ) (d : X 4 → ℝ) : X 4 → ℝ :=
  ramp C d - ramp (-C) (-d)

private lemma weight_sign (C : ℝ) :
    sign (weight C d p) = sign (d p) := by
  rw [weight, Pi.sub_apply]
  rcases lt_trichotomy (d p) 0 with h | h | h
  · rw [ramp_zero C h.le, sign_neg h, sign_neg]
    exact sub_neg.mpr (ramp_pos _ (neg_pos.mpr h))
  · rw [ramp_zero C h.le,
      ramp_zero _ (show (-d) p ≤ 0 from neg_nonpos.mpr h.ge), sub_zero, h]
  · rw [ramp_zero _ (show (-d) p ≤ 0 from neg_nonpos.mpr h.le), sub_zero,
      sign_pos h, sign_pos (ramp_pos _ h)]

private lemma weight_reg (C : ℝ) (hd : CAt 1 d p) : CAt 1 (weight C d) p :=
  (ramp_reg C hd).sub (ramp_reg (-C) hd.neg)

private lemma weight_nonpos {C : ℝ} {v : X 4} (hd : CAt 1 d p)
    (hv : fderiv ℝ d p v ≤ C * |d p| * v 0) :
    fderiv ℝ (weight C d) p v ≤ 0 := by
  have hdn : CAt 1 (-d) p := hd.neg
  rw [weight, fderiv_sub (ramp_reg _ hd).diff1 (ramp_reg _ hdn).diff1, sub_apply]
  have h1 : fderiv ℝ (ramp C d) p v ≤ 0 :=
    ramp_nonpos hd (fun h => by rwa [abs_of_nonneg h] at hv)
  have h2 : fderiv ℝ (ramp (-C) (-d)) p (-v) ≤ 0 := by
    apply ramp_nonpos hdn
    intro h
    rw [abs_of_nonpos (neg_nonneg.mp h)] at hv
    rw [fderiv_neg, map_neg, neg_apply, neg_neg, Pi.neg_apply, Pi.neg_apply]
    exact hv.trans_eq (by rw [neg_mul, neg_mul_neg])
  rw [map_neg, neg_nonpos] at h2
  exact sub_nonpos.mpr (h1.trans h2)

private structure Control (g : Field4) (d : X 4 → ℝ) (I : Set ℝ)
    (C : ℝ) (q : X 4) : Prop where
  reg : CAt 1 d q
  speed : drive g d q 0 = 1
  light : Lightlike (g q) dtCov (drive g d q)
  past : q 0 ∈ I → ∀ v, Future (g q) dtCov v → fderiv ℝ (weight C d) q v ≤ 0
  ray : q 0 ∈ I → 0 ≤ fderiv ℝ (weight (-C) d) q (drive g d q)

private lemma control (h : NullGap g d I p) (hg : TemporalAt 1 g p) :
    ∃ C, ∀ᶠ q in 𝓝 p, Control g d I C q := by
  obtain ⟨C, hC⟩ := (h.drift hg).2
  use C
  filter_upwards [hC, (h.reg.lower (by decide : 1 ≤ (2 : ℕ∞))).ev (by decide)]
    with q hq reg
  refine ⟨reg, hq.1.time, hq.1.light, ?_, ?_⟩
  · intro hi v hv
    apply weight_nonpos reg
    have hm := (le_abs_self _).trans (hq.2 hi)
    exact (hq.1.upper v hv).trans (mul_le_mul_of_nonneg_right hm (by simpa [dtCov] using hv.2))
  · intro hi
    rw [← neg_nonpos, ← map_neg]
    apply weight_nonpos reg
    rw [map_neg, hq.1.attained, Pi.neg_apply, hq.1.time]
    exact ((neg_le_abs _).trans (hq.2 hi)).trans_eq (by rw [mul_neg_one, neg_mul, neg_neg])

private lemma along_past {C : ℝ} {x v : ℝ → X 4} {s t : ℝ}
    (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, Control g d I C (x r) ∧ x r 0 ∈ I)
    (hv : ∀ r ∈ Icc s t, HasDerivAt x (v r) r)
    (hf : ∀ r ∈ Icc s t, Future (g (x r)) dtCov (v r)) :
    sign (d (x t)) ≤ sign (d (x s)) := by
  have hd (r) (hr : r ∈ Icc s t) :
      HasDerivAt (weight C d ∘ x) (fderiv ℝ (weight C d) (x r) (v r)) r :=
    (weight_reg C (h r hr).1.reg).diff1.hasFDerivAt.comp_hasDerivAt r (hv r hr)
  rw [← weight_sign C, ← weight_sign C (p := x s)]
  apply sign.monotone
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => (h r (interior_subset hr)).1.past (h r (interior_subset hr)).2 _
      (hf _ (interior_subset hr)))
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

private lemma along_drive {C : ℝ} {x : ℝ → X 4} {s t : ℝ}
    (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, Control g d I C (x r) ∧ x r 0 ∈ I)
    (hv : ∀ r ∈ Icc s t, HasDerivAt x (drive g d (x r)) r) :
    sign (d (x t)) = sign (d (x s)) := by
  apply le_antisymm
  · exact along_past hst h hv (fun r hr => (h r hr).1.light.future)
  have hd (r) (hr : r ∈ Icc s t) :=
    (weight_reg (-C) (h r hr).1.reg).diff1.hasFDerivAt.comp_hasDerivAt r (hv r hr)
  rw [← weight_sign (-C), ← weight_sign (-C) (p := x t)]
  apply sign.monotone
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => (h r (interior_subset hr)).1.ray (h r (interior_subset hr)).2)
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

-- end internal

/-- C¹ barrier decreasing towards the future within I. -/
theorem barrier (h : NullGap g d I p) (hg : TemporalAt 1 g p) :
    ∃ b : X 4 → ℝ, ∀ᶠ q in 𝓝 p, CAt 1 b q ∧ sign (b q) = sign (d q) ∧
      (q 0 ∈ I → ∀ v, Future (g q) dtCov v → fderiv ℝ b q v ≤ 0) := /-impl-/ by
  obtain ⟨C, hC⟩ := h.control hg
  exact ⟨weight C d, hC.mono fun _ h => ⟨weight_reg C h.reg, weight_sign C, h.past⟩⟩

/-- Null curves along which the sign stays constant. -/
theorem generator (h : NullGap g d I p) (hg : TemporalAt 1 g p)
    (hi : I.OrdConnected) {U : Set (X 4)} (hu : U ∈ 𝓝 p) :
    ∃ a b : ℝ, p 0 ∈ Ioo a b ∧ ∀ᶠ q in 𝓝 p, q 0 ∈ I → q 0 ∈ Ioo a b ∧
      ∃ x v : ℝ → X 4, x (q 0) = q ∧
        ∀ t ∈ Ioo a b ∩ I, x t 0 = t ∧ x t ∈ U ∧
          HasDerivAt x (v t) t ∧ Lightlike (g (x t)) dtCov (v t) ∧
          sign (d (x t)) = sign (d q) := /-impl-/ by
  let V (_ : ℝ) := drive g d
  have r : Ode.Regular V (p 0) p :=
    Ode.regular_of_contDiffAt ((h.drift hg).1.comp _ contDiffAt_snd) (by decide)
  obtain ⟨C, hC⟩ := h.control hg
  let path (q : X 4) (t) := Ode.flow V (q 0) t q
  have loc : ∀ᶠ z in 𝓝 (p, p 0),
      Control g d I C (path z.1 z.2) ∧ path z.1 z.2 ∈ U ∧
      HasDerivAt (path z.1) (drive g d (path z.1 z.2)) z.2 := by
    have ht : Tendsto (fun z : X 4 × ℝ => (z.1 0, z.2, z.1)) (𝓝 (p, p 0)) (𝓝 (p 0, p 0, p)) :=
      (((continuous_apply 0).comp continuous_fst).prodMk
        (continuous_snd.prodMk continuous_fst)).continuousAt
    have ht' : Tendsto (fun z => path z.1 z.2) (𝓝 (p, p 0)) (𝓝 p) := by
      simpa only [Ode.flow_self] using! r.flows.continuousAt.tendsto.comp ht
    filter_upwards [ht.eventually r.flows.eventually, ht'.eventually hC, ht' hu]
      with z hz hc hu using ⟨hc, hu, hz.hasDerivAt⟩
  rw [nhds_prod_eq] at loc
  obtain ⟨B, hB, T, hT, loc'⟩ := mem_prod_iff.mp loc
  obtain ⟨a, b, hp, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  refine ⟨a, b, hp, ?_⟩
  filter_upwards [hB, (continuous_apply 0).continuousAt (isOpen_Ioo.mem_nhds hp)]
    with q hq (ht : q 0 ∈ Ioo a b) hiq
  have eq : path q (q 0) = q := Ode.flow_self
  have H (t) (ht : t ∈ Ioo a b) :
      Control g d I C (path q t) ∧ path q t ∈ U ∧
      HasDerivAt (path q) (drive g d (path q t)) t := loc' (a := (q, t)) ⟨hq, sub ht⟩
  have time (t) (ht' : t ∈ Ioo a b) : path q t 0 = t := by
    have hd (s) (hs : s ∈ Ioo a b) : HasDerivAt (fun r => path q r 0) 1 s := by
      rw [← (H s hs).1.speed]
      exact hasDerivAt_pi.mp (H s hs).2.2 0
    exact isOpen_Ioo.eqOn_of_deriv_eq (f := fun r => path q r 0) (g := id) isPreconnected_Ioo
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) differentiableOn_id
      (fun s hs => (hd s hs).deriv.trans (hasDerivAt_id _).deriv.symm) ht
      (congrArg (· 0) eq) ht'
  have same (s t) (hs : s ∈ Ioo a b ∩ I) (ht' : t ∈ Ioo a b ∩ I) (le : s ≤ t) :
      sign (d (path q t)) = sign (d (path q s)) := by
    have sub := (ordConnected_Ioo.inter hi).out hs ht'
    apply along_drive (g := g) (C := C) (I := I) le
    · intro r hr
      exact ⟨(H r (sub hr).1).1, by rw [time r (sub hr).1]; exact (sub hr).2⟩
    · exact fun r hr => (H r (sub hr).1).2.2
  refine ⟨ht, path q, fun t => drive g d (path q t), eq, fun t ht' =>
    ⟨time t ht'.1, (H t ht'.1).2.1, (H t ht'.1).2.2, (H t ht'.1).1.light, ?_⟩⟩
  conv_rhs => rw [← eq]
  rcases le_total (q 0) t with h | h
  · exact same _ _ ⟨ht, hiq⟩ ht' h
  · exact (same _ _ ht' ⟨ht, hiq⟩ h).symm

/-- Comparison from initial edge sections. -/
theorem compare {e : X 4 → ℝ} (h : NullGap g d I p) (h' : NullGap g e I p)
    (hg : TemporalAt 1 g p) (hi : I.OrdConnected)
    (init : ∀ᶠ q in 𝓝 p, q 0 = p 0 → sign (d q) ≤ sign (e q)) :
    ∀ᶠ q in 𝓝 p, q 0 ∈ I → p 0 ≤ q 0 → sign (d q) ≤ sign (e q) := /-impl-/ by
  obtain ⟨C, hC⟩ := h.control hg
  obtain ⟨a, b, hp, loc⟩ := h'.generator hg hi (U := {x |
    Control g d I C x ∧ (x 0 = p 0 → sign (d x) ≤ sign (e x))})
    (hC.and init)
  filter_upwards [loc] with q hq hiq le
  obtain ⟨ht, x, v, eq, H⟩ := hq hiq
  have sub : Icc (p 0) (q 0) ⊆ Ioo a b ∩ I :=
    (ordConnected_Ioo.inter hi).out ⟨hp, h.mem⟩ ⟨ht, hiq⟩
  have hp' := H (p 0) ⟨hp, h.mem⟩
  calc
    sign (d q) = sign (d (x (q 0))) := by rw [eq]
    _ ≤ sign (d (x (p 0))) := by
      apply along_past (g := g) (I := I) (C := C) (v := v) le
      · exact fun t ht => ⟨(H t (sub ht)).2.1.1,
          by rw [(H t (sub ht)).1]; exact (sub ht).2⟩
      · exact fun t ht => (H t (sub ht)).2.2.1
      · exact fun t ht => (H t (sub ht)).2.2.2.1.future
    _ ≤ sign (e (x (p 0))) := hp'.2.1.2 hp'.1
    _ = sign (e q) := hp'.2.2.2.2

theorem agree_future {e : X 4 → ℝ}
    (h : NullGap g d (Ici (p 0)) p) (h' : NullGap g e (Ici (p 0)) p)
    (hg : TemporalAt 1 g p)
    (init : ∀ᶠ q in 𝓝 p, q 0 = p 0 → sign (d q) = sign (e q)) :
    ∀ᶠ q in 𝓝 p, p 0 ≤ q 0 → sign (d q) = sign (e q) := by
  have h₁ := h.compare h' hg ordConnected_Ici (init.mono fun _ h e => (h e).le)
  have h₂ := h'.compare h hg ordConnected_Ici (init.mono fun _ h e => (h e).ge)
  filter_upwards [h₁, h₂] with q h₁ h₂ le using le_antisymm (h₁ le le) (h₂ le le)

end NullGap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc
