module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve.Blowup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveRadiationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Resonance lemma for polar Poisson inversion

For a homogeneous load `Y` of degree n−2 (n ≥ 0), we can locally invert
the Laplacian with output of polar order n, allowing a single log
times a (regular) harmonic function of degree n.

Instead of spherical harmonics as in V K4 we do this by Newton
potentials. The idea is to write the load as a continuous superposition
of dilations of a compactly supported load in an annulus, invert on each
dilation by a correspondingly dilated Newton potential (renormalized by
tossing out irrelevant Taylor components), and observe that this sums
with the indicated structure, the log coming from one more Taylor
component.

We then run through the formal asymptotic solver and Borel summation,
for Laplacian plus lower order (V K4.2) and for a drift-type elliptic
operator as needed in the rolling-frame Helmholtz problem (V K3.3).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve

set_option autoImplicit false

noncomputable section

open Filter Set Asymptotics
open scoped Topology ContDiff FastInstances FastInstances.Normed

open MeasureTheory

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {s : ℝ} {n m : ℤ}
  {f g : Fn E} {Z : Set X}

/-- Bound by power `n` at infinity on each ray, with smooth residual. -/
def Tail (n : ℤ) (f : Fn E) : Prop :=
  ∃ a : Cyl → E,
    (∀ z, Off z.2 → ContDiffAt ℝ ∞ a z) ∧
    ∀ s, 0 < s → ∀ x, Off x → f (sc s⁻¹ x) = s⁻¹^n • a (s,x)

lemma Tail.zero : Tail n (0 : Fn E) :=
  ⟨fun _ ↦ 0, fun _ _ ↦ contDiffAt_const, fun _ _ _ _ ↦ (smul_zero _).symm⟩

lemma Tail.add (hf : Tail n f) (hg : Tail n g) : Tail n (f+g) := by
  obtain ⟨a, ca, ha⟩ := hf
  obtain ⟨b, cb, hb⟩ := hg
  exact ⟨fun z ↦ a z + b z, fun _ hz ↦ (ca _ hz).add (cb _ hz), fun s hs x hx ↦ by
    rw [Fn.add_apply, ha s hs x hx, hb s hs x hx, smul_add]⟩

lemma Tail.neg (hf : Tail n f) : Tail n (-f) := by
  obtain ⟨a, ca, ha⟩ := hf
  exact ⟨fun z ↦ -a z, fun _ hz ↦ (ca _ hz).neg, fun s hs x hx ↦ by
    rw [Fn.neg_apply, ha s hs x hx, smul_neg]⟩

lemma Tail.sub (hf : Tail n f) (hg : Tail n g) : Tail n (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma Tail.push (hf : Tail n f) (L : E →L[ℝ] F) : Tail n (push L f) := by
  obtain ⟨a, ca, ha⟩ := hf
  exact ⟨fun z ↦ L (a z), fun z hz ↦ L.contDiff.contDiffAt.comp z (ca z hz),
    fun s hs x hx ↦ by rw [push_apply, ha s hs x hx, map_smul]⟩

lemma Tail.step (hf : Tail (n-1) f) : Tail n f := by
  obtain ⟨a, ca, ha⟩ := hf
  refine ⟨fun z ↦ z.1 • a z, fun _ hz ↦ contDiffAt_fst.smul (ca _ hz), fun s hs x hx ↦ ?_⟩
  dsimp
  rw [ha s hs x hx, smul_smul, zpow_sub₀ (inv_ne_zero hs.ne'), zpow_one, div_inv_eq_mul]

lemma Hom.tail (hf : Hom n f) : Tail n f :=
  ⟨fun z ↦ f z.2, fun z hz ↦ (f.cd hz).comp z contDiffAt_snd,
    fun _ hs ↦ hf _ (inv_pos.mpr hs)⟩

/-! ## Normalized Newton inverse -/

def Newton (Z : Set X) (n : ℤ) (f : Fn E) : Prop :=
  ∃ v, BlZ Z n v ∧ Cart v ∧ lap v = f ∧ Tail (n-1) v

lemma Newton.zero : Newton Z n (0 : Fn E) :=
  ⟨0, .zero, .zero, map_zero _, .zero⟩

lemma Newton.add (hf : Newton Z n f) (hg : Newton Z n g) : Newton Z n (f + g) := by
  obtain ⟨u,hu,cu,lu,tu⟩ := hf
  obtain ⟨v,hv,cv,lv,tv⟩ := hg
  exact ⟨u+v, hu.add hv, cu.add cv, by rw [map_add, lu, lv], tu.add tv⟩

lemma Newton.push (hf : Newton Z n f) (A : E →L[ℝ] F) : Newton Z n (push A f) := by
  obtain ⟨u,hu,cu,lu,tu⟩ := hf
  exact ⟨_, hu.push A, cu.push A, by rw [lap_push, lu], tu.push A⟩

lemma newton_reduce [FiniteDimensional ℝ E] (h : ∀ A : E →L[ℝ] ℂ, Newton Z n (push A f)) :
    Newton Z n f := by
  let b := Module.finBasis ℝ E
  let A := fun i ↦ Complex.ofRealCLM.comp (b.coord i).toContinuousLinearMap
  let B := fun i ↦ Complex.reCLM.smulRight (b i)
  have he : ∑ i, push (B i) (push (A i) f) = f := Fn.ext fun x _ ↦ by
    rw [Fn.sum_apply]
    exact b.sum_repr (f x)
  rw [← he]
  exact Finset.sum_induction _ _ (fun _ _ ↦ Newton.add) Newton.zero
    fun i _ ↦ (h _).push (B i)

public lemma axis_induction {P : V 3 → Prop} (hc : IsClosed {y | P y})
    (h : ∀ y : V 3, y ≠ 0 → P y) (y : V 3) : P y :=
  closure_minimal (s := ({0}ᶜ : Set (V 3))) (fun _ ↦ h _) hc (dense_compl_singleton 0 y)

lemma rapidFamily_cut {a : X → ℂ} (ca : ContDiff ℝ ∞ a)
    (ha : ∀ x, 1 < r x → a x = 0) : RapidFamily a := by
  refine ⟨ca, fun t {y} hy ↦ (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_⟩
  have he : ∀ᶠ z : Cyl in 𝓝 (0,t,y), z.1 < r z.2 :=
    (isOpen_lt continuous_fst (continuous_r.comp continuous_snd)).mem_nhds
      (rad_pos_iff.mpr hy)
  filter_upwards [he] with z hz
  split
  next h =>
    refine ha _ (show 1 < r (sc z.1⁻¹ z.2) from ?_)
    rw [r_sc (inv_pos.mpr h), lt_inv_mul_iff₀ h, mul_one]
    exact hz
  next => rfl

lemma newton_complex [HelmKernel] (hz : Tube Z) {f : Fn ℂ} (cf : Cart f) (zf : Vanish Z f)
    (hcut : ∀ x, 1 < r x → f x = 0) : Newton Z 0 f := by
  obtain ⟨a,ca,ha⟩ := cf
  obtain ⟨u,B,cu,cB,hu,zu,tu⟩ := HelmKernel.solve 0 (rapidFamily_cut ca fun x hx ↦ by
    rw [← ha x (rad_pos_iff.mp (zero_lt_one.trans hx)), hcut x hx])
  let v := field u fun _ _ ↦ cu.contDiffAt
  have hv : ∀ x, Off x → v x = u x := fun _ hx ↦ field_apply hx
  have cv : Cart v := ⟨u,cu,hv⟩
  refine ⟨v, ⟨cv.bl,?_⟩, cv, ?_, ?_⟩
  · intro x hx
    by_cases ho : Off x
    · rw [hv x ho]
      refine zu x.1 (axis_induction ?_ fun y hy ↦ by
        rw [← ha (x.1,y) hy]
        exact zf _ (hz _ hx y)) x.2
      exact isClosed_eq (ca.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const
    · exact v.axis ho
  · refine Fn.ext fun x hx ↦ ?_
    have he : (fun y ↦ v (x.1,y)) =ᶠ[𝓝 x.2] fun y ↦ u (x.1,y) :=
      (eventually_ne_nhds hx).mono fun _ hy ↦ hv (_,_) hy
    rw [lap_eq_pd hx he, ha x hx]
    simpa [helm, lap3] using hu x.1 x.2
  · refine ⟨fun z ↦ (r z.2)⁻¹ • B (z.1 * (r z.2)⁻¹, ang z.2), fun z hz ↦ ?_,
      fun s hs x hx ↦ ?_⟩
    · have hr := (hz.cdr.inv hz.pos.ne').comp z contDiffAt_snd
      exact hr.smul (cB.contDiffAt.comp z ((contDiffAt_fst.mul hr).prodMk
        (hz.cdang.comp z contDiffAt_snd)))
    · have h' := inv_pos.mpr hs
      have e := tu (ang x).1 _ (mul_pos h' hx.pos) _ hx.unit
      change u (sc _ (ang x)) = _ at e
      rw [← sc_sc, sc_ang, neg_zero, oscK_zero, one_mul, mul_inv, inv_inv] at e
      rw [hv _ (hx.sc h'), e, smul_smul, zero_sub, zpow_neg, zpow_one, inv_inv]

lemma harmonic_peel [CompleteSpace E] (hz : Tube Z) (hn : 0 ≤ n)
    (cf : Cart f) (hf : BlZ Z n f) (hl : Bl (n-1) (lap f)) :
    ∃ H, Hom n H ∧ Cart H ∧ Vanish Z H ∧ lap H = 0 ∧ Bl (n+1) (f-H) := by
  obtain ⟨H,hh,hr,ch⟩ := cf.peel hf.bl hn
  refine ⟨H,hh,ch,hf.zeroOn.peel hz.cone hh hr, hh.lap.zero_of_bl ?_, hr⟩
  rw [show lap H = lap f - lap (f-H) by rw [map_sub, sub_sub_cancel]]
  exact (hl.mono (by omega)).sub (hr.lap.mono (by omega))

lemma newton [FiniteDimensional ℝ E] [HelmKernel] (hz : Tube Z) (hn : 0 ≤ n)
    (cf : Cart f) (hf : BlZ Z (n-2) f)
    (hcut : ∀ x, 1 < r x → f x = 0) : Newton Z n f := by
  induction n, hn using Int.leInduction with
  | base =>
    exact newton_reduce fun A ↦ newton_complex hz (cf.push A) (hf.push A).zeroOn
      (fun x hx ↦ by rw [push_apply, hcut x hx, map_zero])
  | succ n hn ih =>
    obtain ⟨v,hv,cv,lv,tv⟩ := ih (hf.mono (by omega))
    obtain ⟨H,hh,ch,zh,lh,hr⟩ := harmonic_peel hz hn cv hv
      (by rw [lv]; exact hf.bl.mono (by omega))
    exact ⟨v-H, ⟨hr,hv.zeroOn.sub zh⟩, cv.sub ch, by rw [map_sub, lv, lh, sub_zero],
      by rw [add_sub_cancel_right]; exact tv.step.sub hh.tail⟩

def χ (s : ℝ) := 1 - mask s

lemma χ_small (hs : s < 1/2) : χ s = 1 := by rw [χ, mask_small hs.le, sub_zero]
lemma χ_large (hs : 1 < s) : χ s = 0 := by rw [χ, mask_large hs.le, sub_self]
lemma cdχ : ContDiff ℝ ∞ χ := contDiff_const.sub cd_mask

def cut : Fn ℝ :=
  field (fun x ↦ χ (r x)) fun x hx ↦ cdχ.contDiffAt.comp x hx.cdr

lemma cut_apply (hx : Off x) : cut x = χ (r x) := field_apply hx

lemma cut_cart : Cart cut := by
  refine ⟨_, contDiff_iff_contDiffAt.mpr (fun x ↦ ?_), fun _ ↦ cut_apply⟩
  by_cases hx : Off x
  · exact cdχ.contDiffAt.comp x hx.cdr
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hr : r x < 1/2 := by rw [axis_r hx]; norm_num
    exact (continuous_r.continuousAt.eventually (gt_mem_nhds hr)).mono fun _ hy ↦ χ_small hy

lemma cut_mod [CompleteSpace E] : Rapid (times cut f - f) :=
  .cut (show (0 : ℝ) < 1/2 by norm_num)
    fun x hx hr ↦ by rw [Fn.sub_apply, times_apply, cut_apply hx, χ_small hr, one_smul, sub_self]

/-- Local inversion on Cartesian loads, gaining two orders. -/
public theorem cart_inverse [FiniteDimensional ℝ E] [HelmKernel] (hz : Tube Z) (hn : 0 ≤ n)
    (cf : Cart f) (hf : BlZ Z (n-2) f) :
    ∃ v, BlZ Z n v ∧ Cart v ∧ Rapid (lap v - f) := by
  obtain ⟨v,hv,cv,lv,_⟩ := newton hz hn (cut_cart.times cf)
    ((hf.times cut_cart.bl).mono (by omega))
    (fun x hx ↦ by
      have ho : Off x := rad_pos_iff.mp (zero_lt_one.trans hx)
      rw [times_apply, cut_apply ho, χ_large hx, zero_smul])
  exact ⟨v,hv,cv, by rw [lv]; exact cut_mod⟩

/-! ## Integrating paths -/

structure Integrated (w : ℝ → Fn E) (W : Fn E) : Prop where
  sm (z : Cyl) : Off z.2 → ContDiffAt ℝ ∞ (fun p : Cyl ↦ w p.1 p.2) z
  eq (x : X) : Off x → W x = ∫ t in (0 : ℝ)..1, w t x

variable {w w' : ℝ → Fn E} {W W' : Fn E}

lemma seg (a : ℝ → E) : (∫ t in (0 : ℝ)..1, a t) = ∫ t in Icc (0 : ℝ) 1, a t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma smooth_int {a : ℝ → F → E} {y : F}
    (ca : ∀ s, ContDiffAt ℝ ∞ (fun z : ℝ × F ↦ a z.1 z.2) (s,y)) :
    ContDiffAt ℝ ∞ (fun x ↦ ∫ t in (0 : ℝ)..1, a t x) y := by
  simp only [seg]
  exact contDiffAt_setIntegral_compact isCompact_Icc
    (fun t _ ↦ (ca t).comp (y,t) (contDiffAt_snd.prodMk contDiffAt_fst))
    (by simp)

lemma integrate (h : ∀ z : Cyl, Off z.2 → ContDiffAt ℝ ∞ (fun p : Cyl ↦ w p.1 p.2) z) :
    ∃ W, Integrated w W :=
  ⟨field _ (fun _ hx ↦ smooth_int fun t ↦ h (t,_) hx),
    h, fun _ hx ↦ field_apply hx⟩

lemma Integrated.cont (h : Integrated w W) (hx : Off x) :
    Continuous (fun t ↦ w t x) :=
  continuous_iff_continuousAt.mpr fun t ↦ by
    have H := (h.sm (t,x) hx).comp t (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
    exact H.continuousAt

lemma Integrated.zero : Integrated (fun _ ↦ 0) (0 : Fn E) :=
  ⟨fun _ _ ↦ contDiffAt_const, fun _ _ ↦ by simp⟩

lemma Integrated.add (h : Integrated w W) (h' : Integrated w' W') :
    Integrated (fun t ↦ w t + w' t) (W + W') :=
  ⟨fun _ hz ↦ (h.sm _ hz).add (h'.sm _ hz), fun x hx ↦ by
    simp only [Fn.add_apply, h.eq x hx, h'.eq x hx, intervalIntegral.integral_add
      ((h.cont hx).intervalIntegrable _ _) ((h'.cont hx).intervalIntegrable _ _)]⟩

lemma line (hx : Off x) (v : X) (f : Fn E) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (D v f x) 0 := by
  rw [D_apply _ _ hx]
  have d : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact HasFDerivAt.comp_hasDerivAt_of_eq _ (f.diff hx).hasFDerivAt d (by simp)

lemma Integrated.der (h : Integrated w W) (v : X) :
    Integrated (fun t ↦ D v (w t)) (D v W) := by
  refine ⟨fun z hz ↦ (cd_cylDer (h.sm z hz) v).congr_of_eventuallyEq ?_, fun x hx ↦ ?_⟩
  · exact (continuous_snd.continuousAt.eventually hz.ev).mono fun _ hy ↦ D_apply _ _ hy
  · rw [seg]
    let p := fun s : ℝ ↦ x + s • v
    have cp : ContDiff ℝ ∞ p := contDiff_const.add (contDiff_id.smul contDiff_const)
    have ho : Off (p 0) := by simpa [p]
    apply (line hx v W).unique
    have d := hasDerivAt_setIntegral_compact (f := fun s t ↦ w t (p s))
      (K := Icc 0 1) (μ := volume) isCompact_Icc
      (fun t _ ↦ ((h.sm (t,p 0) ho).comp (0,t)
        (contDiffAt_snd.prodMk ((cp.comp contDiff_fst).contDiffAt))).of_le (by simp))
    have hd t : deriv (fun s ↦ w t (p s)) 0 = D v (w t) x := (line hx v _).deriv
    simp only [hd] at d
    exact d.congr_of_eventuallyEq ((cp.continuous.continuousAt.eventually ho.ev).mono
      fun s hs ↦ (h.eq (p s) hs).trans (seg _))

lemma Integrated.lap (h : Integrated w W) :
    Integrated (fun t ↦ lap (w t)) (lap W) := by
  simp only [lap_eq]
  generalize (Finset.univ : Finset (Fin 3)) = u
  induction u using Finset.induction_on with
  | empty => simpa using (Integrated.zero (E := E))
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h.der _).der _).add ih

lemma scale_int (a : ℝ → E) (s : ℝ) :
    (∫ t in (0 : ℝ)..s, a t) = s • ∫ t in (0 : ℝ)..1, a (s*t) := by
  obtain rfl | hs := eq_or_ne s 0
  · simp
  · rw [intervalIntegral.integral_comp_mul_left a hs, mul_one, mul_zero, smul_inv_smul₀ hs]

lemma pos_int {a b : ℝ → E} (h : ∀ t, 0 < t → a t = b t) :
    (∫ t in (0 : ℝ)..1, a t) = ∫ t in (0 : ℝ)..1, b t :=
  intervalIntegral.integral_congr_ae (by
    rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun t ht ↦ h t ht.1)

/-! ## Dilation integral -/

structure Dilates (n : ℤ) (v : Fn E) (w : ℝ → Fn E) (W : Fn E) : Prop where
  int : Integrated w W
  eq : ∀ t, 0 < t → ∀ x, Off x → v (sc t⁻¹ x) = t⁻¹^(n-1) • w t x

variable {v H : Fn E}

lemma Tail.dilate (hv : Tail (n-1) v) : ∃ w W, Dilates n v w W := by
  obtain ⟨a,ca,ha⟩ := hv
  let w := fun t ↦ field (fun x ↦ a (t,x))
    fun x hx ↦ (ca (t,x) hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have e t x (hx : Off x) : w t x = a (t,x) := field_apply hx
  obtain ⟨W,hW⟩ := integrate (w := w) fun z hz ↦
    (ca z hz).congr_of_eventuallyEq ((continuous_snd.continuousAt.eventually hz.ev).mono
      fun _ hy ↦ e _ _ hy)
  exact ⟨w,W,hW, fun t ht x hx ↦ by rw [ha t ht x hx, e t x hx]⟩

lemma Dilates.path (h : Dilates n v w W) (hs : 0 < s) (hx : Off x) :
    w s x = s^(n-1) • v (sc s⁻¹ x) := by
  rw [h.eq s hs x hx, inv_zpow, smul_inv_smul₀ (zpow_ne_zero _ hs.ne')]

lemma Dilates.vanish (h : Dilates n v w W) (hz : Tube Z) (hv : Vanish Z v) :
    Vanish Z W := by
  intro x hx
  by_cases ho : Off x
  · rw [h.int.eq x ho, ← intervalIntegral.integral_zero
      (a := 0) (b := 1) (μ := volume) (E := E)]
    exact pos_int fun t ht ↦ by rw [h.path ht ho, hv (sc t⁻¹ x) (hz _ hx _), smul_zero]
  · exact W.axis ho

lemma Dilates.lap (h : Dilates n v w W) :
    Dilates (n-2) (lap v) (fun t ↦ lap (w t)) (lap W) :=
  ⟨h.int.lap, fun t ht ↦ by
    rw [show n-2-1 = n-1-2 by omega]
    exact lap_sc (inv_pos.mpr ht) (h.eq _ ht)⟩

lemma Dilates.scale (h : Dilates n v w W) (hs : 0 < s) (hx : Off x) :
    W (sc s x) = s^n • ∫ t in (0 : ℝ)..s⁻¹, w t x := by
  rw [h.int.eq _ (hx.sc hs), scale_int (fun t ↦ w t x), smul_smul,
    ← intervalIntegral.integral_smul]
  refine pos_int fun t ht ↦ ?_
  rw [h.path ht (hx.sc hs), h.path (mul_pos (inv_pos.mpr hs) ht) hx, sc_sc,
    mul_inv_rev, inv_inv, smul_smul, mul_zpow, inv_zpow]
  rw [← mul_assoc, ← div_eq_mul_inv _ s, show s^n / s = s^(n-1) by
    rw [zpow_sub₀ hs.ne', zpow_one], mul_inv_cancel₀ (zpow_ne_zero _ hs.ne'), one_mul]

lemma Dilates.der [CompleteSpace E] (h : Dilates n v w W) {b : ℝ → E}
    (hs : 0 < s) (hx : Off x) {c : E}
    (he : v (sc s x) = s^n • c + s^(n+1) • b s) :
    HasDerivAt (fun u ↦ ((∫ t in (0 : ℝ)..u⁻¹, w t x) + Real.log u • c)) (-(b s)) s := by
  have cw := h.int.cont hx
  have d := intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable 0 s⁻¹)
    (cw.stronglyMeasurableAtFilter _ _) cw.continuousAt
  have d' := (d.scomp s (hasDerivAt_inv hs.ne')).add
    ((Real.hasDerivAt_log hs.ne').smul_const c)
  rw [h.path (inv_pos.mpr hs) hx, inv_inv, he, inv_zpow, smul_add, smul_add] at d'
  simp only [smul_smul, zpow_add₀ hs.ne', zpow_sub₀ hs.ne', zpow_one] at d'
  have hs' := zpow_ne_zero n hs.ne'
  have j : -(s^2)⁻¹ * ((s^n / s)⁻¹ * s^n) = -s⁻¹ := by field_simp
  have k : -(s^2)⁻¹ * ((s^n / s)⁻¹ * (s^n * s)) = -1 := by field_simp
  rw [j, k, neg_one_smul, neg_smul, add_right_comm, neg_add_cancel, zero_add] at d'
  exact d'

lemma prim_cd {b : Cyl → E} (cb : ∀ z, Off z.2 → ContDiffAt ℝ ∞ b z)
    (z : Cyl) (hz : Off z.2) :
    ContDiffAt ℝ ∞ (fun p : Cyl ↦ ∫ u in (0 : ℝ)..p.1, b (u,p.2)) z := by
  have h : ContDiffAt ℝ ∞
      (fun p : Cyl ↦ p.1 • ∫ t in (0 : ℝ)..1, b (p.1*t,p.2)) z := by
    refine contDiffAt_fst.smul (smooth_int fun t ↦ ?_)
    exact (cb (z.1*t,z.2) hz).comp (t,z)
      ((contDiffAt_snd.fst.mul contDiffAt_fst).prodMk contDiffAt_snd.snd)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ scale_int _ _)

lemma Dilates.bl [CompleteSpace E] (h : Dilates n v w W) (hh : Hom n H)
    (hr : Bl (n+1) (v-H)) : Bl n (W + L H) := by
  obtain ⟨b,cb,hb⟩ := hr
  let B := fun p : Cyl ↦ ∫ u in (0 : ℝ)..p.1, b (u,p.2)
  refine ⟨fun p ↦ (W + L H) p.2 + (B (1,p.2) - B p), fun z hz ↦ ?_, fun s hs x hx ↦ ?_⟩
  · have cB : ContDiffAt ℝ ∞ B (1,z.2) := prim_cd cb (1,z.2) hz
    have cp := cB.comp z ((contDiffAt_const (c := (1 : ℝ))).prodMk contDiffAt_snd)
    exact (((W + L H).cd hz).comp z contDiffAt_snd).add (cp.sub (prim_cd cb z hz))
  · have c : Continuous (fun u ↦ b (u,x)) := continuous_iff_continuousAt.mpr fun t ↦ by
      have d := (cb (t,x) hx).comp t (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
      exact d.continuousAt
    have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := s)
      (fun u hu ↦ h.der (b := fun t ↦ b (t,x)) ((lt_min zero_lt_one hs).trans_le hu.1)
        hx (c := H x) (by
          rw [← hb _ ((lt_min zero_lt_one hs).trans_le hu.1) x hx, Fn.sub_apply,
            hh u _ x hx, add_sub_cancel]
          exact (lt_min zero_lt_one hs).trans_le hu.1))
      (c.neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg, inv_one, Real.log_one, zero_smul, add_zero,
      ← h.int.eq x hx] at d
    have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (c.intervalIntegrable 0 1) (c.intervalIntegrable 1 s)
    dsimp only
    rw [Fn.add_apply, L_apply, Fn.add_apply, L_apply, logR_sc hs hx, hh s hs x hx,
      h.scale hs hx, smul_comm (_ + _) (s^n), ← smul_add]
    congr 1
    dsimp only [B]
    rw [← e, sub_add_eq_sub_sub, sub_self, zero_sub, d, add_smul]
    abel

/-! ## The shell -/

def shell : Fn ℝ :=
  field (fun x ↦ -r x * deriv χ (r x)) fun x hx ↦
    hx.cdr.neg.mul (((cdχ.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv').contDiffAt.comp x hx.cdr)

lemma shell_apply (hx : Off x) : shell x = -r x * deriv χ (r x) := field_apply hx

lemma shell_zero (h : r x < 1/2 ∨ 1 < r x) : shell x = 0 := by
  by_cases hx : Off x
  · have he : ∃ c, χ =ᶠ[𝓝 (r x)] (fun _ ↦ c) := by
      rcases h with h | h
      · exact ⟨_, mem_of_superset (gt_mem_nhds h) (fun _ ↦ χ_small)⟩
      · exact ⟨_, mem_of_superset (lt_mem_nhds h) (fun _ ↦ χ_large)⟩
    obtain ⟨c,ec⟩ := he
    rw [shell_apply hx, ec.deriv_eq, deriv_const, mul_zero]
  · exact shell.axis hx

lemma shell_rapid [CompleteSpace E] : Rapid (times shell f) :=
  .cut (show (0 : ℝ) < 1/2 by norm_num)
    fun _ _ hr ↦ by rw [times_apply, shell_zero (.inl hr), zero_smul]

lemma shell_dilate [CompleteSpace E] (h : Dilates n (times shell f) w W)
    (hf : Hom n f) : W = times cut f := by
  refine Fn.ext fun x hx ↦ ?_
  let g := fun t : ℝ ↦ if 0 < t then χ (t⁻¹ * r x) • f x else 0
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt g (w t x) t := by
    have hi := inv_pos.mpr ht
    rw [h.path ht hx, times_apply, shell_apply (hx.sc hi), hf _ hi x hx, r_sc hi,
      smul_smul, smul_smul]
    have d := ((cdχ.differentiable (by simp) (t⁻¹ * r x)).hasDerivAt.comp t
      ((hasDerivAt_inv ht.ne').mul_const (r x))).smul_const (f x)
    have e : t^(n-1) * ((-(t⁻¹ * r x) * deriv χ (t⁻¹ * r x)) * t⁻¹^n) =
        deriv χ (t⁻¹ * r x) * (-(t^2)⁻¹ * r x) := by
      rw [inv_zpow, zpow_sub₀ ht.ne', zpow_one]
      have ht' := zpow_ne_zero n ht.ne'
      field_simp
    rw [mul_assoc, e]
    exact d.congr_of_eventuallyEq (f₁ := g)
      (mem_of_superset (lt_mem_nhds ht) (fun _ hu ↦ ite_eq_left hu))
  have c : ContinuousOn g (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with he|hp
    · subst t
      have e : g =ᶠ[𝓝 0] (fun _ ↦ 0) := by
        filter_upwards [gt_mem_nhds hx.pos] with u hu
        dsimp [g]
        split
        next h =>
          rw [χ_large, zero_smul]
          rw [lt_inv_mul_iff₀ h, mul_one]
          exact hu
        next => rfl
      exact (continuousAt_const.congr_of_eventuallyEq e).continuousWithinAt
    · exact (hd t hp).continuousAt.continuousWithinAt
  rw [h.int.eq x hx, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c
      (fun t ht ↦ hd t ht.1) ((h.int.cont hx).intervalIntegrable _ _),
    times_apply, cut_apply hx]
  simp [g]

/-- Leading-order correction. Crucially the logarithmic coefficient is
Cartesian smooth and harmonic. -/
public theorem polar_inverse [FiniteDimensional ℝ E] [HelmKernel] (hz : Tube Z)
    (hn : 0 ≤ n) (hf : BlZ Z (n-2) f) :
    ∃ u v, BlZ Z n u ∧ BlZ Z n v ∧ Cart v ∧ lap v = 0 ∧
      Bl (n-1) (lap (u + L v) - f) := by
  obtain ⟨Y,hy,ry⟩ := hf.bl.peel
  have hs : Rapid (times shell Y) := shell_rapid
  obtain ⟨v,hv,cv,lv,tv⟩ := newton hz hn (Cart.of_smooth hs.smooth)
    ⟨hs _, (hf.zeroOn.peel hz.cone hy ry).times _⟩
    (fun x hx ↦ by rw [times_apply, shell_zero (.inr hx), zero_smul])
  obtain ⟨H,hh,ch,zh,lh,hr⟩ := harmonic_peel hz hn cv hv (by rw [lv]; exact hs _)
  obtain ⟨w,W,h⟩ := tv.dilate
  refine ⟨W + L H, -H, ⟨h.bl hh hr,(h.vanish hz hv.zeroOn).add zh.log⟩,
    ⟨hh.bl.neg,zh.neg⟩, ch.neg, by rw [map_neg, lh, neg_zero], ?_⟩
  have hd := h.lap
  rw [lv] at hd
  rw [map_neg, add_neg_cancel_right, shell_dilate hd hy, ← sub_sub_sub_cancel_right
    (times cut Y) f Y]
  exact (cut_mod _).sub (ry.mono (by omega))

/-!
## Filtered operator calculus

For a linear differential operator of polar order `m` we will need that
it and all its iterated commutators with `L` respect filtration and
vanishing. This condition composes well.
-/

@[expose] public section

abbrev Op (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Fn E →ₗ[ℝ] Fn F

/-- Commutation with `L`. -/
def ad : Op E F →ₗ[ℝ] Op E F where
  toFun P := P.comp L - L.comp P
  map_add' P Q := LinearMap.ext fun f ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add]
    abel
  map_smul' c P := LinearMap.ext fun f ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_smul, smul_sub, RingHom.id_apply]

variable {P Q : Op E F}

lemma ad_apply (P : Op E F) (f : Fn E) : ad P f = P (L f) - L (P f) := rfl

lemma ad_comp (R : Op F G) (P : Op E F) :
    ad (R.comp P) = (ad R).comp P + R.comp (ad P) :=
  LinearMap.ext fun f ↦ by
    simp only [ad_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
    abel

def Good (Z : Set X) (m : ℤ) (P : Op E F) : Prop :=
  ∀ (k : ℕ) ⦃n : ℤ⦄ ⦃f : Fn E⦄, BlZ Z n f → BlZ Z (n+m) ((ad ^ k) P f)

lemma Good.map (h : Good Z m P) (hf : BlZ Z n f) : BlZ Z (n+m) (P f) := h 0 hf

lemma Good.comm (h : Good Z m P) : Good Z m (ad P) := by
  intro k _ _ hf
  have ht := h (k+1) hf
  rw [pow_succ] at ht
  exact ht

lemma good (h : ∀ ⦃n f⦄, BlZ Z n f → BlZ Z (n+m) (P f))
    (had : Good Z m (ad P)) : Good Z m P := by
  intro k _ _ hf
  cases k with
  | zero => exact h hf
  | succ k => rw [pow_succ]; exact had k hf

lemma Good.zero : Good Z m (0 : Op E F) := by
  intro k _ _ _
  rw [map_zero]
  exact .zero

lemma Good.add (h : Good Z m P) (h' : Good Z m Q) : Good Z m (P+Q) := by
  intro k _ _ hf
  rw [map_add]
  exact (h k hf).add (h' k hf)

lemma Good.neg (h : Good Z m P) : Good Z m (-P) := by
  intro k _ _ hf
  rw [map_neg]
  exact (h k hf).neg

lemma Good.sub (h : Good Z m P) (h' : Good Z m Q) : Good Z m (P-Q) :=
  sub_eq_add_neg P Q ▸ h.add h'.neg

lemma Good.smul (h : Good Z m P) (c : ℝ) : Good Z m (c • P) := by
  intro k _ _ hf
  rw [map_smul]
  exact (h k hf).smul _

lemma Good.mono (h : Good Z n P) (hle : m ≤ n) : Good Z m P :=
  fun k _ _ hf ↦ (h k hf).mono (by omega)

lemma Good.sum {ι : Type*} {u : Finset ι} {b : ι → Op E F}
    (h : ∀ i ∈ u, Good Z m (b i)) : Good Z m (∑ i ∈ u, b i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Good.add) Good.zero h

lemma Good.comp {R : Op F G} (h : Good Z m R) (h' : Good Z n P) :
    Good Z (m+n) (R.comp P) := by
  intro k a f hf
  induction k generalizing R P with
  | zero => exact (h.map (h'.map hf)).mono (by omega)
  | succ k ih =>
    rw [pow_succ]
    change BlZ Z _ ((ad ^ k) (ad (R.comp P)) f)
    rw [ad_comp, map_add]
    exact (ih h.comm h').add (ih h h'.comm)

lemma good_push (A : E →L[ℝ] F) : Good Z 0 (push A) := by
  have e : ad (push A) = 0 := LinearMap.ext fun _ ↦ Fn.ext fun _ _ ↦ by
    simp [ad_apply, L_apply]
  exact good (fun _ _ hf ↦ (hf.push A).mono (by omega)) (by rw [e]; exact .zero)

lemma good_bilin (B : E →L[ℝ] F →L[ℝ] G) (hf : Bl n f) :
    Good Z n (bilin B f) := by
  have e : ad (bilin B f) = 0 := LinearMap.ext fun _ ↦ Fn.ext fun _ _ ↦ by
    simp [ad_apply, L_apply]
  exact good (fun _ _ hg ↦ (hg.bilin hf B).mono (by omega)) (by rw [e]; exact .zero)

lemma good_times {a : Fn ℝ} (ha : Bl n a) : Good Z n (times (E := E) a) :=
  good_bilin _ ha

lemma good_der {v : X} (hv : Dir m v) (ht : Tangent Z v) :
    Good Z (-m) (D (E := E) v) := by
  have e : ad (D (E := E) v) = times (D v logR) := LinearMap.ext fun f ↦ by
    rw [ad_apply]
    unfold L
    rw [D_times, add_sub_cancel_left]
  exact good (fun _ _ hf ↦ hf.der hv ht)
    (by rw [e]; exact good_times (hom_der_logR hv).bl)

lemma good_lap (ht : ∀ v, Tangent Z (0,v)) : Good Z (-2) (lap (E := E)) :=
  .sum fun i _ ↦
    have hd : Good Z (-1) (D (E := E) (ei i)) := good_der (.spatial _) (ht _)
    hd.comp hd

/-! ## Log polynomials -/

def lp (d : ℕ) : Op E E := L ^ d

lemma lp_zero (f : Fn E) : lp 0 f = f := rfl

lemma lp_succ (d : ℕ) (f : Fn E) : lp (d+1) f = L (lp d f) := by
  rw [lp, pow_succ']
  rfl

lemma lp_apply (d : ℕ) (f : Fn E) (x : X) : lp d f x = logR x ^ d • f x := by
  induction d with
  | zero => rw [lp_zero, pow_zero, one_smul]
  | succ d ih => rw [lp_succ, L_apply, ih, smul_smul, pow_succ']

lemma Rapid.lp [CompleteSpace E] (hf : Rapid f) (d : ℕ) : Rapid (lp d f) := by
  induction d with
  | zero => exact hf
  | succ d ih => rw [lp_succ]; exact ih.log

/-- Sum of log monomials of degree strictly less than the natural index. -/
def Series (Z : Set X) (n : ℤ) : ℕ → Fn E → Prop
  | 0 => fun f ↦ f = 0
  | d+1 => fun f ↦ ∃ a, BlZ Z n a ∧ Series Z n d (f - lp d a)

variable {d e : ℕ}

lemma series_zero : Series Z n 0 f ↔ f = 0 := by rw [Series]

lemma series_succ :
    Series Z n (d+1) f ↔ ∃ a, BlZ Z n a ∧ Series Z n d (f - lp d a) := by rw [Series]

namespace Series

lemma step (hf : Series Z n d f) : Series Z n (d+1) f :=
  series_succ.mpr ⟨0,.zero, by rw [map_zero, sub_zero]; exact hf⟩

lemma longer (hf : Series Z n d f) (h : d ≤ e) : Series Z n e f := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih => exact ih.step

lemma zero : Series Z n d (0 : Fn E) :=
  (series_zero.mpr rfl).longer d.zero_le

lemma monomial (hf : BlZ Z n f) (d : ℕ) : Series Z n (d+1) (lp d f) :=
  series_succ.mpr ⟨f,hf, by rw [sub_self]; exact .zero⟩

lemma add (hf : Series Z n d f) (hg : Series Z n d g) :
    Series Z n d (f+g) := by
  induction d generalizing f g with
  | zero => rw [series_zero.mp hf, zero_add]; exact hg
  | succ d ih =>
    obtain ⟨a,ha,h⟩ := series_succ.mp hf
    obtain ⟨b,hb,k⟩ := series_succ.mp hg
    exact series_succ.mpr ⟨_, ha.add hb, by rw [map_add, add_sub_add_comm]; exact ih h k⟩

lemma smul (hf : Series Z n d f) (c : ℝ) : Series Z n d (c • f) := by
  induction d generalizing f with
  | zero => rw [series_zero.mp hf, smul_zero]; exact .zero
  | succ d ih =>
    obtain ⟨a,ha,h⟩ := series_succ.mp hf
    exact series_succ.mpr ⟨_, ha.smul c, by rw [map_smul, ← smul_sub]; exact ih h⟩

lemma neg (hf : Series Z n d f) : Series Z n d (-f) := by simpa using hf.smul (-1)

lemma sub (hf : Series Z n d f) (hg : Series Z n d g) : Series Z n d (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma log (hf : Series Z n d f) : Series Z n (d+1) (L f) := by
  induction d generalizing f with
  | zero => rw [series_zero.mp hf, map_zero]; exact .zero
  | succ d ih =>
    obtain ⟨a,ha,h⟩ := series_succ.mp hf
    exact series_succ.mpr ⟨a,ha, by rw [lp_succ, ← map_sub]; exact ih h⟩

lemma zeroOn (hf : Series Z n d f) : Vanish Z f := by
  induction d generalizing f with
  | zero => rw [series_zero.mp hf]; exact .zero
  | succ d ih =>
    obtain ⟨a,ha,h⟩ := series_succ.mp hf
    rw [← sub_add_cancel f (lp d a)]
    exact (ih h).add fun x hx ↦ by rw [lp_apply, ha.zeroOn x hx, smul_zero]

end Series

lemma commute_one (P : Op E F) (f : Fn E) : P (L f) = ad P f + L (P f) := by
  rw [ad_apply, sub_add_cancel]

lemma Good.tri (h : Good Z m P) (hf : BlZ Z n f) (d : ℕ) :
    Series Z (n+m) d (P (lp d f) - lp d (P f)) := by
  induction d generalizing P with
  | zero => rw [lp_zero, lp_zero, sub_self]; exact .zero
  | succ d ih =>
    rw [lp_succ, lp_succ, commute_one, add_sub_assoc, ← map_sub]
    exact (series_succ.mpr ⟨_, h.comm.map hf, ih h.comm⟩).add (ih h).log

lemma Good.series (h : Good Z m P) (hf : Series Z n d f) :
    Series Z (n+m) d (P f) := by
  induction d generalizing f with
  | zero => rw [series_zero.mp hf, map_zero]; exact .zero
  | succ d ih =>
    obtain ⟨a,ha,k⟩ := series_succ.mp hf
    rw [← sub_add_cancel f (lp d a), map_add]
    exact (ih k).step.add (series_succ.mpr ⟨_, h.map ha, h.tri ha d⟩)

lemma Good.two (h : Good Z m P) (hf : BlZ Z n f) (d : ℕ) :
    Series Z (n+m) d
      (P (lp (d+1) f) - lp (d+1) (P f) - (d+1 : ℝ) • lp d (ad P f)) := by
  induction d with
  | zero =>
    simp only [lp_succ, lp_zero, Nat.cast_zero, zero_add, one_smul]
    rw [ad_apply, sub_self]
    exact .zero
  | succ d ih =>
    rw [lp_succ (d+1) f, lp_succ (d+1) (P f), commute_one, Nat.cast_succ,
      add_smul (_+1 : ℝ), one_smul]
    have ha := ih.log.add (h.comm.tri hf (d+1))
    rw [map_sub, map_sub, map_smul, ← lp_succ d] at ha
    convert ha using 1
    abel

/-!
## Two-by-two solver

The unknowns are a log-free field and the coefficient of a logarithm.
The operator is
```
   P   ad P
   0   P
```
We invert modulo infinitely high order, assuming an improvement step:
an approximate inversion of this matrix gaining a single order.
Admissible loads for the second row can be restricted by an invariant `C`.
-/

def Step (Z : Set X) (n m : ℤ) (C : Fn F → Prop) (P : Op E F) : Prop :=
  ∀ ⦃a b⦄, BlZ Z (n+m) a → BlZ Z (n+m) b → C b →
    ∃ u v, BlZ Z n u ∧ BlZ Z n v ∧
      BlZ Z (n+m+1) (a - P u - ad P v) ∧
      BlZ Z (n+m+1) (b - P v) ∧ C (b - P v)

/-- Can solve log-free loads, allowing log corrections in the output. -/
def Invert (Z : Set X) (n m : ℤ) (P : Op E F) : Prop :=
  ∀ ⦃a⦄, BlZ Z (n+m) a →
    ∃ u v, BlZ Z n u ∧ BlZ Z n v ∧ Rapid (a - P u - ad P v) ∧ Rapid (P v)

private theorem follow {A : Type} {R : ℕ → A → Prop} {S : ℕ → A → A → Prop}
    (hz : ∃ x, R 0 x)
    (hs : ∀ k x, R k x → ∃ y, R (k+1) y ∧ S k x y) :
    ∃ u : ℕ → A, (∀ k, R k (u k)) ∧ ∀ k, S k (u k) (u (k+1)) := by
  obtain ⟨x,hx⟩ := hz
  choose y hy hxy using hs
  let v : (k : ℕ) → {z // R k z} := Nat.rec ⟨x,hx⟩
    (fun k t ↦ ⟨y k t.1 t.2, hy k t.1 t.2⟩)
  exact ⟨fun k ↦ (v k).1, fun k ↦ (v k).2, fun k ↦ hxy k _ (v k).2⟩

theorem Good.invert [CompleteSpace E] (hp : Good Z m P)
    (hc : Cone Z) {C : Fn F → Prop} (hz : C 0)
    (hs : ∀ j, n ≤ j → Step Z j m C P) :
    Invert Z n m P := by
  intro a ha
  let R := fun (k : ℕ) (w : Fn E × Fn E) ↦
    BlZ Z n w.1 ∧ BlZ Z n w.2 ∧
    BlZ Z (n+k+m) (a - P w.1 - ad P w.2) ∧ BlZ Z (n+k+m) (-P w.2) ∧ C (-P w.2)
  let S := fun (k : ℕ) (w w' : Fn E × Fn E) ↦
    Bl (n+k) (w'.1 - w.1) ∧ Bl (n+k) (w'.2 - w.2)
  have rz : R 0 (0,0) := by simp [R, BlZ.zero, ha, hz]
  have rs : ∀ k w, R k w → ∃ y, R (k+1) y ∧ S k w y := by
    rintro k ⟨u,v⟩ ⟨hu,hv,h,h',hC⟩
    obtain ⟨x,y,hx,hy,h₁,h₂,h₃⟩ := hs (n+k) (by omega) h h' hC
    refine ⟨(u+x,v+y), ?_, by simpa [S] using And.intro hx.bl hy.bl⟩
    dsimp only [R]
    rw [show n + ((k+1 : ℕ) : ℤ) + m = n+k+m+1 by omega,
      show a - P (u+x) - ad P (v+y) = a - P u - ad P v - P x - ad P y by
        rw [map_add, map_add]; abel,
      show -P (v+y) = -P v - P y by rw [map_add]; abel]
    exact ⟨hu.add (hx.mono (by omega)), hv.add (hy.mono (by omega)), h₁,h₂,h₃⟩
  obtain ⟨w,rw,sw⟩ := follow ⟨_,rz⟩ rs
  obtain ⟨u,hu,eu⟩ := BlZ.complete hc (fun k ↦ (rw k).1) (fun k ↦ (sw k).1)
  obtain ⟨v,hv,ev⟩ := BlZ.complete hc (fun k ↦ (rw k).2.1) (fun k ↦ (sw k).2)
  have e (k : ℕ) : BlZ Z (n+k+m) (a - P u - ad P v) ∧ BlZ Z (n+k+m) (P v) := by
    have h := (((rw k).2.2.1).sub (hp.map (eu k))).sub (hp.comm.map (ev k))
    have h' := (hp.map (ev k)).sub (rw k).2.2.2.1
    rw [map_sub, map_sub] at h
    rw [map_sub, sub_neg_eq_add, sub_add_cancel] at h'
    refine ⟨?_,h'⟩
    convert h using 1
    abel
  exact ⟨u,v,hu,hv,fun j ↦ (e (j-n-m).toNat).1.bl.mono (by omega),
    fun j ↦ (e (j-n-m).toNat).2.bl.mono (by omega)⟩

private lemma Invert.monomial [CompleteSpace F] (hi : Invert Z n m P)
    (hp : Good Z m P) {a} (ha : BlZ Z (n+m) a) (d : ℕ) :
    ∃ u b, Series Z n (d+2) u ∧ Series Z (n+m) d b ∧ Rapid (lp d a - P u + b) := by
  obtain ⟨x,y,hx,hy,h₁,h₂⟩ := hi ha
  let z := (d+1 : ℝ)⁻¹ • y
  have hz : BlZ Z n z := hy.smul _
  have hpz : Rapid (P z) := by unfold z; rw [map_smul]; exact h₂.smul _
  have e : (d+1 : ℝ) • lp d (ad P z) = lp d (ad P y) := by
    rw [← map_smul, ← map_smul]
    unfold z
    rw [smul_inv_smul₀ (by positivity : (d+1 : ℝ) ≠ 0)]
  refine ⟨_, _, ((Series.monomial hx d).step.add (Series.monomial hz _)),
    (hp.tri hx d).add (hp.two hz d), ?_⟩
  rw [map_add, e]
  have h := (h₁.lp d).sub (hpz.lp (d+1))
  rw [map_sub, map_sub] at h
  convert h using 1
  abel

/-- Inverse on log-polynomials of degree less than `d`. The key to the
one-degree loss (instead of uncontrolled log growth) is that at top
degree we are allowed to add *one higher* degree correction whose
contribution comes via a commutator. The resulting triangular system
is precisely the one in `Invert`. -/
theorem Invert.solve [CompleteSpace F] (hi : Invert Z n m P)
    (hp : Good Z m P) {a} (ha : Series Z (n+m) d a) :
    ∃ u, Series Z n (d+1) u ∧ Rapid (a - P u) := by
  induction d generalizing a with
  | zero =>
    exact ⟨0,.zero, by rw [map_zero, sub_zero, series_zero.mp ha]; exact .zero⟩
  | succ d ih =>
    obtain ⟨c,hc,h⟩ := series_succ.mp ha
    obtain ⟨x,b,hx,hb,h₁⟩ := hi.monomial hp hc d
    obtain ⟨y,hy,h₂⟩ := ih (h.sub hb)
    refine ⟨x+y,hx.add hy.step,?_⟩
    rw [map_add]
    convert h₁.add h₂ using 1
    abel

/-! ## Laplacian plus lower order -/

structure Regular (Z : Set X) (m : ℤ) (P : Op E F) : Prop where
  good : Good Z m P
  cart : ∀ ⦃f⦄, Cart f → Cart (P f)

namespace Regular

lemma zero : Regular Z m (0 : Op E F) := ⟨.zero, fun _ _ ↦ .zero⟩

lemma add (h : Regular Z m P) (h' : Regular Z m Q) : Regular Z m (P+Q) :=
  ⟨h.good.add h'.good, fun _ hf ↦ (h.cart hf).add (h'.cart hf)⟩

lemma neg (h : Regular Z m P) : Regular Z m (-P) :=
  ⟨h.good.neg, fun _ hf ↦ (h.cart hf).neg⟩

lemma sub (h : Regular Z m P) (h' : Regular Z m Q) : Regular Z m (P-Q) :=
  sub_eq_add_neg P Q ▸ h.add h'.neg

lemma mono (h : Regular Z n P) (hle : m ≤ n) : Regular Z m P :=
  ⟨h.good.mono hle, h.cart⟩

lemma sum {ι : Type*} {u : Finset ι} {b : ι → Op E F}
    (h : ∀ i ∈ u, Regular Z m (b i)) : Regular Z m (∑ i ∈ u, b i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) zero h

lemma comp {R : Op F G} (h : Regular Z m R) (h' : Regular Z n P) :
    Regular Z (m+n) (R.comp P) :=
  ⟨h.good.comp h'.good, fun _ hf ↦ h.cart (h'.cart hf)⟩

lemma push (A : E →L[ℝ] F) : Regular Z 0 (push A) :=
  ⟨good_push A, fun _ hf ↦ hf.push _⟩

lemma bilin (B : E →L[ℝ] F →L[ℝ] G) (cf : Cart f) (hf : Bl n f) :
    Regular Z n (bilin B f) :=
  ⟨good_bilin B hf, fun _ hg ↦ cf.bilin hg _⟩

lemma times {a : Fn ℝ} (ca : Cart a) (ha : Bl n a) :
    Regular Z n (times (E := E) a) :=
  bilin _ ca ha

lemma der {v : X} (hv : Dir m v) (ht : Tangent Z v) :
    Regular Z (-m) (D (E := E) v) :=
  ⟨good_der hv ht, fun _ hf ↦ hf.der _⟩

lemma lap (hz : Tube Z) : Regular Z (-2) (lap (E := E)) :=
  ⟨good_lap hz.spatial, fun _ hf ↦ hf.lap⟩

end Regular

variable {A : Op E E}

lemma regular_poisson (hz : Tube Z) (h : Regular Z (-1) (A - lap)) :
    Regular Z (-2) A := by
  rw [← sub_add_cancel A lap]
  exact (h.mono (by decide)).add (.lap hz)

private theorem step_poisson [FiniteDimensional ℝ E] [HelmKernel]
    (hz : Tube Z) (hn : 0 ≤ n) (h : Regular Z (-1) (A - lap)) :
    Step Z n (-2) Cart A := by
  intro a b ha hb cb
  have hA := regular_poisson hz h
  -- First solve away the second-row load by a Cartesian term y.
  obtain ⟨y,hy,cy,ry⟩ := cart_inverse hz hn cb hb
  -- Now solve the adjusted first-row load by u plus a log
  -- times a Cartesian harmonic z (thus preserving the gain
  -- in the second row).
  obtain ⟨u,z,hu,hz,cz,lz,ru⟩ :=
    polar_inverse hz hn (ha.sub (hA.good.comm.map hy))
  rw [map_add, commute_one, lz, map_zero, add_zero] at ru
  have hv := hy.add hz
  refine ⟨u,y+z, hu,hv,
    ⟨?_, ((ha.sub (hA.good.map hu)).sub (hA.good.comm.map hv)).zeroOn⟩,
    ⟨?_, (hb.sub (hA.good.map hv)).zeroOn⟩,
    cb.sub (hA.cart (cy.add cz))⟩
  · have H := (ru.neg.sub (h.good.map hu).bl).sub (h.good.comm.map hz).bl
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply] at H
    rw [map_add, show n+ -2+1=n-1 by omega]
    convert H using 1
    abel
  · have H := (ry (n + -1)).neg.sub (h.good.map hv).bl
    rw [LinearMap.sub_apply, map_add lap, lz, add_zero] at H
    rw [show n+ -2+1=n+ -1 by omega]
    convert H using 1
    abel

theorem invert_poisson [FiniteDimensional ℝ E] [HelmKernel]
    (hz : Tube Z) (hn : 0 ≤ n) (h : Regular Z (-1) (A - lap)) :
    Invert Z n (-2) A :=
  (regular_poisson hz h).good.invert hz.cone Cart.zero fun _ hj ↦
    step_poisson hz (hn.trans hj) h

/-! ## Euler-leading operator -/

def coord (i : Fin 3) : Fn ℝ :=
  field (fun x ↦ x.2 i) fun _ _ ↦ contDiffAt_pi.mp contDiffAt_snd i

lemma coord_apply (i : Fin 3) (hx : Off x) : coord i x = x.2 i := field_apply hx

lemma hom_coord (i : Fin 3) : Hom 1 (coord i) :=
  fun _ hs _ hx ↦ by rw [coord_apply _ (hx.sc hs), coord_apply _ hx, zpow_one]; rfl

def eu : Op E E :=
  ∑ i, (times (coord i)).comp (D (ei i))

lemma eu_eq (f : Fn E) :
    eu f = ∑ i, times (coord i) (D (ei i) f) := by simp [eu, LinearMap.sum_apply]

lemma ei_sum (y : V 3) : ∑ i, y i • ei i = (0,y) := by
  apply Prod.ext
  · simp [ei, Prod.fst_sum]
  · ext j
    simp [ei, Prod.snd_sum, Pi.single_apply]

lemma eu_apply (f : Fn E) (hx : Off x) :
    eu f x = fderiv ℝ f x (0,x.2) := by
  rw [eu_eq, Fn.sum_apply, ← ei_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [times_apply, coord_apply _ hx, D_apply _ _ hx, map_smul]

lemma Hom.eu (hf : Hom n f) : eu f = (n : ℝ) • f := by
  refine Fn.ext fun x hx ↦ ?_
  have d : HasDerivAt (fun s ↦ sc s x) (0,x.2) 1 := by
    rw [show (fun s ↦ sc s x) = (fun s : ℝ ↦ (x.1,0) + s • (0,x.2)) by
      funext s; simp [sc]]
    simpa using ((hasDerivAt_id' (1 : ℝ)).smul_const ((0,x.2) : X)).const_add (x.1,0)
  rw [eu_apply _ hx, Fn.smul_apply]
  apply (HasFDerivAt.comp_hasDerivAt_of_eq _ (f.diff hx).hasFDerivAt d
    (sc_one _).symm).unique
  have h := (hasDerivAt_zpow n (1 : ℝ) (.inl one_ne_zero)).smul_const (f x)
  rw [one_zpow, mul_one] at h
  exact h.congr_of_eventuallyEq (mem_of_superset (lt_mem_nhds zero_lt_one)
    fun _ hs ↦ hf _ hs x hx)

lemma good_eu (ht : ∀ v, Tangent Z (0,v)) : Good Z 0 (eu (E := E)) :=
  .sum fun i _ ↦
    have hd : Good Z (-1) (D (E := E) (ei i)) := good_der (.spatial _) (ht _)
    (good_times (hom_coord i).bl).comp hd

def cmul (z : ℂ) : Op ℂ ℂ := push (ContinuousLinearMap.mul ℝ ℂ z)

@[simp] lemma cmul_apply (z : ℂ) (f : Fn ℂ) (x : X) : cmul z f x = z * f x := rfl

def lower : Op ℂ ℂ := (times (rp 3)).comp lap

def drift (z : ℂ) : Op ℂ ℂ := lower + (cmul z).comp eu

lemma good_lower (ht : ∀ v, Tangent Z (0,v)) : Good Z 1 lower :=
  (good_times (hom_rp (n := 3)).bl).comp (good_lap ht)

lemma good_cmul (z : ℂ) : Good Z 0 (cmul z) := good_push _

lemma good_drift (ht : ∀ v, Tangent Z (0,v)) (z : ℂ) : Good Z 0 (drift z) :=
  ((good_lower ht).mono (by decide)).add ((good_cmul z).comp (good_eu ht))

lemma Hom.push (hf : Hom n f) (B : E →L[ℝ] F) : Hom n (push B f) :=
  fun s hs x hx ↦ by rw [push_apply, hf s hs x hx, map_smul, push_apply]

variable {z : ℂ}

private lemma drift_correction (hc : Cone Z) (ht : ∀ v, Tangent Z (0,v))
    (hn : 0 < n) (hz : z ≠ 0) {f : Fn ℂ} (hf : BlZ Z n f) :
    ∃ u, BlZ Z n u ∧ BlZ Z (n+1) (f - drift z u) := by
  obtain ⟨Y,hy,ry⟩ := hf.bl.peel
  let u := cmul (z * n)⁻¹ Y
  have zy := hf.zeroOn.peel hc hy ry
  have hu : BlZ Z n u := BlZ.push ⟨hy.bl,zy⟩ _
  have hh : Hom n u := hy.push _
  have e : cmul z (eu u) = Y := by
    rw [hh.eu]
    refine Fn.ext fun x _ ↦ ?_
    rw [cmul_apply, Fn.smul_apply, Complex.real_smul, Complex.ofReal_intCast]
    unfold u
    rw [cmul_apply, ← mul_assoc, mul_inv_cancel_left₀ (mul_ne_zero hz
      (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0))]
  refine ⟨u,hu,?_⟩
  change BlZ Z _ (f - (lower u + cmul z (eu u)))
  rw [e, add_comm (lower u), ← sub_sub]
  exact BlZ.sub ⟨ry,hf.zeroOn.sub zy⟩ ((good_lower ht).map hu)

theorem invert_drift (hc : Cone Z) (ht : ∀ v, Tangent Z (0,v))
    (hn : 0 < n) (hz : z ≠ 0) :
    Invert Z n 0 (drift z) := by
  refine (good_drift ht z).invert hc (C := fun b ↦ b = 0) rfl fun j hj ↦ ?_
  intro a b ha _ hb
  subst b
  rw [add_zero] at ha
  obtain ⟨u,hu,ru⟩ := drift_correction hc ht (hn.trans_le hj) hz ha
  exact ⟨u,0,hu,.zero, by simp [ru], by simp [BlZ.zero], by simp⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve
