module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion.Adapter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.HamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.EscapeAPI
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hamilton motion and damping

For `HamAPI` (Zb2.1). We also supply future covector coordinates and
flow identification for use with escape functions.

* `inject` takes the spatial momentum phase state to the future wave cone;
  `boost` converts from the paced velocity there to the quadratic
  Hamilton field. Following the degree-one Hamiltonian (`pcar`) just
  introduces another factor on shell.
* Thus to read the endpoint of a Hamilton arc with parameter duration
  T starting on the wave cone, we use the paced flow for a duration
  of magnitude at least a uniform constant times |T|. The radial
  expansion under the outgoing condition and the frequency power
  growth are measured against that **same** duration, so we have a
  strict net decay.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion

set_option autoImplicit false

section
open scoped VacuumCollapse.Extensions.Matrix
open Driver Cyl Ultra Bichar Real Set Filter Function
open scoped Matrix.Norms.Elementwise Topology ContDiff Matrix
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {g : Fabric} {z : Pt}

@[expose] public section

/-! ## Coordinates on the future cone -/

abbrev Full := V 4 × V 4

def inject (g : Fabric) (z : Pt) : Full := (z.1, -wav (met g z.1) z.2)
def drop (y : Full) : Pt := (y.1, sp (-y.2))
def quadratic (g : Fabric) (y : Full) := bil (met g y.1)⁻¹ y.2 y.2
def raising (g : Fabric) (y : Full) := ((met g y.1)⁻¹ *ᵥ y.2) 0

theorem drop_inject (g : Fabric) (z : Pt) : drop (inject g z) = z := by
  simp [drop, inject, wav]

structure Future (g : Fabric) (y : Full) : Prop where
  x : y.1 ≠ 0
  null : quadratic g y = 0
  pos : 0 < raising g y

variable {y : Full}

theorem Future.wave (h : Future g y) : Wav (met g y.1) (-y.2) :=
  ⟨by rw [bil_neg_left, bil_neg_right, neg_neg]; exact h.null,
   by rw [Matrix.mulVec_neg, Pi.neg_apply]; exact neg_lt_zero.mpr h.pos⟩

theorem Future.mem (h : Future g y) : y ∈ X ×ˢ X :=
  ⟨h.x, neg_ne_zero.mp h.wave.ne⟩

theorem raising_inject (g : Fabric) (z : Pt) :
    raising g (inject g z) = -aff (met g z.1) z.2 := by
  rw [raising, inject, Matrix.mulVec_neg]; rfl

def boost (g : Fabric) (z : Pt) := (2 * raising g (inject g z)) / jump g z

namespace Basic
open SmoothBranching.Extensions Micro.Extensions

variable (h : Basic g)
include h

theorem dom_drop (hy : Future g y) : Dom (drop y) :=
  ⟨hy.x, hy.wave.sp_ne (h.base.good _ hy.x)⟩

theorem inject_drop (hy : Future g y) : inject g (drop y) = y :=
  Prod.ext rfl (neg_eq_iff_eq_neg.mpr (hy.wave.eq (h.base.good _ hy.x)).symm)

theorem future (hz : Dom z) : Future g (inject g z) :=
  ⟨hz.x, by
    rw [quadratic, inject, bil_neg_left, bil_neg_right, neg_neg]
    exact (wav_spec (h.sliced hz) hz.p).null,
   by rw [raising_inject]; exact neg_pos.mpr (aff_neg (h.sliced hz) hz.p)⟩

theorem boost_pos (hz : Dom z) : 0 < boost g z :=
  div_pos (mul_pos (by norm_num) (h.future hz).pos) (h.jump_pos hz)

theorem cd_inject {n} (hz : Dom z) (hc : ContDiffAt ℝ n g z.1) :
    ContDiffAt ℝ n (inject g) z :=
  contDiffAt_fst.prodMk ((cd_wav (h.sliced hz) hz.p).comp z
    (f := fun z : Pt => (met g z.1, z.2))
    (((contDiffAt_met hc).comp z contDiffAt_fst).prodMk contDiffAt_snd)).neg

theorem cd1_inject (hz : Dom z) : ContDiffAt ℝ 1 (inject g) z :=
  h.cd_inject hz ((h.cd _ hz.x).of_le (by decide))

theorem d_inject (hz : Dom z) :
    fderiv ℝ (inject g) z (vf g z) =
      jump g z • (tang (met g z.1) z.2, -pushCov (met g) z.1 z.2) := by
  let s := z.1 0
  let e := phase z
  let w (r : ℝ) := ray (met g) s e r
  let f (r : ℝ) : Pt := (tx r (w r).1, (w r).2)
  have ex : tx s e.1 = z.1 := tx_sp _
  have ef : f s = z := by simp [f, w, ex, show e.2 = z.2 from rfl]
  have l : Lives (met g) s e s := lives_refl
    ⟨by change Regular _ (tx s e.1); rw [ex]; exact h.regular hz.x, hz.p⟩
  have df := l.base_deriv.prodMk (deriv_snd l.deriv)
  have df' := l.base_deriv.prodMk l.deriv_cov.neg
  have di : DifferentiableAt ℝ (inject g) (f s) :=
    ef ▸ (h.cd1_inject hz).differentiableAt one_ne_zero
  have eq := (di.hasFDerivAt.comp_hasDerivAt s (f := f) df).unique df'
  rw [vf, map_smul]
  congr 1
  simpa [ef, ex, Bichar.field, show e.2 = z.2 from rfl] using eq

theorem H_inject (hz : Dom z) :
    H g (inject g z) = boost g z • (fderiv ℝ (inject g) z (vf g z)) := by
  rw [boost, raising_inject, h.d_inject hz, smul_smul, div_mul_cancel₀ _ (h.jump_pos hz).ne']
  simp only [H, inject, Matrix.mulVec_neg, raise_wav (h.sliced hz) hz.p,
    bil_neg_left, bil_neg_right, neg_neg, ← pushCov_grad (h.regular hz.x) hz.p]
  exact Prod.ext (by simp [smul_smul]) (by simp)

theorem fst_d_inject (hz : Dom z) :
    (fderiv ℝ (inject g) z (vf g z)).1 = (vf g z).1 := by rw [h.d_inject hz]; rfl

variable {n : ℕ∞ω}

theorem cd_inv (hx : y.1 ≠ 0) (hc : ContDiffAt ℝ n g y.1) :
    ContDiffAt ℝ n (fun y : Full => (met g y.1)⁻¹) y :=
  ((contDiffAt_met hc).matrix_inv (h.base.good _ hx).det_ne).comp _ contDiffAt_fst

theorem cd_quadratic (hx : y.1 ≠ 0) (hc : ContDiffAt ℝ n g y.1) :
    ContDiffAt ℝ n (quadratic g) y :=
  (h.cd_inv hx hc).bil contDiffAt_snd contDiffAt_snd

theorem cd_raising (hx : y.1 ≠ 0) (hc : ContDiffAt ℝ n g y.1) :
    ContDiffAt ℝ n (raising g) y :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.comp _ ((h.cd_inv hx hc).cmat_vec contDiffAt_snd)

theorem raising_ne (hy : y ∈ X ×ˢ X) (hq : quadratic g y = 0) : raising g y ≠ 0 := by
  intro e
  have m := h.base.good _ hy.1
  have hn : (met g y.1)⁻¹ *ᵥ y.2 ≠ 0 := by
    intro e
    exact hy.2 (by rw [← mulVec_inv_mulVec₀ m.det_ne y.2, e, Matrix.mulVec_zero]; rfl)
  have p := m.bil_pos e hn
  rw [bil_raise m.isSymm m.det_ne] at p
  exact p.ne' hq

end Basic

end

/-! ## The auxiliary symbol -/

variable {y : Full}

theorem skew (p : Full → ℝ) (y : Full) : fderiv ℝ p y (Micro.hamVF p y) = 0 := by
  have e (z : Full) : z = ∑ i : Fin 4, (z.1 i • ((Pi.single i 1, 0) : Full)
      + z.2 i • ((0, Pi.single i 1) : Full)) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, ← Pi.single_smul, Finset.univ_sum_single]
  rw [e (Micro.hamVF p y), map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_add, map_smul, map_smul]
  simp [Micro.hamVF, mul_comm]

def weight (y : Full) := rad y.1 / rad y.2

theorem diff_weight (hy : y ∈ X ×ˢ X) : DifferentiableAt ℝ weight y :=
  (((contDiffAt_rad (k := 1) hy.1).comp y contDiffAt_fst).div
    ((contDiffAt_rad hy.2).comp y contDiffAt_snd)
    (rad_pos_iff.mpr hy.2).ne').differentiableAt one_ne_zero

theorem symbol (g : Fabric) : pcar g = weight * quadratic g :=
  funext fun _ => mul_div_right_comm ..

namespace Basic

variable (h : Basic g)
include h

theorem diff_quad (hx : y.1 ≠ 0) : DifferentiableAt ℝ (quadratic g) y :=
  (h.cd_quadratic hx (h.cd _ hx)).differentiableAt (by decide)

theorem diff_pcar (hy : y ∈ X ×ˢ X) : DifferentiableAt ℝ (pcar g) y := by
  rw [symbol]; exact (diff_weight hy).mul (h.diff_quad hy.1)

theorem ham_quad (hx : y.1 ≠ 0) : Micro.hamVF (quadratic g) y = H g y := by
  have d := (h.diff_quad hx).hasFDerivAt
  apply Prod.ext <;> ext i
  · have a := d.comp y.2 (f := fun k => (y.1, k))
       ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id _))
    have e := fderiv_bil (x := y.2) (differentiableAt_const ((met g y.1)⁻¹))
      differentiableAt_id differentiableAt_id (Pi.single i 1)
    rw [(hasFDerivAt_const _ _).fderiv, fderiv_id] at e
    refine (DFunLike.congr_fun a.fderiv.symm (Pi.single i 1)).trans (e.trans ?_)
    simp only [id_eq, zero_apply, ContinuousLinearMap.id_apply]
    rw [zero_bil, zero_add, bil_comm (h.base.good _ hx).isSymm.inv y.2, bil_single_left]
    simp [H, two_mul]
  · have a := d.comp y.1 (f := fun x => (x, y.2))
       ((hasFDerivAt_id _).prodMk (hasFDerivAt_const y.2 y.1))
    exact congrArg Neg.neg (DFunLike.congr_fun a.fderiv.symm (Pi.single i 1))

theorem ham_symbol (hy : y ∈ X ×ˢ X) (e : quadratic g y = 0) :
    Micro.hamVF (pcar g) y = weight y • H g y := by
  have d : fderiv ℝ (pcar g) y = weight y • fderiv ℝ (quadratic g) y := by
    rw [symbol, fderiv_mul (diff_weight hy) (h.diff_quad hy.1), e]
    simp
  rw [← h.ham_quad hy.1]
  ext <;> simp [Micro.hamVF, d]

end Basic

/-! ## Hamilton paths stay on the cone -/

abbrev I := Icc (0 : ℝ) 1

theorem start : 0 ∈ I := left_mem_Icc.mpr zero_le_one
theorem finish : 1 ∈ I := right_mem_Icc.mpr zero_le_one

theorem constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (h : ∀ t ∈ I, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ I) : f t = f 0 :=
  sub_eq_zero.mp <| by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t' ht' => h t' (uIcc_subset_Icc start ht ht')) intervalIntegrable_const]
    simp

def Margin (c T : ℝ) (g : Fabric) (y : Full) :=
  -c * rad y.1 * rad y.2 ≤ sign T * y.1 0 * raising g y

structure Track (c T : ℝ) (g : Fabric) (f : ℝ → Full) : Prop where
  mem : ∀ t ∈ I, f t ∈ X ×ˢ X
  cone : ∀ t ∈ I, quadratic g (f t) = 0
  deriv : ∀ t ∈ I, HasDerivAt f (T • weight (f t) • H g (f t)) t
  margin : Margin c T g (f 0)

variable {f : ℝ → Full} {c C T : ℝ}

theorem Basic.track (h : Basic g) (hm : ∀ t ∈ I, f t ∈ X ×ˢ X)
    (hd : ∀ t ∈ I, HasDerivAt f (T • Micro.hamVF (pcar g) (f t)) t)
    (he : pcar g (f 0) = 0) (ha : Margin c T g (f 0)) : Track c T g f := by
  have d (t) (ht : t ∈ I) : HasDerivAt (pcar g ∘ f) 0 t := by
    simpa [skew] using (h.diff_pcar (hm t ht)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have q (t) (ht : t ∈ I) : quadratic g (f t) = 0 := by
    have e : pcar g (f t) = 0 := (constant d ht).trans he
    rw [symbol, Pi.mul_apply] at e
    exact (mul_eq_zero.mp e).resolve_left (div_pos
      (rad_pos_iff.mpr (hm t ht).1) (rad_pos_iff.mpr (hm t ht).2)).ne'
  exact ⟨hm, q, fun t ht => by rw [← h.ham_symbol (hm t ht) (q t ht)]; exact hd t ht, ha⟩

def swap (y : Full) : Full := (y.1, -y.2)

theorem raising_swap (g : Fabric) (y : Full) :
    raising g (swap y) = -raising g y := by rw [raising, swap, Matrix.mulVec_neg]; rfl

theorem Track.swap_track (a : Track c T g f) : Track c (-T) g (swap ∘ f) := by
  refine ⟨fun t ht => ⟨(a.mem t ht).1, neg_ne_zero.mpr (a.mem t ht).2⟩,
    fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [quadratic, comp_apply, swap, bil_neg_left, bil_neg_right, neg_neg]; exact a.cone t ht
  · convert! (deriv_fst (a.deriv t ht)).prodMk (deriv_snd (a.deriv t ht)).neg using 1
    ext <;> simp [swap, H, weight, Matrix.mulVec_neg, bil_neg_left, bil_neg_right]
  · rw [Margin, comp_apply, raising_swap]
    simpa [Margin, swap, Real.sign_neg] using a.margin

theorem Track.future (a : Track c T g f) (h : Basic g) (hp : 0 < raising g (f 0)) (t) (ht : t ∈ I) :
    Future g (f t) := by
  have d : ContinuousOn (raising g ∘ f) I := fun t ht =>
    let hx := (a.mem t ht).1
    ((h.cd_raising hx (h.cd _ hx)).continuousAt.comp (a.deriv t ht).continuousAt).continuousWithinAt
  refine ⟨(a.mem t ht).1, a.cone t ht, ?_⟩
  by_contra! hn
  obtain ⟨u, hu, e⟩ := isPreconnected_Icc.intermediate_value ht start d ⟨hn, hp.le⟩
  exact h.raising_ne (a.mem u hu) (a.cone u hu) e

/-! ## Time comparison -/

def ratio (g : Fabric) (y : Full) := rad y.2 / raising g y

def slope (g : Fabric) (y : Full) := 2 / (ratio g y * pace g (drop y))

def prune : Full →L[ℝ] Pt :=
  (ContinuousLinearMap.fst ..).prod
    ((spCLM 3).comp (-ContinuousLinearMap.snd ℝ _ _))

theorem prune_drop : ⇑prune = drop := rfl

theorem Future.ratio_pos (h : Future g y) : 0 < ratio g y :=
  div_pos (rad_pos_iff.mpr h.mem.2) h.pos

namespace Basic

variable (h : Basic g)
include h

theorem ratio_len (l : Limit g C) (hy : Future g y) :
    ratio g y ≤ C ∧ |ell y.2 - ell (drop y).2| ≤ C := by
  rw [← h.inject_drop hy, drop_inject, ratio, raising_inject, inject, rad_neg, ell, rad_neg]
  exact (l.bounds (h.dom_drop hy)).2.2

theorem slope_lb (l : Limit g C) (hy : Future g y) :
    2 / (C * C) ≤ slope g y :=
  have d := h.dom_drop hy
  div_le_div_of_nonneg_left (by norm_num) (mul_pos hy.ratio_pos (h.pace_pos d))
    (mul_le_mul (h.ratio_len l hy).1 (l.bounds d).1.1 (h.pace_pos d).le l.pos.le)

theorem slope_cont (hy : Future g y) : ContinuousAt (slope g) y :=
  have d := h.dom_drop hy
  continuousAt_const.div
    (((continuous_rad.comp continuous_snd).continuousAt.div
      (h.cd_raising hy.x (h.cd _ hy.x)).continuousAt hy.pos.ne').mul
        ((h.cd_pace d (by decide) (h.cd _ d.x)).continuousAt.comp (f := drop)
          prune.continuous.continuousAt))
    (mul_pos hy.ratio_pos (h.pace_pos d)).ne'

theorem prune_H (hy : Future g y) :
    weight y • prune (H g y) = slope g y • vf g (drop y) := by
  let z := drop y
  have d := h.dom_drop hy
  have b : weight y * boost g z = slope g y := by
    rw [weight, boost, h.inject_drop hy, jump, slope, ratio]
    have hx := (rad_pos_iff.mpr hy.x).ne'
    change _ * (_ / (_ * rad y.1)) = _
    rw [div_mul_eq_mul_div _ (raising g y)]
    field_simp
    rfl
  have e := h.H_inject d
  rw [h.inject_drop hy] at e
  rw [e, map_smul, smul_smul, b, h.d_inject d, map_smul, prune_drop, drop, drop,
    neg_neg, sp_pushCov]; rfl

end Basic

theorem Strong.cancel (h : Strong g) (hz : Dom z) (u v : ℝ) :
    fderiv ℝ (uncurry (ψ g)) (u, z) (-v, v • vf g z) = 0 := by
  have d := (((hasDerivAt_id' (0 : ℝ)).neg).const_add u).prodMk (h.ψ_deriv hz 0)
  have e : (u + -0, ψ g 0 z) = (u, z) := by simp [ψ_zero]
  have a := ((h.cd1_ψ hz u).differentiableAt one_ne_zero).hasFDerivAt
  rw [← e] at a
  have b := a.comp_hasDerivAt 0 (f := fun t => (u + -t, ψ g t z)) d
  simp only [Function.comp_def, uncurry_apply_pair, ← h.ψ_add hz,
    neg_add_cancel_right, neg_zero, add_zero, ψ_zero] at b
  rw [show (-v, v • vf g z) = v • (-1, vf g z) by exact Prod.ext (by simp) rfl,
      map_smul, b.unique (hasDerivAt_const _ _), smul_zero]

theorem Track.duration (a : Track c T g f) (h : Strong g) (l : Limit g C)
    (hp : 0 < raising g (f 0)) :
    ∃ w ≥ 2 / (C * C), drop (f 1) = ψ g (T * w) (drop (f 0)) := by
  have m := a.future h.toBasic hp
  let clamp (t : ℝ) := max 0 (min 1 t)
  have mem (t : ℝ) : clamp t ∈ I :=
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  let d (t : ℝ) := slope g (f (clamp t))
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun _ =>
    ((h.slope_cont (m _ (mem _))).comp (a.deriv _ (mem _)).continuousAt).comp (f := clamp)
      (continuousAt_const.max (continuousAt_const.min continuousAt_id))
  let w (t : ℝ) := ∫ u in (0 : ℝ)..t, d u
  refine ⟨w 1, ?_, ?_⟩
  · simpa using intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (cd.intervalIntegrable 0 1) (fun t _ => h.slope_lb l (m _ (mem t)))
      (μ := MeasureTheory.volume)
  have d0 (t) (ht : t ∈ I) :
      HasDerivAt (fun u => ψ g (-(T * w u)) (drop (f u))) 0 t := by
    have dw : HasDerivAt w (d t) t := intervalIntegral.integral_hasDerivAt_right
      (cd.intervalIntegrable _ _) (cd.stronglyMeasurable.stronglyMeasurableAtFilter) cd.continuousAt
    have em : d t = slope g (f t) := by simp [d, clamp, ht.1, ht.2]
    have hz := h.dom_drop (m t ht)
    have de := prune.hasFDerivAt.comp_hasDerivAt t (a.deriv t ht)
    rw [map_smul, map_smul, h.prune_H (m t ht), ← em, smul_smul] at de
    rw [← h.cancel hz (-(T * w t)) (T * d t)]
    exact ((h.cd1_ψ hz _).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (f := fun u => (-(T * w u), drop (f u))) ((dw.const_mul T).neg.prodMk de)
  have e := constant d0 finish
  rw [show w 0 = 0 by simp [w], mul_zero, neg_zero, ψ_zero] at e
  rw [← e, ← h.ψ_add (h.dom_drop (m 1 finish)), add_neg_cancel, ψ_zero]

/-! ## Decay -/

variable {δ w : ℝ}

theorem outgoing (hy : Future g y) (hw : 0 < w)
    (hm : Margin c T g y) (hc : c * ratio g y ≤ δ) :
    -(δ * |T * w|) ≤ T * w * lat y.1 := by
  have hr := rad_pos_iff.mpr hy.x
  have he : -δ ≤ sign T * lat y.1 := by
    refine (neg_le_neg hc).trans ?_
    unfold ratio lat
    rw [← mul_div_assoc, ← mul_div_assoc, ← neg_div,
        div_le_div_iff₀ hy.pos hr]
    exact le_trans (by ring_nf; exact le_rfl) hm
  have h := mul_le_mul_of_nonneg_right he (abs_nonneg (T * w))
  have e : sign T * |T * w| = T * w := by
    rw [abs_mul, abs_of_pos hw]
    rcases lt_trichotomy T 0 with ht|rfl|ht
    · rw [abs_of_neg ht, sign_of_neg ht]; ring
    · simp
    · rw [abs_of_pos ht, sign_of_pos ht, one_mul]
  rwa [neg_mul, mul_right_comm _ (lat _), e] at h

def gain (x y : Full) := ell y.1 + ell y.2 - (ell x.1 + ell x.2)

theorem gain_exp {x y : Full} (hx : x ∈ X ×ˢ X) (hy : y ∈ X ×ˢ X) :
    exp (gain x y) = (rad y.1 * rad y.2) / (rad x.1 * rad x.2) := by
  rw [gain, exp_sub, exp_add, exp_add, exp_ell hx.1, exp_ell hx.2, exp_ell hy.1, exp_ell hy.2]

variable {k : ℕ} {b L : ℝ}

theorem constants (hC : 0 < C) (hb : b ∈ Ioo 0 (1 / (k + 0.5 : ℝ))) (hL : 0 < L) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ g, Strong g → Limit g C →
      Long false b L g → HamiltonBound c B k g := by
  obtain ⟨δ, hδ, A, out⟩ := Timer.outward
  let K : ℝ := k + 0.5
  let gap := 1 - b * K
  let d := 2 / (C * C)
  let c := min (δ / C) (gap * d)
  have gp : 0 < gap := sub_pos.mpr ((lt_div_iff₀ (by unfold K; positivity)).mp hb.2)
  have dp : 0 < d := by unfold d; positivity
  have cp : 0 < c := lt_min (div_pos hδ hC) (mul_pos gp dp)
  have cd : c * C ≤ δ := (le_div_iff₀ hC).mp (min_le_left ..)
  refine ⟨c, exp (A + (L + 2 * C) * K), cp, exp_pos _, ?_⟩
  intro g h l ll U curve hm deriv he ha s hs
  have bound {T f} (a : Track c T g f) (hp : 0 < raising g (f 0)) :
      ell (f 0).1 - ell (f 1).1 + gain (f 0) (f 1) * (s + 1 / 2) ≤
        A + (L + 2 * C) * K + -c * |T| := by
    obtain ⟨w, hw, e⟩ := a.duration h l hp
    have wp := dp.trans_le hw
    have h0 := a.future h.toBasic hp 0 start
    have hz := h.dom_drop h0
    obtain ⟨ratio, len⟩ := h.ratio_len l h0
    have hT := out g _ (h.paced hz) (T * w)
    rw [ψ_zero, ← e] at hT
    have o : ell (f 0).1 - ell (f 1).1 ≤ A - |T * w| := by
      have ht : -A ≤ ell (f 1).1 - ell (f 0).1 - _ :=
        (abs_le.mp (hT (outgoing h0 wp a.margin
          ((mul_le_mul_of_nonneg_left ratio cp.le).trans cd)))).1
      linarith only [ht]
    have g1 : gain (f 0) (f 1) ≤ L + 2 * C + b * |T * w| := by
      have len' := (h.ratio_len l (a.future h.toBasic hp 1 finish)).2
      have fr := (abs_le.mp (ll.freq h hz (T * w))).2
      rw [Δ, ← e, q, q] at fr
      dsimp only [drop] at len len' fr
      unfold gain
      linarith only [abs_le.mp len, abs_le.mp len', fr]
    have hs₀ := hs.1
    have hb₀ := hb.1
    have sk : s + 1 / 2 ≤ K := by unfold K; linarith only [hs.2]
    refine (add_le_add o (mul_le_mul g1 sk (by positivity) (by positivity))).trans ?_
    rw [abs_mul, abs_of_pos wp]
    have c1 : c ≤ gap * w := (min_le_right ..).trans (mul_le_mul_of_nonneg_left hw gp.le)
    unfold gap at c1
    linarith only [mul_le_mul_of_nonneg_right c1 (abs_nonneg T)]
  have a : Track c U g curve := h.track hm deriv he ha
  rw [← gain_exp (hm _ start) (hm _ finish), ← exp_mul,
      ← exp_ell (hm _ start).1, ← exp_ell (hm _ finish).1, ← exp_sub,
      ← exp_add, ← exp_add, exp_le_exp]
  rcases (h.raising_ne (hm _ start) (a.cone _ start)).lt_or_gt with hp | hp
  · have q := bound a.swap_track (by rw [comp_apply, raising_swap]; exact neg_pos.mpr hp)
    simpa [swap, gain, ell] using q
  · exact bound a hp

theorem ev_ham [ChangeAPI] [TransferAPI] {gi : Hy Fabric} (m : Modeled (Damped k) gi) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Ev (∀ j : ℤ, HamiltonBound c C k (recenter j gi)) := by
  obtain ⟨C, cp, h⟩ := ev_limit (m.mono (fun _ d => d.ma.base))
  obtain ⟨b, hb, L, hL, l⟩ := long_of_ma (by positivity) m
  obtain ⟨c, B, hp, bp, hB⟩ := constants cp hb hL
  refine ⟨c, B, hp, bp, ?_⟩
  filter_upwards [h, l] with i hi li j
  refine hB _ (hi.1.shift j) (hi.2.shift j) (fun z hz t => ?_)
  rw [← hi.1.cost_scale (shell_dom hz)]
  exact li _ ⟨((shell_dom hz).scale (dpos j)).x, hz.2⟩ t

theorem monotone {c' C'} (h : HamiltonBound c C k g) (hc : c' ≤ c) (hp : 0 < C)
    (hC : C ≤ C') : HamiltonBound c' C' k g := by
  intro T z m d e a s hs
  have hx := rad_pos_iff.mpr (m 0 start).1
  have hy := rad_pos_iff.mpr (m 0 start).2
  refine (h T z m d e (le_trans ?_ a) s hs).trans ?_
  · gcongr
  · exact mul_le_mul_of_nonneg_left (show exp (-c * |T|) ≤ exp (-c' * |T|) by gcongr) hp.le
      |>.trans (mul_le_mul_of_nonneg_right hC (exp_pos _).le)

public theorem makeHamAPI [ChangeAPI] [TransferAPI] : HamAPI where
  hamilton := ev_ham
  hamilton_compact := by
    intro K k compact good
    suffices ∃ n : ℕ, Ev (∀ g ∈ K, ∀ j : ℤ,
        HamiltonBound (n + 1 : ℝ)⁻¹ (n + 1 : ℝ) k (recenter j g)) by
      obtain ⟨n, h⟩ := this
      exact ⟨_, _, inv_pos.mpr (by positivity), by positivity, ev_const.mp h⟩
    apply uniformize
    · exact Ev.of_forall fun _ _ _ hm a hg j =>
        monotone (a hg j) (by gcongr) (by positivity) (by gcongr)
    intro gi
    by_cases hi : Ev (gi ∈ K)
    swap; · exact ⟨0, ev_imp.mpr fun h => (hi h).elim⟩
    obtain ⟨g, hg, ht⟩ := compact.lim (u := ultra) hi
    obtain ⟨r, hr⟩ := compact.mem hg
    obtain ⟨d, _, p, e⟩ := good _ hg
    obtain ⟨c, C, cp, Cp, hl⟩ :=
      ev_ham (Modeled.of_cdGauge stableMa d.ma p e hr.1 ht)
    obtain ⟨n, hn⟩ := exists_nat_gt (max c⁻¹ C)
    have n1 : (n + 1 : ℝ)⁻¹ ≤ c :=
      (inv_le_comm₀ (by positivity) cp).mpr (by linarith only [(max_lt_iff.mp hn).1])
    exact ⟨n, hl.mono fun h _ j => monotone (h j) n1 Cp (by linarith only [(max_lt_iff.mp hn).2])⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Damping.Motion.makeHamAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion
