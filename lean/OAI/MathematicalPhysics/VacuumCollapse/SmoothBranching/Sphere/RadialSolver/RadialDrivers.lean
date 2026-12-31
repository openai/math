module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialPicard
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutoffs, ordinary transport, solver with turns, and normalization

Continuation of the Picard solver. Applies it to the turning
geometry (one radial block and one transported along parabolas) for
the `Theory.turn` result. Also reduces the singular radial problem to a
normalized form and one outstanding obligation (the local step at
the crossing).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Picard MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-! ## Cutoffs

Transition obtained by moving-average smoothing the standard smooth
transition. This gives us an easy explicit derivative bound.
-/

private def trans (t : ℝ) := ∫ u in (2*t-1)..(2*t), Real.smoothTransition u

section Transition

open Real.smoothTransition
open Real (smoothTransition)

private lemma trans_der (t : ℝ) :
    HasDerivAt trans (2*smoothTransition (2*t)-2*smoothTransition (2*t-1)) t := by
  have hc : Continuous smoothTransition := (Real.smoothTransition.contDiff (n := ⊤)).continuous
  have h := intervalIntegral.integral_hasFDerivAt
    (hc.intervalIntegrable (2*t-1) (2*t)) (hc.stronglyMeasurableAtFilter _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt hc.continuousAt
  have hd : HasDerivAt (fun x => 2*x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  exact h.comp_hasDerivAt t ((hd.sub_const 1).prodMk hd)

private lemma trans_smooth : ContDiff ℝ ∞ trans := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (trans_der t).differentiableAt, ?_⟩
  rw [show deriv trans = _ from funext fun t => (trans_der t).deriv]
  have h : ContDiff ℝ ∞ (fun t : ℝ => 2*t) := contDiff_const.mul contDiff_id
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp h)).sub
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (h.sub contDiff_const)))

private lemma trans_der_le (t : ℝ) : |deriv trans t| ≤ 2 := by
  rw [(trans_der t).deriv, abs_le]
  constructor <;> linarith [nonneg (2*t), nonneg (2*t-1), le_one (2*t), le_one (2*t-1)]

private lemma trans_bound (t : ℝ) : trans t ∈ Icc (0:ℝ) 1 := by
  have h : 2*t-1 ≤ 2*t := sub_le_self _ zero_le_one
  have hc : Continuous smoothTransition := (Real.smoothTransition.contDiff (n := ⊤)).continuous
  refine ⟨intervalIntegral.integral_nonneg h (fun _ _ => nonneg _),
    (intervalIntegral.integral_mono_on h (hc.intervalIntegrable ..)
      intervalIntegrable_const (fun _ _ => le_one _)).trans ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_sub_cancel]

private lemma trans_eq {t r : ℝ} (h : ∀ u ∈ Icc (2*t-1) (2*t), smoothTransition u = r) :
    trans t = r := by
  unfold trans
  rw [intervalIntegral.integral_congr (g := fun _ => r),
    intervalIntegral.integral_const, sub_sub_cancel, one_smul]
  rwa [uIcc_of_le (sub_le_self _ zero_le_one)]

private lemma trans_zero {t : ℝ} (ht : t ≤ 0) : trans t = 0 :=
  trans_eq fun _ hu => zero_of_nonpos (by linarith only [hu.2, ht])

private lemma trans_one {t : ℝ} (ht : 1 ≤ t) : trans t = 1 :=
  trans_eq fun _ hu => one_of_one_le (by linarith only [hu.1, ht])

end Transition

@[no_expose] def cut (y δ x : ℝ) :=
  trans ((x-y)*(2/δ)+2) - trans ((x-y)*(2/δ)+(-1))

variable {y δ : ℝ} {n : ℕ}

section Cut

lemma nat_smooth (n : ℕ) : (n:ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top)

lemma necast (hn : 1 ≤ n) : (n:ℕ∞ω) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt hn)

lemma cut_smooth : ContDiff ℝ n (cut y δ) := by
  have h : ContDiff ℝ ∞ (fun x => (x-y)*(2/δ)) :=
    (contDiff_id.sub contDiff_const).mul contDiff_const
  exact ((trans_smooth.comp (h.add contDiff_const)).sub
    (trans_smooth.comp (h.add contDiff_const))).of_le (nat_smooth n)

lemma cut_der_le (x : ℝ) (hδ : 0 < δ) : |deriv (cut y δ) x| ≤ 8/δ := by
  let g k x := (x-y)*(2/δ)+k
  have h k : HasDerivAt (fun x => trans (g k x)) (deriv trans (g k x) * (2/δ)) x := by
    refine (trans_der _).differentiableAt.hasDerivAt.comp x ?_
    simpa only [one_mul] using! (((hasDerivAt_id x).sub_const y).mul_const (2/δ)).add_const k
  have e := ((h 2).sub (h (-1))).deriv
  change deriv (cut y δ) x = _ at e
  rw [e, ← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 2/δ)]
  exact (mul_le_mul_of_nonneg_right
    ((abs_sub ..).trans (add_le_add (trans_der_le _) (trans_der_le _)))
    (by positivity)).trans_eq (by ring)

lemma cut_bound (y δ x : ℝ) : ‖cut y δ x‖ ≤ 1 := by
  have h (t s : ℝ) : ‖trans t - trans s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [(trans_bound t).1, (trans_bound s).2],
      by linarith only [(trans_bound s).1, (trans_bound t).2]⟩
  exact h ..

lemma cut_zero {x} (hδ : 0 < δ) (hx : δ ≤ |x-y|) : cut y δ x = 0 := by
  rcases le_abs.mp hx with h|h
  · have h' : 2 ≤ (x-y)*(2/δ) := by rw [← mul_div_assoc, le_div_iff₀ hδ]; linarith only [h]
    rw [cut, trans_one, trans_one, sub_self] <;> linarith only [h']
  · have h' : (x-y)*(2/δ) ≤ -2 := by rw [← mul_div_assoc, div_le_iff₀ hδ]; linarith only [h]
    rw [cut, trans_zero, trans_zero, sub_self] <;> linarith only [h']

lemma cut_one {x} (hδ : 0 < δ) (hx : |x-y| ≤ δ/2) : cut y δ x = 1 := by
  have h : |(x-y)*(2/δ)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2/δ), ← mul_div_assoc, div_le_iff₀ hδ]
    linarith only [hx]
  rw [cut, trans_one, trans_zero, sub_zero] <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

end Cut

/-! ## The two blocks -/

open ContinuousLinearMap

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Slab} {G : Guard} {d : ℝ} {x : Dom}

def pu : U × V →L[ℝ] U × V := inl ℝ U V ∘L fst ℝ U V
def pv : U × V →L[ℝ] U × V := inr ℝ U V ∘L snd ℝ U V

lemma pu_bound : ‖pu (U := U) (V := V)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, show pu x = (x.1, 0) from rfl, Prod.norm_def]
  exact max_le (le_max_left ..) ((norm_zero (E := V)).le.trans (norm_nonneg _))

lemma pv_bound : ‖pv (U := U) (V := V)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, show pv x = (0, x.2) from rfl, Prod.norm_def]
  exact max_le ((norm_zero (E := U)).le.trans (norm_nonneg _)) (le_max_right ..)

/-- Principal radial/transport pair. -/
def pair (v : Dom → Dom) : Principal (U × V) :=
  fun x => pu ∘L apply ℝ _ dr + pv ∘L apply ℝ _ (v x)

lemma pair_apply (v : Dom → Dom) (x : Dom) (D : Dom →L[ℝ] U × V) :
    pair v x D = ((D dr).1, (D (v x)).2) := by
  change ((D dr).1, 0) + (0, (D (v x)).2) = _
  exact Prod.ext (add_zero _) (zero_add _)

lemma pair_smooth {v} (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (pair (U := U) (V := V) v) x :=
  contDiffAt_const.add (contDiffAt_const.clm_comp ((apply (E := Dom) ℝ (U × V)).contDiff.contDiffAt.comp x hv))

section Integral
variable [CompleteSpace U] [CompleteSpace V] {a b : ℝ} {w : ℝ → U × V}

lemma integral_u {g : ℝ → U} (h : ∀ t, w t = (g t, 0)) :
    (∫ t in a..b, w t) = ((∫ t in a..b, g t), 0) := by
  rw [funext h]
  exact (LinearIsometry.inl ℝ U V).intervalIntegral_comp_comm g

lemma integral_v {g : ℝ → V} (h : ∀ t, w t = (0, g t)) :
    (∫ t in a..b, w t) = (0, ∫ t in a..b, g t) := by
  rw [funext h]
  exact (LinearIsometry.inr ℝ U V).intervalIntegral_comp_comm g

end Integral

/-! ### First component driver -/

def regular (S : Slab) (y δ : ℝ) : Op Dom (U × V) :=
  radial S (fun x => cut y δ x.2.1 • pu)

private lemma regular_reg :
    Reg (S.box G d) n (fun x => cut y δ x.2.1 • pu (U := U) (V := V)) :=
  fun x _ => (cut_smooth.contDiffAt.comp x contDiffAt_snd.fst).smul contDiffAt_const

lemma cost_regular (hab : S.a < S.b) (hδ : 0 < δ) :
    Cost (S.box G d) n (4*δ) (regular (U := U) (V := V) S y δ) := by
  refine (cost_radial (y := y) hab hδ.le zero_le_one regular_reg ?_ ?_).mono
    (mul_one _).le
  · intro x _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_bound ..)).trans pu_bound
  · intro x _ h
    contrapose! h
    rw [cut_zero hδ h.le, zero_smul]

variable {f z : Dom → U × V}

section Verify

lemma fst_der {r : ℝ → U × V} {t w} (h : HasDerivAt r w t) :
    HasDerivAt (fun s => (r s).1) w.1 t :=
  (fst ℝ U V).hasFDerivAt.comp_hasDerivAt _ h

lemma snd_der {r : ℝ → U × V} {t w} (h : HasDerivAt r w t) :
    HasDerivAt (fun s => (r s).2) w.2 t :=
  (snd ℝ U V).hasFDerivAt.comp_hasDerivAt _ h

variable [CompleteSpace U] [CompleteSpace V]

lemma regular_snd : (regular S y δ f x).2 = 0 := by
  rw [regular, radial, integral_u (g := fun t => cut y δ t • (f (setPos x t)).1)]
  exact fun _ => Prod.ext rfl (smul_zero _)

lemma regular_verify (hab : S.a < S.b) (hd : 0 < d)
    (hf : Reg (S.box G d) n f)
    (hx : x ∈ S.win d) (hc : cut y δ x.2.1 = 1)
    (hz : DifferentiableAt ℝ z x)
    (he : ∀ w ∈ S.win d, (z w).1 = (regular S y δ f w).1) :
    (fderiv ℝ z x dr).1 = (f x).1 := by
  have h := radial_der hab hd (regular_reg (y := y) (δ := δ)) hf hx
  rw [hc, one_smul] at h
  refine (fst_der (pos_der hz)).unique ((fst_der h).congr_of_eventuallyEq ?_)
  filter_upwards [(setPos_der x).continuousAt (Slab.win_nhds hx)] with _ ht using he _ ht

end Verify

/-! ## Local step endpoints -/

lemma ends (hab : S.a < S.b) (hy : y ∈ Icc S.a S.b) (hδ : 0 < δ) :
    ∃ lo hi, lo ∈ Ico S.a S.b ∧ (lo = S.a ∨ lo ∈ Ico S.a y) ∧ y < hi ∧
      ∀ t ∈ Ico lo hi, |t-y| ≤ δ/2 := by
  have hl : y-δ/2 < y := sub_lt_self _ (half_pos hδ)
  refine ⟨max S.a (y-δ/2), y+δ/2,
    ⟨le_max_left .., max_lt hab (hl.trans_le hy.2)⟩, ?_,
    lt_add_of_pos_right _ (half_pos hδ), fun t ht =>
      abs_le.mpr ⟨by linarith only [(le_max_right ..).trans ht.1], by linarith only [ht.2]⟩⟩
  rcases max_choice S.a (y-δ/2) with h|h
  · left; exact h
  · right; exact ⟨le_max_left .., h.trans_lt hl⟩

def always : Guard := fun _ _ => True

/-- To get a local step, it suffices to invert the principal part
near `y` at arbitrarily small cost, through a small neighborhood
which may depend on that cost. -/
lemma local_of_light {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {M : Moment F} {P : Principal F}
    (hab : S.a < S.b) (hy : y ∈ Icc S.a S.b)
    (hM : ∀ x ∈ S.core, M.Smooth S n x)
    (h : ∀ c > 0, ∃ δ > 0, ∀ᶠ d in 𝓝[>] 0,
      ∃ T : Op Dom F, Cost (S.box always d) n c T ∧
        ∀ f z, Reg (S.box always d) n f → Reg (S.box always d) n z →
          (∀ x ∈ S.win d, z x = T f x) →
          ∀ x ∈ S.win d, |x.2.1-y| ≤ δ/2 → S.a+d ≤ x.2.1 →
            P x (fderiv ℝ z x) = f x) :
    LocalStep n S M P G y := by
  obtain ⟨l, hl, hL⟩ := M.eventual_cost hab hM
  let c := (1/2)/l
  have hc : 0 < c := by unfold c; positivity
  have hcl : 0+c*l < 1 := by rw [zero_add, div_mul_cancel₀ _ hl.ne']; norm_num
  obtain ⟨δ, hδ, ht⟩ := h c hc
  obtain ⟨lo, hi, hlo, hl, hr, he⟩ := ends hab hy hδ
  refine ⟨lo, hi, hl, hr, Step.weaken (build_step (G := always)
    hlo (.of_forall fun _ _ _ => trivial) hcl hc.le ?_)⟩
  filter_upwards [ht, hL, self_mem_nhdsWithin] with d ht hL (hd : 0 < d)
  obtain ⟨T, hT, hv⟩ := ht
  exact ⟨_, T, _, cost_zero, hT, hL always, fun _ _ hf hz heq x hx hu =>
    hv _ _ (((hL always).tame.reg hz).add hf) hz
      (fun w hw => (heq w hw).trans (zero_add _)) x hx
      (he _ ⟨(le_add_of_nonneg_right hd.le).trans hu.1, hu.2⟩)
      ((add_le_add_left hlo.1 _).trans hu.1)⟩

/-! ## Turning geometry -/

namespace Turn

/- The second integral runs back along a parabola to its vertex.
On this path we never have to read the input at a *later*
position; we may have to follow the path before the starting
position. Smoothly clamp the reading there; this costs a bounded
factor in the pull derivative. The equation by FTC applies once
we're past the clamp layer, and the early vanishing covers that
layer. -/

private def clip (a d t : ℝ) := a+(t-a)*trans ((t-a)/d)
private def clamp (S : Slab) (d : ℝ) (x : Dom) : Dom := (x.1, clip S.a d x.2.1, x.2.2)

section Clip

variable {a t : ℝ}

private lemma clip_low (hd : 0 < d) (ht : t ≤ a) : clip a d t = a := by
  rw [clip, trans_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le), mul_zero, add_zero]

private lemma clip_high (hd : 0 < d) (ht : a+d ≤ t) : clip a d t = t := by
  rw [clip, trans_one ((le_div_iff₀ hd).mpr (by linarith)), mul_one, add_sub_cancel]

private lemma clip_mem {b} (hd : 0 < d) (ha : a ≤ b) (ht : t ≤ b) :
    clip a d t ∈ Icc a b := by
  rcases le_total t a with h|h
  · rw [clip_low hd h]; exact left_mem_Icc.mpr ha
  · have h' := sub_nonneg.mpr h
    exact ⟨le_add_of_nonneg_right (mul_nonneg h' (trans_bound _).1),
      (add_le_add_right (mul_le_of_le_one_right h' (trans_bound _).2) _).trans
        ((add_sub_cancel ..).le.trans ht)⟩

private lemma clip_smooth : ContDiff ℝ ∞ (clip a d) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (trans_smooth.comp ((contDiff_id.sub contDiff_const).div_const d)))

private lemma clip_der (hd : 0 < d) : |deriv (clip a d) t| ≤ 3 := by
  rcases lt_or_ge t a with ht|ht
  · have h : clip a d =ᶠ[𝓝 t] fun _ => a :=
      eventually_of_mem (ge_mem_nhds ht) fun _ => clip_low hd
    rw [h.deriv_eq, deriv_const', abs_zero]
    norm_num
  rcases lt_or_ge (a+d) t with ht'|ht'
  · have h : clip a d =ᶠ[𝓝 t] id :=
      eventually_of_mem (le_mem_nhds ht') fun _ => clip_high hd
    rw [h.deriv_eq, deriv_id, abs_one]
    norm_num
  have hs := (hasDerivAt_id' t).sub_const a
  have h := (hs.mul (((trans_der _).differentiableAt.hasDerivAt).comp t
    (hs.div_const d))).const_add a
  let r := (t-a)/d
  have hr : r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
  have he : deriv (clip a d) t = trans r + r * deriv trans r := h.deriv.trans (by dsimp [r]; ring)
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (trans_bound _).1, abs_mul, abs_of_nonneg hr.1]
  exact (add_le_add (trans_bound _).2
    ((mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (trans_der_le _))).trans (by norm_num)

private lemma clamp_smooth : ContDiff ℝ ∞ (clamp S d) :=
  contDiff_fst.prodMk ((clip_smooth.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd))

private lemma clamp_der (hd : 0 < d) : ‖fderiv ℝ (clamp S d) x‖ ≤ 3 := by
  have hc : LipschitzWith 3 (clip S.a d) := by
    refine lipschitzWith_of_nnnorm_deriv_le (clip_smooth.differentiable (by simp)) fun t => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_ofNat]
    exact clip_der hd
  have h : LipschitzWith 3 (clamp S d) := by
    refine .of_dist_le_mul fun p q => ?_
    have h0 : dist p q ≤ ↑(3 : NNReal) * dist p q :=
      le_mul_of_one_le_left dist_nonneg (by norm_num)
    have hs : dist p.2 q.2 ≤ dist p q := le_max_right ..
    exact max_le ((le_max_left ..).trans h0)
      (max_le ((hc.dist_le_mul ..).trans
        (mul_le_mul_of_nonneg_left ((le_max_left ..).trans hs) (NNReal.coe_nonneg _)))
        ((le_max_right ..).trans (hs.trans h0)))
  exact (norm_fderiv_le_of_lipschitz _ h).trans (by norm_num)

end Clip

/-- The characteristic velocity. -/
def velocity (x : Dom) : Dom := (0, x.2.2, 1)

private def path (x : Dom) (s : ℝ) : Dom :=
  (x.1, x.2.1-x.2.2^2/2+s^2/2, s)

private def arc (p : Dom × ℝ) : Dom := path p.1 (p.1.2.2 * p.2)

private def read (S : Slab) (d : ℝ) := clamp S d ∘ arc

private lemma path_smooth : ContDiff ℝ ∞ (Function.uncurry path) := by
  have hx : ContDiff ℝ ∞ (fun p : Dom × ℝ => p.1.2) := contDiff_snd.comp contDiff_fst
  exact (contDiff_fst.comp contDiff_fst).prodMk
    ((((contDiff_fst.comp hx).sub (((contDiff_snd.comp hx).pow 2).div_const _)).add
      ((contDiff_snd.pow 2).div_const _)).prodMk contDiff_snd)

private lemma arc_smooth : ContDiff ℝ ∞ arc :=
  path_smooth.comp (contDiff_fst.prodMk
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).mul contDiff_snd))

private lemma path_end : path x x.2.2 = x := by rw [path, sub_add_cancel]

private lemma path_path (t s : ℝ) : path (path x t) s = path x s := by
  simp only [path, add_sub_cancel_right]

private lemma path_der : HasDerivAt (path x) (velocity x) x.2.2 := by
  refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_id' _))
  refine HasDerivAt.const_add _ ?_
  have h := (hasDerivAt_pow 2 x.2.2).div_const 2
  norm_num at h
  exact h

private lemma arc_label {s t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    s*t ∈ uIcc 0 s := by
  simpa only [smul_eq_mul, mul_zero, zero_add, mul_comm t s] using
    (convex_uIcc (0:ℝ) s left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel _ _))

private lemma path_maps (hab : S.a < S.b) (h0 : 0 ∈ S.band) (hd : 0 < d)
    {K} (hK : S.Zone always d K) (hx : x ∈ K)
    {t} (ht : t ∈ uIcc 0 x.2.2) : clamp S d (path x t) ∈ K := by
  obtain ⟨A, e, he, u, -, rfl, -, hg⟩ := hK
  have hu : S.a ≤ u := hg.elim (hab.le.trans ·) And.left
  have ht0 : 0 ∈ Icc (S.l-e) (S.r+e) :=
    ⟨(sub_le_self _ he.1).trans h0.1, h0.2.trans (le_add_of_nonneg_right he.1)⟩
  have hs : |t| ≤ |x.2.2| := by simpa using abs_sub_left_of_mem_uIcc ht
  have hc := clip_mem hd hu (show x.2.1-x.2.2^2/2+t^2/2 ≤ u by
    linarith only [hx.2.1.2, sq_le_sq.mpr hs])
  exact ⟨hx.1, ⟨(sub_le_self _ he.1).trans hc.1, hc.2⟩,
    ordConnected_Icc.uIcc_subset ht0 hx.2.2 ht⟩

private lemma pull (n : ℕ) (hab : S.a < S.b) (h0 : 0 ∈ S.band) :
    ∃ P ≥ 1, ∀ᶠ d in 𝓝[>] 0, Pull (S.box always d) n 0 1 P (read S d) := by
  let D (p : Dom × ℝ) := fderiv ℝ (fun x => arc (x, p.2)) p.1
  have hD : ContDiff ℝ ∞ D := ContDiff.fderiv
    (f := fun p x => arc (x, p.2))
    (arc_smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
    contDiff_fst (by simp)
  obtain ⟨B, hB, hb⟩ := uniform_margin
    (K := S.core ×ˢ Icc (0:ℝ) 1) (S.compact_core.prod isCompact_Icc)
    (fun _ _ => hD.continuous.continuousAt)
  have hb' x (hx : x ∈ S.core) : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0:ℝ) 1, ‖D (y, t)‖ ≤ B :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun _ ht => hb _ ⟨hx, ht⟩
  refine ⟨3*B+1, by linarith only [hB], ?_⟩
  filter_upwards [Slab.around_core hab hb', self_mem_nhdsWithin] with d hb (hd : 0 < d)
  refine ⟨fun _ _ _ _ => ((clamp_smooth.comp arc_smooth).of_le (nat_smooth n)).contDiffAt,
    fun _ hK _ hx _ ht => path_maps hab h0 hd hK hx (arc_label ht), ?_⟩
  intro x hx t ht
  change ‖fderiv ℝ (clamp S d ∘ (fun y => arc (y, t))) x‖ ≤ _
  rw [fderiv_comp (f := fun y => arc (y, t)) x (clamp_smooth.differentiable (by simp) _)
    ((arc_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _)]
  exact ((opNorm_comp_le ..).trans (mul_le_mul (clamp_der hd) (hb x hx t ht)
    (norm_nonneg _) (by norm_num))).trans (le_add_of_nonneg_right zero_le_one)

/-! ### The parabola integral -/

private def bend (S : Slab) (d y δ : ℝ) : Op Dom (U × V) :=
  fun f x => ∫ t in (0:ℝ)..x.2.2,
    cut y δ (path x t).2.1 • pv (f (clamp S d (path x t)))

private def weight (y δ : ℝ) (p : Dom × ℝ) : U × V →L[ℝ] U × V :=
  p.1.2.2 • cut y δ (arc p).2.1 • pv

private lemma spread {L a s t : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : |a+(L*s)^2/2-y| ≤ δ) (ht' : |a+(L*t)^2/2-y| ≤ δ) :
    |L| * |t-s| ≤ 2*√δ := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm]; exact this ht hs ht' hs' (le_of_not_ge h)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← abs_mul, sq_abs, mul_pow 2, Real.sq_sqrt hδ.le]
  have h' := mul_nonneg (mul_nonneg (sq_nonneg L) hs) (sub_nonneg.mpr h)
  linarith only [(abs_le.mp hs').1, (abs_le.mp ht').2, h']

private lemma bend_cost {P : ℝ} (hP : 1 ≤ P) (hp : Pull (S.box always d) n 0 1 P (read S d))
    (hδ : 0 < δ) :
    Cost (S.box always d) n (4*√δ*P^n) (bend (U := U) (V := V) S d y δ) := by
  let w := weight (U := U) (V := V) y δ
  have he : bend S d y δ = driver 0 1 w (read S d) := by
    funext f x
    symm
    simp only [driver, w, weight, smul_apply, intervalIntegral.integral_smul]
    exact (intervalIntegral.smul_integral_comp_mul_left
      (fun t => cut y δ (path x t).2.1 • pv (f (clamp S d (path x t)))) _).trans
      (by rw [mul_zero, mul_one]; rfl)
  rw [he]
  refine hp.cost zero_le_one hP (by positivity) (fun x _ t _ =>
    contDiffAt_fst.snd.snd.smul
      ((cut_smooth.contDiffAt.comp (x, t)
        (arc_smooth.of_le (nat_smooth n)).contDiffAt.snd.fst).smul contDiffAt_const))
    (fun x _ => ?_)
  have near t (h : w (x, t) ≠ 0) : |(arc (x, t)).2.1-y| ≤ δ := by
    contrapose! h
    unfold w; rw [weight, cut_zero hδ h.le, zero_smul, smul_zero]
  refine (duration (abs_nonneg x.2.2) zero_le_one (Real.sqrt_nonneg _)
    (fun t _ => ?_) (fun s hs t ht hs' ht' =>
      spread hδ hs.1 ht.1 (near s hs') (near t ht'))).trans (mul_one _).le
  dsimp only [w, weight]
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (cut_bound ..)).trans pv_bound) (abs_nonneg _)

variable [CompleteSpace U] [CompleteSpace V]

private lemma bend_fst : (bend S d y δ f x).1 = 0 := by
  rw [bend, integral_v (g := fun t =>
    cut y δ (path x t).2.1 • (f (clamp S d (path x t))).2)]
  exact fun _ => Prod.ext (smul_zero _) rfl

private lemma bend_der (hab : S.a < S.b) (h0 : 0 ∈ S.band) (hd : 0 < d)
    (hf : Reg (S.box always d) n f)
    (hx : x ∈ S.win d) (hx' : S.a+d ≤ x.2.1) (hc : cut y δ x.2.1 = 1) :
    HasDerivAt (fun t => bend S d y δ f (path x t)) (pv (f x)) x.2.2 := by
  let p := clamp S d ∘ path x
  let g t := cut y δ (path x t).2.1 • pv (f (p t))
  have hp0 : Continuous (path x) :=
    path_smooth.continuous.comp (continuous_const.prodMk continuous_id')
  have hp : Continuous p := clamp_smooth.continuous.comp hp0
  let s := p ⁻¹' S.win d
  have hs : IsOpen s := (isOpen_iff_mem_nhds.mpr (fun _ => Slab.win_nhds)).preimage hp
  obtain ⟨K, hK, -, hxK⟩ := (S.box always d).cover hx
  have hi : uIcc 0 x.2.2 ⊆ s := fun _ ht =>
    (S.box always d).sub hK (path_maps hab h0 hd hK (mem_of_mem_nhds hxK) ht)
  have hend := hi right_mem_uIcc
  have hg : ContinuousOn g s := fun t ht =>
    ((((cut_smooth (n := 0)).continuous.comp hp0.snd.fst).continuousAt).smul
      (pv.continuous.continuousAt.comp ((hf _ ht).continuousAt.comp hp.continuousAt))).continuousWithinAt
  have h := intervalIntegral.integral_hasDerivAt_right ((hg.mono hi).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter hs _ hend) (hg.continuousAt (hs.mem_nhds hend))
  have he : g x.2.2 = pv (f x) := by
    dsimp only [g, p, Function.comp_apply, clamp]
    rw [path_end, hc, one_smul, clip_high hd hx']
  rw [he] at h
  simp only [bend, path_path]
  exact h

private lemma bend_verify (hab : S.a < S.b) (h0 : 0 ∈ S.band) (hd : 0 < d)
    (hf : Reg (S.box always d) n f)
    (hx : x ∈ S.win d) (hx' : S.a+d ≤ x.2.1) (hc : cut y δ x.2.1 = 1)
    (hz : DifferentiableAt ℝ z x)
    (he : ∀ w ∈ S.win d, (z w).2 = (bend S d y δ f w).2) :
    (fderiv ℝ z x (velocity x)).2 = (f x).2 := by
  have endp := (path_end (x := x))
  have hz' : HasFDerivAt z (fderiv ℝ z x) (path x x.2.2) := by rw [endp]; exact hz.hasFDerivAt
  refine (snd_der (hz'.comp_hasDerivAt _ path_der)).unique
    ((snd_der (bend_der hab h0 hd hf hx hx' hc)).congr_of_eventuallyEq ?_)
  have hp := (path_der (x := x)).continuousAt.tendsto
  rw [endp] at hp
  filter_upwards [hp (Slab.win_nhds hx)] with _ ht using he _ ht

/-! ### Local and global solves -/

private lemma turn_step {M : Moment (U × V)}
    (hn : 1 ≤ n) (hab : S.a < S.b) (h0 : 0 ∈ S.band)
    (hM : ∀ w ∈ S.core, M.Smooth S n w)
    (hy : y ∈ Icc S.a S.b) :
    LocalStep n S M (pair velocity) always y := by
  refine local_of_light hab hy hM fun c hc => ?_
  obtain ⟨P, hP, hp⟩ := pull n hab h0
  have hs : ContinuousAt (fun δ => 4*δ + 4*√δ*P^n) 0 :=
    (continuousAt_const.mul continuousAt_id).add
      ((continuousAt_const.mul continuousAt_id.sqrt).mul continuousAt_const)
  have hδ : ∀ᶠ δ in 𝓝[>] 0, 4*δ + 4*√δ*P^n ≤ c :=
    hs.continuousWithinAt (ge_mem_nhds (by simpa))
  obtain ⟨δ, hδc, (hδ : 0 < δ)⟩ := (hδ.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hp, self_mem_nhdsWithin] with d hp (hd : 0 < d)
  refine ⟨_, ((cost_regular (y := y) hab hδ).add
    (bend_cost (y := y) hP hp hδ)).mono hδc, ?_⟩
  intro f z hf hz he x hx hy hx'
  have hc := cut_one hδ hy
  have hzd := (hz x hx).differentiableAt (necast hn)
  rw [pair_apply, regular_verify hab hd hf hx hc hzd, bend_verify hab h0 hd hf hx hx' hc hzd]
  · intro w hw; rw [he w hw, Prod.snd_add, regular_snd, zero_add]
  · intro w hw; rw [he w hw, Prod.fst_add, bend_fst, add_zero]

private theorem solve {M : Moment (U × V)}
    (hn : 1 ≤ n) (hab : S.a < S.b) (h0 : 0 ∈ S.band)
    (hM : ∀ w ∈ S.core, M.Smooth S n w) (hf : Data n S f) :
    ∃ z, Data n S z ∧ ∀ w ∈ S.core, ∀ᶠ v in 𝓝 w,
      pair velocity v (fderiv ℝ z v) = M.run S z v + f v := by
  obtain ⟨_, -, h⟩ := solve_of_local hn hab hM
    (P := pair velocity) (fun _ _ => pair_smooth
      (contDiffAt_const.prodMk (contDiffAt_snd.snd.prodMk contDiffAt_const)))
    (fun _ => turn_step hn hab h0 hM)
  obtain ⟨z, hz, he, -⟩ := h f hf
  exact ⟨z, hz, he⟩

/-- Solver in turning geometry. Use a dummy family parameter. -/
theorem turn
      {m : ℕ} {a b T : ℝ}
      {A B : ℝ × ℝ → U × V →L[ℝ] U × V}
      {K : ℝ × ℝ → V →L[ℝ] U} {f : ℝ × ℝ → U × V}
      (hm : 1 ≤ m) (hab : a < b) (hT : 0 < T)
      (hA : ∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m A x)
      (hB : ∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m B x)
      (hK : ∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m K x)
      (hf : ∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m f x)
      (h0 : ∀ t ∈ Icc (-T) T, ∀ᶠ x in 𝓝 (a, t), f x = 0) :
    ∃ z : ℝ × ℝ → U × V,
      (∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m z x) ∧
      (∀ t ∈ Icc (-T) T, ∀ᶠ x in 𝓝 (a, t), z x = 0) ∧
      (∀ x ∈ Icc a b ×ˢ Icc (-T) T, ∀ᶠ y in 𝓝 x,
        ((fderiv ℝ z y (1, 0)).1, (fderiv ℝ z y (y.2, 1)).2)
          = A y (z y) + B y (z (y.1, 0)) +
            ((∫ t in Icc (-T) T, K (y.1, t) (z (y.1, t)).2), 0) + f y) := by
  obtain ⟨h, hh⟩ := nonempty_Ioo.mpr hab
  have hh' : h ∈ uIoo a b := by rwa [uIoo_of_lt hab]
  let S : Slab := ⟨0, a, b, h, -T, T, 0, (neg_neg_of_pos hT).trans hT,
    ⟨(neg_neg_of_pos hT).le, hT.le⟩, hh'⟩
  let M : Moment (U × V) := ⟨fun w => A w.2, fun w => B w.2,
    fun p => inl ℝ U V ∘L (K (p.1.2.1, p.2) ∘L snd ℝ U V)⟩
  have hc : S.core = ({0} : Set ℝ) ×ˢ Icc a b ×ˢ Icc (-T) T := by
    rw [Slab.core, show S.seg = _ from uIcc_of_le hab.le]; rfl
  have hM : ∀ w ∈ S.core, M.Smooth S m w := by
    rw [hc]
    exact fun w hw => ⟨(hA _ hw.2).comp w contDiffAt_snd, (hB _ hw.2).comp w contDiffAt_snd,
      fun t ht => contDiffAt_const.clm_comp (((hK (w.2.1, t) ⟨hw.2.1, ht⟩).comp (w, t)
        (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd)).clm_comp contDiffAt_const)⟩
  have hd : Data m S (fun w => f w.2) := by
    constructor
    · rw [hc]
      exact fun w hw => (hf _ hw.2).comp w contDiffAt_snd
    · rintro ⟨p, r, t⟩ ⟨-, (hr : r = a), ht⟩
      subst r
      exact (continuousAt_snd (p := (p, a, t))).tendsto.eventually (h0 t ht)
  obtain ⟨z, hz, he⟩ := solve hm (S := S) hab S.mem hM hd
  let i := inr ℝ ℝ (ℝ × ℝ)
  have hi {x} (hx : x ∈ Icc a b ×ˢ Icc (-T) T) : i x ∈ S.core :=
    hc.symm ▸ (show i x ∈ ({0} : Set ℝ) ×ˢ Icc a b ×ˢ Icc (-T) T from ⟨rfl, hx⟩)
  refine ⟨z ∘ i, fun x hx => (hz.reg _ (hi hx)).comp x i.contDiff.contDiffAt,
    fun t ht => i.continuous.continuousAt (hz.zero (i (a, t)) ⟨rfl, rfl, ht⟩),
    fun x hx => ?_⟩
  have hi' := i.continuous.continuousAt (x := x)
  filter_upwards [hi'.tendsto.eventually (he _ (hi hx)),
    hi'.tendsto.eventually ((hz.reg _ (hi hx)).eventually (by simp))] with y he hy
  rw [fderiv_comp y (hy.differentiableAt (necast hm)) i.differentiableAt, i.fderiv]
  rw [pair_apply, Moment.run, integral_u (g := fun t => K (y.1, t) (z (i (y.1, t))).2)
    (w := fun t => M.K (i y, t) (z (setLab (i y) t))) (fun _ => rfl),
    intervalIntegral.integral_of_le S.lr.le, ← integral_Icc_eq_integral_Ioc] at he
  exact he

end Turn

/-! ## Singular system

We normalize it by constant scalings; this sets the direction,
makes the *full* derivative of the speed small at the crossing,
and gives small full coupling there (apart from damping). Then
it's enough to build the local step at the crossing, all other
positions being handled by ordinary radial integration.
-/

lemma cut_nonneg (y δ x : ℝ) : 0 ≤ cut y δ x := by
  rw [cut, sub_nonneg]
  rcases le_total ((x-y)*(2/δ)+(-1)) 0 with h|h
  · rw [trans_zero h]; exact (trans_bound _).1
  · rw [trans_one (show 1 ≤ (x-y)*(2/δ)+2 by linarith)]
    exact (trans_bound _).2

namespace System
variable (H : System U V)

def drag : V →L[ℝ] V := ContinuousLinearMap.id ℝ V + H.freq • H.J

def dragBlock : U × V →L[ℝ] U × V := inr ℝ U V ∘L (H.drag ∘L snd ℝ U V)

def moment : Moment (U × V) := ⟨H.A, H.B, H.K⟩

def full : Moment (U × V) := ⟨fun x => H.dragBlock + H.A x, H.B, H.K⟩

lemma full_eq :
    H.full.run S z x = (0, H.drag (z x).2) + H.moment.run S z x := by
  simp only [full, Moment.run, moment, add_apply, add_assoc]
  rfl

def principal : Principal (U × V) := pair (fun x => H.q (x.1, x.2.1) • dr)

def guard : Guard := fun p t => H.q (p, t) ≤ 0

end System

def slowRate (n : ℕ) := 2 / (1000 * (n+1 : ℝ))

structure Normal (n : ℕ) (S : Slab) (H : System U V) : Prop where
  pos : 1 ≤ n
  ab : S.a < S.b
  q : ∀ t ∈ S.seg, ContDiffAt ℝ n H.q (S.p, t)
  root : ∀ t ∈ S.seg, H.q (S.p, t) = 0 ↔ t = S.h
  pre : ∀ t ∈ Ico S.a S.h, H.q (S.p, t) < 0
  slow : ‖fderiv ℝ H.q (S.p, S.h)‖ < slowRate n
  J_sq : ∀ v, H.J (H.J v) = -v
  J_bound : ∀ v, ‖H.J v‖ ≤ ‖v‖
  moment : ∀ x ∈ S.core, H.moment.Smooth S n x
  small : ∀ e ∈ S.band, H.moment.Small S (1/64) (S.p, S.h, e)

variable {H : System U V}

/-- Outstanding obligation in the singular solver. -/
def Crossing (n : ℕ) (S : Slab) (H : System U V) : Prop :=
  LocalStep n S H.full H.principal H.guard S.h

namespace Normal

private lemma full (h : Normal n S H) :
    ∀ x ∈ S.core, H.full.Smooth S n x :=
  fun x hx => ⟨contDiffAt_const.add (h.moment x hx).A, (h.moment x hx).B, (h.moment x hx).K⟩

/-! ### Away from the crossing -/

private def inv (H : System U V) (p : ℝ × ℝ) : U × V →L[ℝ] U × V :=
  pu + (H.q p)⁻¹ • pv

end Normal

lemma par_close {p : ℝ} (hp : p ∈ S.par d) : |p-S.p| < d := by
  rw [abs_lt]
  exact ⟨by linarith only [hp.1], by linarith only [hp.2]⟩

lemma disk {p t : ℝ} {Q : ℝ × ℝ → Prop} (h : ∀ᶠ w in 𝓝 (p, t), Q w) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ w : ℝ × ℝ, |w.1-p| ≤ δ → |w.2-t| ≤ δ → Q w := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hd w h₁ h₂
  apply hr'
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact (max_le h₁ h₂).trans_lt hd.2

namespace Normal

private lemma inv_verify
    (hq : H.q (x.1, x.2.1) ≠ 0)
    (he : fderiv ℝ z x dr = inv H (x.1, x.2.1) (f x)) :
    H.principal x (fderiv ℝ z x) = f x := by
  rw [System.principal, pair_apply, map_smul, he, inv, add_apply, smul_apply]
  change ((f x).1 + _ • (0 : U), H.q _ • (0 + (H.q _)⁻¹ • (f x).2)) = _
  rw [smul_zero, add_zero, zero_add, smul_inv_smul₀ hq]

variable [CompleteSpace U] [CompleteSpace V]

private lemma away (h : Normal n S H) (hy : y ∈ Icc S.a S.b) (hne : y ≠ S.h) :
    LocalStep n S H.full H.principal H.guard y := by
  refine local_of_light h.ab hy h.full fun c hc => ?_
  have hys : y ∈ S.seg := by rwa [Slab.seg, uIcc_of_le h.ab.le]
  have hq := h.q y hys
  have hn : H.q (S.p, y) ≠ 0 := mt (h.root _ hys).mp hne
  have hi : ContDiffAt ℝ n (inv H) (S.p, y) :=
    contDiffAt_const.add ((hq.inv hn).smul contDiffAt_const)
  obtain ⟨B, hB⟩ := exists_gt ‖inv H (S.p, y)‖
  have hBp := (norm_nonneg _).trans hB.le
  have hl : ∀ᶠ δ in 𝓝[>] 0, 4*δ*B ≤ c :=
    ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).continuousWithinAt
      (ge_mem_nhds (by simpa))
  obtain ⟨δ, hdisk, hl, (hδ : 0 < δ)⟩ :=
    ((disk ((hq.continuousAt.eventually_ne hn).and
      ((hi.eventually (by simp)).and (hi.continuousAt.norm (ge_mem_nhds hB))))).and
      (hl.and self_mem_nhdsWithin)).exists
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with d hd
  let M (x : Dom) := cut y δ x.2.1 • inv H (x.1, x.2.1)
  have hM0 (x : Dom) (hx : δ ≤ |x.2.1-y|) : M x = 0 := by
    unfold M
    rw [cut_zero hδ hx, zero_smul]
  have near x (hx : x ∈ S.win d) := hdisk (x.1, x.2.1) ((par_close hx.1).trans hd.2).le
  have hr : Reg (S.box always d) n M := by
    intro x hx
    rcases le_or_gt |x.2.1-y| δ with ht|ht
    · exact (cut_smooth.contDiffAt.comp x contDiffAt_snd.fst).smul
        ((near x hx ht).2.1.comp (f := fun w : Dom => (w.1, w.2.1)) x (contDiffAt_fst.prodMk contDiffAt_snd.fst))
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
      filter_upwards [((continuousAt_snd.fst.sub continuousAt_const).abs)
        (le_mem_nhds ht)] with w hw using hM0 w hw
  refine ⟨_, (cost_radial (y := y) h.ab hδ.le hBp hr ?_
    (fun x _ h => le_of_not_ge (fun hx => h (hM0 x hx)))).mono hl, ?_⟩
  · intro x hx
    rcases le_total |x.2.1-y| δ with ht|ht
    · unfold M
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cut_bound ..)).trans (near x hx ht).2.2
    · rw [hM0 x ht, norm_zero]; exact hBp
  · intro f z hf hz he x hx ht _
    have hr' := radial_der h.ab hd.1 hr hf hx
    unfold M at hr'
    rw [cut_one hδ ht, one_smul] at hr'
    refine inv_verify (near x hx (ht.trans (half_le_self hδ.le))).1
      ((pos_der ((hz x hx).differentiableAt (necast h.pos))).unique (hr'.congr_of_eventuallyEq ?_))
    filter_upwards [(setPos_der x).continuousAt (Slab.win_nhds hx)] with _ ht using he _ ht

theorem solve (h : Normal n S H) (hc : Crossing n S H) : Solvable n S H := by
  have hp : ∀ w ∈ S.core, ContDiffAt ℝ n H.principal w := by
    rintro ⟨p, t, e⟩ ⟨(rfl : p = S.p), ht, -⟩
    exact pair_smooth (((h.q _ ht).comp (S.p, t, e)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)).smul contDiffAt_const)
  have hl : ∀ y ∈ Icc S.a S.b, LocalStep n S H.full H.principal H.guard y := by
    intro y hy
    rcases eq_or_ne y S.h with rfl|hne
    · exact hc
    · exact h.away hy hne
  obtain ⟨C, hC, hs⟩ := solve_of_local h.pos h.ab h.full hp hl
  refine ⟨C, hC, fun f hf => ?_⟩
  obtain ⟨z, hz, he, hb⟩ := hs f hf
  refine ⟨z, hz, fun x hx => ?_, hb.mono fun p hb t ht hg =>
    hb t ht (hg.imp_left (nonpos_of_mul_nonpos_right · (sub_pos.mpr h.ab)))⟩
  filter_upwards [he x hx, (hz.reg x hx).eventually (by simp)] with w he hz
  rw [System.principal, pair_apply, map_smul, H.full_eq, add_assoc] at he
  dsimp only [Equation]
  have hd := (pos_der (hz.differentiableAt (necast h.pos))).deriv
  unfold setPos at hd
  rw [hd]
  exact ⟨(congrArg Prod.fst he).trans (zero_add _), congrArg Prod.snd he⟩

end Normal

/-! ## Rescaling

Write `x = t X` for the position scaling,
`p = s P` for parameter scaling.
With `d > 0` small, take

* `r = (b-a)d`, `t = r d`, `s = t d`.
* unknowns `u = d U`, `v = V`.
* multiply the regular block RHS by `r`; divide the speed by `t`.

Thus `d → 0` yields the full coefficient and derivative
smallness from just the singular-block and radial assumptions.
-/

structure Scale (S : Slab) where
  d : ℝ
  pos : 0 < d

namespace Scale

variable (w : Scale S)

private def r := (S.b-S.a) * w.d
private def t := w.r * w.d
private def s := w.t * w.d

private lemma ne : S.b ≠ S.a := by
  intro e
  simpa [e] using S.hor

private lemma nr : w.r ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ne) w.pos.ne'
private lemma nt : w.t ≠ 0 := mul_ne_zero w.nr w.pos.ne'
private lemma ns : w.s ≠ 0 := mul_ne_zero w.nt w.pos.ne'

private lemma oriented : 0 < (S.b-S.a)*w.t := by
  have : (S.b-S.a)*w.t = w.r^2 := by unfold t r; ring
  exact this.symm ▸ sq_pos_of_ne_zero w.nr

private lemma orient (c : ℝ) : c/w.t = ((S.b-S.a)*c)/((S.b-S.a)*w.t) := by
  rw [mul_div_mul_left _ _ (sub_ne_zero.mpr ne)]

private lemma hor : S.h/w.t ∈ Ioo (S.a/w.t) (S.b/w.t) := by
  have hh := S.hor
  rcases lt_or_gt_of_ne (ne (S := S)) with hb|ha
  · rw [uIoo_comm, uIoo_of_lt hb] at hh
    have ht : w.t⁻¹ < 0 := inv_neg''.mpr (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hb) w.pos) w.pos)
    simp only [div_eq_mul_inv]
    exact ⟨mul_lt_mul_of_neg_right hh.2 ht, mul_lt_mul_of_neg_right hh.1 ht⟩
  · rw [uIoo_of_lt ha] at hh
    have ht : 0 < w.t⁻¹ := inv_pos.mpr (mul_pos (mul_pos (sub_pos.mpr ha) w.pos) w.pos)
    simp only [div_eq_mul_inv]
    exact ⟨mul_lt_mul_of_pos_right hh.1 ht, mul_lt_mul_of_pos_right hh.2 ht⟩

private lemma ab : S.a/w.t < S.b/w.t := w.hor.1.trans w.hor.2

private def slab : Slab :=
  { S with
    p := S.p/w.s
    a := S.a/w.t
    b := S.b/w.t
    h := S.h/w.t
    hor := (uIoo_of_lt w.ab).symm ▸ w.hor }

private lemma mul_seg (c : ℝ) {a b e : ℝ} (he : e ∈ uIcc a b) : e*c ∈ uIcc (a*c) (b*c) := by
  rcases le_total 0 c with h|h
  · exact Monotone.mapsTo_uIcc (f := (· * c)) (fun _ _ he => mul_le_mul_of_nonneg_right he h) he
  · exact Antitone.mapsTo_uIcc (f := (· * c)) (fun _ _ he => mul_le_mul_of_nonpos_right he h) he

private lemma to_seg {a b e : ℝ} (he : e ∈ uIcc (a/w.t) (b/w.t)) :
    w.t * e ∈ uIcc a b := by
  rw [mul_comm]
  simpa only [div_mul_cancel₀ _ w.nt] using mul_seg w.t he

private lemma from_seg {a b e : ℝ} (he : e ∈ uIcc a b) :
    e/w.t ∈ uIcc (a/w.t) (b/w.t) := by
  simp only [div_eq_mul_inv]
  exact mul_seg _ he

private lemma ps : w.s * w.slab.p = S.p := mul_div_cancel₀ _ w.ns
private lemma hh : w.t * w.slab.h = S.h := mul_div_cancel₀ _ w.nt

private def out (x : Dom) : Dom := (w.s*x.1, w.t*x.2.1, x.2.2)
private def back (x : Dom) : Dom := (x.1/w.s, x.2.1/w.t, x.2.2)

private lemma ob : w.out (w.back x) = x := by
  rw [out, back]; dsimp only
  rw [mul_div_cancel₀ _ w.ns, mul_div_cancel₀ _ w.nt]

private lemma out_smooth : ContDiff ℝ n w.out :=
  (contDiff_const.mul contDiff_fst).prodMk
    ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))

private lemma back_smooth : ContDiff ℝ n w.back :=
  (contDiff_fst.div_const _).prodMk
    (((contDiff_fst.comp contDiff_snd).div_const _).prodMk (contDiff_snd.comp contDiff_snd))

private lemma out_mem (hx : x ∈ w.slab.core) : w.out x ∈ S.core := by
  rcases x with ⟨p, t, e⟩
  obtain ⟨(rfl : p = _), ht, he⟩ := hx
  exact ⟨w.ps, w.to_seg ht, he⟩

private lemma back_mem (hx : x ∈ S.core) : w.back x ∈ w.slab.core := by
  rcases x with ⟨p, t, e⟩
  obtain ⟨(rfl : p = _), ht, he⟩ := hx
  exact ⟨rfl, w.from_seg ht, he⟩

private def warp (c : ℝ) : U × V →L[ℝ] U × V := c • pu + pv

private lemma warp_apply (c : ℝ) (u : U × V) : warp c u = (c • u.1, u.2) := by
  change ((c • u.1) + 0, c • (0 : V) + u.2) = _
  rw [add_zero, smul_zero, zero_add]

private def adjust (S : Slab) (d : ℝ) (L : U × V →L[ℝ] U × V) :=
  warp ((S.b-S.a)*d) ∘L (L ∘L warp d)

private def sys (H : System U V) : System U V :=
  { H with
    q := fun a => H.q (w.s*a.1, w.t*a.2) / w.t
    A := fun x => adjust S w.d (H.A (w.out x))
    B := fun x => adjust S w.d (H.B (w.out x))
    K := fun p => adjust S w.d (H.K (w.out p.1, p.2)) }

/-! ### Transporting solvability -/

private def force (f : Dom → U × V) (x : Dom) := warp w.r (f (w.out x))
private def answer (z : Dom → U × V) (x : Dom) := warp w.d (z (w.back x))

private lemma force_data (hf : Data n S f) : Data n w.slab (w.force f) := by
  refine ⟨fun x hx => contDiffAt_const.clm_apply
    ((hf.reg _ (w.out_mem hx)).comp x w.out_smooth.contDiffAt), ?_⟩
  rintro ⟨p, t, e⟩ ⟨(rfl : p = _), (rfl : t = _), he⟩
  filter_upwards [(w.out_smooth (n := n)).continuous.continuousAt.tendsto.eventually
    (hf.zero (w.out (w.slab.p, w.slab.a, e)) ⟨w.ps, mul_div_cancel₀ _ w.nt, he⟩)] with x hx
  rw [force, hx, map_zero]

private lemma answer_data (hz : Data n w.slab z) : Data n S (w.answer z) := by
  refine ⟨fun x hx => contDiffAt_const.clm_apply
    ((hz.reg _ (w.back_mem hx)).comp x w.back_smooth.contDiffAt), ?_⟩
  rintro ⟨p, t, e⟩ ⟨(rfl : p = _), (rfl : t = _), he⟩
  filter_upwards [(w.back_smooth (n := n)).continuous.continuousAt.tendsto.eventually
    (hz.zero (w.back (S.p, S.a, e)) ⟨rfl, rfl, he⟩)] with x hx
  rw [answer, hx, map_zero]

private def factor (c : ℝ) := ‖warp (U := U) (V := V) c‖ + 1

local notation "fac" => factor (U := U) (V := V)

private lemma fp (c : ℝ) : 0 < fac c := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one

private lemma warp_bound {M} (c : ℝ) {u : U × V} (hu : ‖u‖ ≤ M) :
    ‖warp c u‖ ≤ fac c * M :=
  (le_opNorm ..).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    hu (norm_nonneg _) (fp _).le)

private lemma force_bound {p t M} (hf : BoundAt S p t M f) :
    BoundAt w.slab (p/w.s) (t/w.t) (fac w.r * M) (w.force f) := by
  intro a ha e he
  refine warp_bound _ ?_
  dsimp only [out]
  rw [mul_div_cancel₀ _ w.ns]
  exact hf _ (w.to_seg ha) _ he

private lemma answer_bound {p t M} (hz : BoundAt w.slab (p/w.s) (t/w.t) M z) :
    BoundAt S p t (fac w.d * M) (w.answer z) :=
  fun _ ha _ he => warp_bound _ (hz _ (w.from_seg ha) _ he)

private lemma speed (H : System U V) (p a : ℝ) : (w.sys H).q (p/w.s, a/w.t) = H.q (p, a) / w.t := by
  dsimp only [sys]
  rw [mul_div_cancel₀ _ w.ns, mul_div_cancel₀ _ w.nt]

private def slope (z : Dom → U × V) (x : Dom) := deriv (fun a => z (setPos x a)) x.2.1

private lemma der_answer (hz : DifferentiableAt ℝ z (w.back x)) :
    slope (w.answer z) x = warp w.d ((1/w.t) • slope z (w.back x)) := by
  let y := w.back x
  have hd : HasDerivAt (fun a => z (setPos y a)) (slope z y) y.2.1 :=
    (pos_der hz).differentiableAt.hasDerivAt
  have h := hd.scomp x.2.1 ((hasDerivAt_id' _).div_const w.t)
  exact ((warp w.d).hasFDerivAt.comp_hasDerivAt _ h).deriv

section Transfer
variable [CompleteSpace U] [CompleteSpace V]

open scoped NNReal in
private lemma warp_integral (g : ℝ → U × V) :
    (∫ t in S.l..S.r, warp w.r (g t)) = warp w.r (∫ t in S.l..S.r, g t) := by
  let R : U × V →L[ℝ] U × V := warp w.r⁻¹
  simp only [intervalIntegral.integral_of_le S.lr.le]
  refine integral_comp_comm' _ (antilipschitz_of_bound _ (K := ‖R‖₊) fun u => ?_) g
  have he : R (warp w.r u) = u := by
    unfold R
    simp only [warp_apply, inv_smul_smul₀ w.nr]
  exact (congrArg norm he.symm).le.trans (R.le_opNorm _)

private lemma rhs_back :
    rhs w.slab (w.sys H) (w.force f) z (w.back x) =
      warp w.r (rhs S H f (w.answer z) x) := by
  rw [rhs, rhs, map_add, map_add, map_add, ← w.warp_integral]
  dsimp only [sys, force]
  rw [w.ob]
  rfl

private lemma eq_back (hz : DifferentiableAt ℝ z (w.back x))
    (he : Equation w.slab (w.sys H) (w.force f) z (w.back x)) :
    Equation S H f (w.answer z) x := by
  let v := slope z (w.back x)
  let R := rhs S H f (w.answer z) x
  dsimp only [Equation] at he ⊢
  rw [w.rhs_back, warp_apply] at he
  have hd := w.der_answer hz
  rw [warp_apply] at hd
  unfold slope setPos at hd
  rw [hd]
  constructor
  · change w.d • ((1/w.t) • v.1) = R.1
    have hu : v.1 = w.r • R.1 := he.1
    have ht : w.d*(1/w.t)*w.r = 1 := by
      rw [mul_one_div, div_mul_eq_mul_div, mul_comm w.d w.r]
      exact div_self w.nt
    rw [hu, ← mul_smul, ← mul_smul, ht, one_smul]
  · have hv := he.2
    have hs : (w.sys H).q ((w.back x).1, (w.back x).2.1) =
        H.q (x.1, x.2.1) / w.t := w.speed ..
    rw [hs] at hv
    rw [answer, warp_apply]
    change H.q _ • ((1/w.t) • v.2) = _
    rw [← mul_smul, mul_one_div]
    exact hv

private lemma transfer (hn : 1 ≤ n) (h : Solvable n w.slab (w.sys H)) : Solvable n S H := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨fac w.d * (C * fac w.r), mul_pos (fp _) (mul_pos hC (fp _)), fun f hf => ?_⟩
  obtain ⟨z, hz, he, hb⟩ := h _ (w.force_data hf)
  refine ⟨_, w.answer_data hz, fun x hx => ?_, ?_⟩
  · have ht := (w.back_smooth (n := n)).continuous.continuousAt (x := x)
    filter_upwards [ht.tendsto.eventually (he _ (w.back_mem hx)),
      ht.tendsto.eventually ((hz.reg _ (w.back_mem hx)).eventually (by simp))]
      with y he hy using w.eq_back (hy.differentiableAt (necast hn)) he
  · have ht : Tendsto (· / w.s) (𝓝 S.p) (𝓝 w.slab.p) := tendsto_id.div_const _
    filter_upwards [ht.eventually hb] with p hb a ha hg M hM hMf
    rw [mul_assoc, mul_assoc]
    refine w.answer_bound (hb _ (w.from_seg ha) ?_ _
      (mul_nonneg (fp _).le hM) (w.force_bound hMf))
    rcases hg with hg|rfl
    · left
      rw [w.speed, w.orient]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr w.ab.le)
        (div_nonpos_of_nonpos_of_nonneg hg w.oriented.le)
    · right; rfl

end Transfer

/-! ### The smallness conditions -/

private lemma horizon_mem (S : Slab) : S.h ∈ S.seg := uIoo_subset_uIcc_self S.hor

private def centerD (S : Slab) (H : System U V) (d : ℝ) :=
  fderiv ℝ H.q (S.p, S.h) ∘L warp d

private lemma der_q (h : Good n S H) :
    fderiv ℝ (w.sys H).q (w.slab.p, w.slab.h) = centerD S H w.d := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := w.t • warp w.d
  have hl y : L y = (w.s*y.1, w.t*y.2) := by
    unfold L
    rw [smul_apply, warp_apply, s, mul_assoc]
    rfl
  have hc : L (w.slab.p, w.slab.h) = (S.p, S.h) := by rw [hl]; dsimp only; rw [w.ps, w.hh]
  have hq : HasFDerivAt H.q (fderiv ℝ H.q (S.p, S.h)) (L (w.slab.p, w.slab.h)) := by
    rw [hc]
    exact ((h.q _ (horizon_mem S)).differentiableAt (necast h.m_pos)).hasFDerivAt
  have he : (w.sys H).q = fun y => w.t⁻¹ • (H.q ∘ L) y := by
    funext y
    rw [Function.comp_apply, hl, smul_eq_mul, ← div_eq_inv_mul]; rfl
  rw [he]
  refine ((hq.comp _ L.hasFDerivAt).const_smul w.t⁻¹).fderiv.trans ?_
  unfold L
  rw [comp_smul, inv_smul_smul₀ w.nt]
  rfl

private lemma warp_cont : Continuous (warp (U := U) (V := V)) :=
  (continuous_id.smul continuous_const).add continuous_const

private lemma center_slow (h : Good n S H) :
    ∀ᶠ d in 𝓝 0, ‖centerD S H d‖ < slowRate n := by
  have hc : Continuous (centerD S H) := continuous_const.clm_comp warp_cont
  refine hc.continuousAt.norm (gt_mem_nhds ?_)
  let q' := fderiv ℝ H.q (S.p, S.h) (0, 1)
  have hd : HasDerivAt (fun t => H.q (S.p, t)) q' S.h :=
    ((h.q _ (horizon_mem S)).differentiableAt (necast h.m_pos)).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have hlt : ‖q'‖ < slowRate n := by
    rw [← hd.deriv, Real.norm_eq_abs]
    exact h.slow.trans (div_lt_div_of_pos_right (by norm_num) (by positivity))
  refine lt_of_le_of_lt (opNorm_le_bound _ (norm_nonneg _) fun u => ?_) hlt
  have hu : warp 0 u = u.2 • ((0, 1) : ℝ × ℝ) := by
    rw [warp_apply, zero_smul]
    exact Prod.ext (mul_zero _).symm (mul_one _).symm
  rw [centerD, comp_apply, hu, map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _)

private lemma adj_small {E : Type} [TopologicalSpace E] {K : Set E}
    {L : E → U × V →L[ℝ] U × V} {b c : ℝ}
    (hb : 0 ≤ b) (hc : b < c) (hK : IsCompact K) (hl : ∀ x ∈ K, ContinuousAt L x)
    (h : ∀ x ∈ K, ∀ u, ‖(L x (0, u)).2‖ ≤ b * ‖u‖) :
    ∀ᶠ d in 𝓝 0, ∀ x ∈ K, ‖adjust S d (L x)‖ < c := by
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  have hr : ContinuousAt (fun p : ℝ × E => adjust S p.1 (L p.2)) (0, x) :=
    (warp_cont.continuousAt.comp (continuousAt_const.mul continuousAt_fst)).clm_comp
      (((hl x hx).comp continuousAt_snd).clm_comp (warp_cont.continuousAt.comp continuousAt_fst))
  refine hr.norm (gt_mem_nhds (lt_of_le_of_lt (opNorm_le_bound _ hb fun u => ?_) hc))
  dsimp only
  rw [adjust, mul_zero, comp_apply, comp_apply, warp_apply, warp_apply,
    zero_smul, zero_smul, Prod.norm_def]
  exact max_le ((norm_zero (E := U)).le.trans (mul_nonneg hb (norm_nonneg _)))
    ((h x hx _).trans (mul_le_mul_of_nonneg_left (le_max_right ..) hb))

private lemma find_scale (h : Good n S H) :
    ∃ w : Scale S, ‖centerD S H w.d‖ < slowRate n ∧
      ∀ e ∈ S.band, (w.sys H).moment.Small w.slab (1/64) (w.slab.p, w.slab.h, e) := by
  let x e : Dom := (S.p, S.h, e)
  have hx : Continuous x := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hx' e (he : e ∈ S.band) : x e ∈ S.core := ⟨rfl, horizon_mem S, he⟩
  have hc : (1:ℝ)/100 < 1/64 := by norm_num
  have hk : IsCompact S.band := isCompact_Icc
  have hA := adj_small (S := S) (L := fun e => H.A (x e)) (by norm_num) hc hk
    (fun e he => (h.A _ (hx' e he)).continuousAt.comp hx.continuousAt)
    (fun _ he u => (h.A_small _ he u).trans_eq (by ring))
  have hB := adj_small (S := S) (L := fun e => H.B (x e)) (by norm_num) hc hk
    (fun e he => (h.B _ (hx' e he)).continuousAt.comp hx.continuousAt)
    (fun _ he u => (h.B_small _ he u).trans_eq (by ring))
  have hc' : (0:ℝ) < 1/64/(S.r-S.l) := div_pos (by norm_num) (sub_pos.mpr S.lr)
  have hK := adj_small (S := S) (L := fun p : ℝ × ℝ => H.K (x p.1, p.2)) le_rfl hc' (hk.prod hk)
    (fun p hp => (h.K (x p.1, p.2) ⟨hx' _ hp.1, hp.2⟩).continuousAt.comp
      (f := fun p : ℝ × ℝ => (x p.1, p.2)) ((hx.continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd))
    (fun p hp u => by
      dsimp only [x]
      rw [h.K_zero _ hp.1 _ hp.2 u, norm_zero, zero_mul])
  obtain ⟨d, hd, hs, hA, hB, hK⟩ := (Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin)
    (((center_slow h).and (hA.and (hB.and hK))).filter_mono nhdsWithin_le_nhds)).exists
  let w : Scale S := ⟨d, hd⟩
  refine ⟨w, hs, fun e he => ?_⟩
  dsimp only [sys, System.moment, Moment.Small, out]
  rw [w.ps, w.hh]
  exact ⟨hA _ he, hB _ he, fun t ht => hK (e, t) ⟨he, ht⟩⟩

private lemma q_eq (H : System U V) (a : ℝ) :
    (w.sys H).q (w.slab.p, a) = H.q (S.p, w.t*a)/w.t := by
  dsimp only [sys]; rw [w.ps]

private lemma q_smooth (h : Good n S H) (a : ℝ) (ha : a ∈ w.slab.seg) :
    ContDiffAt ℝ n (w.sys H).q (w.slab.p, a) := by
  have hq : ContDiffAt ℝ n H.q (w.s*w.slab.p, w.t*a) := by rw [w.ps]; exact h.q _ (w.to_seg ha)
  exact (hq.comp (w.slab.p, a) ((contDiffAt_const.mul contDiffAt_fst).prodMk
    (contDiffAt_const.mul contDiffAt_snd))).div_const _

private lemma moment_smooth (h : Good n S H) (x : Dom) (hx : x ∈ w.slab.core) :
    (w.sys H).moment.Smooth w.slab n x :=
  ⟨contDiffAt_const.clm_comp
      (((h.A _ (w.out_mem hx)).comp x w.out_smooth.contDiffAt).clm_comp contDiffAt_const),
    contDiffAt_const.clm_comp
      (((h.B _ (w.out_mem hx)).comp x w.out_smooth.contDiffAt).clm_comp contDiffAt_const),
    fun e he => contDiffAt_const.clm_comp
      (((h.K (w.out x, e) ⟨w.out_mem hx, he⟩).comp (x, e)
        ((w.out_smooth.contDiffAt.comp (x, e) contDiffAt_fst).prodMk contDiffAt_snd)).clm_comp
        contDiffAt_const)⟩

private lemma to_hor {a : ℝ} : w.t*a = S.h ↔ a = w.slab.h := by
  rw [← w.hh, mul_right_inj' w.nt]

private lemma normalize (h : Good n S H) : ∃ w : Scale S, Normal n w.slab (w.sys H) := by
  obtain ⟨w, hs, hsmall⟩ := find_scale h
  refine ⟨w, h.m_pos, w.ab, w.q_smooth h, ?_, ?_, by rwa [w.der_q h],
    h.J_sq, h.J_bound, w.moment_smooth h, hsmall⟩
  · intro a ha
    rw [q_eq, div_eq_zero_iff, or_iff_left w.nt, h.root _ (w.to_seg ha), w.to_hor]
  · intro a ha
    rw [q_eq, w.orient]
    exact div_neg_of_neg_of_pos (h.pre _ (w.to_seg (Icc_subset_uIcc
      (Ico_subset_Icc_self ha))) (mt w.to_hor.mp ha.2.ne)) w.oriented

end Scale

theorem solve_of_crossing [CompleteSpace U] [CompleteSpace V]
    (cross : ∀ (S : Slab) (H : System U V), Normal n S H → Crossing n S H)
    (h : Good n S H) : Solvable n S H := by
  obtain ⟨w, hw⟩ := Scale.normalize h
  exact w.transfer h.m_pos (hw.solve (cross _ _ hw))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver
