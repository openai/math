module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

open scoped Names

open_stabilization_methods

/-!
# Slice utilities

The all-time weak wave estimate asks for the full phase at one lower
level, while in top-order propagation we have only low displacement.
We help bridge this gap with

* an acceleration bound in H⁻¹, using spatial differentiation on L²;
* time interpolation absorbing the extra velocity term.

Also L² comparison for central slices vs the torus, and a local
Sobolev estimate from L² of derivatives through order four.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open _root_.Set _root_.Filter SmoothBranching.Ultra Branching.WJ SmoothBranching.WJ Branching.Ground SmoothBranching.Ground MeasureTheory SmoothBranching.Gauge Branching.Micro SmoothBranching.Micro
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix
open scoped SmoothBranching.FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : Ground E} {A B t : ℝ}

lemma phase_j1 [RegAPI] (hc : u.Class 1 {t}) (hp : Ground.Phase.gauge 1 (u.pair t) A) :
    TorBall (sob 0) (u.j1 t) A := by
  have hd := hp.2
  rw [sub_self] at hd
  have hn := Ground.Phase.gauge_valid.nonneg hp
  have h1 : WS (0+1) 0 {t} u A := by
    rw [zero_add, WS_zero_iff]
    exact ⟨hn, fun _ h => by obtain rfl := mem_singleton_iff.mp h; exact hp.1⟩
  have h2 : WS 0 0 {t} u.dt A := WS_zero_iff.mpr
    ⟨hn, fun _ h => by obtain rfl := mem_singleton_iff.mp h; exact hd⟩
  exact WS_apply (WS_j1 h1 h2 hc) rfl

/-- Convert torus estimate to slice L² on the central cube. -/
lemma slice_bound :
    ∃ C > 0, ∀ S ⊆ Metric.closedBall (0 : V 3) (1/2), ∀ (f : V 3 → E) A,
      TorBall (sob 0) f A → L2 (volume.restrict S) f (C * A) := by
  have hc := frameCost_nonneg E
  refine ⟨_, add_pos_of_nonneg_of_pos hc one_pos, fun S sub f A hf => ?_⟩
  rw [sob_zero] at hf
  have n := hf.nonneg
  have i : IntegrableOn (fun x => ‖f x‖ ^ 2) (Metric.closedBall 0 (1/2)) :=
    (hf.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall ..)
  refine L_valid.mono (ball.lof_integrable_sq (i.mono_set sub))
    ((Real.sqrt_le_iff.mpr ⟨mul_nonneg hc n,
      (setIntegral_mono_set i (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall sub)).trans
        ?_⟩).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) n))
  exact ((hf.per.map (fun y => ‖y‖ ^ 2)).integral_closedBall 0).trans_le hf.l2

variable {d : Deck} {q b : ℕ}

lemma Firm.center_sub (hd : d.Firm q b) : d.center ⊆ Metric.closedBall 0 (1/2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad x).trans ((show rad x < d.R from hx).le.trans
    (hd.radius.2.trans (by norm_num)))

lemma j1_bd [RegAPI] (hd : d.Firm q b) :
    ∃ C > 0, ∀ (u : Ground E) (t), u.Class 1 {t} → ∀ A,
      Ground.Phase.gauge 1 (u.pair t) A →
      L2 (volume.restrict d.center) (u.j1 t) (C * A) := by
  obtain ⟨C,hC,h⟩ := slice_bound (E := Jet1 E)
  exact ⟨C,hC,fun _ _ hc _ hp => h _ hd.center_sub _ _ (phase_j1 hc hp)⟩

lemma wave_sl [RegAPI] (hd : d.Firm q b) :
    ∃ C > 0, ∀ (u : Ground E) A, Wave 1 univ u A → d.sl u.j1 (C * A) := by
  obtain ⟨C,hC,h⟩ := j1_bd (E := E) hd
  exact ⟨C,hC,fun u _ hw => ⟨mul_nonneg hC.le hw.nonneg, fun t =>
    h u t (hw.smooth.mono (subset_univ _)) _ (hw.pair t trivial)⟩⟩

/-! ## Negative-order acceleration estimate -/

section
open SmoothBranching.Micro.Extensions

variable {M : ℝ}

private lemma ws_dom {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Ground F} (hu : WS 0 0 univ u A) (n : 0 ≤ M)
    (h : ∀ t x, ‖w t x‖ ≤ M * ‖u t x‖)
    (hp : w.Per univ) (hc : ∀ t, Continuous (w t)) :
    WS 0 0 univ w (frameCost E * M * A) := by
  have c := frameCost_nonneg E
  have a := hu.1
  refine WS_zero_iff.mpr ⟨by positivity, fun t ht => ?_⟩
  have b := WS_apply hu ht
  rw [sob_zero] at b ⊢
  have k := b.smul M
  rw [abs_of_nonneg n] at k
  rw [mul_assoc]
  refine k.one_dom (hp _ ht) (hc _) fun x => ?_
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg n]
  exact h t x

private lemma ws_product {a : Ground ℝ} (hu : WS 0 0 univ u A)
    (n : 0 ≤ M) (h : ∀ t x, ‖a t x‖ ≤ M) (hp : a.Per univ) (hc : ∀ t, Continuous (a t)) :
    WS 0 0 univ (a • u) (frameCost E * M * A) := by
  refine ws_dom hu n ?_ ?_ (fun t => (hc t).smul (WS_apply hu trivial).continuous)
  · intro t x
    change ‖a t x • u t x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (h ..) (norm_nonneg _)
  · intro t ht x k
    exact congrArg₂ (fun (r : ℝ) (x : E) => r • x) (hp t ht x k) (WS_per hu t ht x k)

private lemma ws_spatial [RegAPI] {a : Ground ℝ} (hu : WS 0 0 univ u A)
    (du : u.Class 1 univ) (i : Fin 3)
    (n : 0 ≤ M) (h : ∀ t x, ‖a t x‖ ≤ M) (hp : a.Per univ) (da : a.Class 1 univ)
    (h' : ∀ t x, ‖a.dx i t x‖ ≤ M) :
    WS (-1) 0 univ (a • u.dx i) (2 * (frameCost E * M) * A) := by
  have b := ws_product hu n h hp (fun _ => (da.space trivial).continuous)
  have b' := ws_product hu n h'
    (fun _ ht => (hp _ ht).pd _) (fun _ => ((da.dx i).space trivial).continuous)
  have c : Ground.Class (a • u) 1 univ := fun t ht x =>
    (da t ht x).smul (du t ht x)
  have d := WS_dx (s := -1) (by simpa using b) c i
  have eq : a • u.dx i = (a • u).dx i - (a.dx i • u) := by
    funext t x
    change _ = pd i (a t • u t) x - pd i (a t) x • u t x
    rw [pd_smul ((da.space trivial).differentiable (by decide) x)
      ((du.space trivial).differentiable (by decide) x), add_sub_cancel_left]
    rfl
  rw [eq, two_mul, add_mul]
  exact WS_valid.sub d (WS_of_le b' (by norm_num) le_rfl)

private lemma ws_hess [RegAPI] (hu : Wave 1 univ u A) (du : u.Class 2 univ)
    {a : Ground ℝ} (ha : Iso 1 univ a M) (hp : a.Per univ) (da : a.Class 1 univ)
    (i j : Fin 4) :
    WS (-1) 0 univ (fun t x => a t x • (noTT (u.j2 t x)).2 i j) (2 * (frameCost E * M) * A) := by
  have hh (k : Fin 3) (j : Fin 4) :
      WS (-1) 0 univ (a • (u.derivSlice j).dx k) (2 * (frameCost E * M) * A) := by
    obtain ⟨c,f,g⟩ := Wave_iff.mp hu
    rw [sub_self] at g
    refine ws_spatial (WS_derivSlice (by rwa [zero_add]) g c _) (du.derivSlice j)
      k ha.1 (fun _ => Iso_eval ha trivial) hp da ?_
    rw [← derivSlice_succ]
    exact fun _ => Iso_eval (Iso_derivSlice ha da .univ _) trivial
  simp only [noTT_apply]
  cases i using Fin.cases with
  | succ i =>
    refine WS_congr (hh i j) fun t ht => funext fun x => ?_
    rw [ite_eq_right (by simp), du.hess ht, derivSlice_succ]
    rfl
  | zero =>
    cases j using Fin.cases with
    | succ j =>
      refine WS_congr (hh j 0) fun t ht => funext fun x => ?_
      rw [ite_eq_right (by simp), du.hess_symm ht x 0, du.hess ht, derivSlice_succ]
      rfl
    | zero =>
      simp only [and_self, ↓reduceIte, smul_zero]
      exact WS_valid.zero_of_nonneg (mul_nonneg
        (mul_nonneg zero_le_two (mul_nonneg (frameCost_nonneg E) ha.1)) hu.nonneg)

private lemma ws_box [RegAPI] (hu : Wave 1 univ u A) (du : u.Class 2 univ)
    {a : Ground (Mat 4 4)} (ha : Iso 1 univ a M) (hp : a.Per univ) (da : a.Class 1 univ) :
    WS (-1) 0 univ (fun t x => boxJet (a t x) (noTT (u.j2 t x)).2)
      ((4 * (4 * (2 * (frameCost E * M)))) * A) := by
  have h (i j : Fin 4) : Iso 1 univ (fun t x => a t x i j) M := by
    have hn : ‖cmatEntryL (𝕜 := ℝ) i j‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
        (Matrix.norm_entry_le_entrywise_sup_norm z).trans_eq (one_mul _).symm
    exact Iso_valid.mono (Iso_clm ha (cmatEntryL i j))
      ((mul_le_mul_of_nonneg_right hn ha.1).trans_eq (one_mul _))
  have k := WS_valid.sum fun i (_ : i ∈ Finset.univ) =>
    WS_valid.sum fun j (_ : j ∈ Finset.univ) =>
      ws_hess hu du (h i j)
        (fun _ ht => (hp _ ht).map (fun z => z i j))
        (fun t ht x => (da t ht x).cmat_entry i j)
        i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at k
  rw [mul_assoc 4, mul_assoc 4]
  refine WS_congr k fun t _ => funext fun x => ?_
  simp only [Finset.sum_apply, boxJet]

end

/-- Uniform low coefficient bounds needed for negative-order estimate. -/
structure Basic {I : Type} [Fintype I] (l : Ground (LC I ℝ)) (M : ℝ) : Prop where
  good : ∀ t x, (l t x).good
  per : l.Per univ
  reg : l.Class 1 univ
  bd : Iso 0 univ l M
  top : Iso 1 univ (principal l) M

section
variable {I : Type} [Fintype I]

variable (I) in
private def lowL : LC I ℝ →L[ℝ] Jet1 (I → ℝ) →L[ℝ] (I → ℝ) :=
  bundle₂ LC.lower LC.add_lower LC.smul_lower LC.lower_add LC.lower_smul

private lemma ws_lower [RegAPI] {l : Ground (LC I ℝ)} {v : Ground (I → ℝ)} {M : ℝ}
    (h : Basic l M) (hv : Wave 1 univ v A) :
    WS (-1) 0 univ (fun t x => (l t x).lower (v.j1 t x))
      (frameCost (Jet1 (I → ℝ)) * (‖lowL I‖ * M) * A) := by
  have j : WS 0 0 univ v.j1 A := by
    obtain ⟨c,f,g⟩ := Wave_iff.mp hv
    rw [sub_self] at g
    exact WS_j1 (by rwa [zero_add]) g c
  refine WS_of_le (ws_dom j (mul_nonneg (norm_nonneg (lowL I)) h.bd.1) ?_ ?_ ?_) (by norm_num) le_rfl
  · intro t x
    exact ((lowL I).le_opNorm₂ (l t x) (v.j1 t x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Iso_eval h.bd trivial x)
        (norm_nonneg _)) (norm_nonneg _))
  · exact fun t ht x k => congrArg₂ LC.lower (h.per t ht x k) (WS_per j t ht x k)
  · exact fun _ => ((lowL I).continuous.comp (h.reg.space trivial).continuous).clm_apply
      (WS_apply j trivial).continuous

/-- Acceleration minus residual, bounded on the torus. -/
theorem accel_bound [RegAPI] (M : ℝ) :
    ∃ C > 0, ∀ (l : Ground (LC I ℝ)) (v : Ground (I → ℝ)) A,
      Basic l M → Wave 1 univ v A → v.Class 2 univ →
      WS (-1) 0 univ (v.dt.dt - hit l v) (C * A) := by
  let X := 4 * (4 * (2 * (frameCost (I → ℝ) * M)))
  let Y := frameCost (Jet1 (I → ℝ)) * (‖lowL I‖ * M)
  refine ⟨max (X + Y) 1, one_pos.trans_le (le_max_right ..), fun l v A h hv dv => ?_⟩
  refine WS_valid.mono ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) hv.nonneg)
  rw [add_mul]
  have box := ws_box hv dv h.top (fun _ ht => (h.per _ ht).map LC.a)
    (fun t ht x => (h.reg t ht x).fst)
  refine WS_congr (WS_valid.add box (ws_lower h hv)) fun t ht => funext fun x => ?_
  have eq := LC.resid_noTT (l t x) (v.j2 t x)
  rw [dv.hess_tt ht, (h.good t x).2, neg_one_smul] at eq
  apply neg_injective
  change (l t x).resid (noTT (v.j2 t x)) = -(v.dt.dt t x - (l t x).resid (v.j2 t x))
  rw [eq]
  abel

end

/-! ## Absorption -/

private lemma lower_phase [RegAPI] (dv : u.Class 2 univ)
    (h : Wave 1 univ u B) (low : WS 0 0 univ u A) (hab : A ≤ B)
    (acc : WS (-1) 0 univ u.dt.dt B) :
    Wave 0 univ u ((interpC 2 + 1) * (√A * √B)) := by
  obtain ⟨c,f,g⟩ := Wave_iff.mp h
  have w2 : WS (-1) 2 univ u B :=
    (WS_dt_iff c .univ).mpr
      ⟨WS_of_le f (by norm_num) le_rfl, (WS_dt_iff dv.dt .univ).mpr
        ⟨WS_of_le g (by norm_num) le_rfl, acc⟩⟩
  have w0 : WS (-1) 0 univ u A := WS_of_le low (by norm_num) le_rfl
  have w1 := (torGauge_valid _).cube_interpolate (n := 2) (k := 1) (θ := 1/2) w0 w2
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at w1
  rw [Wave_iff, zero_sub]
  refine ⟨c, WS_valid.mono low ?_, ((WS_dt_iff c .univ).mp w1).2⟩
  exact (Real.mul_self_sqrt low.1).symm.trans_le
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg A)).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (interpC_pos 2).le)))

/-- Eliminate low velocity using an acceleration bound. -/
theorem absorb_phase [RegAPI] {M K : ℝ} (m : 0 ≤ M) (k : 1 ≤ K) :
    ∃ C > 0, ∀ (u : Ground E) A, (Wave 1 univ).mem u → u.Class 2 univ →
      WS 0 0 univ u A →
      (∀ B, A ≤ B → Wave 1 univ u B → WS (-1) 0 univ u.dt.dt (K * B)) →
      (∀ B, Wave 0 univ u B → Wave 1 univ u (M * (A + B))) →
      Wave 1 univ u (C * A) := by
  let c := M * (1 + (interpC 2 + 1) * √K)
  refine ⟨max (c^2) 1, one_pos.trans_le (le_max_right ..), fun u A mem dv low acc weak => ?_⟩
  let B := (Wave 1 univ).norm u
  have init : Wave 1 univ u B := Wave_valid.self mem
  refine Wave_valid.mono init ?_
  rcases le_or_gt B A with h | h
  · exact h.trans (le_mul_of_one_le_left low.1 (le_max_right ..))
  have hk := le_mul_of_one_le_left init.nonneg k
  have vel := lower_phase dv (Wave_valid.mono init hk) low (h.le.trans hk) (acc B h.le init)
  have a : A ≤ √A * √B := (Real.mul_self_sqrt low.1).symm.trans_le
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.le) (Real.sqrt_nonneg A))
  have ineq : B ≤ c * √A * √B := by
    refine (Wave_valid.norm_le (weak _ vel)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a _) m).trans_eq ?_)
    rw [Real.sqrt_mul (by positivity)]
    unfold c
    ring
  have sq := pow_le_pow_left₀ init.nonneg ineq 2
  rw [mul_pow, mul_pow, Real.sq_sqrt low.1, Real.sq_sqrt init.nonneg, pow_two B] at sq
  exact (le_of_mul_le_mul_right sq (low.1.trans_lt h)).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) low.1)

/-! ## Local Sobolev on the center slices

For estimates from jets controlled in slice L² we can stay in the
chamber all the way to the pointwise conclusion. Expand along segments
to nearby points and average.
-/

private lemma segment_aux (F : ℕ → ℝ → E) {b : ℝ → ℝ}
    (dF : ∀ i < 4, ∀ t, HasDerivAt (F i) (F (i+1) t) t)
    (cF : Continuous (F 4)) (hb : ∀ i ≤ 4, ∀ t, ‖F i t‖ ≤ b t)
    (cb : Continuous b) :
    ‖F 0 0‖ ≤ 4 * b 1 + ∫ t in Icc (0 : ℝ) 1, t^3 * b t := by
  let p t := F 0 t - t • F 1 t + (t^2/2) • F 2 t - (t^3/6) • F 3 t
  let q t := -(t^3/6) • F 4 t
  have dp (t) : HasDerivAt p (q t) t := by
    convert! (((dF 0 (by decide) t).sub
      ((hasDerivAt_id' t).smul (dF 1 (by decide) t))).add
      (((hasDerivAt_pow 2 t).div_const 2).smul (dF 2 (by decide) t))).sub
      (((hasDerivAt_pow 3 t).div_const 6).smul (dF 3 (by decide) t)) using 1
    dsimp [q]
    module
  have h1 : ‖p 1‖ ≤ 4 * b 1 := by
    have mul (r : ℝ) (hr : |r| ≤ 1) (i) (hi : i ≤ 4) : ‖r • F i 1‖ ≤ b 1 := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (hb i hi _)
    rw [show 4 * b 1 = b 1 + b 1 + b 1 + b 1 by ring]
    exact (norm_sub_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add
        ((norm_sub_le ..).trans (add_le_add (hb 0 (by decide) _) (mul _ (by norm_num) _ (by decide))))
        (mul _ (by norm_num) _ (by decide))))
      (mul _ (by norm_num) _ (by decide)))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← show p 0 = F 0 0 by simp [p],
    ← sub_sub_cancel (p 1) (p 0),
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dp t)
      (Continuous.intervalIntegrable (by unfold q; fun_prop) _ _)]
  refine (norm_sub_le ..).trans (add_le_add h1
    (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun t ht => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)))
  have ht3 := pow_nonneg ht.1.le 3
  unfold q
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (div_le_self ht3 (by norm_num)) (hb _ le_rfl _) (norm_nonneg _) ht3

private lemma segment {z : ℝ → V 4} {w : V 4} (dz : ∀ t, HasDerivAt z w t) (hw : ‖w‖ ≤ 1)
    {f : V 4 → E} (hf : ContDiff ℝ 4 f) :
    ‖f (z 0)‖ ≤ 4 * jnorm 4 f (z 1) + ∫ r in Icc (0 : ℝ) 1, r^3 * jnorm 4 f (z r) := by
  let F (i : ℕ) r := iteratedFDeriv ℝ i f (z r) (fun _ => w)
  let ev (i : ℕ) := ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => V 4) E (fun _ => w)
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (dz t).continuousAt
  rw [← show F 0 0 = _ from iteratedFDeriv_zero_apply ..]
  refine segment_aux F (b := fun r => jnorm 4 f (z r)) ?_
    ((ev 4).continuous.comp ((hf.continuous_iteratedFDeriv (by decide)).comp cz))
    ?_ (hf.continuous_jnorm.comp cz)
  · intro i hi t
    unfold F
    rw [iteratedFDeriv_succ_apply_left]
    exact (ev i).hasFDerivAt.comp_hasDerivAt t
      (((hf.differentiable_iteratedFDeriv (m := i) (by exact_mod_cast hi) _).hasFDerivAt).comp_hasDerivAt
        t (dz t))
  · intro i hi t
    refine (ContinuousMultilinearMap.le_opNorm ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (iteratedFDeriv_le_jnorm hi))
    simpa using pow_le_one₀ (norm_nonneg _) hw (n := i)

open AffineMap
open scoped Pointwise in
private lemma average_step {S : Set (V 3)} {x} (cv : Convex ℝ S) (hx : x ∈ S)
    {g : V 3 → ℝ} (hg : IntegrableOn g S) (pos : ∀ y, 0 ≤ g y) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ y in S, r ^ 3 * g (lineMap x y r) ≤ ∫ y in S, g y := by
  rw [integral_const_mul]
  rcases hr.1.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide), zero_mul]
    exact integral_nonneg pos
  let a := (1-r) • x
  simp only [lineMap_apply_module]
  change r^3 * (∫ y in S, (fun z => g (a + z)) (r • y)) ≤ _
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => g (a + z)) S h,
    show Module.finrank ℝ (V 3) = 3 by simp [V], smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity),
    ← (measurePreserving_add_left volume a).setIntegral_image_emb
      (Homeomorph.addLeft a).measurableEmbedding g]
  refine setIntegral_mono_set hg (.of_forall pos) (.of_forall ?_)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact cv hx hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel ..)

lemma chamber_cv : Convex ℝ d.center := by
  intro x hx y hy a b ha hb e
  refine (rad_add_le ..).trans_lt ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact convex_Iio d.R (show rad x ∈ Iio _ from hx) (show rad y ∈ Iio _ from hy) ha hb e

lemma flux_finite (d : Deck) : IsFiniteMeasure (volume.restrict d.center) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    apply lt_of_le_of_lt _ ((isCompact_rad_le d.R (n := 3)).measure_lt_top (μ := volume))
    exact measure_mono fun y h => (show rad y < d.R from h).le⟩

private lemma width_tx (hd : d.Firm q b) {x y : V 3} (hx : x ∈ d.center) (hy : y ∈ d.center) :
    ‖tx 0 (y-x)‖ ≤ 1 := by
  have h (a : V 3) (ha : a ∈ d.center) : ‖a‖ ≤ 1/2 := by simpa using hd.center_sub ha
  have h1 := (norm_sub_le y x).trans ((add_le_add (h _ hy) (h _ hx)).trans_eq (add_halves _))
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  cases i using Fin.cases with
  | zero => simp
  | succ i => simpa using (norm_le_pi_norm _ i).trans h1

private lemma average (hd : d.Firm q b) {x} (hx : x ∈ d.center)
    {g : V 3 → ℝ} (gc : Continuous g) (gn : ∀ y, 0 ≤ g y)
    (h : ∀ y ∈ d.center, A ≤ 4 * g y +
      ∫ r in Icc (0 : ℝ) 1, r^3 * g (lineMap x y r)) :
    (volume.restrict d.center).real univ * A ≤ 5 * ∫ y in d.center, g y := by
  let μ := volume.restrict d.center
  have : IsFiniteMeasure μ := flux_finite d
  let ν := volume.restrict (Icc (0 : ℝ) 1)
  let p y r := r^3 * g (lineMap x y r)
  have gi : Integrable g μ :=
    (gc.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set hd.center_sub
  have pi : Integrable (Function.uncurry p) (μ.prod ν) := by
    have pc : Continuous (Function.uncurry p) := by
      simp only [p, lineMap_apply_module]
      fun_prop
    rw [Measure.prod_restrict]
    exact (pc.continuousOn.integrableOn_compact
      ((isCompact_closedBall ..).prod isCompact_Icc)).mono_set
        (prod_mono hd.center_sub (Subset.refl _))
  have tail : ∫ y, ∫ r, p y r ∂ν ∂μ ≤ ∫ y, g y ∂μ := by
    rw [integral_integral_swap pi]
    calc
      _ ≤ ∫ _r, (∫ y, g y ∂μ) ∂ν := integral_mono_ae pi.integral_prod_right (integrable_const _)
        ((ae_restrict_mem measurableSet_Icc).mono fun _ hr => average_step chamber_cv hx gi gn hr)
      _ = _ := by simp [ν]
  have avg : ∫ _y, A ∂μ ≤ ∫ y, 4 * g y + (∫ r, p y r ∂ν) ∂μ :=
    integral_mono_ae (integrable_const _) ((gi.const_mul _).add pi.integral_prod_left)
      ((ae_restrict_mem (isOpen_lt continuous_rad continuous_const).measurableSet).mono h)
  have ti : Integrable (fun y => ∫ r, p y r ∂ν) μ := pi.integral_prod_left
  rw [integral_const, integral_add (gi.const_mul _) ti, integral_const_mul] at avg
  exact avg.trans ((add_le_add le_rfl tail).trans_eq (show 4 * (∫ y, g y ∂μ) + (∫ y, g y ∂μ) =
    5 * (∫ y, g y ∂μ) by ring))

lemma sob_center (hd : d.Firm q b) :
    ∃ C > 0, ∀ (f : V 4 → E) (t : ℝ) B, ContDiff ℝ 4 f →
      (L2 (volume.restrict d.center)) (fun y => jnorm 4 f (tx t y)) B →
      ∀ x ∈ d.center, ‖f (tx t x)‖ ≤ C * B := by
  let μ := volume.restrict d.center
  have : IsFiniteMeasure μ := flux_finite d
  have vol : 0 < μ.real univ := by
    rw [Measure.real_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [Measure.restrict_apply_univ]
    exact ((isOpen_lt continuous_rad continuous_const).measure_pos volume
      ⟨0, by simpa using lt_of_lt_of_le (by norm_num) hd.radius.1⟩).ne'
  refine ⟨(μ.real univ)⁻¹ * (5 * √(μ.real univ)), by positivity, ?_⟩
  intro f t B hf hb x hx
  let g (y : V 3) := jnorm 4 f (tx t y)
  have gc : Continuous g :=
    hf.continuous_jnorm.comp ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id'))
  rw [mul_assoc, mul_assoc, le_inv_mul_iff₀ vol]
  change L2 μ g B at hb
  refine (average hd hx gc (fun _ => jnorm_nonneg ..) ?_).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb.lto1.lintegral) (by norm_num))
  intro y hy
  simpa only [lineMap_apply_zero, lineMap_apply_one] using segment
    (z := fun r => tx t (lineMap x y r)) (fun _ => (txCLE 3).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const (_:ℝ) t).prodMk hasDerivAt_lineMap)) (width_tx hd hx hy) hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
