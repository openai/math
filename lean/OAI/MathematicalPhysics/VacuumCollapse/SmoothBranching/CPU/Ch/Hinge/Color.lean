module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.NSP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.MeasureTheory.Group.Integral

/-!
# Frequency ceilings

A low-frequency solution may cover a broad spectrum; "low" here is a
derivative ceiling at one fixed frequency power. For compactly supported
fields of some finite power type this ceiling can be tested by negligibility
above it in the ordinary Fourier transform (`Low.cut`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll RealArith Ultra.Grow

open Filter Set Topology MeasureTheory
open Ultra Param EAlg Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped Tree.Fast FastInstances.Normed
local notation "X" => V 4
local notation "Y" => V 3
local notation "U" => Ten ℂ

sb_fix_matrix

open Micro (ft)

variable {n : ℕ}

section
variable {A : Type} [NormedAddCommGroup A]

private lemma pop_aux : ∃ C : ℝ, ∀ f : V n → A, ∃ k,
    ∫ q, ‖f q‖ ≤ C * (Micro.brk k ^ (n+1) * ‖f k‖) := by
  let w := fun q : V n => Micro.brk q ^ (n+1)
  have p q : 0 < w q := pow_pos (Micro.brk_pos _) _
  let C := ∫ q, (w q)⁻¹
  have c : 0 ≤ C := integral_nonneg fun q => inv_nonneg.2 (p q).le
  refine ⟨C+1, fun f => ?_⟩
  let D := ∫ q, ‖f q‖
  by_contra! h
  have m (k) := (lt_div_iff₀' (show 0 < C+1 by positivity)).mpr (h k)
  have d : 0 < D / (C+1) := lt_of_le_of_lt
    (mul_nonneg (p 0).le (norm_nonneg (f 0))) (m 0)
  apply lt_irrefl D
  calc D
    _ ≤ ∫ q, D / (C+1) * (w q)⁻¹ := by
      have g : Integrable (fun q => (w q)⁻¹) :=
        Micro.integrable_brk_inv_pow (by simp)
      exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        (g.const_mul _) (.of_forall fun q => (le_mul_inv_iff₀' (p q)).mpr (m q).le)
    _ = D / (C+1) * C := integral_const_mul ..
    _ < D / (C+1) * (C+1) := mul_lt_mul_of_pos_left (lt_add_one _) d
    _ = D := div_mul_cancel₀ _ (by positivity)

lemma pop_weight {u : Budget} (f : Hy (V n → A)) (z : Hy (V n)) :
    ∃ k : Hy (V n), (∫ q, ‖f q‖) ≲[u] max 1 ‖k-z‖ ^ (n+1) * ‖f k‖ := by
  obtain ⟨C,h⟩ := pop_aux (n := n) (A := A)
  obtain ⟨k,m⟩ := ev_exists.mp (.of_forall (h (fun q => f (q+z))))
  have m : Ev ((∫ q, ‖f q‖) ≤ C * (Micro.brk k ^ (n+1) * ‖f (k+z)‖)) := by
    filter_upwards [m] with _ e
    rw [← integral_add_right_eq_self _ z]
    exact e
  refine ⟨k+z, Budget.Bound.trans (.of_le
    (.of_forall (integral_nonneg fun _ => norm_nonneg _)) m) ?_⟩
  simp only [add_sub_cancel_right]
  have b : Micro.brk k ≲[u] max 1 ‖k‖ :=
    Budget.Bound.trans (.of_le (.of_forall (Micro.brk_pos _).le)
      (.of_forall (Micro.brk_le k))) (.add
        (.of_le (.of_forall zero_le_one) (.of_forall (le_max_left ..)))
        (.mul_left (.const _) (.of_le (.of_forall (norm_nonneg _))
          (.of_forall (le_max_right ..)))))
  exact .mul_left (.const _) ((b.pow _).mul .rfl)

end

def Tucked {A : Type} [Zero A] (f : Hy (V n → A)) : Prop :=
  ∃ z : Hy (V n), Ev (∀ x, 1 < ‖x-z‖ → f x = 0)

namespace Tucked

variable {A : Type} [NormedAddCommGroup A] {f : Hy (V n → A)}

lemma pop {u : Budget} (h : Tucked f) :
    ∃ k : Hy (V n), (∫ q, ‖f q‖) ≲[u] ‖f k‖ := by
  obtain ⟨z,h⟩ := h
  obtain ⟨k,b⟩ := pop_weight (u := u) f z
  refine ⟨k, b.trans (.of_ev_eq ?_)⟩
  filter_upwards [h] with _ h
  rcases le_or_gt ‖k-z‖ 1 with a|a
  · rw [max_eq_left a, one_pow, one_mul]
  · rw [h _ a, norm_zero, mul_zero]

lemma compact (h : Tucked f) : Ev (HasCompactSupport f) := by
  obtain ⟨z,h⟩ := h
  exact h.mono fun h => HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall z 1)
    (fun x hx => Metric.mem_closedBall.mpr (le_of_not_gt fun e => hx (h _ (dist_eq_norm x z ▸ e))))

lemma integrable (h : Tucked f) (c : Ev (Continuous f)) : Ev (Integrable f) :=
  filter_all _ => (¡c).integrable_of_hasCompactSupport ¡h.compact

lemma pop_ft [NormedSpace ℂ A] {u : Budget} (h : Tucked f) (k : Hy (V n)) :
    ∃ x : Hy (V n), ‖ft f k‖ ≲[u] ‖f x‖ :=
  let ⟨x,b⟩ := h.pop (u := u)
  ⟨x, Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (Micro.norm_ft_le f k))) b⟩

protected lemma pds [NormedSpace ℝ A] (h : Tucked f) (l : Hy (List (Fin n))) :
    Tucked (pds l f) := by
  obtain ⟨z,h⟩ := h
  refine ⟨z, ?_⟩
  filter_upwards [h] with _ h
  intro x e
  refine image_eq_zero_of_notMem_tsupport
    (mt (fun h => Micro.tsupport_pds l h) ?_)
  exact notMem_tsupport_iff_eventuallyEq.mpr
    (((continuous_id'.sub continuous_const).norm.continuousAt.eventually
      (lt_mem_nhds e)).mono (fun x e => h x e))

end Tucked

private lemma freq_word (m : ℕ) (k : V n) :
    ∃ l : List (Fin n), l.length ≤ m ∧
      ‖Micro.freqMon Complex.I l k‖ = max 1 ‖k‖ ^ m := by
  rcases le_or_gt ‖k‖ 1 with h|h
  · exact ⟨[],Nat.zero_le _,by simp [max_eq_left h,Micro.freqMon_nil]⟩
  have q := lt_irrefl ‖k‖
  rw [pi_norm_lt_iff (one_pos.trans h)] at q
  obtain ⟨i,b⟩ := not_forall.mp q
  refine ⟨List.replicate m i, (List.length_replicate ..).le, ?_⟩
  rw [max_eq_right h.le, le_antisymm (not_lt.mp b) (norm_le_pi_norm _ i)]
  simp [Micro.freqMon]

private lemma freqMon_le (k : V n) (l : List (Fin n)) :
    ‖Micro.freqMon Complex.I l k‖ ≤ max 1 ‖k‖ ^ l.length := by
  induction l with
  | nil => rw [Micro.freqMon_nil, norm_one, List.length_nil, pow_zero]
  | cons i l ih =>
    rw [Micro.freqMon_cons, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, List.length_cons, pow_succ']
    exact mul_le_mul ((norm_le_pi_norm k i).trans (le_max_right ..))
      ih (norm_nonneg _) (by positivity)

section
variable [Scale] [Fact Scale.Ok] {p q d : Hy ℝ} {f : Hy (V n → U)}

lemma ft_decay (box : Tucked f) (hf : ∀ x : Hy (V n), Typed p d f x)
    (hp : Ev (0 ≤ p)) (k : Hy (V n)) {m : Hy ℕ} (sm : Std YY m) :
    max 1 ‖k‖ ^ m * ‖ft f k‖ ≲[sub] hh ^ (d - m * p) := by
  obtain ⟨l,w⟩ := ev_exists.mp (.of_forall (freq_word m k))
  obtain ⟨x,a⟩ := (box.pds l).pop_ft (u := sub) k
  have cd : Ev (ContDiff ℝ m f) :=
    (ev_forall.mpr fun x => ((hf x).jet sm).cd).mono fun e => contDiff_iff_contDiffAt.mpr e
  refine Budget.Bound.trans (.of_ev_eq ?_) (a.trans ((((hf x).jet sm).val_pds
    (w.mono (·.1))).trans (scaleOk.rpow_le ?_)))
  · filter_upwards [w,cd,box.compact] with _ h c b
    rw [Micro.ft_pds c b _ h.1, norm_smul, h.2]
  · exact filter_all _ => sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (¡w).1) ¡hp) _

lemma Low.ft_cap (hf : Low p f) (box : Tucked f) (hp : Ev (0 ≤ p))
    {k : Hy (V n)} (h : 1 ≲[powb] ‖ft f k‖) :
    max 1 ‖k‖ ≲[sub] hh ^ (-p) := by
  obtain ⟨d,sd,q⟩ := hf
  by_contra e
  have g : 1 ≺[sub] max 1 ‖k‖ / hh ^ (-p) := by ugrow [e,scaleOk.rpow_pos (-p)]
  refine scaleOk.negligible_of_rapid g (scaleOk.powb_rpow sd).1 ?_ h
  intro m sm
  refine (Budget.Bound.trans (.of_ev_eq ?_) ((ft_decay box q hp k sm).mul
    (Budget.Bound.rfl (x := hh ^ (p * m))))).trans (.of_ev_eq ?_)
  · filter_upwards [scaleOk.pos] with _ h
    rw [Real.rpow_neg h.le, div_inv_eq_mul, abs_of_pos (by positivity),
      mul_pow, Real.rpow_mul_natCast h.le, ← mul_assoc, mul_comm ‖_‖]
  · filter_upwards [scaleOk.pos] with _ h
    rw [← Real.rpow_add h, mul_comm p, sub_add_cancel]

lemma Low.ft_ceiling (hf : Low p f) (box : Tucked f)
    (sp : Std YY p) (hp : Ev (0 ≤ p)) {k : Hy (V n)} {e : Hy ℝ}
    (freq : Freq k e) (h : 1 ≲[powb] ‖ft f k‖) :
    Ev (e ≤ p) :=
  (freq.bound_iff scaleOk sp hp).mp (Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_right ..))) (hf.ft_cap box hp h))

lemma Low.ft_freq (hf : Low p f) (box : Tucked f)
    (sp : Std YY p) (hp : Ev (0 ≤ p)) {k : Hy (V n)}
    (h : 1 ≲[powb] ‖ft f k‖) :
    ∃ e : Hy ℝ, Freq k e :=
  Freq.exists scaleOk (Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_right ..)))
    (((hf.ft_cap box hp h).mono sub_le_powb).trans (scaleOk.powb_rpow (sp.map _)).1))

lemma Low.unweight (hf : Low p f) (box : Tucked f)
    (sp : Std YY p) (hp : Ev (0 ≤ p)) {k : Hy (V n)} {m : Hy ℕ} (sm : Std YY m)
    (h : 1 ≲[powb] max 1 ‖k‖ ^ m * ‖ft f k‖) :
    1 ≲[powb] ‖ft f k‖ := by
  obtain ⟨d,sd,a⟩ := hf
  have b := (ft_decay box a hp k (sm.map (· + 1))).mono sub_le_powb
  have c := b.trans (scaleOk.powb_rpow (sd.map₂ (sm.map₂ sp (fun m p => ((m+1 : ℕ) : ℝ) * p)) (· - ·))).1
  simp only [pow_succ] at c
  have k0 : max 1 ‖k‖ ≲[powb] 1 := by ugrow [h,c]
  have km := k0.pow_of_closed (powb_powers sm)
  simp only [one_pow] at km
  exact h.trans (km.mul_left .rfl)

lemma Low.moderate_ft (hf : Low p f) (box : Tucked f)
    (k : Hy (V n)) : ‖ft f k‖ ≲[powb] 1 :=
  let ⟨x,b⟩ := box.pop_ft k
  b.trans (hf.moderate x)

/-- Frequency criterion for a ceiling sharper than an a priori ceiling.
Only frequencies with standard exponents need to be considered. -/
theorem Low.cut (hf : Low p f) (box : Tucked f) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (sq : Std YY q)
    (cut : ∀ k : Hy (V n), ∀ e : Hy ℝ, Freq k e → 1 ≲[powb] ‖ft f k‖ → Ev (e ≤ q)) :
    Low q f := by
  obtain ⟨d,sd,b⟩ := hf
  have hf : Low p f := ⟨d,sd,b⟩
  have cap (k : Hy (V n)) {m : Hy ℕ} (sm : Std YY m) :
      max 1 ‖k‖ ^ m * ‖ft f k‖ ≲[sub] hh ^ (d - m * q) := by
    by_cases h : 1 ≲[powb] max 1 ‖k‖ ^ m * ‖ft f k‖
    · have a := hf.unweight box sp hp sm h
      obtain ⟨e,freq⟩ := hf.ft_freq box sp hp a
      have c := freq.same.1.trans
        (scaleOk.rpow_le ((cut k e freq a).mono neg_le_neg))
      obtain ⟨x,g⟩ := box.pop_ft (u := sub) k
      have c' : max 1 ‖k‖ ≲[sub] hh ^ (-q) :=
        Budget.Bound.trans (.of_le (.of_forall (by intro; positivity))
          (.of_forall (max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right
            zero_le_one)))) c
      refine ((c'.pow_of_closed (sub_powers sm)).mul (g.trans (b x).val)).trans (.of_ev_eq ?_)
      filter_upwards [scaleOk.pos] with _ h
      rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_add h, neg_mul, mul_comm q,
        neg_add_eq_sub]
    · exact scaleOk.negl_iff.mp h _ (sd.map₂ (sm.map₂ sq (fun m q => m * q)) (· - ·))
  refine ⟨d - ((n+1 : ℕ) : ℝ) * q, sd.map₂ sq (fun d q => d - ((n+1 : ℕ) : ℝ) * q),
     fun x m sm =>
    Jet.of_pds sm ((b x).jet sm).cd ?_⟩
  intro l hl
  obtain ⟨k,a⟩ := pop_weight (u := sub) (fun k =>
    Micro.freqMon Complex.I l k • ft f k) 0
  simp only [sub_zero] at a
  have j := cap k ((sm.of_le hl).map (n+1 + ·))
  refine (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) a).trans
    (Budget.Bound.trans (.of_le (.of_forall (by intro; positivity)) ?_)
      (j.trans (.of_ev_eq ?_)))
  · have cd := hf.cd (sm.map (· + Fintype.card (Fin n) + 1))
    filter_upwards [cd,box.compact,hl] with _ c b h
    rw [← Micro.ift_freqMon_ft c b l (Nat.lt_succ_of_le (Nat.add_le_add_right h _))]
    exact Micro.norm_ift_le _ _
  · apply Ev.of_forall
    intro
    rw [pow_add _ (n+1),mul_assoc,norm_smul]
    gcongr
    exact freqMon_le _ _
  · exact .of_forall (by intro; rw [Nat.cast_add (n+1),add_mul,sub_add_eq_sub_sub])

end

/-! ## Slicing -/

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

private lemma interval_point (f : ℝ → A) {s t : ℝ} (le : s ≤ t) :
    ∃ r ∈ Icc s t, ‖∫ q in s..t, f q‖ ≤ ‖f r‖ * (|t-s| + 1) := by
  by_contra! h
  let c := ‖∫ q in s..t, f q‖ / (|t-s| + 1)
  have b r hr : ‖f r‖ < c := (lt_div_iff₀ (by positivity)).mpr (h r hr)
  have hp := lt_of_le_of_lt (norm_nonneg _) (b s (left_mem_Icc.mpr le))
  refine not_lt.mpr (intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
    (a := s) (b := t) (C := c) ?_) ?_
  · rw [uIoc_of_le le]
    exact fun x hx => (b x ⟨hx.1.le,hx.2⟩).le
  · exact (mul_lt_mul_of_pos_left (lt_add_one _) hp).trans_eq
      (div_mul_cancel₀ _ (by positivity))

lemma pop_interval {u : Budget} {s t : Hy ℝ} (le : Ev (s ≤ t))
    (dur : t - s ≲[u] 1) (f : Hy (ℝ → A)) :
    ∃ r : Hy ℝ, Ev (r ∈ Icc s t) ∧ ‖∫ q in s..t, f q‖ ≲[u] ‖f r‖ := by
  obtain ⟨r,h⟩ := ev_exists.mp (le.mono (interval_point f))
  exact ⟨r,h.mono (·.1),Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (h.mono (·.2))) (by ugrow [dur])⟩

end

lemma tx_dot (q : X) (r : ℝ) (x : Y) :
    q ⬝ᵥ tx r x = q 0 * r + sp q ⬝ᵥ x := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp [dotProduct,sp_apply]

lemma ft_slice {f : CFld} (hi : Integrable f) {s t : ℝ} (le : s ≤ t)
    (supp : ∀ z, z 0 ∉ Ioo s t → f z = 0) (q : X) :
    ft f q = ∫ r in s..t, Micro.cis (-(q 0 * r)) • ft (sliceAt f r) (sp q) := by
  simp only [Micro.ft]
  rw [integral_tx (Micro.integrable_ft_integrand hi q),
    intervalIntegral.integral_of_le le]
  simp_rw [tx_dot, neg_add, Micro.cis_add, mul_smul, integral_smul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro r hr
  have h (x) : f (tx r x) = 0 := supp _ (fun e => hr ⟨e.1,e.2.le⟩)
  simp only [h,smul_zero, integral_zero]

lemma ft_star (f : V n → U) (q : V n) :
    ft (star f) q = star (ft f (-q)) := by
  simp only [Micro.ft, neg_dotProduct, neg_neg,Pi.star_apply]
  have h x : Micro.cis (-(q ⬝ᵥ x)) • star (f x) =
      (starL' ℝ) (Micro.cis (q ⬝ᵥ x) • f x) := by
    change _ = star _
    rw [star_smul, Complex.star_def, Micro.conj_cis]
  simp_rw [h]
  exact (starL' ℝ).integral_comp_comm _

/-! ## Spacetime patches -/

private lemma fixed_smooth [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hc : HasCompactSupport f) (h : ContDiff ℝ ∞ f) (z : Hy E) :
    Typed 0 0 f z := by
  choose C b using fun j : ℕ => (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (h.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  intro m sm
  refine ⟨.of_forall ((h.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),fun i hi => ?_⟩
  simp only [mul_zero, sub_zero, Real.rpow_zero]
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (b i z)))
    (sub.bound_one.mpr (((sm.of_le hi).map C).subpow_ok _))

lemma typed_bump [Scale] (f : ContDiffBump (0 : V n)) (z : Hy (V n)) :
    Typed 0 0 f z :=
  fixed_smooth f.hasCompactSupport f.contDiff z

def tin : ℝ := 0.01 * b

lemma tin_pos : 0 < tin := by unfold tin b; norm_num
lemma tin_lt : tin < floorRate := by unfold tin floorRate b; norm_num

def bead : ContDiffBump (0 : X) := ⟨1/2, 1, by norm_num, by norm_num⟩

section
variable [Scale] [Fact Scale.Ok] [Kit]

def mid : Hy (ℝ → ℝ) := fun t => t + studio.step / 8

def patch : Hy (ℝ → Y → X → ℝ) :=
  fun t x z => bead (hh ^ (-tin) • (z - tx (mid t) x))

def patchOf : Hy (ℝ → Y → CFld → CFld) :=
  fun t x u z => patch t x z • u z

lemma mid_mem (t : Hy ℝ) : Ev (mid t ∈ ahead t) :=
  prism.step_pos.mono fun h => by unfold mid; exact ⟨by rarith [h], by rarith [h]⟩

variable (t : Hy ℝ) (x : Hy Y)

lemma typed_patch (z : Hy X) : Typed tin 0 (patch t x) z := by
  have a := (typed_bump bead _).zoom_shift (x := 0) (q := -tin)
    (y := -(tx (mid t) x) + z)
  simpa only [zero_add,neg_add_eq_sub,zero_sub,neg_neg] using! a.shift

lemma patch_center (u : Hy CFld) :
    Ev (patchOf t x u =ᶠ[𝓝 (tx (mid t) x)] u) := by
  apply Ev.of_forall
  intro
  have c : Tendsto (fun z => hh ^ (-tin) • (z - tx (mid t) x))
      (𝓝 (tx (mid t) x)) (𝓝 0) := by
    have h : Continuous (fun z => hh ^ (-tin) • (z - tx (mid t) x)) :=
      by fun_prop
    simpa only [sub_self, smul_zero] using h.tendsto (tx (mid t) x)
  refine Eventually.mono (c.eventually_mem (Metric.closedBall_mem_nhds _ bead.rIn_pos)) ?_
  intro z h
  rw [patchOf, patch, bead.one_of_mem_closedBall h, one_smul]

lemma patch_out :
    Ev (∀ z, hh ^ tin < ‖z - tx (mid t) x‖ → patch t x z = 0) := by
  filter_upwards [scaleOk.pos] with _ h z e
  apply bead.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg h.le _),
    Real.rpow_neg h.le]
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos h _)).mpr (by simpa [bead] using e.le)

omit [Kit] in
lemma tin_small : hh ^ tin ≺[Budget.level YY] 1 :=
  fun h => scaleOk.strict_rpow (.const _) (.of_forall tin_pos) (h.mono level_le_sub)

omit [Kit] in
lemma tin_bound : Ev (hh ^ tin < 1) := by ugrow [tin_small]

lemma patch_inner :
    Ev (∀ z, ‖z - tx (mid t) x‖ ≤ hh ^ tin → z 0 ∈ Ioo t (t + studio.step/4)) := by
  have a : studio.step⁻¹ ≲[sub] 1 :=
    sub.bound_one.mpr ((prism.step_std.map _).subpow_ok _)
  have b : Ev (hh ^ tin < studio.step / 8) := by
    ugrow [a,prism.step_pos,scaleOk.strict_rpow (.const _) (.of_forall tin_pos)]
  filter_upwards [b] with _ h z e
  have g : |z 0 - (t + studio.step / 8)| < studio.step / 8 :=
    lt_of_le_of_lt (norm_le_pi_norm (z - tx (mid t) x) 0) (e.trans_lt h)
  exact ⟨by rarith [(abs_lt.mp g).1], by rarith [(abs_lt.mp g).2]⟩

lemma patch_time :
    Ev (∀ z, z 0 ∉ Ioo t (t + studio.step/4) → patch t x z = 0) :=
  filter_all _ => fun z h => (¡(patch_out t x)) z (lt_of_not_ge fun e =>
    h ((¡(patch_inner t x)) z e))

lemma patch_box (u : Hy CFld) : Tucked (patchOf t x u) := by
  refine ⟨tx (mid t) x, ?_⟩
  filter_upwards [patch_out t x,tin_bound] with _ h b z e
  rw [patchOf,h z (b.trans e),zero_smul]

lemma patch_slice_box (u : Hy CFld) (r : Hy ℝ) :
    Tucked (sliceAt (patchOf t x u) r) := by
  refine ⟨x, ?_⟩
  filter_upwards [patch_out t x,tin_bound] with _ h b z e
  rw [sliceAt,patchOf,h _ _,zero_smul]
  refine lt_of_lt_of_le ?_ (norm_sp_le _)
  rw [show sp (tx r z - tx (mid t) x) = z - x from by ext; simp [sp_apply]]
  exact b.trans e

lemma patch_germ {z : Hy X} (hz : Ev (hh ^ tin < ‖z - tx (mid t) x‖)) :
    Ev (patch t x =ᶠ[𝓝 z] 0) := by
  filter_upwards [patch_out t x,hz] with _ h e
  exact (((continuous_id'.sub continuous_const).norm.continuousAt.eventually
    (lt_mem_nhds e))).mono (fun a b => h a b)

lemma patch_peak {u : Hy CFld}
    (hu : Ev (Integrable (patchOf t x u))) (q : Hy X) :
    ∃ r : Hy ℝ, Ev (r ∈ ahead t) ∧
      ‖ft (patchOf t x u) q‖ ≲[powb] ‖ft (sliceAt (patchOf t x u) r) (sp q)‖ := by
  have le : Ev (t ≤ t + studio.step/4) :=
    prism.step_pos.mono fun h => le_add_of_nonneg_right (by positivity)
  have dur : (t + studio.step/4) - t ≲[powb] 1 := by
    simp only [add_sub_cancel_left]
    exact powb.bound_one.mpr ((prism.step_std.map (· / 4)).poly_ok hh⁻¹)
  obtain ⟨r,m,b⟩ := pop_interval le dur
    (fun r => Micro.cis (-(q 0 * r)) • ft (sliceAt (patchOf t x u) r) (sp q))
  refine ⟨r,m,Budget.Bound.trans (.of_ev_eq ?_) (b.trans (.of_ev_eq ?_))⟩
  · filter_upwards [hu,le,patch_time t x] with _ hu le p
    rw [ft_slice hu le]
    intro z h
    rw [patchOf,p _ h,zero_smul]
  · exact .of_forall (by intro; rw [norm_smul,Micro.norm_cis,one_mul])

end

/-! ## Branch separation -/

variable [Scale] [Fact Scale.Ok] [Kit]

/-- Emitter sign at a Fourier frequency. -/
structure Hue (t : Hy ℝ) (x : Hy Y) (q : Hy X) (e : Hy ℝ) : Prop where
  spatial : Freq (sp q) e
  witness : ∃ s : Hy ℝ, ∃ p : Hy Phase,
    NearTime studio.lo s ∧
    (s - mid t ≺[Budget.level YY] 1) ∧
    (‖p.1 - x‖ ≺[Budget.level YY] 1) ∧
    Ev (p.2 ≠ 0) ∧
    ‖q - cov medium s p‖ ≺[Budget.level YY] ‖p.2‖

lemma Hue.disjoint {t : Hy ℝ} {x : Hy Y} {q : Hy X} {e : Hy ℝ}
    (a : Hue t x q e) (b : Hue t x (-q) e) : False := by
  obtain ⟨s,p,n,h,k,m,w⟩ := a.witness
  obtain ⟨s',p',n',h',k',m',w'⟩ := b.witness
  have near : |s - s'| + ‖p.1 - p'.1‖ ≺[Budget.level YY] 1 := by
    have r : Ev (p.1 - p'.1 = (p.1-x) - (p'.1-x)) :=
      .of_forall (sub_sub_sub_cancel_right ..).symm
    have r' : Ev (s - s' = (s-mid t)-(s'-mid t)) :=
      .of_forall (sub_sub_sub_cancel_right ..).symm
    vgrow [r,r',h,h',k,k']
  have sep := prism.engine.medium.sep_cov n near m m'
  have r : Ev (cov medium s p + cov medium s' p' =
      -((q - cov medium s p) + (-q - cov medium s' p'))) :=
    .of_forall (by intro; abel)
  apply w
  vgrow! [sep,w,w',r,prism.engine.medium.norm_cov n m,
    prism.engine.medium.norm_cov n' m']

/-- A short wave with a single sign. We use a little room from the
validity of the wave beyond the seam to read off its sign. -/
structure Gleam (t : Hy ℝ) (u : Hy CFld) : Prop where
  echo (r : Hy ℝ) : Ev (r ∈ ahead t) → Echo coeffs r u
  coat (x : Hy Y) : Low high (patchOf t x u)
  hue (x : Hy Y) {q : Hy X} {e : Hy ℝ} :
    Freq q e → Ev (floorRate < e) → 1 ≲[powb] ‖ft (patchOf t x u) q‖ →
      Hue t x q e

variable {t : Hy ℝ} {u v : Hy CFld}

lemma patch_coat {d : Hy ℝ} (sd : Std YY d)
    (h : ∀ z : Hy X, Ev (z 0 ∈ ahead t) → Typed high d u z) (x : Hy Y) :
    Low high (patchOf t x u) := by
  refine ⟨d,sd,fun z => ?_⟩
  by_cases hz : Ev (‖z - tx (mid t) x‖ ≤ hh ^ tin)
  · have hm : Ev (z 0 ∈ ahead t) := filter_all _ =>
      Ioo_subset_Icc_self ((¡(patch_inner t x)) z ¡hz)
    exact (((typed_patch t x z).mono_p
      (floor_le.mono (tin_lt.le.trans))).smul (h z hm)).congr_cost (.of_forall (zero_add _))
  · refine Typed.zero.congr ?_
    exact (patch_germ t x ((ev_not.mpr hz).mono lt_of_not_ge)).mono fun g =>
      g.mono fun z h => by rw [patchOf,h,Pi.zero_apply,zero_smul]

namespace Gleam

variable (hu : Gleam t u)
include hu

lemma lit : Lit t u := (hu.echo t (ahead_left _)).lit

lemma coat_integrable (x : Hy Y) : Ev (Integrable (patchOf t x u)) :=
  (patch_box t x u).integrable (hu.coat x).continuous

protected lemma sub (hv : Gleam t v) : Gleam t (u-v) := by
  have eq (x : Hy Y) : Ev (patchOf t x (u-v) = patchOf t x u - patchOf t x v) :=
    .of_forall (funext fun _ => smul_sub ..)
  refine ⟨fun r hr => (hu.echo r hr).sub (hv.echo r hr), fun x =>
    ((hu.coat x).sub (hv.coat x)).congr ((eq x).mono Eq.symm), ?_⟩
  intro x q e fq gt big
  have h : Ev (ft (patchOf t x (u-v)) q = ft (patchOf t x u) q - ft (patchOf t x v) q) := by
    filter_upwards [eq x,hu.coat_integrable x,hv.coat_integrable x] with _ h i j
    rw [h]; exact Micro.ft_sub i j q
  by_cases a : 1 ≲[powb] ‖ft (patchOf t x u) q‖
  · exact hu.hue _ fq gt a
  · exact hv.hue _ fq gt (by vgrow [a,h,big])

lemma add (hv : Gleam t v) : Gleam t (u+v) := by
  have eq (x : Hy Y) : Ev (patchOf t x (u+v) = patchOf t x u + patchOf t x v) :=
    .of_forall (funext fun _ => smul_add ..)
  refine ⟨fun r hr => (hu.echo r hr).add (hv.echo r hr), fun x =>
    ((hu.coat x).add (hv.coat x)).congr ((eq x).mono Eq.symm), ?_⟩
  intro x q e fq gt big
  have h : Ev (ft (patchOf t x (u+v)) q = ft (patchOf t x u) q + ft (patchOf t x v) q) := by
    filter_upwards [eq x,hu.coat_integrable x,hv.coat_integrable x] with _ h i j
    rw [h]; exact Micro.ft_add i j q
  by_cases a : 1 ≲[powb] ‖ft (patchOf t x u) q‖
  · exact hu.hue _ fq gt a
  · exact hv.hue _ fq gt (by vgrow [a,h,big])

private lemma sum_ft (hv : Gleam t v) (x : Hy Y) (q : Hy X) :
    Ev (Integrable (patchOf t x (u + star v)) ∧
      ft (patchOf t x (u + star v)) q =
        ft (patchOf t x u) q + star (ft (patchOf t x v) (-q))) := by
  filter_upwards [hu.coat_integrable x,hv.coat_integrable x] with _ i j
  rw [show patchOf t x (u + star v) = patchOf t x u + star (patchOf t x v) from
    funext fun z => by simp [patchOf,smul_add], ← ft_star]
  have j' : Integrable (star (patchOf t x v)) :=
    (starL' ℝ).toContinuousLinearMap.integrable_comp j
  exact ⟨i.add j', Micro.ft_add i j' q⟩

private lemma separate (hv : Gleam t v)
    (low : ∀ r : Hy ℝ, Ev (r ∈ ahead t) → Low floorRate (sliceAt (u + star v) r))
    (x : Hy Y) :
    Low floorRate (patchOf t x u) := by
  refine (hu.coat x).cut (patch_box _ _ _) high_std high_pos (.const _) ?_
  intro q e fq big
  by_contra small
  have gt := (ev_not.mpr small).mono lt_of_not_ge
  have hue := hu.hue x fq gt big
  have minor : ‖ft (patchOf t x v) (-q)‖ ≺[powb] 1 :=
    fun h => hue.disjoint (hv.hue x fq.neg gt h)
  obtain ⟨i,h⟩ := ev_and.mp (hu.sum_ft hv x q)
  have peak : 1 ≲[powb] ‖ft (patchOf t x (u + star v)) q‖ := by
    have e' : Ev (‖star (ft (patchOf t x v) (-q))‖ = _) := .of_forall (norm_star _)
    vgrow! [minor,e',big,h]
  obtain ⟨r,m,b⟩ := patch_peak _ _ i q
  have patchSlice : Low floorRate (fun y => patch t x (tx r y)) :=
    ⟨_,.const 0,fun _ => (typed_slice (typed_patch t x _)).mono_p (.of_forall tin_lt.le)⟩
  have l : Low floorRate (sliceAt (patchOf t x (u + star v)) r) :=
    patchSlice.smul (low r m)
  exact small (l.ft_ceiling (patch_slice_box _ _ _ _) (.const _) (.of_forall floor_pos.le)
    hue.spatial (peak.trans b))

/-- The two signed Cauchy-data classes have zero intersection modulo low
frequencies. -/
theorem one_side [Gate.StressAPI] (hv : Gleam t v) (ht : Port t)
    (h : Dim t (u + star v)) : Dim t u := by
  have small := hu.separate hv fun r hr =>
    (ht.ahead_dim (fun s hs => (hu.echo s hs).add (hv.echo s hs).star)
      (ahead_left t) hr h).low
  obtain ⟨d,sd,b⟩ := Low.uniform (Set.univ : Hy (Set Y)) (fun x => patchOf t x u)
    (.of_forall floor_pos.le) (fun x _ => small x)
  have a (x : Hy Y) : Typed floorRate d u (tx (mid t) x) :=
    (b x (.of_forall trivial) (tx (mid t) x)).congr ((patch_center t x u).mono fun g => g.symm)
  exact ht.ahead_dim hu.echo (mid_mem t) (ahead_left t)
    ⟨(hu.echo _ (mid_mem t)).lit, ⟨_,sd,fun x => typed_slice (a x)⟩,
      ⟨_,sd.map (· - floorRate),fun x => typed_slice ((a x).pd 0)⟩⟩

end Gleam

/-! ## Detecting an interior Fourier peak -/

omit [Scale] [Fact Scale.Ok] [Kit] in
private lemma peak {f : V n → U} {r : ℝ} (hr : 0 ≤ r) (k : V n) :
    ∃ q, ∀ x,
      ‖ft f x‖ * Real.exp (-(r * ‖x-k‖)) ≤ 2 * ‖ft f q‖ * Real.exp (-(r * ‖q-k‖)) := by
  let F := fun x => ‖ft f x‖ * Real.exp (-(r * ‖x-k‖))
  have b : BddAbove (range F) := by
    refine ⟨∫ x, ‖f x‖, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans (Micro.norm_ft_le f x)
  have p : ∃ q, (⨆ x, F x) ≤ 2 * F q := by
    rcases le_or_gt (⨆ x, F x) 0 with h|h
    · exact ⟨0,h.trans (by unfold F; positivity)⟩
    · obtain ⟨q,e⟩ := exists_lt_of_lt_ciSup (half_lt_self h)
      exact ⟨q, by rarith [e]⟩
  obtain ⟨q,hq⟩ := p
  exact ⟨q,fun x => by rw [mul_assoc]; exact (le_ciSup b x).trans hq⟩

omit [Kit] in
lemma exp_pay {x : Hy ℝ} (xp : Ev (0 ≤ x)) (h : 1 ≲[powb] Real.exp (-x)) :
    x ≲[sub] 1 := by
  by_contra a
  refine scaleOk.negligible_of_rapid a (.rfl (x := 1)) ?_ h
  intro m sm
  have b : ↑m.factorial ≲[sub] 1 :=
    sub.bound_one.mpr ((sm.map (fun m => (m.factorial : ℝ))).subpow_ok hh⁻¹)
  refine Budget.Bound.trans (.of_le (.of_forall (by intro; positivity)) ?_) b
  filter_upwards [xp] with _ xp
  rw [abs_of_nonneg xp,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)).mp
    (Real.pow_div_factorial_le_exp x xp m)

omit [Kit] [Fact Scale.Ok] in
private lemma exp_neighbor {f : Hy (V n → U)} (r : Hy ℝ) (rp : Ev (0 ≤ r))
    {x k q : Hy (V n)} (near : Ev (r * ‖x-q‖ ≤ 1))
    (h : Ev (‖ft f x‖ * Real.exp (-(r * ‖x-k‖)) ≤
      2 * ‖ft f q‖ * Real.exp (-(r * ‖q-k‖)))) :
    ‖ft f x‖ ≲[sub] ‖ft f q‖ := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (.mul_left (.const (Real.exp 1 * 2)) .rfl)
  filter_upwards [rp,near,h] with _ rp n h
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(r * ‖x-k‖)))
  refine h.trans ?_
  rw [mul_assoc (Real.exp _) 2, mul_comm (Real.exp 1), mul_assoc (2 * _),
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rarith [n,rp * norm_sub_le_norm_sub_add_norm_sub x q k]

omit [Kit] in
lemma Low.with_peak {p : Hy ℝ} {f : Hy (V n → U)} (hf : Low p f) (box : Tucked f)
    {k : Hy (V n)} {e : Hy ℝ} (fq : Freq k e) (gt : Ev (floorRate < e))
    (h : 1 ≲[powb] ‖ft f k‖) :
    ∃ q : Hy (V n), Freq q e ∧ 1 ≲[powb] ‖ft f q‖ ∧
      ∀ x : Hy (V n), ‖x-q‖ ≲[sub] hh ^ (-tin) → ‖ft f x‖ ≲[sub] ‖ft f q‖ := by
  let r : Hy ℝ := hh ^ floorRate
  have rp := (scaleOk.rpow_pos floorRate).mono le_of_lt
  obtain ⟨q,m⟩ := ev_exists.mp (rp.mono fun g => peak (f := f) g k)
  have a : Ev (0 ≤ r * ‖q-k‖) := rp.mono fun g => mul_nonneg g (norm_nonneg _)
  have c : Ev (‖ft f k‖ ≤ 2 * ‖ft f q‖ * Real.exp (-(r * ‖q-k‖))) :=
    m.mono fun e => by simpa using e k
  have b := exp_pay a (by ugrow [h,c,hf.moderate_ft box q])
  have e1 : Ev (r * hh ^ (-floorRate) = 1) := by
    filter_upwards [scaleOk.pos] with _ hp
    unfold r
    rw [← Real.rpow_add hp,add_neg_cancel,Real.rpow_zero]
  refine ⟨q,fq.perturb_of_bound scaleOk (.const _) gt (by ugrow [e1,b]),?_,?_⟩
  · have e : Ev (0 < Real.exp (-(r * ‖q-k‖)) ∧ Real.exp (-(r * ‖q-k‖)) ≤ 1) :=
      a.mono fun g => ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr g)⟩
    ugrow [e,h,c]
  · intro x near
    refine exp_neighbor r rp ?_ (m.mono fun h => h x)
    ugrow [near,e1,(scaleOk.rpow_lt_rpow (.const _) (.const _)).mpr
      (.of_forall (neg_lt_neg tin_lt))]

/-- Fourier-side seam argument, used both for small jump errors and
(one order lower) to invert a readout. Here `e` is the spatial error and
`r k` is its response to a normalized input at Fourier frequency `k`.
The `test` can hold vacuously (accurate jumps); in the readout case,
`e+g` is low by assumption and `test` only has to give a gain and a
frequency-shift bound. -/
theorem seam_cut {e g : Hy VecFld} (le : Low high e) (be : Tucked e)
    (lg : Low high g) (bg : Tucked g)
    (sum_box : Tucked (e + g)) (r : Hy (Y → VecFld))
    (pop : ∀ q : Hy Y, ∃ k : Hy Y,
      ‖ft e q‖ ≲[sub] max 1 ‖k-q‖ ^ 4 * (‖ft g k‖ * ‖ft (r k) q‖))
    (box : ∀ k : Hy Y, Tucked (r k))
    (moderate : ∀ k x : Hy Y, ‖r k x‖ ≲[powb] 1)
    (low : ∀ k : Hy Y, ∀ p : Hy ℝ, Freq k p → Ev (p ≤ floorRate) → Low floorRate (r k))
    (test : ∀ k q : Hy Y, ∀ p : Hy ℝ, Freq k p → Ev (floorRate < p ∧ p ≤ high) →
      1 ≲[powb] ‖ft (r k) q‖ →
        ‖k-q‖ ≲[sub] hh ^ (-tin) ∧
        ‖ft (r k) q‖ ≲[sub] hh ^ (0.15 * b) ∧ Low floorRate (e + g)) :
    Low floorRate e := by
  refine le.cut be high_std high_pos (.const _) ?_
  intro q' d fq' sig'
  by_contra h
  have gt := (ev_not.mpr h).mono lt_of_not_ge
  obtain ⟨q,fq,sig,peak⟩ := le.with_peak be fq' gt sig'
  obtain ⟨k,reach⟩ := pop q
  have strong := sig.trans (reach.mono sub_le_powb)
  obtain ⟨x,i⟩ := (box k).pop_ft (u := powb) q
  have mk : Ev (1 ≤ max 1 ‖k‖ ∧ ‖k‖ ≤ max 1 ‖k‖ ∧ max 1 ‖k‖ ≤ 1 + ‖k‖) :=
    .of_forall ⟨le_max_left ..,le_max_right ..,
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)⟩
  have mkq : Ev (1 ≤ max 1 ‖k-q‖ ∧ max 1 ‖k-q‖ ≤ 1 + ‖k-q‖) :=
    .of_forall ⟨le_max_left ..,
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)⟩
  have span : max 1 ‖k-q‖ ≲[powb] max 1 ‖k‖ := by
    vgrow [mk,mkq,fq.moderate scaleOk]
  have peak_g : 1 ≲[powb] ‖ft g k‖ :=
    lg.unweight bg high_std high_pos (.const 4) (by
      ugrow [strong,span,i.trans (moderate k x)])
  obtain ⟨p,fp⟩ := lg.ft_freq bg high_std high_pos peak_g
  have sig_r : 1 ≲[powb] ‖ft (r k) q‖ := by
    ugrow [mk,strong,fp.moderate scaleOk,span,lg.moderate_ft bg k]
  have above : Ev (floorRate < p) := by
    by_contra a
    exact h ((low k p fp ((ev_not.mpr a).mono le_of_not_gt)).ft_ceiling
      (box k) (.const _) (.of_forall floor_pos.le) fq sig_r)
  obtain ⟨near,gain,l⟩ := test k q p fp
    (above.and (lg.ft_ceiling bg high_std high_pos fp peak_g)) sig_r
  have tiny : ‖ft (e + g) k‖ ≺[powb] 1 := fun a =>
    (ev_not.mp (above.mono not_le.mpr))
      (l.ft_ceiling sum_box (.const _) (.of_forall floor_pos.le) fp a)
  have near_peak : ‖ft g k‖ ≲[sub] ‖ft e q‖ := by
    have eq : Ev (ft (e+g) k = ft e k + ft g k) :=
      filter_all _ => Micro.ft_add ¡(be.integrable le.continuous)
        ¡(bg.integrable lg.continuous) k
    have small : ‖ft (e+g) k‖ ≺[sub] ‖ft e q‖ :=
      fun a => tiny (sig.trans (a.mono sub_le_powb))
    vgrow! [eq,peak k near,small]
  have fail : max 1 ‖k-q‖ ^ 4 * ‖ft (r k) q‖ ≺[sub] 1 := by
    have pay : (hh ^ (-tin)) ^ 4 * hh ^ (0.15 * b) ≺[sub] 1 := by
      have eq : Ev ((hh ^ (-tin)) ^ 4 * hh ^ (0.15 * b) =
          hh ^ (-tin * ((4 : ℕ) : ℝ) + 0.15 * b)) :=
        scaleOk.pos.mono fun h => by rw [Real.rpow_add h, Real.rpow_mul_natCast h.le]
      exact fun a => scaleOk.strict_rpow (.const _) (.of_forall (by
        unfold tin b; norm_num)) (a.trans (.of_ev_eq eq))
    have unit : 1 ≲[sub] hh ^ (-tin) := by
      simpa only [Real.rpow_zero] using
        scaleOk.rpow_le (.of_forall (neg_nonpos.mpr tin_pos.le))
    ugrow [mkq,unit,near,pay,gain]
  have ne : Ev (‖ft e q‖ ≠ 0) := by ugrow [sig]
  apply fail
  ugrow [reach,near_peak,ne]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge
