module

public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.ElemReg
import OAI.Analysis.AsymptoticField.NI

/-!
# Integral estimates and bookkeeping

* A bound by finitely many width profiles. For instance, bounding
  `‖x - p‖ * ‖f x‖` controls the integral: an inverse-displacement
  profile costs at most logarithmic divergence on any range of
  polynomial scales, hence no loss in norm.
* Analogous estimate on hyperfinite sums.
* Lower bounds from a plateau.
* Bundled calculations: keep NI hypotheses alongside values.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set
open scoped FastCol

variable [Scale]

/-! ## Width profiles -/

variable {a b : 𝓡}

private theorem width {r : 𝓡} (hr : 0 < r) (p : 𝓡) :
    let g x := (r + |x - p|)⁻¹
    NearlyInternal g ∧ ∀ a b, ‖intervalIntegral a b g‖ ≤ 1 := by
  intro g
  have hg {s} : NearlyInternalOn g s :=
    ((NearlyInternalOn.const r).add (NearlyInternalOn.id.sub (NearlyInternalOn.const p)).abs).inv
      fun _ _ => (add_pos_of_pos_of_nonneg hr (abs_nonneg _)).ne'
  have endpoint t : ‖intervalIntegral p t g‖ ≤ 1 := by
    -- Both segments see the same integrand, parametrized from
    -- their left endpoint; the directed lengths have equal norm.
    let u := r + |t - p|
    have pos : ∀ x ∈ uIcc r u, x ≠ 0 :=
      fun _ hx => ((ordConnected_Ioi.uIcc_subset hr
        (add_pos_of_pos_of_nonneg hr (abs_nonneg _))) hx : (0 : 𝓡) < _).ne'
    calc
      _ = ‖intervalIntegral r u (fun x => x⁻¹)‖ := by
        rw [intervalIntegral_unit hg, intervalIntegral_unit
          (NearlyInternalOn.id.inv pos), norm_smul, norm_smul,
          show u - r = |t - p| from add_sub_cancel_left .., norm_abs_eq_norm]
        congr 2
        exact intervalIntegral_congr fun x hx => by
          rw [uIcc_of_le zero_le_one] at hx
          simp only [g, add_sub_cancel_left, abs_mul, abs_of_nonneg hx.1]
      _ = ‖clog u - clog r‖ := by
        rw [intervalIntegral_eq_sub (niOn_clog.mono fun _ => pos _)
          (fun x hx => (hasDerivAt_clog (pos x hx)).hasDerivWithinAt)]
      _ ≤ _ := um_sub (norm_clog_le _) (norm_clog_le _)
  refine ⟨hg, fun a b => ?_⟩
  rw [← hg.intervalIntegral_sub_intervalIntegral ordConnected_univ (mem_univ p) trivial trivial]
  exact um_sub (endpoint b) (endpoint a)

private theorem majorant {r : 𝓡} (hr : 0 < r) (s : Finset 𝓡) {A : ℝ} (ha : 0 ≤ A) :
    ∃ g, NearlyInternal g ∧ (∀ x : 𝓡, (0 : 𝓡) ≤ g x) ∧
      (∀ a b, ‖intervalIntegral a b g‖ ≤ 1) ∧
      ∀ x p, p ∈ s → ∀ R, max ‖r‖ ‖x - p‖ * R ≤ A → R ≤ A * ‖g x‖ := by
  let g (p x : 𝓡) := (r + |x - p|)⁻¹
  have ni {t} : ∀ p ∈ s, NearlyInternalOn (g p) t := fun p _ => (width hr p).1.mono (subset_univ _)
  have den p x : 0 < r + |x - p| := by positivity
  have nn x p (_ : p ∈ s) : 0 ≤ g p x := (inv_pos.mpr (den p x)).le
  refine ⟨_, .sum ni, fun x => Finset.sum_nonneg (nn x), fun a b => ?_, fun x p hp R h => ?_⟩
  · rw [intervalIntegral_sum ni]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun p _ => (width hr p).2 ..
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (norm_mono (nn x p hp) (Finset.single_le_sum (nn x) hp)) ha)
    rwa [show ‖g p x‖ = _ from norm_inv _, ← div_eq_mul_inv,
      le_div_iff₀' (norm_pos_iff.mpr (den p x).ne'),
      um_add_nonneg hr.le (abs_nonneg _), norm_abs_eq_norm]

section

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  {f : 𝓡 → Y} {B : ℝ}

/-- Multiple scales around finitely many centers, with no loss. -/
theorem norm_intervalIntegral_le_of_centers (hf : NearlyInternalOn f (uIcc a b)) (s : Finset 𝓡)
    (h : ∀ x ∈ uIcc a b, ∃ p ∈ s, ‖x - p‖ * ‖f x‖ ≤ B) :
    ‖intervalIntegral a b f‖ ≤ B := by
  obtain ⟨_, _, bound⟩ := h a left_mem_uIcc
  refine le_of_forall_gt_imp_ge_of_dense fun A hA => ?_
  have pos : 0 < A := lt_of_le_of_lt (by positivity) (bound.trans_lt hA)
  -- Thicken the profiles on a sufficiently small scale.
  obtain ⟨M, hM⟩ := hf.interval_bounded
  obtain ⟨U, hU, big⟩ : ∃ U, 0 < U ∧ M ≤ U :=
    ⟨_, lt_of_lt_of_le zero_lt_one (le_max_left ..), le_max_right ..⟩
  obtain ⟨r, hr, er⟩ := exists_col_pos (div_pos pos hU)
  obtain ⟨g, hg, nn, cost, dom⟩ := majorant hr s pos.le
  refine (norm_intervalIntegral_le_norm_intervalIntegral hf
    (hg.mono (subset_univ _)) (fun x _ => nn x)
    pos.le (fun x hx => ?_)).trans (mul_le_of_le_one_right pos.le (cost ..))
  obtain ⟨p, hp, low⟩ := h x hx
  apply dom x p hp
  rw [er]
  rcases max_choice (A / U) ‖x - p‖ with e | e <;> rw [e]
  · exact (mul_le_mul_of_nonneg_left ((hM x hx).trans big)
      (div_pos pos hU).le).trans_eq (div_mul_cancel₀ _ hU.ne')
  · exact low.trans hA.le

theorem norm_intervalIntegral_le_of_center (hf : NearlyInternalOn f (uIcc a b)) (p : 𝓡)
    (h : ∀ x ∈ uIcc a b, ‖x - p‖ * ‖f x‖ ≤ B) :
    ‖intervalIntegral a b f‖ ≤ B :=
  norm_intervalIntegral_le_of_centers hf {p} fun x hx => ⟨p, Finset.mem_singleton_self p, h x hx⟩

/-- Sum analogue of `norm_intervalIntegral_le_norm_intervalIntegral`. -/
theorem norm_isum_le_norm_isum (hf : NearlyInternalOn f (irange a b))
    {g : 𝓡 → 𝓡} (hg : NearlyInternalOn g (irange a b)) (hn : ∀ k ∈ irange a b, 0 ≤ g k) (hb : 0 ≤ B)
    (h : ∀ k ∈ irange a b, ‖f k‖ ≤ B * ‖g k‖) :
    ‖isum a b f‖ ≤ B * ‖isum a b g‖ := by
  obtain ⟨L, hL, hL', he⟩ := ModelVectorSpace.dc_norming (isum a b f)
  rw [← he, ← isum_map hf hL (map_sub _)]
  exact (isNIFunctional_isum a b).norm_le isum_mono (hL.after hf) hg hn hb
    (fun k hk => (L.le_of_opNorm_le hL' _).trans (by rw [one_mul]; exact h k hk))

/-- Sum analogue of `norm_intervalIntegral_le_of_centers`. Compare with the
integral on each unit interval. -/
theorem norm_isum_le_of_centers (hf : NearlyInternalOn f (irange a b)) (s : Finset 𝓡) (hb : 0 ≤ B)
    (h : ∀ k ∈ irange a b, ∃ p ∈ s, max 1 ‖k - p‖ * ‖f k‖ ≤ B) :
    ‖isum a b f‖ ≤ B := by
  obtain ⟨g, hg, nn, cost, dom⟩ := majorant zero_lt_one s hb
  let G k := intervalIntegral k (k + 1) g
  have hG : NearlyInternal G := NearlyInternalOn.ci
    (hg.after NearlyInternalOn.id.snd) NearlyInternalOn.id (NearlyInternalOn.id.add (.const 1))
  have nn' k : 0 ≤ G k := intervalIntegral_nonneg
    (lt_add_one k).le (hg.mono (subset_univ _)) (fun _ _ => nn _)
  have bound k (hk : k ∈ irange a b) : ‖f k‖ ≤ B * ‖G k‖ := by
    have hk' : intervalIntegral k (k + 1) (fun _ => f k) = f k := by simp [intervalIntegral_const]
    rw [← hk']
    refine norm_intervalIntegral_le_norm_intervalIntegral (.const _)
      (hg.mono (subset_univ _)) (fun _ _ => nn _) hb
      (fun x hx => ?_)
    obtain ⟨p, hp, low⟩ := h k hk
    apply dom x p hp
    rw [norm_one]
    refine le_trans (mul_le_mul_of_nonneg_right (max_le (le_max_left ..) ?_) (norm_nonneg _)) low
    have hx' : ‖x - k‖ ≤ 1 := by simpa using col_step hx
    rw [← sub_add_sub_cancel x k p]
    exact um_add (hx'.trans (le_max_left ..)) (le_max_right ..)
  refine (norm_isum_le_norm_isum hf (hG.mono (subset_univ _)) (fun _ _ => nn' _) hb bound).trans
    (mul_le_of_le_one_right hb ?_)
  rw [isum_of_primitive ((ni_intervalIntegral_right hg 0).mono (subset_univ _))
      (fun _ _ => hg.intervalIntegral_sub_intervalIntegral ordConnected_univ trivial trivial trivial),
    hg.intervalIntegral_sub_intervalIntegral ordConnected_univ trivial trivial trivial]
  exact cost ..

end

/-! ## Plateau estimates -/

section

variable {x y z : 𝓡} {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f (Icc a b))
include hf

theorem NearlyInternalOn.intervalIntegral_upper (hab : a ≤ b) (h : ∀ t ∈ Icc a b, f t ≤ z) :
    AsymptoticField.intervalIntegral a b f ≤ (b - a) * z :=
  (intervalIntegral_mono hab hf (.const _) h).trans_eq (AsymptoticField.intervalIntegral_const ..)

theorem NearlyInternalOn.intervalIntegral_lower (hab : a ≤ b) (h : ∀ t ∈ Icc a b, z ≤ f t) :
    (b - a) * z ≤ AsymptoticField.intervalIntegral a b f :=
  (AsymptoticField.intervalIntegral_const ..).symm.trans_le
    (intervalIntegral_mono hab (.const _) hf h)

variable (hn : ∀ t ∈ Icc a b, 0 ≤ f t) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
include hn hx hxy hy

theorem NearlyInternalOn.intervalIntegral_segment :
    AsymptoticField.intervalIntegral x y f ≤ AsymptoticField.intervalIntegral a b f := by
  have hab := hx.trans (hxy.trans hy)
  have sub {u v} (h : a ≤ u) (k : u ≤ v) (l : v ≤ b) :=
    intervalIntegral_nonneg k (hf.mono (Icc_subset_Icc h l))
      (fun _ ht => hn _ (Icc_subset_Icc h l ht))
  have seg {u v} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) := hf.mono (uIcc_subset_Icc hu hv)
  have ax : x ∈ Icc a b := ⟨hx, hxy.trans hy⟩
  have yb : y ∈ Icc a b := ⟨hx.trans hxy, hy⟩
  rw [← intervalIntegral_add_adjacent (seg ⟨le_rfl, hab⟩ yb) (seg yb ⟨hab, le_rfl⟩),
    ← intervalIntegral_add_adjacent (seg ⟨le_rfl, hab⟩ ax) (seg ax yb)]
  exact (le_add_of_nonneg_left (sub le_rfl hx ax.2)).trans
    (le_add_of_nonneg_right (sub yb.1 hy le_rfl))

theorem NearlyInternalOn.norm_intervalIntegral_segment :
    ‖AsymptoticField.intervalIntegral x y f‖ ≤ ‖AsymptoticField.intervalIntegral a b f‖ :=
  let s := Icc_subset_Icc hx hy
  norm_mono (intervalIntegral_nonneg hxy (hf.mono s) (fun _ ht => hn _ (s ht)))
    (hf.intervalIntegral_segment hn hx hxy hy)

theorem NearlyInternalOn.intervalIntegral_rect (h : ∀ t ∈ Icc x y, z ≤ f t) :
    (y - x) * z ≤ AsymptoticField.intervalIntegral a b f :=
  ((hf.mono (Icc_subset_Icc hx hy)).intervalIntegral_lower hxy h).trans
    (hf.intervalIntegral_segment hn hx hxy hy)

theorem NearlyInternalOn.norm_intervalIntegral_rect {C : ℝ} (h : ∀ t ∈ Icc x y, C ≤ ‖f t‖) :
    ‖y - x‖ * C ≤ ‖AsymptoticField.intervalIntegral a b f‖ := by
  rcases le_or_gt C 0 with hC | hC
  · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hC).trans (norm_nonneg _)
  refine le_trans ?_ (hf.norm_intervalIntegral_segment hn hx hxy hy)
  rw [← le_div_iff₀ hC, div_eq_inv_mul]
  have e : AsymptoticField.intervalIntegral x y (fun _ => (1 : 𝓡)) = y -
    x := by rw [AsymptoticField.intervalIntegral_const, smul_eq_mul, mul_one]
  have sub : uIcc x y ⊆ Icc a b := uIcc_of_le hxy ▸ Icc_subset_Icc hx hy
  rw [← e]
  exact norm_intervalIntegral_le_norm_intervalIntegral (.const _)
    (hf.mono sub) (fun _ ht => hn _ (sub ht)) (by positivity)
    (fun t ht => by rw [norm_one, ← div_eq_inv_mul, one_le_div hC]; exact h t (uIcc_of_le hxy ▸ ht))

end

/-! ## Bundled integral calculations -/

variable {E F : Type} {E₀ F₀ : ℕ → Type}
variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- Keep the hypothesis alongside the value. Start with
`hf.hasCI` for `hf : NearlyInternalOn f (uIcc a b)`. Combine with linear
operations and finish by congruence or estimates. -/
structure HasCI (a b : 𝓡) (f : 𝓡 → E) (x : E) : Prop where
  ni : NearlyInternalOn f (uIcc a b)
  eq : intervalIntegral a b f = x

variable {f g : 𝓡 → E} {x y : E}

lemma NearlyInternalOn.hasCI (hf : NearlyInternalOn f (uIcc a b)) :
    HasCI a b f (AsymptoticField.intervalIntegral a b f) := ⟨hf, rfl⟩

lemma hasCI (a b : 𝓡) (hf : NearlyInternal f) :
    HasCI a b f (AsymptoticField.intervalIntegral a b f) :=
  (hf.mono (subset_univ _)).hasCI

namespace HasCI

lemma unique (hf : HasCI a b f x) (hg : HasCI a b f y) : x = y :=
  hf.eq.symm.trans hg.eq

lemma congr (hf : HasCI a b f x) (h : EqOn f g (uIcc a b)) : HasCI a b g x :=
  ⟨hf.ni.congr h.symm, (intervalIntegral_congr h.symm).trans hf.eq⟩

lemma equal (hf : HasCI a b f x) (hg : HasCI a b g y) (h : EqOn f g (uIcc a b)) : x = y :=
  (hf.congr h).unique hg

variable [ModelVectorSpace E E₀] [ModelVectorSpace F F₀]

lemma const (a b : 𝓡) (x : E) : HasCI a b (fun _ => x) ((b - a) • x) :=
  ⟨NearlyInternalOn.const _, intervalIntegral_const ..⟩

lemma zero (a b : 𝓡) : HasCI a b (fun _ => (0 : E)) 0 := by
  simpa only [smul_zero] using const a b (0 : E)

lemma flip (hf : HasCI a b f x) : HasCI b a f (-x) :=
  ⟨by rw [uIcc_comm]; exact hf.ni, by rw [intervalIntegral_symm hf.ni, hf.eq]⟩

lemma add (hf : HasCI a b f x) (hg : HasCI a b g y) :
    HasCI a b (fun t => f t + g t) (x + y) :=
  ⟨hf.ni.add hg.ni, by rw [intervalIntegral_add hf.ni hg.ni, hf.eq, hg.eq]⟩

lemma sub (hf : HasCI a b f x) (hg : HasCI a b g y) :
    HasCI a b (fun t => f t - g t) (x - y) :=
  ⟨hf.ni.sub hg.ni, by rw [intervalIntegral_sub hf.ni hg.ni, hf.eq, hg.eq]⟩

lemma neg (hf : HasCI a b f x) : HasCI a b (fun t => -f t) (-x) :=
  ⟨hf.ni.neg, by rw [intervalIntegral_neg hf.ni, hf.eq]⟩

lemma smul (hf : HasCI a b f x) (r : 𝓡) : HasCI a b (fun t => r • f t) (r • x) :=
  ⟨(NearlyInternalOn.const r).smul hf.ni, by rw [intervalIntegral_smul hf.ni, hf.eq]⟩

lemma map [FiniteDimensional 𝓡 E] (hf : HasCI a b f x) (L : E →L[𝓡] F) :
    HasCI a b (fun t => L (f t)) (L x) :=
  ⟨hf.ni.clm L, by rw [intervalIntegral_clm hf.ni, hf.eq]⟩

lemma linear [FiniteDimensional 𝓡 E] (hf : HasCI a b f x) (L : E →ₗ[𝓡] F) :
    HasCI a b (fun t => L (f t)) (L x) :=
  hf.map L.toContinuousLinearMap

lemma bound (hf : HasCI a b f x) {B : ℝ} (h : ∀ t ∈ uIcc a b, ‖f t‖ ≤ B) :
    ‖x‖ ≤ ‖b - a‖ * B :=
  hf.eq ▸ norm_intervalIntegral_le hf.ni h

lemma bound_center (hf : HasCI a b f x) (p : 𝓡) {B : ℝ}
    (h : ∀ t ∈ uIcc a b, ‖t - p‖ * ‖f t‖ ≤ B) : ‖x‖ ≤ B :=
  hf.eq ▸ norm_intervalIntegral_le_of_center hf.ni p h

variable {M : ℝ}

lemma bound_short (hf : HasCI a b f x) (hl : ‖b - a‖ ≤ 1)
    (h : ∀ t ∈ uIcc a b, ‖f t‖ ≤ M) : ‖x‖ ≤ M :=
  hf.eq ▸ norm_intervalIntegral_le_short hf.ni hl h

lemma bound_unit (hf : HasCI 0 1 f x) (h : ∀ t ∈ uIcc 0 1, ‖f t‖ ≤ M) : ‖x‖ ≤ M :=
  hf.eq ▸ norm_intervalIntegral_le_unit hf.ni h

lemma const_unit (x : E) : HasCI 0 1 (fun _ => x) x := by
  simpa only [sub_zero, one_smul] using HasCI.const 0 1 x

lemma of_real {u : 𝓡 → 𝓡} {z : 𝓡} (h : HasCI a b u z) :
    HasCI a b (fun t => (u t : 𝓒)) (z : 𝓒) :=
  h.linear (Algebra.linearMap 𝓡 𝓒)

variable {u : 𝓡 → 𝓒} {z : 𝓒}

lemma const_mul (h : HasCI a b u z) (c : 𝓒) :
    HasCI a b (fun t => c * u t) (c * z) :=
  h.map (c • ContinuousLinearMap.id 𝓡 𝓒)

lemma mul_const (h : HasCI a b u z) (c : 𝓒) :
    HasCI a b (fun t => u t * c) (z * c) := by
  simp_rw [mul_comm _ c]
  exact h.const_mul c

lemma conj (h : HasCI a b u z) :
    HasCI a b (fun t => star (u t)) (star z) :=
  h.linear (starLinearEquiv 𝓡).toLinearMap

end HasCI

open scoped Matrix
variable [ModelVectorSpace E E₀]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma HasCI.total {x : ι → E} {f : ι → 𝓡 → E} (h : ∀ i, HasCI a b (f i) (x i)) :
    HasCI a b (fun t => ∑ i, f i t) (∑ i, x i) :=
  ⟨NearlyInternalOn.sum fun i _ => (h i).ni, by simp_rw [intervalIntegral_sum
    (fun i _ => (h i).ni), (h _).eq]⟩

variable [FiniteDimensional 𝓡 E]

lemma HasCI.get {f : 𝓡 → ι → E} {x} (h : HasCI a b f x) (i) :
    HasCI a b (fun t => f t i) (x i) :=
  h.map (ContinuousLinearMap.proj i)

lemma HasCI.const_mulVec {f : 𝓡 → ι → 𝓡} {x} (h : HasCI a b f x) (M : Matrix κ ι 𝓡) :
    HasCI a b (fun t => M *ᵥ f t) (M *ᵥ x) :=
  h.linear M.mulVecLin

lemma intervalIntegral_const_mulVec {f : 𝓡 → ι → 𝓡}
    (hf : NearlyInternalOn f (uIcc a b)) (M : Matrix κ ι 𝓡) :
    intervalIntegral a b (fun t => M *ᵥ f t) = M *ᵥ intervalIntegral a b f :=
  (hf.hasCI.const_mulVec M).eq

end AsymptoticField

end

end OAI.Analysis
