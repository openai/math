module

public import OAI.NumberTheory.BSD.C05.Var.Call.Draft
public import OAI.NumberTheory.BSD.C05.Energy.PaintNorm
public import OAI.NumberTheory.BSD.C05.Var.Call.Steps

/-!
# One-sided control and derivative capture

* `Small`: a neighbourhood with uniform good determinant estimates.
* `rank_growth` and `corank_growth`: bounds in terms of the **end** masses.
* `capture`: below a presentation, find a sub-presentation whose
  degree detects a given mass increment.
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open Filter hiding map_inf map_sup map_bot
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

namespace Canvas

variable (C : Canvas P)

lemma exists_gauge : ∃ G : P.Swatch, 0 ≤ G ∧
    (∀ X, 0 ≤ X → X ⬝ₘ G < 1 → X ∈ C.dom) ∧
    ∀ X Y, 0 ≤ X → X ≤ Y → X ⬝ₘ G < 1 → Y ⬝ₘ G < 1 → ∀ i,
      8 * |factor (C.g i) Y - factor (C.g i) X| ≤ (Y-X) ⬝ₘ G := by
  choose L T hT hL using fun i => factor_lip (C.g i) 0
  have ev : ∀ᶠ X in 𝓝[Set.Ici 0] 0, ∀ i, X ∈ T i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (hT i)
  obtain ⟨ε,hε,hg⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem C.dom_nhds ev)
  obtain ⟨b,hb⟩ := (Set.finite_range fun i => 8 * (L i : ℝ)).bddAbove
  let k := max ε⁻¹ b
  have hk : 0 ≤ k := (inv_nonneg_of_nonneg hε.le).trans (le_max_left ..)
  have he (X : P.Swatch) (h : 0 ≤ X) (hx : X ⬝ₘ (k • 1) < 1) : X ∈ C.dom ∧ ∀ i, X ∈ T i := by
    refine hg ⟨?_,h⟩
    rw [Paint.dot_smul_right] at hx
    rw [Metric.mem_ball, dist_zero_right, ← div_lt_one hε, div_eq_inv_mul]
    exact lt_of_le_of_lt (mul_le_mul (le_max_left _ b) (P.norm_le_dot_one h)
      (norm_nonneg _) hk) hx
  refine ⟨_, P.smul_one_nonneg hk, fun X h hx => (he X h hx).1, fun X Y h hle hx hy i => ?_⟩
  rw [Paint.dot_smul_right, ← Real.dist_eq]
  apply (mul_le_mul_of_nonneg_left ((hL i).dist_le_mul _ ((he Y (h.trans hle) hy).2 i) _
    ((he X h hx).2 i)) (by norm_num : (0:ℝ) ≤ 8)).trans
  rw [← mul_assoc, dist_eq_norm]
  exact mul_le_mul ((hb (Set.mem_range_self i)).trans (le_max_right ..))
    (P.norm_le_dot_one (sub_nonneg.mpr hle)) (norm_nonneg _) hk

public def gauge : P.Swatch := C.exists_gauge.choose

@[expose] public section

lemma gauge_nonneg : 0 ≤ C.gauge := C.exists_gauge.choose_spec.1

/-- A down-neighbourhood for the determinant estimates. -/
def Small (X : P.Swatch) := 0 ≤ X ∧ X ⬝ₘ C.gauge < 1

lemma small_zero : C.Small 0 := ⟨le_rfl, by simp⟩

namespace Small

variable {C} {X Y : P.Swatch}

lemma mono (hy : C.Small Y) (hx : 0 ≤ X) (hle : X ≤ Y) : C.Small X :=
  ⟨hx, (P.dot_mono_left hle C.gauge_nonneg).trans_lt hy.2⟩

lemma dom (hx : C.Small X) : X ∈ C.dom :=
  C.exists_gauge.choose_spec.2.1 X hx.1 hx.2

lemma change (hx : C.Small X) (hy : C.Small Y) (hle : X ≤ Y) (i) :
    8 * |factor (C.g i) Y - factor (C.g i) X| ≤ (Y-X) ⬝ₘ C.gauge :=
  C.exists_gauge.choose_spec.2.2 X Y hx.1 hle hx.2 hy.2 i

lemma factor_range (hx : C.Small X) (i) :
    factor (C.g i) X ∈ Set.Icc (7/8 : ℝ) (9/8) := by
  have h := C.small_zero.change hx hx.1 i
  rw [factor_zero, sub_zero] at h
  constructor
  · linarith only [h, hx.2, neg_le_abs (factor (C.g i) X - 1)]
  · linarith only [h, hx.2, le_abs_self (factor (C.g i) X - 1)]

lemma factor_pos (hx : C.Small X) (i) : 0 < factor (C.g i) X :=
  lt_of_lt_of_le (by norm_num) (hx.factor_range i).1

lemma factor_change (hx : C.Small X) (hy : C.Small Y) (hle : X ≤ Y) (i) :
    (1 - (Y-X) ⬝ₘ C.gauge) * factor (C.g i) Y ≤ factor (C.g i) X ∧
    factor (C.g i) X ≤ (1 + (Y-X) ⬝ₘ C.gauge) * factor (C.g i) Y := by
  have hz := P.dot_nonneg (sub_nonneg.mpr hle) C.gauge_nonneg
  have h := abs_le.mp (show |factor (C.g i) Y - factor (C.g i) X| ≤
      (Y-X) ⬝ₘ C.gauge * factor (C.g i) Y by
    linarith only [hx.change hy hle i, hz, mul_le_mul_of_nonneg_left (hy.factor_range i).1 hz])
  constructor <;> linarith only [h.1, h.2]

lemma r_le (hx : C.Small X) (U) : C.r X U ≤ 2 * total C.L := by
  rw [mass_eq, Finset.mul_sum]
  apply (C.r_mono hx.dom (show U ≤ ⊤ from le_top)).trans
  rw [C.r_top hx.dom]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hx.factor_range i).2.trans (by norm_num)) (C.w_pos i).le

lemma fits (hx : C.Small X) {i} {p : Param P i} (hX : C.Small (X + jump p))
    (hp : 0 < p.2) (hp' : p.2 ≤ 3/4) : C.Fits p X :=
  ⟨hp, hp'.trans (by norm_num), hx.dom, hX.dom, fun j =>
    (mul_le_mul hp' (hX.factor_range j).2 (hX.factor_pos j).le (by norm_num)).trans
      (le_trans (by norm_num) (hx.factor_range j).1)⟩

end Small
end

variable {C} {X Y : P.Swatch}

/-- Extend the fraction comparison from probe increments to all PSD increments. -/
lemma fraction_all (hx : C.Small X) (hy : C.Small Y) (hle : X ≤ Y) (i)
    {U} (h : U ≤ C.piece {i}) :
    C.r Y U / factor (C.g i) Y ≤ C.r X U / factor (C.g i) X := by
  obtain ⟨D,hD,rfl⟩ : ∃ D, 0 ≤ D ∧ Y = X + D :=
    ⟨Y-X, sub_nonneg.mpr hle, by abel⟩
  clear hle
  induction D, hD using P.test_induction generalizing X with
  | probe j y => exact C.fraction i h j y hx.dom hy.dom rfl
  | add A B ha hb ih₁ ih₂ =>
    rw [← add_assoc] at hy ⊢
    have hm := hy.mono (add_nonneg hx.1 ha) (le_add_of_nonneg_right hb)
    exact (ih₂ hm hy).trans (ih₁ hx hm)

lemma rank_lane (hx : C.Small X) (hy : C.Small Y) (hle : X ≤ Y) (i)
    {U} (h : U ≤ C.piece {i}) :
    (1 - (Y-X) ⬝ₘ C.gauge) * C.r Y U ≤ C.r X U := by
  apply le_of_mul_le_mul_right _ (hy.factor_pos i)
  have hfrac := (div_le_div_iff₀ (hy.factor_pos i) (hx.factor_pos i)).mp
    (fraction_all hx hy hle i h)
  rw [mul_comm _ (C.r Y U), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hx.factor_change hy hle i).1
    (C.r_nonneg hy.dom U)).trans hfrac

lemma corank_lane (hx : C.Small X) (hy : C.Small Y) (hle : X ≤ Y) (i)
    {U} (h : U ≤ C.piece {i}) :
    C.w i * factor (C.g i) X - C.r X U ≤
    (1 + (Y-X) ⬝ₘ C.gauge) * (C.w i * factor (C.g i) Y - C.r Y U) := by
  have hn : 0 ≤ C.w i * factor (C.g i) Y - C.r Y U := by
    rw [← C.r_lane hy.dom]; exact sub_nonneg.mpr (C.r_mono hy.dom h)
  apply le_of_mul_le_mul_right _ (hy.factor_pos i)
  have hfrac := (div_le_div_iff₀ (hy.factor_pos i) (hx.factor_pos i)).mp
    (fraction_all hx hy hle i h)
  linarith only [hfrac, mul_le_mul_of_nonneg_right (hx.factor_change hy hle i).2 hn]

lemma rank_ratio (hx : C.Small X) (hy : C.Small Y) (hle : X ≤ Y) (U) :
    (1 - (Y-X) ⬝ₘ C.gauge) * C.r Y U ≤ C.r X U := by
  obtain ⟨v,hv,hr,_⟩ := C.exists_grade U
  rw [hr hy.dom, hr hx.dom, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => rank_lane hx hy hle i (hv i)

public lemma rank_growth (hx : C.Small X) (hy : C.Small Y) (hle : X ≤ Y) (U) :
    C.r Y U - C.r X U ≤ (Y-X) ⬝ₘ C.gauge * C.r Y U := by
  linarith only [rank_ratio hx hy hle U]

public lemma corank_growth (hx : C.Small X) (hy : C.Small Y) (hle : X ≤ Y) (U) :
    C.r Y U - C.r X U - (C.r Y ⊤ - C.r X ⊤) ≤
      (Y-X) ⬝ₘ C.gauge * (C.r Y ⊤ - C.r Y U) := by
  obtain ⟨v,hv,hr,_⟩ := C.exists_grade U
  have h : C.r X ⊤ - C.r X U ≤ (1 + (Y-X) ⬝ₘ C.gauge) * (C.r Y ⊤ - C.r Y U) := by
    rw [hr hy.dom, hr hx.dom, C.r_top hx.dom, C.r_top hy.dom, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => corank_lane hx hy hle i (hv i)
  linarith only [h]

/-! ### Dropping and capturing -/

/-- Drop along arbitrary small PSD displacements, by chaining probes.
Can prescribe a ratio up to the universal bound. -/
lemma drop_all (hd : C.Drop) {Z} (hz : 0 ≤ Z) {b : ℝ}
    (hb : 0 < b) (h : b ≤ 1 - Z ⬝ₘ C.gauge) (U) :
    ∃ V, V ≤ U ∧ ∀ X, 0 ≤ X → C.Small (X+Z) → C.r X V = b * C.r (X+Z) U := by
  induction Z, hz using P.test_induction generalizing U b with
  | probe i y =>
    let p : Param P i := (Real.sqrt b • y, b)
    have hj : jump p = P.probe i y := by
      rw [jump, show p.2 = b from rfl, show p.1 = Real.sqrt b • y from rfl, Paint.probe_smul,
        Real.sq_sqrt hb.le, inv_smul_smul₀ hb.ne']
    have hn := P.probe_nonneg i y
    have fits (X) (hx : 0 ≤ X) (hs : C.Small (X + P.probe i y)) : C.Fits p X := by
      have hle := le_add_of_nonneg_right (a := X) hn
      have hs' := hs.mono hx hle
      refine ⟨hb, h.trans (sub_le_self _ (P.dot_nonneg hn C.gauge_nonneg)),
        hs'.dom, by rw [hj]; exact hs.dom, ?_⟩
      intro j
      rw [hj]
      have hc := (hs'.factor_change hs hle j).1
      rw [add_sub_cancel_left] at hc
      exact (mul_le_mul_of_nonneg_right h (hs.factor_pos j).le).trans hc
    have hs : C.Small (P.probe i y) := ⟨hn, by linarith only [h,hb]⟩
    obtain ⟨V,hV,he⟩ := hd (fits 0 le_rfl (by rwa [zero_add])) U
    refine ⟨V,hV,fun X hx hs => ?_⟩
    rw [he (fits X hx hs), hj]
  | add A B ha hk ih₁ ih₂ =>
    rw [Paint.dot_add_left] at h
    have hp := P.dot_nonneg ha C.gauge_nonneg
    have hq := P.dot_nonneg hk C.gauge_nonneg
    have h₁ : 0 < 1 - A ⬝ₘ C.gauge := by linarith only [h,hq,hb]
    have h₂ : b / (1 - A ⬝ₘ C.gauge) ≤ 1 - B ⬝ₘ C.gauge := by
      rw [div_le_iff₀ h₁]
      linarith only [h,mul_nonneg hp hq]
    obtain ⟨W,hW,hW'⟩ := ih₂ (div_pos hb h₁) h₂ U
    obtain ⟨V,hV,hV'⟩ := ih₁ h₁ le_rfl W
    refine ⟨V,hV.trans hW, fun X hx hs => ?_⟩
    rw [← add_assoc] at hs ⊢
    rw [hV' X hx (hs.mono (add_nonneg hx ha) (le_add_of_nonneg_right hk)),
      hW' _ (add_nonneg hx ha) hs, ← mul_assoc, mul_div_cancel₀ _ h₁.ne']

/-- Capture a mass increment on a sub-presentation, measured by
presentation degree at zero. The rank guarantee controls how far down
the sub-presentation can be. -/
public lemma capture (hd : C.Drop) (hx : 0 ≤ X) (hy : C.Small Y) (hle : X ≤ Y) (U) :
    ∃ V, V ≤ U ∧
      (1 - Y ⬝ₘ C.gauge)^2 * C.r Y U ≤ C.r 0 V ∧
      (1 - Y ⬝ₘ C.gauge) * (C.r Y U - C.r X U) ≤ (Y-X) ⬝ₘ C.d V := by
  let A (t : ℝ) := X + t • (Y-X)
  have A0 : A 0 = X := by simp [A]
  have A1 : A 1 = Y := by simp [A]
  have hn := sub_nonneg.mpr hle
  have mono : Monotone A := fun _ _ h => add_le_add le_rfl (P.smul_mono_left h hn)
  have leY {t} (h : t ≤ 1) := (mono h).trans_eq A1
  have sm {t} (h : 0 ≤ t) (k : t ≤ 1) : C.Small (A t) :=
    hy.mono (add_nonneg hx (P.smul_nonneg h hn)) (leY k)
  have diff (t s) : A t - A s = (t-s) • (Y-X) := by simp [A, sub_smul]
  obtain ⟨t,⟨ht,ht1⟩,hsec⟩ := right_secant (fun t => C.r (A t) U) (by
    rintro t ⟨ht,ht1⟩
    refine ⟨(Y-X) ⬝ₘ C.gauge * C.r (A t) U, ?_⟩
    rintro s ⟨hs,hst⟩
    have hg := rank_growth (sm hs (hst.trans ht1)) (sm ht ht1) (mono hst) U
    rwa [diff, Paint.dot_smul_left, mul_assoc] at hg)
  have htA := sm ht ht1.le
  have htY := leY ht1.le
  have hb := sub_pos.mpr hy.2
  obtain ⟨V,hV,he⟩ := drop_all hd htA.1 hb
    (sub_le_sub le_rfl (P.dot_mono_left htY C.gauge_nonneg)) U
  have hz := he 0 le_rfl (by rwa [zero_add])
  rw [zero_add] at hz
  refine ⟨V,hV,?_,?_⟩
  · rw [hz, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (rank_ratio htA hy htY U)) hb.le
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (P.dot_mono_left (sub_le_self Y htA.1) C.gauge_nonneg))
      (C.r_nonneg hy.dom U)
  · apply ge_of_tendsto (C.r_lim hn V)
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr ht1)] with s ⟨hs,hs1⟩
    have hs' : s+t ≤ 1 := (le_sub_iff_add_le).mp hs1
    have heq : s • (Y-X) + A t = A (s+t) := by
      rw [← eq_sub_iff_add_eq, diff, add_sub_cancel_right]
    have hu := hsec (s+t) (lt_add_of_pos_left _ hs) hs'
    rw [A1,A0,add_sub_cancel_right] at hu
    rw [le_div_iff₀ hs, he _ (P.smul_nonneg hs.le hn)
      (by rw [heq]; exact sm (add_nonneg hs.le ht) hs'), heq, hz, ← mul_sub,
      mul_assoc, mul_comm (C.r Y U - C.r X U)]
    exact mul_le_mul_of_nonneg_left hu hb.le

end Canvas

/-! ### Directional quotients at vanishing scale -/

@[expose] public section
open Tick

lemma dot_lim {x y : Tick → P.Swatch} {X Y} (hx : x ⇝ X) (hy : y ⇝ Y) :
    (fun τ => x τ ⬝ₘ y τ) ⇝ (X ⬝ₘ Y) := by
  have hc : Continuous (fun p : P.Swatch × P.Swatch => p.1 ⬝ₘ p.2) := by
    unfold Paint.dot
    fun_prop
  have hh := (hc.tendsto (X,Y)).comp (hx.prodMk_nhds hy)
  exact hh

/-- PSD directions tending to a limit. -/
structure Dir (x : Tick → P.Swatch) (X : P.Swatch) : Prop where
  lim : x ⇝ X
  nn : ∀ᶠ τ in ν, 0 ≤ x τ

variable {x y : Tick → P.Swatch} {X Y : P.Swatch} {C : Canvas P}

lemma Dir.const (h : 0 ≤ X) : Dir (fun _ => X) X :=
  ⟨tconst X, Eventually.of_forall fun _ => h⟩

lemma Dir.shrink (hx : Dir x X) : (fun τ => τ.s • x τ) ⇝ 0 := by
  simpa using s_lim.smul hx.lim

lemma Dir.small (C : Canvas P) (hx : Dir x X) : ∀ᶠ τ in ν, C.Small (τ.s • x τ) := by
  filter_upwards [hx.nn, (dot_lim hx.shrink (tconst C.gauge)).eventually_lt_const
    (show (0 ⬝ₘ C.gauge) < 1 by simp)] with τ hτ h
  exact ⟨P.smul_nonneg τ.pos.le hτ, h⟩

lemma Dir.le_of_pd (hx : Dir x X) (hy : Dir y Y) (h : P.PD (Y-X)) :
    ∀ᶠ τ in ν, x τ ≤ y τ := by
  filter_upwards [(hy.lim.sub hx.lim).eventually h.eventually] with τ hτ
  exact sub_nonneg.mp hτ.nonneg

namespace Canvas

variable (C)

/-- Directional quotient from zero. -/
def dq (τ : Tick) (X : P.Swatch) (U : C.Cut) :=
  (C.r (τ.s • X) U - len (C.cut U)) / τ.s

lemma dq_zero (τ U) : C.dq τ 0 U = 0 := by simp [dq, len_cut]

lemma s_dq (τ X U) :
    τ.s * C.dq τ X U = C.r (τ.s • X) U - len (C.cut U) :=
  mul_div_cancel₀ _ τ.pos.ne'

variable {C}

lemma dq_bot {τ : Tick} (h : τ.s • X ∈ C.dom) : C.dq τ X ⊥ = 0 := by
  simp [dq, C.r_bot h]

lemma dq_split {τ : Tick} (h : τ.s • X ∈ C.dom) (U V) :
    C.dq τ X (U ⊓ V) + C.dq τ X (U ⊔ V) = C.dq τ X U + C.dq τ X V := by
  unfold dq
  rw [← add_div, ← add_div, sub_add_sub_comm, C.r_split h, map_inf, map_sup, len_val,
    ← sub_add_sub_comm]

lemma dq_diff {τ : Tick} (hx : C.Small (τ.s • X)) (hy : C.Small (τ.s • Y))
    (hle : X ≤ Y) (U) :
    C.dq τ Y U - C.dq τ X U ≤ (Y-X) ⬝ₘ C.gauge * C.r (τ.s • Y) U := by
  apply le_of_mul_le_mul_left _ τ.pos
  rw [mul_sub, s_dq, s_dq, sub_sub_sub_cancel_right, ← mul_assoc, ← Paint.dot_smul_left,
    smul_sub]
  exact rank_growth hx hy (P.smul_mono_right τ.pos.le hle) U

lemma dq_le {τ : Tick} (hx : C.Small (τ.s • X)) (U) :
    C.dq τ X U ≤ X ⬝ₘ C.gauge * C.r (τ.s • X) U := by
  apply le_of_mul_le_mul_left _ τ.pos
  rw [s_dq, len_cut, ← mul_assoc, ← Paint.dot_smul_left]
  simpa only [sub_zero] using rank_growth C.small_zero hx hx.1 U

lemma dq_sub_le {τ : Tick} (hx : C.Small (τ.s • X)) (U) :
    C.dq τ X U - C.dq τ X ⊤ ≤
      X ⬝ₘ C.gauge * (C.r (τ.s • X) ⊤ - C.r (τ.s • X) U) := by
  apply le_of_mul_le_mul_left _ τ.pos
  rw [mul_sub, s_dq, s_dq, len_cut, len_cut, ← mul_assoc, ← Paint.dot_smul_left]
  simpa only [sub_zero] using corank_growth C.small_zero hx hx.1 U

variable (C)

lemma dq_diff_ub (hx : Dir x X) (hy : Dir y Y)
    (hle : ∀ᶠ τ in ν, x τ ≤ y τ) (U : Tick → C.Cut) :
    UB (fun τ => C.dq τ (y τ) (U τ) - C.dq τ (x τ) (U τ)) ((Y-X) ⬝ₘ C.gauge * (2 * total C.L)) := by
  apply (UB.of_lim ((dot_lim (hy.lim.sub hx.lim) (tconst C.gauge)).mul_const _)).mono
  filter_upwards [hx.small C, hy.small C, hle] with τ h₁ h₂ h
  exact (dq_diff h₁ h₂ h _).trans (mul_le_mul_of_nonneg_left (h₂.r_le _)
    (P.dot_nonneg (sub_nonneg.mpr h) C.gauge_nonneg))

lemma dq_bdd (hx : Dir x X) (U : Tick → C.Cut) :
    ∃ b, ∀ᶠ τ in ν, C.dq τ (x τ) (U τ) ≤ b := by
  simpa only [dq_zero, sub_zero] using
    (C.dq_diff_ub (.const le_rfl) hx hx.nn U).exists_upper

/-- The presentation family does not lose mass too fast. -/
def Tame (x : Tick → P.Swatch) (U : Tick → C.Cut) : Prop :=
  ∃ l, (fun τ => C.dq τ (x τ) (U τ)) ⇝ l

lemma tame_of (hx : Dir x X) (U : Tick → C.Cut)
    (h : ∃ b, ∀ᶠ τ in ν, b ≤ C.dq τ (x τ) (U τ)) : C.Tame x U :=
  exists_lim h (C.dq_bdd hx U)

variable {C} {U V : Tick → C.Cut}

lemma Tame.lower (hu : C.Tame x U) :
    ∃ b, ∀ᶠ τ in ν, b ≤ C.dq τ (x τ) (U τ) := by
  obtain ⟨l,hl⟩ := hu
  obtain ⟨b,hb⟩ := exists_lt l
  exact ⟨b,hl.eventually_const_le hb⟩

lemma Tame.of_le (hu : C.Tame y U) (hx : Dir x X) (hy : Dir y Y)
    (hle : ∀ᶠ τ in ν, x τ ≤ y τ) : C.Tame x U := by
  obtain ⟨a,ha⟩ := hu.lower
  obtain ⟨b,hb⟩ := (C.dq_diff_ub hx hy hle U).exists_upper
  refine C.tame_of hx U ⟨a-b,?_⟩
  filter_upwards [ha,hb] with τ h₁ h₂ using (by linarith only [h₁,h₂])

lemma Tame.inf (hu : C.Tame x U) (hv : C.Tame x V) (hx : Dir x X) :
    C.Tame x (fun τ => U τ ⊓ V τ) := by
  obtain ⟨a,ha⟩ := hu.lower
  obtain ⟨b,hb⟩ := hv.lower
  obtain ⟨c,hc⟩ := C.dq_bdd hx fun τ => U τ ⊔ V τ
  refine C.tame_of hx _ ⟨a+b-c,?_⟩
  filter_upwards [hx.small C, ha, hb, hc] with τ hs h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,dq_split hs.dom (U τ) (V τ)]

lemma Tame.r_diff (hu : C.Tame x U) :
    (fun τ => C.r (τ.s • x τ) (U τ) - len (C.cut (U τ))) ⇝ 0 := by
  obtain ⟨l,hl⟩ := hu
  simpa [s_dq] using s_lim.mul hl

lemma Tame.r_lim (hu : C.Tame x U) {b} (h : (fun τ => len (C.cut (U τ))) ⇝ b) :
    (fun τ => C.r (τ.s • x τ) (U τ)) ⇝ b := by
  simpa using hu.r_diff.add h

/-! ### Quotient recovery -/

variable (C)

lemma dq_stage {V : ℕ → C.Cut} {m} (h : Tendsto (fun n => C.d (V n)) atTop (𝓝 m))
    (hX : 0 ≤ X) :
    (fun τ => C.dq τ X (V τ.stage)) ⇝ (X ⬝ₘ m) := by
  have hout := dot_lim (tconst X) (h.comp stage_lim)
  have hin (i) : Tendsto (fun n => C.dq ⟨i,n⟩ X (V i)) atTop (𝓝 (X ⬝ₘ C.d (V i))) := by
    simp only [dq, len_cut]
    have hs : Tendsto (fun n => s ⟨i,n⟩) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun _ => Tick.pos _⟩
    exact (C.r_lim hX (V i)).comp hs
  have hd : (fun τ => C.dq τ X (V τ.stage) - X ⬝ₘ C.d (V τ.stage)) ⇝ 0 := by
    intro S hS
    refine eventually_tick (Eventually.of_forall fun i => ?_)
    have hh := (hin i).sub_const (X ⬝ₘ C.d (V i))
    rw [sub_self] at hh
    exact hh hS
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hd.add hout

lemma dq_const (hX : 0 ≤ X) (U : C.Cut) :
    (fun τ => C.dq τ X U) ⇝ (X ⬝ₘ C.d U) :=
  C.dq_stage (V := fun _ => U) tendsto_const_nhds hX

lemma dq_recover (hX : P.PD X) (hx : Dir x X)
    {V : ℕ → C.Cut} {m} (h : Tendsto (fun n => C.d (V n)) atTop (𝓝 m)) :
    (fun τ => C.dq τ (x τ) (V τ.stage)) ⇝ (X ⬝ₘ m) := by
  let U τ := V (stage τ)
  let d (Z : P.Swatch) := Z ⬝ₘ C.gauge * (2 * total C.L)
  let e (τ : Tick) : P.Swatch := τ.s • 1
  have hp (i) : P.PD (e i) := P.pd_one.smul i.pos
  have he : e ⇝ 0 := by simpa [e] using s_lim.smul_const (1 : P.Swatch)
  have hd : (fun i => d (e i)) ⇝ 0 := by
    simpa [d] using (dot_lim he (tconst C.gauge)).mul_const (2 * total C.L)
  apply tendsto_order.2
  constructor
  · intro b hb
    have hy := he.const_add X
    rw [add_zero] at hy
    have hl := hd.sub (dot_lim hy (tconst m))
    rw [zero_sub] at hl
    obtain ⟨i,hi⟩ := (hl.eventually_lt_const (neg_lt_neg hb)).exists
    have hy0 := (hX.add (hp i)).nonneg
    have hle := hx.le_of_pd (.const hy0) (by simpa using hp i)
    have hu := (C.dq_diff_ub hx (.const hy0) hle U).sub (C.dq_stage h hy0)
    rw [add_sub_cancel_left] at hu
    filter_upwards [hu.eventually_lt hi] with τ hτ
    dsimp [U] at hτ
    linarith only [hτ]
  · intro b hb
    have hy := (tconst X).sub he
    rw [sub_zero] at hy
    have hl := hd.add (dot_lim hy (tconst m))
    rw [zero_add] at hl
    obtain ⟨i,hi,hpd⟩ := ((hl.eventually_lt_const hb).and (hy.eventually hX.eventually)).exists
    have hle := (Dir.const hpd.nonneg).le_of_pd hx (by simpa using hp i)
    have hu := (C.dq_diff_ub (.const hpd.nonneg) hx hle U).add
      (UB.of_lim (C.dq_stage h hpd.nonneg))
    simp only [sub_sub_cancel, U, sub_add_cancel] at hu
    exact hu.eventually_lt hi

/-! ### Asymptotic capture -/

variable {C}

lemma len_has_lim {L : Type*} [RankLat L] (f : Tick → L) : ∃ b, (fun τ => len (f τ)) ⇝ b :=
  exists_lim ⟨_, Eventually.of_forall fun _ => len_nonneg _⟩
    ⟨_, Eventually.of_forall fun _ => len_le_total _⟩

/-- A lower bound on degrees tested along a sequence approaching a PD
point makes the presentation degree matrices precompact. -/
lemma d_has_lim (hx : x ⇝ X) (hX : P.PD X) {a}
    (h : ∀ᶠ τ in ν, a ≤ x τ ⬝ₘ C.d (U τ)) : ∃ m, (fun τ => C.d (U τ)) ⇝ m := by
  obtain ⟨c,hc,hle⟩ := hX.exists_locally_le
  obtain ⟨M,hM⟩ : ∃ M, ∀ U, C.d U ≤ M := C.draft.bdd
  obtain ⟨b,hb⟩ := (UB.of_lim (dot_lim hx (tconst M))).exists_upper
  obtain ⟨m,_,hm⟩ := has_lim (f := fun τ => C.d (U τ))
    (isCompact_closedBall M ((b - a)/c)) (by
      filter_upwards [h, hx.eventually hle, hb] with τ h₁ h₂ h₃
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      apply (P.norm_le_dot_one (sub_nonneg.mpr (hM _))).trans
      rw [le_div_iff₀ hc, mul_comm, ← Paint.dot_smul_right]
      apply (P.dot_mono_right (sub_nonneg.mpr (hM _)) h₂).trans
      rw [Paint.dot_comm, Paint.dot_sub_right]
      exact sub_le_sub h₃ h₁)
  exact ⟨m,hm⟩

/-- Capture positive definite increments: for end-tame presentations,
quotient differences are bounded above by degree limits of presentations
at vanishing distance in rank. -/
lemma capture_lim (hd : C.Drop) (hx : Dir x X) (hy : Dir y Y) (hpd : P.PD (Y-X))
    (hu : C.Tame y U) :
    ∃ (V : Tick → C.Cut) (m : P.Swatch),
      ((fun τ => dist (C.cut (V τ)) (C.cut (U τ))) ⇝ 0) ∧
      ((fun τ => C.d (V τ)) ⇝ m) ∧
      UB (fun τ => C.dq τ (y τ) (U τ) - C.dq τ (x τ) (U τ)) ((Y-X) ⬝ₘ m) := by
  have hle := hx.le_of_pd hy hpd
  obtain ⟨a,ha⟩ := hu.of_le hx hy hle
  obtain ⟨b,hb⟩ := hu
  let k (τ : Tick) := 1 - (τ.s • y τ) ⬝ₘ C.gauge
  have hk : k ⇝ 1 := by simpa [k] using (tconst 1).sub (dot_lim hy.shrink (tconst C.gauge))
  have ev : ∀ᶠ τ in ν, ∃ V, V ≤ U τ ∧
      k τ ^ 2 * C.r (τ.s • y τ) (U τ) ≤ len (C.cut V) ∧
      k τ * (C.dq τ (y τ) (U τ) - C.dq τ (x τ) (U τ)) ≤ (y τ - x τ) ⬝ₘ C.d V := by
    filter_upwards [hle, hx.small C, hy.small C] with τ hl h₁ h₂
    obtain ⟨V,hV,hr,hg⟩ := capture hd h₁.1 h₂ (P.smul_mono_right τ.pos.le hl) (U τ)
    refine ⟨V,hV,by rwa [len_cut],?_⟩
    apply le_of_mul_le_mul_left _ τ.pos
    rwa [mul_left_comm, mul_sub, s_dq, s_dq, sub_sub_sub_cancel_right, ← Paint.dot_smul_left,
      smul_sub]
  obtain ⟨V,hV⟩ := ev_choose ev
  have hmul := hk.mul (hb.sub ha)
  rw [one_mul] at hmul
  obtain ⟨c,hc⟩ := exists_lt (b-a)
  obtain ⟨m,hm⟩ := d_has_lim (U := V) (hy.lim.sub hx.lim) hpd (a := c) (by
    filter_upwards [hmul.eventually_const_le hc, hV] with τ h₁ h₂ using h₁.trans h₂.2.2)
  refine ⟨V,m,?_,hm,?_⟩
  · obtain ⟨r,hr⟩ := len_has_lim (fun τ => C.cut (U τ))
    have hrl := hr.sub ((hk.pow 2).mul (Tame.r_lim (x := y) ⟨b,hb⟩ hr))
    rw [one_pow, one_mul, sub_self] at hrl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tconst 0) hrl
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hV] with τ hτ
    rw [dist_rank_of_le (OrderHomClass.mono C.cut hτ.1)]
    exact sub_le_sub le_rfl hτ.2.1
  · exact (UB.of_lim (hb.sub ha)).relax
      (le_of_tendsto_of_tendsto hmul (dot_lim (hy.lim.sub hx.lim) hm)
        (hV.mono fun _ hτ => hτ.2.2))

lemma capture_lim_zero (hd : C.Drop) (hx : Dir x X) (hpd : P.PD X) (hu : C.Tame x U) :
    ∃ (V : Tick → C.Cut) (m : P.Swatch),
      ((fun τ => dist (C.cut (V τ)) (C.cut (U τ))) ⇝ 0) ∧
      ((fun τ => C.d (V τ)) ⇝ m) ∧
      UB (fun τ => C.dq τ (x τ) (U τ)) (X ⬝ₘ m) := by
  simpa only [dq_zero, sub_zero] using
    capture_lim hd (.const le_rfl) hx (by simpa) hu

end Canvas
end
end OAI.NumberTheory.BSD.C05.Variation
