module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Head
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge

/-!
# Gaining weight up to a scale

If an equation on the wedge is satisfied to infinite order with
respect to a small scale `d`, we can clip its solution below
angular radius `d`, getting good wedge bounds above the clipping.
This also works with parameters; we use the equation only one
slice at a time, and recover derivative estimates by interpolation.

Used for the capsule `trim` construction. We first treat the linear
PDE and angular cutoff estimates, then apply to playback.

We also conclude the capsule comparisons with free JP.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Wedge

open Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {d : Hy ℝ}

namespace Clip

abbrev scale (d : ℝ) (n : ℕ) (A : ℝ → ℝ) : ℝ → ℝ :=
  fun t => d ^ n * A t

lemma scale_mono (hd : Ev (d ∈ Ioc 0 1)) {n m : ℕ} (h : m ≤ n) (t : Hy ℝ) :
    scale d n A t ≲[B] scale d m A t := by
  refine .mul (.of_abs_le ?_) .rfl
  filter_upwards [hd] with _ hd
  simpa only [abs_pow, abs_of_pos hd.1] using pow_le_pow_of_le_one hd.1.le hd.2 h

lemma scale_le (hd : Ev (d ∈ Ioc 0 1)) (n : ℕ) (t : Hy ℝ) :
    scale d n A t ≲[B] A t := by
  simpa [scale] using scale_mono (B := B) (A := A) hd (Nat.zero_le n) t

private lemma either (r d a l g b : ℝ) (n k : ℕ)
    (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < d) (hk : g - l ≤ (b - g) * k) :
    |a * r ^ b| ≤ |d ^ n * a * r ^ g| ∨
      |d ^ (n + n * k) * a * r ^ l| ≤ |d ^ n * a * r ^ g| := by
  simp only [abs_mul, abs_pow, abs_of_pos (Real.rpow_pos_of_pos hr _), abs_of_pos hd]
  rw [mul_comm (d ^ n) |a|, mul_assoc]
  rcases le_total (r ^ (b - g)) (d ^ n) with h|h
  · left; gcongr
    rwa [Real.rpow_sub hr, div_le_iff₀ (Real.rpow_pos_of_pos hr _)] at h
  · right
    rw [mul_comm _ |a|, mul_assoc, pow_add, pow_mul, mul_assoc]
    gcongr
    rw [← le_div_iff₀ (Real.rpow_pos_of_pos hr _), ← Real.rpow_sub hr]
    apply le_trans (pow_le_pow_left₀ (pow_nonneg hd.le _) h k)
    rw [← Real.rpow_mul_natCast hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr' hk

lemma interpolate (hs : WValid S) (hd : Ev (d ∈ Ioc 0 1)) (n k : ℕ)
    {l g b : ℝ} (hk : g - l ≤ (b - g) * k)
    {u : Hy (V 4 → E)}
    (hu : WField B S A b u) (hv : WField B S (scale d (n + n * k) A) l u) :
    WField B S (scale d n A) g u := by
  obtain ⟨v, hsmooth, hp⟩ := hv
  have h := hsmooth.mono (fun _ _ => scale_le hd _ _)
  have high := (hu.sub h.field).pure hs (.const b) hp.lower
  refine ⟨v, hsmooth.mono (fun _ _ => scale_mono hd (by omega) _), ?_, hp.lower⟩
  intro x hx
  rcases ev_or.mp ((hs.valid.and (hd.and hx)).mono fun h =>
    either _ _ (A (x 0)) _ _ _ n k (h.1.ρ_pos h.2.2) (h.1.ρ_lt_one_band h.2.2).le h.2.1.1 hk)
    with h | h
  · exact (high.band x hx).mono (.of_abs_le h)
  · exact (hp.band x hx).mono (.of_abs_le h)

/-- Weight improved modulo errors rapid in d. -/
def Improved (B : Budget) (S : Hy Sector) (A : Hy (ℝ → ℝ))
    (d : Hy ℝ) (g c : ℝ) (u : Hy (V 4 → E)) : Prop :=
  ∀ n : ℕ, ∃ x : Hy (V 4 → E), WPure B S (scale d n A) g x ∧ WPure B S A c (u - x)

section PDE

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {l : Hy (V 4 → LC ι ℝ)} {u : Hy (V 4 → ι → ℝ)} {δ : Hy ℝ}

lemma scale_gap {b : Hy ℝ} (h : InverseGap B S δ l A b)
    (hd : Ev (d ∈ Ioc 0 1)) (n : ℕ) : InverseGap B S δ l (scale d n A) b := by
  refine ⟨h.zoom, { h.ind with
    pos := (hd.and h.ind.pos).mono fun h t ht => mul_pos (pow_pos h.1.1 _) (h.2 t ht)
    local_bound := fun s t hs ht hst => .mul .rfl (h.ind.local_bound s t hs ht hst)
    gap := ?_ }, h.cont.mono fun h => continuousOn_const.mul h⟩
  obtain ⟨ε, he, hg⟩ := h.ind.gap
  refine ⟨ε, he, fun s t ht hst => ?_⟩
  have e [UIdx] (a t : ℝ) : a * scale d n A t = d ^ n * (a * A t) := mul_left_comm ..
  simp only [e]
  exact .mul .rfl (hg s t ht hst)

variable [CorrectAPI]

lemma inverse {b : Hy ℝ} (h : InverseGap B S δ l A b)
    (hu : WField B S A (b - 1) u) :
    ∃ x : Hy (V 4 → ι → ℝ), WPure B S A b x ∧
      WSmooth B S.domain A (applyLC l x - u) := by
  have w (z : ℂ) : WField B S A (b - 1) (Cx.pair u 0 z) := by
    simp only [Cx.pair_apply, smul_zero, sub_zero]
    exact hu.map (z.re • ContinuousLinearMap.id ℝ _)
  obtain ⟨hx, hs⟩ := Sector.correct_works.solves h one_pos w 1
  exact ⟨_, hx, by simpa [Cx.pair_apply] using hs⟩

variable [ZoomAPI]

/-- Gain weight on a solution by subtracting approximate solutions
for the (tiny but low-weight) imperfect-equation errors. -/
lemma improve {a g b c : ℝ}
    (h : InverseGap B S δ l A g) (hd : Ev (d ∈ Ioc 0 1))
    (hgb : g < b) (hbc : b ≤ c)
    (hu : WPure B S A b u)
    (hf : ∀ n : ℕ, ∃ e : Hy (V 4 → ι → ℝ), WField B S (scale d n A) a e ∧
      WField B S A (c - 1) (applyLC l u - e)) :
    Improved B S A d g c u := by
  intro n
  have hs := h.ind.valid
  -- Interpolate the tiny error up to a weight allowing inversion.
  obtain ⟨k, hk⟩ := exists_nat_gt ((g - 1 - a) / (b - 1 - (g - 1)))
  rw [div_lt_iff₀' (by linarith only [hgb])] at hk
  obtain ⟨e, he, hdif⟩ := hf (n + n * k)
  have he' : WField B S A (b - 1) e := by
    have hp := (h.zoom.rules.op hu).field
    simp only [one_mul] at hp
    simpa only [sub_sub_cancel] using hp.sub
      (hdif.mono_b hs (.of_forall (sub_le_sub_right hbc _)))
  obtain ⟨x, hx, hx'⟩ := inverse (scale_gap h hd n) (interpolate hs hd n k hk.le he' he)
  have low := (hu.mono_b hs (.of_forall hgb.le)).sub
    (hx.mono (fun _ _ => scale_le hd _ _))
  refine ⟨x, hx, h.gain low (.const c) ?_⟩
  refine (hdif.sub (hx'.mono (fun _ _ => scale_le hd _ _)).field).congr hs ?_
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  filter_upwards [hu.cd hs 2 y hy, hx.cd hs 2 y hy] with _ hu hx
  simp only [Pi.sub_apply, applyLC_sub l hu hx, sub_sub_sub_cancel_right]

end PDE

section Angular

def mask (S : Sector) (d : ℝ) (x : V 4) : ℝ :=
  Real.smoothTransition (2 - S.ρ (sp x) / d)

lemma mask_band (hs : WValid S) (hd : Ev (0 < d)) :
    WBand B S 1 0 (mask S d) := by
  unfold mask
  simp only [div_eq_inv_mul]
  exact WBand.rho_cut hs (φ := fun z => Real.smoothTransition (2 - z))
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
    (fun _ hz => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.le))
    (hd.mono fun h => (inv_pos.mpr h).le)

lemma mask_zero {S : Sector} (hs : S.Valid) {d : ℝ} (hd : 0 < d)
    {x : V 4} (hx : 2 * d < S.ρ (sp x)) :
    mask S d =ᶠ[𝓝 x] 0 := by
  filter_upwards [(hs.continuous_ρ.comp continuous_sp).continuousAt.eventually
    (lt_mem_nhds hx)] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hd).mpr hy.le))

lemma mask_one {S : Sector} {d : ℝ} (hd : 0 < d)
    {x : V 4} (hx : S.ρ (sp x) ≤ d) : mask S d x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [(div_le_one hd).mpr hx])

variable {U : Hy (Set X)} {u : Hy (X → V 4 → E)} {b : ℝ}

abbrev applyMask (S : Sector) (d : ℝ) (u : X → V 4 → E) : X → V 4 → E :=
  fun p x => mask S d x • u p x

lemma masked (hs : WValid S) (hd : Ev (0 < d))
    (hu : JointPure B U S A b u) :
    JointPure B U S A b (applyMask S d u) where
  band p hp x hx := by
    have m := JointBand.of_const (mask_band (B := B) hs hd) p hp x hx
    simp only [Pi.one_apply, Real.rpow_zero, mul_one] at m
    simpa only [one_mul] using m.smul (hu.band p hp x hx)
  lower := by
    filter_upwards [hu.lower] with _ h p hp x hx
    simp [applyMask, h p hp hx]

lemma masked_decay (hs : WValid S) (hd : Ev (0 < d)) {ε : ℝ} (he : 0 ≤ ε)
    (hu : JointPure B U S A b u) :
    JointPure B U S (fun t => d ^ ε * A t) (b - ε) (applyMask S d u) where
  lower := (masked hs hd hu).lower
  band p hp x hx := by
    rcases ev_or.mp (show Ev (S.ρ (sp x) ≤ 2 * d ∨ 2 * d < S.ρ (sp x)) from
      .of_forall (le_or_gt ..)) with h | h
    · apply ((masked hs hd hu).band p hp x hx).mono
      refine .trans (y := (2 : ℝ) ^ ε * (d ^ ε * A (x 0) * S.ρ (sp x) ^ (b - ε))) (.of_abs_le ?_) ?_
      · filter_upwards [hs.valid, hx, h, hd] with _ hs hx h hd
        rw [← mul_assoc, ← mul_assoc, ← Real.mul_rpow (by norm_num) hd.le]
        have hr := hs.ρ_pos hx
        nth_rw 1 [show b = ε + (b - ε) by ring]
        rw [Real.rpow_add hr, ← mul_assoc, mul_comm (A _)]
        simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
          abs_of_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hd) _)]
        gcongr
      · simpa using (Budget.Bound.const ((2 : ℝ) ^ ε)).mul
          (Budget.Bound.refl (d ^ ε * A (x 0) * S.ρ (sp x) ^ (b - ε)))
    · refine .congr .zero ?_
      filter_upwards [hs.valid, hd, h] with _ hs hd h
      filter_upwards [((S.tendsto_zoom x).comp (continuous_snd.tendsto (p, 0))).eventually
        (mask_zero hs hd h)]
        with z hz
      change mask S d (S.zoom x z.2) = 0 at hz
      simp [applyMask, hz]

variable {g c : ℝ}

lemma Improved.value {v : Hy (V 4 → E)} (h : Improved B S A d g c v)
    (hs : WValid S) (hd : Ev (0 < d)) {x : Hy (V 4)} (hx : Ev (x ∈ S.band))
    (hl : Ev (d ≤ S.ρ (sp x))) :
    ‖v x‖ ≲[B] A (x 0) * S.ρ (sp x) ^ c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (c - g)
  obtain ⟨w, hw, hv⟩ := h n
  have small : ‖w x‖ ≲[B] A (x 0) * S.ρ (sp x) ^ c := by
    refine (hw.band.val x hx).trans (.of_abs_le ?_)
    filter_upwards [hs.valid, hd, hx, hl] with _ hs hd hx hl
    have hr := hs.ρ_pos hx
    simp only [scale, abs_mul, abs_pow, abs_of_pos hd, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    rw [mul_comm (d ^ n), mul_assoc]
    gcongr
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hl n)
      (Real.rpow_nonneg hr.le g)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr (hs.ρ_lt_one_band hx).le (sub_le_iff_le_add.mp hn.le)
  refine Budget.Bound.trans (.of_abs_le ?_) ((hv.band.val x hx).add small)
  refine .of_forall ?_
  intro
  simp only [Pi.sub_apply, abs_norm]
  apply le_trans _ (le_abs_self _)
  simpa using norm_add_le (v x - w x) (w x)

lemma off_mask [JointInterpAPI]
    (hu : JointPure B U S A b u)
    (himp : ∀ p : Hy X, Ev (p ∈ U) → Improved B S A d g (c + 1) (u p))
    (hU : ParamRegion B U) (hs : WValid S) (ht : Ev (S.time = univ))
    (ha : Steady A) (hd : Ev (0 < d)) :
    JointPure B U S A c (u - applyMask S d u) := by
  refine (hu.sub (masked hs hd hu)).interp hU hs ht ha (.const b) (.const c) one_pos ?_
  intro p hp x hx _
  rcases ev_or.mp (show Ev (d ≤ S.ρ (sp x) ∨ S.ρ (sp x) ≤ d) from
    .of_forall (le_total ..)) with h | h
  · refine Budget.Bound.trans (.of_abs_le ?_) ((himp p hp).value hs hd hx h)
    exact .of_forall (by
      simp only [Pi.sub_apply, applyMask, abs_norm]
      intro
      nth_rw 1 [← one_smul ℝ (u p x)]
      unfold mask
      rw [← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self _ (Real.smoothTransition.nonneg _)))
  · apply Budget.Bound.of_abs_le
    filter_upwards [hd, h] with _ hd h
    simp [applyMask, mask_one hd h]
    positivity

end Angular

/-! ## Passing the smallness of jets up from the lower region -/

/-- Mean value bound applied through order k on a segment of size d. -/
lemma jet_segment {k : ℕ} {x y : Hy X} {f : Hy (X → E)} {a : Hy ℝ}
    (hy : JetAt B k (d * a) f y)
    (hd : ‖x - y‖ ≲[B] d)
    (h : ∀ z : Hy X, Ev (z ∈ segment ℝ x y) → JetAt B (k + 1) a f z) :
    JetAt B k (d * a) f x := by
  obtain ⟨C, hC, _, hb⟩ := jetAt_uniform B (· ∈ segment ℝ x y)
    (fun _ => k + 1) (fun _ => a) (fun _ => f) (fun z => z) h
  have hdist : ‖x - y‖ * (C * |a|) ≲[B] d * a :=
    hd.mul (hC.mul_left (.of_abs_le (.of_forall (by simp))))
  refine .of_bound (hdist.add hy.bound) ?_
  filter_upwards [hb] with i hb
  refine ⟨(hb _ (left_mem_segment ..)).1.of_le (by exact_mod_cast Nat.le_succ k),
    jnorm_le_iff.mpr fun j hj =>
      (norm_le_norm_sub_add _ _).trans (add_le_add ?_ (iteratedFDeriv_le_jnorm hj))⟩
  rw [mul_comm]
  refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    ?_ ?_ (right_mem_segment ..) (left_mem_segment ..)
  · exact fun z hz => (hb z hz).1.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_of_le hj)
  · intro z hz
    have e := (iteratedFDeriv_le_jnorm (Nat.succ_le_succ hj)).trans (hb z hz).2
    rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.norm_map] at e

private lemma descend {S : Sector} (hs : S.Valid) (p : X)
    {x : V 4} (hx : x ∈ S.band) :
    ∃ y ∈ S.lower, y 0 = x 0 ∧
      ‖(p, x) - (p, y)‖ ≤ (S.hi - S.lo + 1) * S.ρ (sp x) ∧
      ∀ z ∈ segment ℝ (p, x) (p, y), z.1 = p ∧ z.2 0 = x 0 ∧ z.2 ∈ S.domain := by
  obtain ⟨t, w, θ, rfl⟩ : ∃ t w θ, x = tx t (tx w θ) :=
    ⟨x 0, sp x 0, sp (sp x), by simp⟩
  let r := S.r.rho θ
  have hr := hs.ρ_pos hx
  have hw := Sector.lo_le hx
  obtain ⟨⟨ht, hR, hbot, htop⟩, -⟩ := hx
  simp only [sp_tx, tx_zero, Sector.ρ] at *
  have hb : S.bot < r * S.lo :=
    hs.bot.trans (mul_lt_mul_of_neg_right hR (hs.lo.trans (by norm_num)))
  obtain ⟨v, hv, hv'⟩ := exists_between (max_lt hb (sub_lt_self _ hr))
  obtain ⟨hv₁, hv₂⟩ := max_lt_iff.mp hv
  refine ⟨tx t (tx v θ), ⟨ht, ?_⟩, rfl, ?_, ?_⟩
  · simpa only [Sector.lowerSpace, mem_ofPred, Sector.ρ, sp_tx, tx_zero] using
      And.intro hR (And.intro hv₁ hv')
  · have wh : w ≤ r * S.hi :=
      htop.le.trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg hr.le _)) hr.le)
    simp [Prod.norm_def, ← tx_sub, norm_tx, abs_of_pos (sub_pos.mpr (hv'.trans_le hw))]
    have : w - v ≤ (S.hi - S.lo + 1) * r := by linarith only [wh, hv₂]
    exact ⟨sub_le_iff_le_add.mp this, (sub_nonneg.mpr (hv'.le.trans hw)).trans this⟩
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, ← tx_smul, ← tx_add,
      ← add_smul, ← add_mul, hab, one_smul, one_mul,
      tx_zero, Sector.domain, mem_ofPred, sp_tx, Sector.space, Sector.ρ]
    exact ⟨trivial, trivial, ht, hR, convex_Ioo S.bot _ ⟨hbot, htop⟩
      ⟨hv₁, (hv'.trans_le hw).trans htop⟩ ha hb hab⟩

lemma small_band {S : Sector} (hs : S.Valid)
    {p : Hy X} {f : Hy (X × V 4 → E)} {k : ℕ}
    (h : ∀ x : Hy (V 4), Ev (x ∈ S.domain) → JetAt B (k + 1) (A (x 0)) f (p, x))
    (hl : ∀ x : Hy (V 4), Ev (x ∈ S.lower) → JetAt B k (d * A (x 0)) f (p, x))
    {x : Hy (V 4)} (hx : Ev (x ∈ S.band)) (hd : Ev (S.ρ (sp x) ≤ 2 * d)) :
    JetAt B k (d * A (x 0)) f (p, x) := by
  obtain ⟨y, hy⟩ := ev_exists.mp (hx.mono fun hh => descend hs p hh)
  apply jet_segment (y := (p, y))
  · exact (hl y hy.left).mono (.of_ev_eq (hy.mono fun h => by rw [h.2.1]))
  · refine Budget.Bound.trans (y := (S.hi - S.lo + 1) * (2 * d))
      (.of_le (.of_forall (norm_nonneg _)) ?_) ?_
    · filter_upwards [hy, hd] with _ hy hd
      exact hy.2.2.1.trans (mul_le_mul_of_nonneg_left hd (by linarith only [hs.hi, hs.lo]))
    · simpa [← mul_assoc] using (Budget.Bound.const ((S.hi - S.lo + 1) * 2)).mul
        (Budget.Bound.refl d)
  · intro z hz
    have hv := (hy.and hz).mono (fun h => h.1.2.2.2 _ h.2)
    exact ((h z.2 hv.right.right).mono (.of_ev_eq (hv.mono fun h => by rw [h.2.1]))).congr_point
      (hv.mono fun h => Prod.ext h.1.symm rfl)

end Clip

namespace Capsule.Torque

open Clip Branching.EAlg SmoothBranching.EAlg

local notation "FF" => V 4 → Ten ℝ
variable {θ : Turf} {c : Capsule} {U : Hy (Set X)} {b : ℝ}
variable {h h₀ R f : Hy (X → FF)}

/-- Verify the residual estimate.

* At `ρ > 2d`, no change.
* At `ρ ≤ 2d`, use a uniform bound one derivative up, and take a segment (length
  order d or less) to the lower region, where the formula has not changed either. -/
lemma finish {h' R' : Hy (X → FF)} (ht : c.Torque θ B U A d b h h₀ R f)
    (hs : c.S.Valid) (ha : Steady A)
    (hh : JointPure B U c.S A b h')
    (hc : JointPure B U c.S (fun t => d ^ (0.01 * θ.α) * A t)
      (c.lead + 0.1 * θ.α) (h' - h))
    (hj : ∀ p : Hy X, Ev (p ∈ U) → ∀ x : Hy (V 4), Ev (x ∈ c.S.domain) →
      JetAt B (θ.prominence - 10 + 1) (A (x 0)) (fun z => R' z.1 z.2) (p, x))
    (he : ∀ p : Hy X, Ev (p ∈ U) → ∀ x : Hy (V 4),
      Ev (x ∈ c.S.lower) ∨ (Ev (x ∈ c.S.band) ∧ Ev (2 * d < c.S.ρ (sp x))) →
      Ev ((fun z => R' z.1 z.2) =ᶠ[𝓝 (p, x)] (fun z => R z.1 z.2))) :
    c.Trimmed θ B U A d b h h' R' f := by
  refine ⟨hh, hc, fun p hp x hx => ?_⟩
  let k := θ.prominence - 10
  let r : Hy (X × V 4 → Ten ℝ) := fun z => (R' - f) z.1 z.2
  suffices j : JetAt B k (d * A (x 0)) r (p, x) by
    refine ⟨j.cd, j.bound.trans_strict ?_⟩
    simpa using ht.tiny.mul_bound (Budget.Bound.refl (A (x 0)))
      (ha.pos.mono fun h => (h _).ne')
  have germ (x : Hy (V 4))
      (hy : Ev (x ∈ c.S.lower) ∨ (Ev (x ∈ c.S.band) ∧ Ev (2 * d < c.S.ρ (sp x)))) :
      Ev (r =ᶠ[𝓝 (p, x)] fun z => (R - f) z.1 z.2) :=
    (he p hp x hy).mono fun e => e.sub .rfl
  have low (x : Hy (V 4)) (hx : Ev (x ∈ c.S.lower)) :
      JetAt B k (d * A (x 0)) r (p, x) := by
    simpa only [pow_one] using (ht.lower 1 p hp x hx k).congr (germ x (.inl hx))
  rcases domain_cases hx with hl | hb
  · exact low x hl
  rcases ev_or.mp (show Ev (c.S.ρ (sp x) ≤ 2 * d ∨ 2 * d < c.S.ρ (sp x)) from
    .of_forall (le_or_gt ..)) with h | h
  · exact small_band hs (fun y hy => (hj p hp y hy).sub (ht.target p hp y hy (k + 1)))
      low hb h
  · refine (((ht.band (10 + k + 1)).jet hs.wvalid k hp hb).congr
      (germ x (.inr ⟨hb, h⟩))).mono (.of_abs_le ?_)
    filter_upwards [hb, h, ht.pos, ha.pos] with _ hb h hd ha
    have hr := hs.ρ_pos hb
    rw [show -10 - (k : ℝ) = -(↑(10 + k : ℕ)) by push_cast; ring,
      Real.rpow_neg hr.le, Real.rpow_natCast]
    have hp := ha (x 0)
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity), pow_succ,
      mul_assoc _ d, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm (d * _)]
    gcongr
    linarith only [h, hd]

lemma trim_high [JointInterpAPI] (ht : c.Torque θ B U A d b h h₀ R f)
    {g : ℝ} (himp : ∀ p : Hy X, Ev (p ∈ U) → Improved B c.S A d g (b + 1) (h p))
    (hu : ParamRegion B U) (hs : c.S.Valid) (htime : c.S.time = univ)
    (ha : Steady A) :
    JointPure B U c.S A b (c.trimEach d h h₀) := by
  have off := off_mask ht.low himp hu hs.wvalid (.of_forall htime) ha ht.pos
  convert off.add (masked hs.wvalid ht.pos ht.high) using 1
  funext i p x
  simp only [trimEach, trim, applyMask, mask, smul_sub, Pi.add_apply, Pi.sub_apply]
  abel

lemma trim_change (ht : c.Torque θ B U A d b h h₀ R f)
    (hs : c.S.Valid) (hα : 0 < θ.α) (hb : c.start θ ≤ b) :
    JointPure B U c.S (fun t => d ^ (0.01 * θ.α) * A t)
      (c.lead + 0.1 * θ.α) (c.trimEach d h h₀ - h) := by
  have low := (ht.high.mono_b hs.wvalid (.of_forall hb)).sub ht.low
  have change := masked_decay hs.wvalid ht.pos
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.01) hα.le) low
  have le : c.lead + 0.1 * θ.α ≤ c.start θ - 0.01 * θ.α := by
    unfold start; linarith only [hα]
  convert change.mono_b hs.wvalid (.of_forall le) using 1
  funext i p x
  simp [trimEach, trim, applyMask, mask, smul_sub]

lemma error [LowerAPI] (ht : c.Torque θ B U A d b h h₀ R f)
    (hs : c.S.Valid) (ha : Steady A) {p : Hy X} (hp : Ev (p ∈ U)) (n : ℕ) :
    WField B c.S (scale d n A) (-10) (R p - f p) := by
  have lower := (ht.lower n).slice hp
  have sm := lower.extend_domain hs.wvalid
    (ha.cont.mono fun h => (continuous_const.mul h).continuousOn)
  refine ⟨_, sm, ?_, ?_⟩
  · exact ((ht.band n).slice hp).sub ((sm.band hs.wvalid).mono_b hs.wvalid
      (.of_forall (by norm_num)))
  · exact .of_forall fun hx => sub_eq_zero.mpr (c.S.extend_eqOn _ hx).symm

end Capsule.Torque

/-! ## Application to playback -/

namespace Clip

open Stagecraft Capsule Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Frame SmoothBranching.Ultra.Frame Branching.EAlg SmoothBranching.EAlg

local notation "FF" => V 4 → Ten ℝ

/-- Source with a rapid low-weight error. -/
def Split (B : Budget) (S : Hy Sector) (A : Hy (ℝ → ℝ))
    (d : Hy ℝ) (c : ℝ) (y : Hy FF) :=
  ∀ n : ℕ, ∃ e : Hy FF, WField B S (scale d n A) (-10) e ∧ WField B S A c (y - e)

variable {c : ℝ} {y z : Hy FF}

lemma Split.high (hy : WField B S A c y) : Split B S A d c y :=
  fun _ => ⟨0, .zero, by simpa⟩

lemma Split.sub (hy : Split B S A d c y) (hz : Split B S A d c z) :
    Split B S A d c (y - z) := by
  intro n
  obtain ⟨e, he, he'⟩ := hy n
  obtain ⟨f, hf, hf'⟩ := hz n
  have eq [UIdx] := sub_sub_sub_comm y z e f
  exact ⟨e - f, he.sub hf, by simp only [eq]; exact he'.sub hf'⟩

lemma Improved.op [ZoomAPI] {d' δ : Hy ℝ} {b g c' : ℝ} {l : Hy (V 4 → LC SymIx ℝ)}
    (h : Improved B S 1 d g c y) (hz : Zoom B S A δ l)
    (hy : WPure B S 1 b y) (hs : WValid S)
    (hd : Ev (0 ≤ d)) (hle : Ev (d ≤ d'))
    (hg : -10 ≤ g - 1) (hc : c' ≤ c - 1) :
    Split B S A d' c' (applyLC l y) := by
  intro n
  obtain ⟨x, hx, hx'⟩ := h n
  refine ⟨applyLC l x,
    (((hz.rules.op hx).field.mono_b hs (.of_forall hg)).mono ?_), ?_⟩
  · intro t _
    apply Budget.Bound.of_abs_le
    filter_upwards [hd, hle] with _ hd hle
    simp only [scale, Pi.mul_apply, Pi.one_apply, mul_one, abs_mul, abs_pow]
    rw [mul_comm]
    gcongr
  · have e := hz.rules.op hx'
    simp only [mul_one] at e
    refine (e.field.mono_b hs (.of_forall hc)).congr hs ?_
    refine ev_forall.mpr fun z => ev_imp.mpr fun h => ?_
    filter_upwards [hy.cd hs 2 z h, hx.cd hs 2 z h] with _ hy hx
    exact (applyLC_sub l hy hx).symm

end Clip

namespace Capsule

open Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg Branching.Frame SmoothBranching.Frame SmoothBranching.Ultra.Frame Clip Stagecraft Stagecraft.Ledger

local notation "FF" => V 4 → Ten ℝ

variable {θ : Turf} {c : Capsule} {U : Hy (Set X)} {p : Hy X}
    {g v : Hy (X → Packet θ)} {d' : Hy ℝ}
    {h h₀ k k₀ f df : Hy (X → FF)}

namespace Torque

variable {b : ℝ} {r r₀ : Hy (X → FF)} (ht : c.Torque θ B U A d b h h₀ r f)
include ht

lemma split [LowerAPI] (hs : c.S.Valid) (ha : Steady A) (hp : Ev (p ∈ U)) (b' : ℝ) :
    Split B c.S A d b' (r p) :=
  fun n => ⟨r p - f p, ht.error hs ha hp n, by simpa using (ht.target.slice hp).field⟩

lemma calm (hs : c.S.Valid) : Calm B U c A r := by
  have he := ht.band 0
  simp only [pow_zero, one_mul] at he
  have hc : JointBand B U c.S A (-10) r := by
    simpa using he.add ((ht.target.band hs.wvalid).mono_b hs.wvalid (.of_forall (by norm_num)))
  intro D hD
  have e : D.r.Cost (A D.hour) (-10) r := hc _ D.hp _ D.hx
  exact e.far hD

end Torque

def clearOf (c : Capsule) (d : ℝ) : Set (V 4) :=
  c.S.lower ∪ {x | 2 * d < c.S.ρ (sp x)}

lemma clearOpen (hs : c.S.Valid) (d : ℝ) : IsOpen (clearOf c d) :=
  hs.isOpen_lower.union (isOpen_lt continuous_const (hs.continuous_ρ.comp continuous_sp))

def Away (U : Hy (Set X)) (c : Capsule) (d : Hy ℝ) (y z : Hy (X → FF)) :=
  Ev (∀ p ∈ U, EqOn (y p) (z p) (clearOf c d))

namespace Away

variable {y z : Hy (X → FF)} (he : Away U c d y z)
include he

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma mono (hle : Ev (d ≤ d')) : Away U c d' y z := by
  filter_upwards [he, hle] with _ he hle p hp x hx
  apply he p hp
  simp only [clearOf, mem_union, mem_ofPred] at hx ⊢
  exact hx.imp_right (fun h => lt_of_le_of_lt (by gcongr) h)

omit [NormedSpace ℝ X] in
lemma germ (hu : Ev (IsOpen U)) (hs : c.S.Valid) (p : Hy X) (hp : Ev (p ∈ U)) (x : Hy (V 4))
    (hx : Ev (x ∈ c.S.lower) ∨ (Ev (x ∈ c.S.band) ∧ Ev (2 * d < c.S.ρ (sp x)))) :
    Ev ((fun w => y w.1 w.2) =ᶠ[𝓝 (p, x)] (fun w => z w.1 w.2)) := by
  have hx' : Ev (x ∈ clearOf c d) := hx.elim (fun h => h.mono fun h => .inl h) (fun h => h.2.mono fun h => .inr h)
  filter_upwards [he, hu, hp, hx'] with _ he hu hp hx
  filter_upwards [prod_mem_nhds (hu.mem_nhds hp) ((clearOpen hs d).mem_nhds hx)] with w hw
  exact he _ hw.1 hw.2

lemma calm (hu : Ev (IsOpen U)) (hs : c.S.Valid) (hd : d ≺[B] 1)
    (h : Calm B U c A z) : Calm B U c A y := by
  intro D hD
  apply (h D hD).congr
  refine he.germ hu hs _ D.hp _ (.inr ⟨D.hx, ?_⟩)
  have hp := D.hx.mono fun h => hs.ρ_pos h
  change ¬ c.S.ρ (sp D.x) ≺[B] 1 at hD
  filter_upwards [hp, (((Budget.Bound.const 2).mul_left (.refl d)).trans_strict
    (hd.trans_bound (not_not.mp hD))).strict.lt] with _ hp h
  rw [abs_of_pos hp] at h
  exact lt_of_le_of_lt (le_abs_self _) h

end Away

section
variable [Engine] {g v : Packet θ} {x : V 4} {f f' k k' : FF}
    (hd : Door c.S g) (hf : f =ᶠ[𝓝 x] f')
include hd

omit [Engine] in
lemma back : Tendsto g.inv (𝓝 (g.chart x)) (𝓝 x) := by
  have e := hd.2.2.tendsto (g.chart x)
  rwa [show g.inv (g.chart x) = x from unchart_chart (hd.2.1 _)] at e

include hf
lemma wave_local : c.wave g f =ᶠ[𝓝 (g.chart x)] c.wave g f' :=
  EventuallyEq.add .rfl (hf.comp_tendsto (back hd))

lemma dwave_local (hk : k =ᶠ[𝓝 x] k') :
    c.dwave g v f k =ᶠ[𝓝 (g.chart x)] c.dwave g v f' k' :=
  EventuallyEq.add .rfl ((hk.sub (show g.walk v f =ᶠ[𝓝 x] g.walk v f' by
    filter_upwards [hf.eventuallyEq_nhds] with _ he
    rw [Packet.walk, Packet.walk, he.fderiv_eq])).comp_tendsto (back hd))

open Packet
lemma raw_local : g.raw (c.wave g f) =ᶠ[𝓝 (g.chart x)] g.raw (c.wave g f') := by
  filter_upwards [(wave_local hd hf).eventuallyEq_nhds] with _ he
  rw [raw, raw, j2_congr he]

lemma F_local : c.F g f x = c.F g f' x := (raw_local hd hf).eq_of_nhds

lemma dF_local (hk : k =ᶠ[𝓝 x] k') :
    c.dF g v f k x = c.dF g v f' k' x := by
  rw [dF, dF, dresid, dresid, (raw_local hd hf).fderiv_eq, draw, draw,
    j2_congr (wave_local hd hf), j2_congr (dwave_local (v := v) hd hf hk)]

end

lemma Torque.away {b : ℝ} {r : Hy (X → FF)} (ht : c.Torque θ B U A d b h h₀ r f) :
    Away U c d (c.trimEach d h h₀) h := by
  filter_upwards [ht.pos, ht.low.lower, ht.high.lower] with _ hd hl hh p hp x hx
  rcases hx with hx | hx
  · exact c.trim_eq_of_eq ((hl _ hp hx).trans (hh _ hp hx).symm)
  · exact c.trim_eq_left hd _ _ (le_of_lt hx)

variable [Engine] {h' k' : Hy (X → FF)}

lemma Away.source (he : Away U c d h' h) (hb : Booth U c g) (hs : c.S.Valid) :
    Away U c d (c.R g h') (c.R g h) := by
  filter_upwards [he, hb.door] with _ he hb p hp x hx
  exact F_local (hb _ hp) ((he _ hp).eventuallyEq_of_mem ((clearOpen hs d).mem_nhds hx))

lemma Away.response (he : Away U c d h' h) (hk : Away U c d k' k)
    (hb : Booth U c g) (hs : c.S.Valid) :
    Away U c d (c.dR g v h' k') (c.dR g v h k) := by
  filter_upwards [he, hk, hb.door] with _ he hk hb p hp x hx
  have hm := (clearOpen hs d).mem_nhds hx
  exact dF_local (hb _ hp) ((he _ hp).eventuallyEq_of_mem hm) ((hk _ hp).eventuallyEq_of_mem hm)

local notation "H" => (θ.prominence : ℝ)
local notation "L" => c.lead + 0.1 * θ.α

lemma Torque.wrap {b β : ℝ} {r r' y : Hy (X → FF)} (ht : c.Torque θ B U A d b h h₀ r f)
    (hw : c.Ready B U g) (ho : On U) (ha : Steady A)
    (hb : H ≤ b) (hβ : H - 1 ≤ β)
    (hh : JointPure B U c.S A b (c.trimEach d h h₀))
    (he : Away U c d r' r)
    (hy : JointDomain B U c.S.domain A y)
    (hiy : Calm B U c A r' → JointPure B U c.S A β (r'-y)) :
    c.Trimmed θ B U A d b h (c.trimEach d h h₀) r' f := by
  have hturf := (hw.live ho).turf
  have hs := hw.sector
  have hu := hw.region.open_
  refine ht.finish hs ha hh (ht.trim_change hs
    (ev_const.mp (by upar [hturf])) (le_trans (ev_const.mp (by upar [hturf])) hb))
    ?_ (he.germ hu hs)
  intro p hp x hx
  have hi := hiy (he.calm hu hs ht.tiny (ht.calm hs))
  have hj := hi.jet hu hs.wvalid (θ.prominence - 10 + 1) (by upar [hturf, ev_const.mpr hβ]) hp hx
  simpa only [Pi.sub_apply, sub_add_cancel] using hj.add (hy _ hp _ hx _)

omit [Engine] in
lemma Mild.one (hs : c.S.Valid) (hα : 0 < θ.α) : c.Mild θ 1 := by
  have hκ := hs.κ
  have he := Mild.exp c θ (C := 1) (ν := 0)
    (.of_forall (neg_nonpos.mpr (by positivity)))
  simpa using! he

variable [LocatorAPI] [TransportAPI] [AlignAPI] [Reduced.ReducedAPI] [RollAPI]
    [ZoomAPI] [LiftAPI] [CorrectAPI]

lemma Torque.improved {b : ℝ} {r : Hy (X → FF)} (ht : c.Torque θ B U A d b h h₀ r f)
    (hw : c.Ready B U g) (ha : Steady A) (hm : c.Mild θ A)
    (hb : H ≤ b) (htk : c.Tracks U g) (hp : Ev (p ∈ U))
    (hs : Split B c.S A d (b + 1 - 1) (op g h p)) :
    Improved B c.S A d (L) (b + 1) (h p) := by
  have l := hw.live ⟨p, hp⟩
  have gz := (l.good.out l.valid l.sector).slice p hp
  have hk : Anchored (g p).i := by
    obtain ⟨i, -, hr, hq, per, law, damp, like⟩ := htk
    refine ⟨i, ⟨⟨hr.toFine, hr.base⟩, law, hq.of_le ?_⟩, ⟨_, hw.period, per, damp⟩, like p hp⟩
    have hb : 0 < θ.B := ev_const.mp (by upar [l.turf])
    have hb' : 0 < θ.B ^ 2 := pow_pos hb _
    unfold buffer Cusp.N; omega
  have gap := (l.growth hp hk).gap gz (.of_forall hw.time) ha (.const (L)) hm
    (e := 0.05 * θ.α) (ev_const.mp (by upar [l.turf])) (by upar [l.turf])
  refine improve gap ?_ (ev_const.mp (by upar [l.turf])) (ev_const.mp
    (by upar [l.turf, ev_const.mpr hb])) (ht.low.slice hp) hs
  filter_upwards [ht.pos, ht.tiny.strict.lt] with _ hd h
  rw [abs_one, abs_of_pos hd] at h
  exact ⟨hd, h.le⟩

variable [LowerAPI] [JointInterpAPI] [PrismAPI] [EmitAPI] [FlashAPI]

namespace Tack

variable (ht : c.Tack B U g d h h₀ f)
include ht

lemma boostBase (p : Hy X) (hp : Ev (p ∈ U)) :
    Improved B c.S 1 d (L) (H + 4 + 1) (h p) := by
  have l := ht.ready.live ⟨p, hp⟩
  have hs := ht.ready.sector
  have hq := ht.torque
  refine hq.improved ht.ready .one (Mild.one hs (ev_const.mp (by upar [l.turf])))
    (le_add_of_nonneg_right (by norm_num)) ht.tracks hp ?_
  have split₁ : Split B c.S 1 d (H + 4 + 1 - 1) (surplus c g h p) :=
    (hq.split hs .one hp _).sub (.high ((l.floor_res B).slice hp).field)
  have hpure := (l.triangle (hq.low.mono_b l.sector (by upar [l.turf]))
    (hq.calm hs)).slice hp
  simpa only [Pi.sub_apply, sub_sub_cancel] using split₁.sub
    (.high (hpure.field.mono_b l.sector (by upar [l.turf])))

lemma polish (ho : On U) :
    c.Trimmed θ B U 1 d (H + 4) h (c.trimEach d h h₀) (c.R g (c.trimEach d h h₀)) f := by
  have l := ht.ready.live ho
  have hs := ht.ready.sector
  have hq := ht.torque
  have hhi := hq.trim_high ht.boostBase ht.ready.region hs ht.ready.time .one
  exact hq.wrap ht.ready ho .one (by linarith) (by linarith) hhi
    (hq.away.source l.toBooth hs) (l.floor_res B) (l.high hhi)

variable (hv : c.TackD B U A g v h d' k k₀ df) (hle : Ev (d ≤ d'))
include hv hle

lemma boostPart (p : Hy X) (hp : Ev (p ∈ U)) :
    Improved B c.S A d' (L) (H + 1) (k p) := by
  have l := ht.ready.live ⟨p, hp⟩
  have lv := ht.ready.part hv.variation
  have hs := ht.ready.sector
  have ha := hv.variation.steady
  have hr := hv.variation.rates
  have hq := hv.torque
  refine hq.improved ht.ready ha hv.mild le_rfl ht.tracks hp ?_
  have split₁ : Split B c.S A d' (H + 1 - 1) (drift c g v h k p) :=
    (hq.split hs ha hp _).sub (.high ((l.floor_dres lv.toScroll).slice hp).field)
  have hpure := (l.triangleD lv hr (ht.torque.low.mono_b l.sector (by upar [l.turf]))
    (hq.low.mono_b l.sector (by upar [l.turf])) (hq.calm hs)).slice hp
  have split₂ : Split B c.S A d' (H + 1 - 1) (op g k p + dop g v h p) := by
    simpa only [Pi.add_apply, Pi.sub_apply, sub_sub_cancel] using split₁.sub
      (.high (hpure.field.mono_b l.sector (by upar [l.turf])))
  have split₃ : Split B c.S A d' (H + 1 - 1) (dop g v h p) :=
    (ht.boostBase p hp).op (((l.goodD lv hr).out l.valid l.sector).slice p hp)
      (ht.torque.low.slice hp) l.sector (ht.torque.pos.mono fun h => h.le) hle
      (ev_const.mp (by upar [l.turf])) (by linarith only)
  simpa using split₂.sub split₃

lemma polishD (ho : On U) :
    c.Trimmed θ B U A d' H k (c.trimEach d' k k₀)
      (c.dR g v (c.trimEach d h h₀) (c.trimEach d' k k₀)) df := by
  have l := ht.ready.live ho
  have lv := ht.ready.part hv.variation
  have hs := ht.ready.sector
  have ha := hv.variation.steady
  have hq := hv.torque
  have hhi := hq.trim_high (ht.boostPart hv hle) ht.ready.region hs ht.ready.time ha
  exact hq.wrap ht.ready ho ha le_rfl le_rfl hhi
    ((ht.torque.away.mono hle).response hq.away l.toBooth hs)
    (l.floor_dres lv.toScroll)
    (l.highD lv hv.variation.rates (ht.polish ho).high hhi)

end Tack

lemma makeClipAPI : ClipAPI where
  trimmed {X _ _ _ _ _ U} _ _ _ _ _ ht := by
    by_cases ho : On U
    · exact ht.polish ho
    · exact ⟨pure_off ho, pure_off ho, fun p hp => False.elim (ho ⟨p, hp⟩)⟩
  trimmedD {X _ _ _ _ _ U} _ _ _ _ _ _ _ _ _ _ _ ht hv hle := by
    by_cases ho : On U
    · exact ht.polishD hv hle ho
    · exact ⟨pure_off ho, pure_off ho, fun p hp => False.elim (ho ⟨p, hp⟩)⟩

end Capsule

/-! ## Capsule head comparison -/

namespace Capsule
open scoped VacuumCollapse.Extensions.Matrix

open Branching.Cusp SmoothBranching.Cusp Shell Stagecraft
sb_fix_matrix

lemma makeHeadAPI [Engine] [EmitAPI] [FlashAPI] [TransportAPI] : HeadAPI where
  head {_ _ _ θ c _ _ _} hg {p} hp := by
    have h := hg.live ⟨p, hp⟩
    constructor
    · intro t
      obtain ⟨_, hv, hw⟩ := h.air.fine p hp t
      exact (AllJetAt.of_near (TransportAPI.smooth h.valid hv).cd_J hw).val
    · intro x hx
      have q := (h.air.sound .error).slice hp
      have q := q.mono_b (b' := c.lead + 0.17 * θ.α) h.sector
        (by simp only [Channel.bonus]; upar [h.turf])
      simpa only [Pi.one_apply, one_mul] using! q.band.val x hx
  dhead {_ _ _ θ c B _ _ _ _} hg hv {p} hp := by
    have h := hg.live ⟨p, hp⟩
    have hw := h.wind (hg.part hv).toPart
    constructor
    · intro t
      obtain ⟨_, hf, hn⟩ := h.air.fine p hp t
      have j := AllJetAt.of_near (b := B) (TransportAPI.smooth h.valid hf).cd_J hn
      exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (ContinuousLinearMap.le_opNorm ..)))
        (j.fderiv.val.mul_left (hw.trace p hp t).val)
    · intro x hx
      have q := (h.air.dsound hw .error (fun _ => hv.rates)).slice hp
      exact (q.mono_b h.sector (by simp only [Channel.bonus]; upar [h.turf])).band.val x hx

end Capsule
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Wedge.Capsule.makeClipAPI Stabilization.Branching.Wedge.Capsule.makeHeadAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge
