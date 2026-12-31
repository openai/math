module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsCalendarDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.ScopedNS

/-!
# Speed, logarithms and errors

Elementary scales and comparisons used throughout the analysis
of observable exponents, including accumulation of year-scale errors.

* Comparing clocks and inverting to sharp precision: `StripRaw.clock`,
  `makeClockAPI`.
* Year growth bounds, in particular `Years.length_along`:
  γ times year subtracted from log-log remains bounded.
* Slow changes of detuning and tangential parameter: `YearBounds`,
  `makeYearAPI`.
* Tail equivalence transfer from year scale to reciprocal parameter:
  `SlowOffset.transfer`.

See the last part of “Tidal focusing and the first arrival of light”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Set Filter Real Asymptotics
open scoped Topology

local notation "soon" => 𝓝[>] (0 : ℝ)

section

variable {α : Type} {l : Filter α} {f g k : α → ℝ} {C : ℝ}

lemma high_pos (hf : Tendsto f l atTop) : ∀ᶠ x in l, 0 < f x :=
  hf.eventually (eventually_gt_atTop _)

lemma unO (h : f =O[l] g) (hp : ∀ᶠ x in l, 0 < g x) :
    ∃ C > 0, ∀ᶠ x in l, |f x| ≤ C * g x := by
  obtain ⟨C, hc, h⟩ := isBigO_iff'.mp h
  refine ⟨C, hc, ?_⟩
  filter_upwards [hp, h] with x hx hb
  simpa only [Real.norm_eq_abs, abs_of_pos hx] using hb

lemma uno (h : f =o[l] g) (hp : ∀ᶠ x in l, 0 < g x) (hc : 0 < C) :
    ∀ᶠ x in l, |f x| ≤ C * g x := by
  filter_upwards [hp, h.def hc] with x hx hb
  simpa only [Real.norm_eq_abs, abs_of_pos hx] using hb

lemma makeO (C : ℝ) (h : ∀ᶠ x in l, |f x| ≤ C * g x) : f =O[l] g := by
  apply IsBigO.of_bound |C|
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
  exact hx.trans (le_abs_self _)

lemma O_of_le (h : ∀ᶠ x in l, |f x| ≤ g x) : f =O[l] g :=
  makeO 1 (h.mono fun _ hx => hx.trans (one_mul _).symm.le)

lemma o_const (hf : Tendsto f l atTop) (C : ℝ) :
    (fun _ => C) =o[l] f :=
  isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp hf))

lemma O_one (C : ℝ) (h : ∀ᶠ x in l, |f x| ≤ C) : f =O[l] (fun _ => (1 : ℝ)) :=
  makeO C (h.mono fun _ hx => hx.trans (mul_one _).symm.le)

lemma O_bound (h : f =O[l] (fun _ => (1 : ℝ))) :
    ∃ C > 0, ∀ᶠ x in l, |f x| ≤ C := by
  obtain ⟨C, hc, h⟩ := unO h (.of_forall fun _ => one_pos)
  exact ⟨C, hc, h.mono fun _ hx => hx.trans (mul_one _).le⟩

lemma bounded_diff (hg : Tendsto g l atTop)
    (h : (f - g) =O[l] (fun _ => (1 : ℝ))) :
    f ~[l] g :=
  (h.trans_isLittleO (o_const hg _)).isEquivalent

lemma makeo (hp : ∀ᶠ x in l, 0 < g x) :
    Tendsto (fun x => f x / g x) l (𝓝 0) → f =o[l] g :=
  isLittleO_of_tendsto' (hp.mono fun _ h e => False.elim (h.ne' e))

lemma theta_of_between {D : ℝ} (hc : 0 < C) (hg : ∀ᶠ x in l, 0 < g x)
    (h : ∀ᶠ x in l, f x ∈ Icc (C * g x) (D * g x)) :
    f =Θ[l] g := by
  constructor
  · apply makeO D
    filter_upwards [h, hg] with x hx hp
    rw [abs_of_pos ((mul_pos hc hp).trans_le hx.1)]
    exact hx.2
  · apply makeO C⁻¹
    filter_upwards [h, hg] with x hx hp
    rw [abs_of_pos hp, le_inv_mul_iff₀ hc]
    exact hx.1

/-- Comparable divergent scales. -/
structure Tracks (l : Filter α) (f g : α → ℝ) : Prop where
  left : Tendsto f l atTop
  right : Tendsto g l atTop
  theta : f =Θ[l] g

namespace Tracks

lemma refl (hf : Tendsto f l atTop) : Tracks l f f := ⟨hf, hf, isTheta_rfl⟩

lemma trans (h : Tracks l f g) (h' : Tracks l g k) : Tracks l f k :=
  ⟨h.left, h'.right, h.theta.trans h'.theta⟩

lemma symm (h : Tracks l f g) : Tracks l g f :=
  ⟨h.right, h.left, h.theta.symm⟩

lemma of_equiv (hg : Tendsto g l atTop) (h : f ~[l] g) : Tracks l f g :=
  ⟨h.symm.tendsto_atTop hg, hg, h.isTheta⟩

lemma equiv (h : Tracks l f g) (hk : k ~[l] f) : Tracks l k g :=
  (of_equiv h.left hk).trans h

lemma pos (h : Tracks l f g) : ∀ᶠ x in l, 0 < f x := high_pos h.left

lemma mul (h : Tracks l f g) (hc : 0 < C) : Tracks l (fun x => C * f x) g :=
  ⟨h.left.const_mul_atTop hc, h.right, (isTheta_const_mul_left hc.ne').mpr h.theta⟩

lemma div (h : Tracks l f g) (hc : 0 < C) : Tracks l (fun x => f x / C) g := by
  simp_rw [div_eq_inv_mul]
  exact h.mul (inv_pos.mpr hc)

lemma add (h : Tracks l f g) (C : ℝ) : Tracks l (fun x => C + f x) g :=
  h.equiv ((o_const h.left C).add_isEquivalent .refl)

lemma log_diff (h : Tracks l f g) :
    (fun x => log (f x) - log (g x)) =O[l] (fun _ => (1 : ℝ)) := by
  obtain ⟨C, hc, hC⟩ := unO h.theta.1 h.symm.pos
  obtain ⟨D, hd, hD⟩ := unO h.theta.2 h.pos
  apply O_one (max (log C) (log D))
  filter_upwards [hC, hD, h.pos, h.symm.pos] with x hi lo hf hg
  have a := log_le_log hf ((le_abs_self _).trans hi)
  have b := log_le_log hg ((le_abs_self _).trans lo)
  rw [log_mul hc.ne' hg.ne'] at a
  rw [log_mul hd.ne' hf.ne'] at b
  rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
  exact ⟨by rarith [b, le_max_right (log C) (log D)], by rarith [a, le_max_left (log C) (log D)]⟩

lemma logs (h : Tracks l f g) :
    (fun x => log (f x)) ~[l] (fun x => log (g x)) :=
  bounded_diff (tendsto_log_atTop.comp h.right) h.log_diff

lemma logarithm (h : Tracks l f g) :
    Tracks l (fun x => log (f x)) (fun x => log (g x)) :=
  of_equiv (tendsto_log_atTop.comp h.right) h.logs

end Tracks

lemma floor_gap (hf : Tendsto f l atTop) :
    (fun x => (⌊f x⌋₊ : ℝ) - f x) =O[l] (fun _ => (1 : ℝ)) := by
  apply O_one 1
  filter_upwards [high_pos hf] with x hx
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx.le))]
  rarith [Nat.lt_floor_add_one (f x)]

lemma floor_equiv (hf : Tendsto f l atTop) :
    (fun x => (⌊f x⌋₊ : ℝ)) ~[l] f :=
  bounded_diff hf (floor_gap hf)

lemma Tracks.floor (h : Tracks l f g) :
    Tracks l (fun x => (⌊f x⌋₊ : ℝ)) g :=
  h.equiv (floor_equiv h.left)

lemma Tracks.nat {n : α → ℕ} (h : Tracks l (fun x => (n x : ℝ)) g) : Tendsto n l atTop :=
  tendsto_natCast_atTop_iff.mp h.left

lemma grows_of_O (h : f =O[l] g) (hf : Tendsto f l atTop) (hp : ∀ᶠ x in l, 0 < g x) :
    Tendsto g l atTop := by
  obtain ⟨C, hc, hC⟩ := unO h hp
  refine tendsto_atTop_mono' l ?_ (hf.atTop_div_const hc)
  filter_upwards [hC] with x hx
  exact (div_le_iff₀' hc).mpr ((le_abs_self _).trans hx)

lemma div_cancel_scale (hp : ∀ᶠ x in l, 0 < f x) (hq : Tendsto g l atTop) :
    (fun x => f x / g x) =o[l] f := by
  apply makeo hp
  refine (tendsto_inv_atTop_zero.comp hq).congr' ?_
  filter_upwards [hp] with x hx
  rw [Function.comp_apply, div_right_comm, div_self hx.ne', one_div]

/-! ## Speed scales -/

lemma speed_pos : ∀ᶠ s in soon, 0 < speed s := high_pos tendsto_speed

lemma ell_pos : ∀ᶠ s in soon, 0 < ell s := high_pos tendsto_ell

lemma sqrt_ell_top : Tendsto (fun s => √(ell s)) soon atTop :=
  tendsto_sqrt_atTop.comp tendsto_ell

lemma typical_pos : ∀ᶠ s in soon, 0 < typical s := by
  filter_upwards [speed_pos, high_pos sqrt_ell_top] with s hs he
  exact div_pos hs he

lemma coarse_pos : ∀ᶠ s in soon, 0 < coarse s := by
  filter_upwards [speed_pos, ell_pos] with s hs he
  exact div_pos hs he

lemma ll_less (hf : Tendsto f l atTop) :
    (fun x => log (log (f x))) =o[l] (fun x => √(f x)) := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (isLittleO_log_id_atTop.comp_tendsto (tendsto_log_atTop.comp hf)).trans
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto hf)

lemma sqrt_less_of_less_sqrt (hf : Tendsto f l atTop) (hg : ∀ᶠ x in l, 0 < g x)
    (h : g =o[l] (fun x => √(f x))) :
    (fun x => √(f x)) =o[l] (fun x => f x / g x) := by
  apply makeo
  · filter_upwards [hg, high_pos hf] with x hx hx'
    exact div_pos hx' hx
  refine h.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [high_pos hf] with x hx
  rw [div_div_eq_mul_div]
  rw [div_eq_div_iff (sqrt_pos.mpr hx).ne' hx.ne']
  rarith [sq_sqrt hx.le * g x]

lemma coarse_by_typical :
    coarse =ᶠ[soon] fun s => typical s / √(ell s) := by
  filter_upwards [ell_pos] with s hs
  rw [coarse, typical, div_div, mul_self_sqrt hs.le]

lemma coarse_typical : coarse =o[soon] typical :=
  coarse_by_typical.isEquivalent.trans_isLittleO (div_cancel_scale typical_pos sqrt_ell_top)

lemma typical_speed : typical =o[soon] speed :=
  div_cancel_scale speed_pos sqrt_ell_top

lemma coarse_speed : coarse =o[soon] speed := coarse_typical.trans typical_speed

lemma noise_arg : Tracks soon (fun s => 2 + ell s) ell :=
  (Tracks.refl tendsto_ell).add _

lemma noise_top : Tendsto noise soon atTop :=
  tendsto_log_atTop.comp noise_arg.left

lemma noise_pos : ∀ᶠ s in soon, 0 < noise s := high_pos noise_top

lemma noise_coarse : noise =o[soon] coarse := by
  have h : noise =o[soon] ell :=
    (isLittleO_log_id_atTop.comp_tendsto noise_arg.left).trans_isTheta noise_arg.theta
  have hs := ll_less tendsto_speed
  exact (h.trans hs).trans (sqrt_less_of_less_sqrt tendsto_speed ell_pos hs)

lemma coarse_top : Tendsto coarse soon atTop :=
  grows_of_O noise_coarse.isBigO noise_top coarse_pos

lemma typical_top : Tendsto typical soon atTop :=
  grows_of_O coarse_typical.isBigO coarse_top typical_pos

/-! ## Accumulated cycle errors -/

lemma den_ll (hf : Tendsto f l atTop) :
    (fun x => max (log (log (f x))) 1) =ᶠ[l] (fun x => log (log (f x))) := by
  filter_upwards [(tendsto_log_atTop.comp (tendsto_log_atTop.comp hf)).eventually
    (eventually_ge_atTop 1)] with x hx
  exact max_eq_left hx

lemma rr_equiv {n : α → ℕ} (h : Tracks l (fun x => (n x : ℝ)) g) :
    (fun x => rr (n x)) ~[l] (fun x => (log (log (g x)))⁻¹) := by
  simp_rw [rr, one_div]
  exact ((den_ll h.left).isEquivalent.trans h.logarithm.logs).inv

lemma noise_equiv {n : ℝ → ℕ} (h : Tracks soon (fun x => (n x : ℝ)) speed) :
    (fun s => sigNoise (n s)) ~[soon] noise := by
  have h₁ := h.logarithm.logarithm.equiv (den_ll h.left).isEquivalent
  exact ((h₁.add 2).trans noise_arg.symm).logs

lemma rr_den_top : Tendsto (fun n : ℕ => max (log (log n)) 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_left ..)
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

lemma rr_limit : Tendsto rr atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop rr_den_top

lemma rr_le_one (n) : rr n ≤ 1 :=
  one_div_le_one_div_of_le one_pos (le_max_right _ _) |>.trans (div_one 1).le

lemma rr_anti : Antitone rr := by
  intro m n h
  refine one_div_le_one_div_of_le (one_pos.trans_le (le_max_right _ _)) ?_
  refine max_le ?_ (le_max_right _ _)
  match m with
  | 0 => simpa only [Nat.cast_zero, log_zero] using zero_le_one.trans (le_max_right (log (log n)) 1)
  | 1 => simpa only [Nat.cast_one, log_one, log_zero] using
      zero_le_one.trans (le_max_right (log (log n)) 1)
  | m+2 =>
    have hm : (1 : ℝ) < (↑(m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos m)
    exact le_max_of_le_left
      (log_le_log (log_pos hm) (log_le_log (one_pos.trans hm) (Nat.cast_le.mpr h)))

lemma tracks_stride (p k : ℕ) (hk : 0 < k) :
    Tracks atTop (fun n : ℕ => (↑(p + n * k) : ℝ)) (fun n => (n : ℝ)) := by
  simp_rw [Nat.cast_add, Nat.cast_mul, mul_comm _ (k : ℝ)]
  exact ((Tracks.refl tendsto_natCast_atTop_atTop).mul (Nat.cast_pos.mpr hk)).add p

lemma rr_stride (p k : ℕ) (hk : 0 < k) :
    (fun n => rr (p + n * k)) ~[atTop] rr :=
  (rr_equiv (tracks_stride p k hk)).trans
    (rr_equiv (n := fun n => n) (Tracks.refl tendsto_natCast_atTop_atTop)).symm

lemma rr_block (k : ℕ) (hk : 0 < k) :
    (fun n => rr (n * k)) ~[atTop] rr := by
  simpa only [zero_add] using rr_stride 0 k hk

lemma log_root (hf : Tendsto f l atTop) :
    Tracks l (fun x => log √(f x)) (fun x => log (f x)) := by
  refine ((Tracks.refl (tendsto_log_atTop.comp hf)).div zero_lt_two).equiv ?_
  apply EventuallyEq.isEquivalent
  filter_upwards [high_pos hf] with x hx
  exact log_sqrt hx.le

lemma rr_root :
    (fun n : ℕ => rr ⌊√n⌋₊) ~[atTop] rr :=
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  (rr_equiv ((Tracks.refl (tendsto_sqrt_atTop.comp ht)).floor)).trans
    ((log_root ht).logs.inv.trans
      (rr_equiv (n := fun n => n) (Tracks.refl ht)).symm)

lemma totErr_one (n) : 1 ≤ totErr n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (rr_pos _).le)

lemma totErr_succ (n) : totErr (n+1) = totErr n + rr n := by
  rw [totErr, Finset.sum_range_succ, totErr, add_assoc]

lemma totErr_mono : Monotone totErr :=
  monotone_nat_of_le_succ fun n => by
    rw [totErr_succ]
    exact le_add_of_nonneg_right (rr_pos n).le

lemma totErr_split (n m : ℕ) :
    totErr n ≤ 1 + m + n * rr m := by
  have h₁ := Finset.sum_le_card_nsmul (Finset.range m) rr 1 fun _ _ => rr_le_one _
  have h₂ := Finset.sum_le_card_nsmul (Finset.range n) (fun i => rr (m + i)) (rr m)
    fun _ _ => rr_anti (Nat.le_add_right _ _)
  rw [Finset.card_range, nsmul_eq_mul, mul_one] at h₁
  rw [Finset.card_range, nsmul_eq_mul] at h₂
  refine (totErr_mono (Nat.le_add_left n m)).trans ?_
  rw [totErr, Finset.sum_range_add, ← add_assoc]
  exact add_le_add (add_le_add le_rfl h₁) h₂

lemma totErr_scale :
    totErr =O[atTop] (fun n : ℕ => (n : ℝ) * rr n) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have h : (fun n : ℕ => √(n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) * rr n) := by
    simp_rw [rr, ← div_eq_mul_one_div]
    exact (sqrt_less_of_less_sqrt ht (high_pos rr_den_top)
      ((den_ll ht).isEquivalent.trans_isLittleO (ll_less ht))).isBigO
  have hroot := tendsto_sqrt_atTop.comp ht
  have h₁ := (o_const hroot 1).isBigO.trans h
  have h₂ := (floor_equiv hroot).isBigO.trans h
  refine IsBigO.trans ?_ ((h₁.add h₂).add (isBigO_refl (fun n : ℕ => (n : ℝ)) _
    |>.mul rr_root.isBigO))
  apply O_of_le
  filter_upwards with n
  rw [abs_of_pos (one_pos.trans_le (totErr_one n))]
  exact totErr_split n ⌊√n⌋₊

lemma totErr_coarse {n : ℝ → ℕ} (h : Tracks soon (fun s => (n s : ℝ)) speed) :
    (fun s => totErr (n s)) =O[soon] coarse := by
  change _ =O[soon] (fun s => speed s / ell s)
  simp_rw [div_eq_mul_inv]
  exact (totErr_scale.comp_tendsto h.nat).trans (h.theta.1.mul (rr_equiv h).isBigO)

lemma unO_nat {p q : ℕ → ℝ} (h : p =O[atTop] q) (hq : ∀ n, 0 < q n) :
    ∃ C > 0, ∀ n, |p n| ≤ C * q n := by
  obtain ⟨D, hD⟩ := (isBigO_nat_atTop_iff (fun n e => False.elim ((hq n).ne' e))).mp h
  refine ⟨max D 1, one_pos.trans_le (le_max_right _ _), fun n => ?_⟩
  have hn := hD n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hq n)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hq n).le)

lemma accumulate {p : ℕ → ℝ} (h : (fun n => p (n+1) - p n) =O[atTop] rr) :
    p =O[atTop] totErr := by
  obtain ⟨C, hc, hC⟩ := unO_nat h rr_pos
  apply makeO (C + |p 0|)
  filter_upwards with n
  induction n with
  | zero =>
    rw [totErr, Finset.sum_range_zero, add_zero, mul_one]
    exact le_add_of_nonneg_left hc.le
  | succ n ih =>
    rw [totErr_succ, mul_add, add_comm (_ * totErr n)]
    have hi := (hC n).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg (p 0))) (rr_pos n).le)
    have h' := abs_sub_le (p (n+1)) (p n) 0
    rw [sub_zero, sub_zero] at h'
    exact h'.trans (add_le_add hi ih)

lemma tracks_A {d} (hd : 0 < d) : Tracks soon (A d) speed :=
  (Tracks.refl tendsto_speed).div hd

lemma sharp_equiv {d} (hd : 0 < d) {b : ℝ → ℝ} (hb : (b - A d) =O[soon] coarse) :
    b ~[soon] A d :=
  (hb.trans_isLittleO (coarse_speed.trans_isTheta (tracks_A hd).theta.symm)).isEquivalent

lemma tracks_of_sharp {d} (hd : 0 < d) {b : ℝ → ℝ} (hb : (b - A d) =O[soon] coarse) :
    Tracks soon b speed :=
  (tracks_A hd).equiv (sharp_equiv hd hb)

lemma self_sharp (d) : (A d - A d) =O[soon] coarse := by
  rw [sub_self]
  exact isBigO_zero _ _

lemma snap {d T} (hd : 0 < d) (hT : 0 < T) {b : ℝ → ℝ}
    (hb : (b - A d) =O[soon] coarse) :
    (fun s => (⌊b s / T⌋₊ : ℝ) * T - A d s) =O[soon] coarse := by
  have h := floor_gap ((tracks_of_sharp hd hb).div hT).left
  refine (((h.const_mul_left T).trans (o_const coarse_top _).isBigO).add hb).congr_left ?_
  intro s
  change T * (_ - b s / T) + (b s - _) = _
  rw [mul_sub, mul_div_cancel₀ _ hT.ne']
  rarith

end

lemma exp_back : Tendsto (fun t => exp (-t)) atTop soon :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_exp_atBot.comp tendsto_neg_atTop_atBot, .of_forall fun _ => exp_pos _⟩

lemma speed_back (t) : speed (exp (-t)) = t := by rw [speed, log_exp, neg_neg]

lemma back_speed {s} (hs : 0 < s) : exp (-speed s) = s := by rw [speed, neg_neg, exp_log hs]

/-! ## Comparing clocks

Write speed as a function of strip time. Its derivative `v / σ`
is bounded above and below, hence comparison also for the inverse.
Uniqueness of a global inverse is not needed.

To compare a given `τ` with any reference function, it suffices
to compare speeds. For the `O(coarse)` estimate use the seams
closest to `A` as reference: speeds there are estimated via the
telescoping sum. For two clocks, their speeds at the same strip
time differ by only a bounded amount.
-/

namespace StripRaw

private lemma ratio_logs {v σ : ℝ → ℝ}
    (h : ∃ c > 0, ∃ C, ∀ᶠ a in atTop, v a / σ a ∈ Icc c C) :
    (fun a => speed (σ a) - speed (v a)) =O[atTop] (fun _ => (1 : ℝ)) := by
  obtain ⟨c, hc, C, h⟩ := h
  refine O_one (max (-log c) (log C)) ?_
  filter_upwards [h] with a ha
  have hp := hc.trans_le ha.1
  obtain ⟨hv, hσ⟩ := div_ne_zero_iff.mp hp.ne'
  rw [speed, speed, neg_sub_neg, ← log_div hv hσ, abs_le]
  exact ⟨(neg_le.mp (le_max_left ..)).trans (log_le_log hc ha.1),
    (log_le_log hp ha.2).trans (le_max_right ..)⟩

variable {d T : ℝ} {τ σ v : ℝ → ℝ} (h : StripRaw d T τ σ v)
include h

private lemma secant :
    ∃ c > 0, ∃ C > 0, ∃ a₀, ∀ a ≥ a₀, ∀ b ≥ a₀, ∃ m ∈ Icc c C,
      speed (σ b) - speed (σ a) = m * (b - a) := by
  let p a := speed (σ a)
  let q a := v a / σ a
  obtain ⟨c, hc, C, hb⟩ := h.ratio
  have hder : ∀ᶠ a in atTop, HasDerivAt p (q a) a := by
    filter_upwards [h.deriv, h.limit.eventually self_mem_nhdsWithin] with a ha hp
    have hd := (ha.log (ne_of_gt hp)).neg
    rw [neg_div, neg_neg] at hd
    exact hd
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp (hb.and hder)
  have hle := (ha₀ a₀ le_rfl).1
  have hcC := hle.1.trans hle.2
  have aux (a b) (ha : a₀ ≤ a) (hab : a < b) :
      ∃ m ∈ Icc c C, p b - p a = m * (b - a) := by
    obtain ⟨x, hx, hm⟩ := exists_hasDerivAt_eq_slope p q hab
      (fun y hy => (ha₀ _ (ha.trans hy.1)).2.continuousAt.continuousWithinAt)
      (fun y hy => (ha₀ _ (ha.trans hy.1.le)).2)
    exact ⟨q x, (ha₀ _ (ha.trans hx.1.le)).1,
      (div_eq_iff (sub_pos.mpr hab).ne').mp hm.symm⟩
  refine ⟨c, hc, C, hc.trans_le hcC, a₀, fun a ha b hb' => ?_⟩
  change ∃ m ∈ Icc c C, p b - p a = _
  rcases lt_trichotomy a b with hab|rfl|hba
  · exact aux a b ha hab
  · exact ⟨c, ⟨le_rfl, hcC⟩, by rarith⟩
  · obtain ⟨m, hm, e⟩ := aux b a hb' hba
    exact ⟨m, hm, by rarith [e]⟩

private lemma reference {b : ℝ → ℝ} (hb : Tendsto b soon atTop) :
    (τ - b) =O[soon] (fun s => speed s - speed (σ (b s))) := by
  obtain ⟨c, hc, C, _, a₀, ha₀⟩ := h.secant
  apply IsBigO.of_bound c⁻¹
  filter_upwards [h.rightInv, h.tends.eventually (eventually_ge_atTop a₀),
    hb.eventually (eventually_ge_atTop a₀)] with s hσ ht hs
  obtain ⟨m, hm, e⟩ := ha₀ _ hs _ ht
  rw [hσ] at e
  rw [Pi.sub_apply, e, norm_mul, le_inv_mul_iff₀ hc]
  exact mul_le_mul_of_nonneg_right (hm.1.trans (le_abs_self _)) (norm_nonneg _)

lemma clock (hd : 0 < d) (hT : 0 < T) : StripClock d τ := by
  refine ⟨h.tends, ?_, ?_⟩
  · let n s := ⌊A d s / T⌋₊
    have hn : Tracks soon (fun s => (n s : ℝ)) speed := ((tracks_A hd).div hT).floor
    let b s := n s * T
    have hb : Tendsto b soon atTop := hn.left.atTop_mul_const hT
    have hs : (fun s => b s - A d s) =O[soon] coarse := snap hd hT (self_sharp d)
    have inc : (fun k : ℕ => d * (k * T) - speed (v (k * T))) =O[atTop] totErr := by
      refine accumulate (h.increment.congr_left fun k => ?_)
      rw [speed, speed, Nat.cast_add, Nat.cast_one]
      rarith
    have inc' : (fun s => d * b s - speed (v (b s))) =O[soon] coarse :=
      (inc.comp_tendsto hn.nat).trans (totErr_coarse hn)
    have gap : (fun s => speed (σ (b s)) - speed (v (b s))) =O[soon] coarse :=
      ((ratio_logs h.ratio).comp_tendsto hb).trans (o_const coarse_top _).isBigO
    have comp : (fun s => speed s - speed (σ (b s))) =O[soon] coarse := by
      refine ((inc'.sub gap).sub (hs.const_mul_left d)).congr_left fun s => ?_
      rw [A, mul_sub, mul_div_cancel₀ _ hd.ne']
      rarith
    exact (((h.reference hb).trans comp).add hs).congr_left fun _ => sub_add_sub_cancel ..
  · obtain ⟨c, hc, C, hC, a₀, ha₀⟩ := h.secant
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (exp_back.eventually
      (h.rightInv.and (h.tends.eventually (eventually_ge_atTop a₀))))
    refine ⟨C⁻¹, inv_pos.mpr hC, c⁻¹, ?_⟩
    filter_upwards [eventually_ge_atTop t₀] with t ht u htu
    obtain ⟨et, at'⟩ := ht₀ t ht
    obtain ⟨eu, au⟩ := ht₀ u (ht.trans htu)
    obtain ⟨m, hm, e⟩ := ha₀ _ at' _ au
    rw [eu, et, speed_back, speed_back] at e
    have hp := hc.trans_le hm.1
    have hn := nonneg_of_mul_nonneg_right (e ▸ sub_nonneg.mpr htu) hp
    rw [e]
    exact ⟨(inv_mul_le_iff₀ hC).mpr (mul_le_mul_of_nonneg_right hm.2 hn),
      (le_inv_mul_iff₀ hc).mpr (mul_le_mul_of_nonneg_right hm.1 hn)⟩

end StripRaw

open StripRaw in
theorem makeClockAPI : ClockAPI where
  strip hd hT h := h.clock hd hT
  twin {d T τ σ v} hd hT h ratio := by
    refine ⟨fun i => (h i).clock hd hT, ((h true).reference (h false).tends).trans ?_⟩
    have gap : (fun t => speed (σ false t) - speed (σ true t)) =O[atTop] (fun _ => (1 : ℝ)) := by
      refine (((ratio_logs (h false).ratio).add (ratio_logs ratio)).sub
        (ratio_logs (h true).ratio)).congr_left ?_
      intro t
      rarith
    refine (gap.comp_tendsto (h false).tends).congr' ?_ .rfl
    filter_upwards [(h false).rightInv] with s hs
    rw [Function.comp_apply, hs]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.makeClockAPI

/-! ## Year length

Very loose power bounds suffice. The start is between M and M^7.
Time up to the *send* point is negligible compared with the
subsequent extra part in that year. That extra part is played with
the next mark.
-/

namespace Years

variable {f : Firmware} {c : Calendar} (timed : f.Timed c)

private lemma year_power (c : Calendar) (d : ℕ) : ∀ᶠ y in atTop, y ^ d ≤ c.M y := by
  filter_upwards [c.eventually_year_pow_le_base d, c.eventually_base_le_divisions,
    c.eventually_divisions_le_M] with y h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃)

include timed

private lemma macro_bound : ∀ᶠ y in atTop, c.macroCycles y ≤ c.M y := by
  filter_upwards [timed.slip, eventually_ge_atTop (c.macroStacks * c.stackAtoms),
    year_power c 3] with y hs hy hb
  rw [Calendar.macroCycles, Calendar.stackCycles, ← mul_assoc]
  exact (Nat.mul_le_mul hy hs).trans (by rwa [← pow_succ'])

omit timed in
private lemma sum_pow {x y b n : ℕ} (hb : 1 < b) (hx : x ≤ b^n) (hy : y ≤ b^n) :
    x + y ≤ b^(n+1) :=
  (Nat.add_le_add hx hy).trans (by rw [← two_mul, pow_succ']; exact Nat.mul_le_mul_right _ hb)

omit timed in
private lemma before_bound (c : Calendar) : ∀ᶠ y in atTop, c.beforeSend y ≤ c.M y ^ 4 := by
  filter_upwards [c.tendsto_M.eventually (eventually_ge_atTop 8), c.eventually_divisions_le_M]
    with y hy hd
  have hp : c.finalPlate y ≤ c.M y ^ 2 := by rw [sq]; exact Nat.mul_le_mul hy hd
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (sum_pow (c.one_lt_M y) hp (Nat.pow_pos (c.M_pos _)))

private lemma cycles_bound : ∀ᶠ y in atTop, c.yearCycles y ≤ c.M (y+1) ^ 5 := by
  filter_upwards [macro_bound timed, (tendsto_add_atTop_nat 1).eventually (macro_bound timed),
    before_bound c] with y h h' hb
  have he := c.M_pos (y+1)
  have ha : c.afterSend y ≤ c.M (y+1) ^ 3 :=
    sum_pow (c.one_lt_M _) (Nat.pow_pos he) (by rw [sq]; exact Nat.mul_le_mul_left _ h')
  have hb' : c.beforeSend y ≤ c.M (y+1) ^ 3 :=
    hb.trans ((c.M_pow_le_succ (by decide) _).trans (Nat.le_self_pow (by decide) _))
  rw [pow_succ]
  exact Nat.mul_le_mul (sum_pow (c.one_lt_M _) hb' ha)
    (h.trans (c.M_monotone (Nat.le_succ _)))

lemma start_bound : ∀ᶠ y in atTop, c.start y ≤ (↑(c.M y ^ 7 : ℕ) : ℤ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (cycles_bound timed)
  have aux y (hy : N ≤ y) : c.start y ≤ c.start N + (↑(c.M y ^ 6 : ℕ) : ℤ) := by
    induction y, hy using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (Int.natCast_nonneg _)
    | succ y hy ih =>
      rw [Calendar.start_succ]
      refine (add_le_add ih le_rfl).trans ?_
      rw [add_assoc, ← Int.natCast_add]
      apply add_le_add le_rfl
      apply Int.ofNat_le.mpr
      exact sum_pow (c.one_lt_M _)
        ((c.M_pow_le_succ (by decide) _).trans (Nat.le_self_pow (by decide) _)) (hN y hy)
  filter_upwards [eventually_ge_atTop N,
    c.tendsto_M.eventually (eventually_ge_atTop (c.start N).toNat)] with y hy hg
  rw [← Int.toNat_le]
  apply le_trans _ (sum_pow (c.one_lt_M y)
    (hg.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)) le_rfl)
  rw [Int.toNat_le, Int.natCast_add, Int.toNat_of_nonneg (c.start_nonneg _)]
  exact aux y hy

private lemma send_bound : ∀ᶠ y in atTop, c.send y ≤ (↑(c.M y ^ 8 : ℕ) : ℤ) := by
  filter_upwards [start_bound timed, before_bound c, macro_bound timed] with y hs hb hm
  rw [Calendar.send, Calendar.step, ← Int.natCast_mul]
  refine (add_le_add hs le_rfl).trans ?_
  rw [← Int.natCast_add]
  apply Int.ofNat_le.mpr
  exact sum_pow (c.one_lt_M _) le_rfl ((Nat.mul_le_mul hb hm).trans (by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (c.M_pos y) (by decide)))

lemma send_gap : ∀ᶠ y : ℕ in atTop,
    y * c.time (c.send (y-1)) ≤ c.startTime y := by
  suffices h : ∀ᶠ y : ℕ in atTop,
      (↑(y+1 : ℕ) : ℝ) * c.time (c.send y) ≤ c.startTime (y+1) by
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually h, eventually_ge_atTop 1] with y hy yp
    rwa [Nat.sub_add_cancel yp] at hy
  filter_upwards [send_bound timed, year_power c 2, eventually_ge_atTop 2] with y hs hp hy
  rw [Calendar.startTime, Calendar.time, Calendar.time, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ c.P_pos.le
  have hm : y+1 ≤ c.M y := by
    refine le_trans ?_ hp
    rw [sq]
    exact (show y+1 ≤ y*2 by omega).trans (Nat.mul_le_mul_left _ hy)
  have hi : (↑(y+1 : ℕ) : ℤ) * c.send y ≤ c.start (y+1) := by
    refine (mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg _)).trans
      (le_trans ?_ (c.M_le_start (Nat.succ_pos _)))
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_right _ hm).trans (by
      rw [← pow_succ']
      exact c.M_pow_le_succ (by decide) _))
  exact_mod_cast hi

/-! ## Log log coordinate for years -/

omit timed in
lemma ll_mono {x y : ℝ} (hx : 1 < x) (h : x ≤ y) :
    log (log x) ≤ log (log y) :=
  log_le_log (log_pos hx) (log_le_log (one_pos.trans hx) h)

private lemma ll_M (y) :
    log (log (c.M y)) = f.gamma * y + log (log 2) := by
  rw [Calendar.M_eq, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_pow,
    log_mul (pow_pos (Nat.cast_pos.mpr (c.base_pos _)) _).ne'
      (log_pos (by norm_num)).ne',
    log_pow, Calendar.base_eq, Nat.cast_pow, log_pow, Calendar.level, timed.b, Firmware.gamma]
  push_cast
  rarith

private lemma length :
    (fun t => log (log (t / c.P)) - f.gamma * c.year t) =O[atTop] (fun _ => (1 : ℝ)) := by
  have := timed.runs
  apply O_one (max (-log (log 2)) (log 7 + f.gamma + log (log 2)))
  have hy := c.tendsto_year
  filter_upwards [hy.eventually (eventually_gt_atTop 0),
    ((tendsto_add_atTop_nat 1).comp hy).eventually (start_bound timed)] with t h ht
  have lo : (c.M (c.year t) : ℝ) ≤ t / c.P := by
    refine le_trans ?_ ((le_div_iff₀ c.P_pos).mpr (c.startTime_le h))
    exact_mod_cast c.M_le_start h
  have hi : t / c.P ≤ (c.M (c.year t + 1) : ℝ)^7 := by
    refine ((div_le_iff₀ c.P_pos).mpr (c.lt_startTime_succ t).le).trans ?_
    exact_mod_cast ht
  have hp y : (1 : ℝ) < (c.M y : ℝ) := by exact_mod_cast c.one_lt_M y
  rw [abs_le]
  constructor
  · have w := ll_mono (hp _) lo
    rw [ll_M timed] at w
    exact (neg_le_neg (le_max_left ..)).trans (by rarith [w])
  · have w := ll_mono ((hp _).trans_le lo) hi
    rw [log_pow, Nat.cast_ofNat, log_mul (by norm_num) (log_pos (hp _)).ne', ll_M timed,
      Nat.cast_add, Nat.cast_one] at w
    exact le_max_of_le_right (by rarith [w])

lemma length_along {α : Type} {l : Filter α} {b g : α → ℝ} (h : Tracks l b g) :
    (fun x => log (log (g x)) - f.gamma * c.year (b x)) =O[l] (fun _ => (1 : ℝ)) :=
  ((h.div c.P_pos).symm.logarithm.log_diff.add
    ((length timed).comp_tendsto h.left)).congr_left fun _ => sub_add_sub_cancel ..

lemma years (valid : f.Valid) {α : Type} {l : Filter α} {b g : α → ℝ} (h : Tracks l b g) :
    Tracks l (fun x => (c.year (b x) : ℝ)) (fun x => log (log (g x))) := by
  have := timed.runs
  have hy := Tracks.refl (tendsto_natCast_atTop_iff (R := ℝ) |>.mpr (c.tendsto_year.comp h.left))
  have hm := hy.mul valid.gamma_pos
  exact (hm.equiv (bounded_diff hm.left (length_along timed h))).symm

/-! ## Estimates at cycle indices -/

omit timed in
lemma cycle_year (c : Calendar) [c.Runs] : Tendsto (fun n : ℕ => c.yearOfCycle n) atTop atTop :=
  c.tendsto_yearOfCycle.comp tendsto_natCast_atTop_atTop

private lemma year_inv (valid : f.Valid) :
    (fun n : ℕ => ((c.yearOfCycle n : ℝ) + 1)⁻¹) =Θ[atTop] rr := by
  have hn := Tracks.refl (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tracks atTop (fun n : ℕ => c.time n) (fun n => (n : ℝ)) := by
    simp_rw [Calendar.time, Int.cast_natCast, mul_comm _ c.P]
    exact hn.mul c.P_pos
  have hy := (years timed valid ht).add 1
  simp_rw [Calendar.year_time, add_comm (1 : ℝ)] at hy
  exact hy.theta.inv.trans (rr_equiv (n := fun n => n) hn).isTheta_symm

private lemma h_small (valid : f.Valid) (a : ℝ) (ha : 0 < a) (m : ℕ) :
    (fun n : ℕ => c.h (c.yearOfCycle n) ^ a) =o[atTop] (fun n => rr n ^ m) := by
  have := timed.runs
  have h : (fun y => c.h y ^ a) =o[atTop] (fun y => ((y : ℝ) + 1)⁻¹ ^ m) := by
    apply makeo (.of_forall fun _ => by positivity)
    simp_rw [inv_pow, div_inv_eq_mul]
    exact c.tendsto_h_rpow_mul_add_one_pow ha m
  exact (h.comp_tendsto (cycle_year c)).trans_isTheta ((year_inv timed valid).pow m)

private lemma track_step (valid : f.Valid) {p : ℕ → ℝ} {C : ℝ} (hp : ∀ y, |p y| ≤ C)
    (k m : ℕ) :
    (fun n : ℕ => c.track p (n + k : ℕ) - c.track p n) =o[atTop] (fun n => rr n ^ m) := by
  have := timed.runs
  have hC := (abs_nonneg _).trans (hp 0)
  refine IsBigO.trans_isLittleO ?_ (h_small timed valid 1 one_pos m)
  apply makeO (C + C)
  have ht := cycle_year c
  filter_upwards [((c.tendsto_M.comp (tendsto_sub_atTop_nat 1)).comp ht).eventually
      (eventually_ge_atTop k),
    ht.eventually ((c.tendsto_divisions_mul_h_rpow 1).eventually (eventually_ge_atTop 1))]
    with n hn hd
  let i := (n : ℤ)
  let j := (↑(n + k) : ℤ)
  have hadj : c.Adj (c.label i) (c.label j) := by
    apply c.adj_label
    unfold j i
    rw [Int.natCast_add, add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg k)]
    exact Int.ofNat_le.mpr hn
  have hle : c.label i ≤ c.label j :=
    c.label_monotone (Int.ofNat_le.mpr (Nat.le_add_right _ _))
  change |c.interp p (c.label j) - c.interp p (c.label i)| ≤ _
  rcases hadj with h | h | h
  · rw [h, sub_self, abs_zero]
    exact mul_nonneg (add_nonneg hC hC) (Real.rpow_nonneg (c.h_pos _).le _)
  · rw [← h]
    refine (c.interp_gap (c.valid_label i) p).trans ?_
    rw [div_le_iff₀ (Nat.cast_pos.mpr (c.divisions_pos _)), mul_assoc,
      mul_comm (c.h _ ^ (1 : ℝ))]
    exact (abs_sub _ _).trans ((add_le_add (hp _) (hp _)).trans
      (le_mul_of_one_le_right (add_nonneg hC hC) hd))
  · exact False.elim (not_lt_of_ge hle ((c.lt_next _).trans_eq h))

omit timed

lemma root_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |√x - √y| ≤ √|x - y| := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rarith [sq_sqrt hx, sq_sqrt hy, sqrt_nonneg x * sqrt_le_sqrt h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rarith [sq_sqrt hx, sq_sqrt hy, sqrt_nonneg y * sqrt_le_sqrt h]

/-! ## Detuning -/

lemma track_between {p : ℕ → ℝ} {a b : ℝ} {i} (h : p (c.yearOfCycle i) ∈ Icc a b)
    (h' : p (c.yearOfCycle i + 1) ∈ Icc a b) : c.track p i ∈ Icc a b := by
  rw [Calendar.track, Calendar.interp, Calendar.yr_label]
  have hl := c.age_nonneg (c.label i)
  have hu := c.age_le_one (c.label i)
  exact ⟨by rarith [h.1 * hu, h'.1 * hl], by rarith [h.2 * hu, h'.2 * hl]⟩

def squareMark (scr : Script) (y : ℕ) := (scr.b y : ℝ)^2 / max (y : ℝ) 1

variable {scr : Script} (allow : f.Allows scr)
include allow

lemma b_range (y) : (scr.b y : ℝ) ∈ Icc 1 3 :=
  ⟨by exact_mod_cast (allow.b_bound y).1, by exact_mod_cast (allow.b_bound y).2⟩

lemma b_pos (y) : 0 < (scr.b y : ℝ) := one_pos.trans_le (b_range allow y).1

lemma a_range (y) : (scr.a y : ℝ) ∈ Icc (f.lo : ℝ) (f.hi : ℝ) :=
  ⟨Rat.cast_le.mpr (allow.a_bound y).1, Rat.cast_le.mpr (allow.a_bound y).2⟩

lemma a_bound (y) : |(scr.a y : ℝ)| ≤ max (- (f.lo : ℝ)) f.hi := by
  have h := a_range allow y
  exact abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans h.1, h.2.trans (le_max_right ..)⟩

lemma alpha_range (c : Calendar) (i) : c.alpha scr i ∈ Icc (f.lo : ℝ) (f.hi : ℝ) :=
  track_between (p := fun y => scr.a y) (a_range allow _) (a_range allow _)

private lemma square_local {y z : ℕ} (h : y ≤ z) (h' : z ≤ y + 1) :
    squareMark scr z ∈ Icc ((y : ℝ) + 1)⁻¹ (18 * ((y : ℝ) + 1)⁻¹) := by
  have hn : (scr.b z : ℝ)^2 ∈ Icc 1 9 := by
    have b := b_range allow z
    have bp := b_pos allow z
    exact ⟨by rarith [bp * b.1, b.1], by rarith [bp * b.2, b.2]⟩
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hm := le_max_right (z : ℝ) 1
  have hp := one_pos.trans_le hm
  rw [squareMark, mem_Icc, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) hp, div_le_div_iff₀ hp (by positivity)]
  have hup : max (z : ℝ) 1 ≤ (y : ℝ) + 1 := max_le (by exact_mod_cast h') (by rarith [hy])
  have hlo := (Nat.cast_le.mpr h).trans (le_max_left (z : ℝ) 1)
  exact ⟨by rarith [hn.1, hn.1 * hy, hup], by rarith [hn.2, hn.2 * hy, hm, hlo]⟩

private lemma square_bound (z) : |squareMark scr z| ≤ 18 := by
  have h := square_local allow le_rfl (Nat.le_succ z)
  have hq : 1 ≤ (z : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [abs_of_pos ((inv_pos.mpr (one_pos.trans_le hq)).trans_le h.1)]
  exact h.2.trans (mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ hq))

lemma detune_bound (c : Calendar) (i) : c.detune scr i ∈
    Icc ((c.yearOfCycle i : ℝ) + 1)⁻¹ (18 * ((c.yearOfCycle i : ℝ) + 1)⁻¹) :=
  track_between (p := squareMark scr)
    (square_local allow le_rfl (Nat.le_succ _)) (square_local allow (Nat.le_succ _) le_rfl)

lemma detune_pos (c : Calendar) (i) : 0 < c.detune scr i :=
  lt_of_lt_of_le (by positivity) (detune_bound allow c i).1

lemma detune_le (c : Calendar) (i) : c.detune scr i ≤ 18 :=
  (detune_bound allow c i).2.trans
    (mul_le_of_le_one_right (by norm_num)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))))

include timed

theorem bounds (valid : f.Valid) : YearBounds c scr where
  year_inv := year_inv timed valid
  h_rpow := h_small timed valid
  detune_pos := detune_pos allow c
  detune := by
    refine IsTheta.trans ?_ (year_inv timed valid)
    refine theta_of_between (D := 18) one_pos (.of_forall fun n => by positivity) ?_
    filter_upwards with n
    rw [one_mul]
    exact detune_bound allow c _
  detune_step := track_step timed valid (square_bound allow)
  sqrt_detune_step k m := by
    have h : (fun n => c.detune scr (n + k : ℕ) - c.detune scr n)
        =o[atTop] (fun n => (rr n ^ m)^2) := by
      simp_rw [← pow_mul]
      exact track_step timed valid (square_bound allow) k _
    have hs := h.norm_left.sqrt (.of_forall fun n => sq_nonneg _)
    simp_rw [sqrt_sq (pow_nonneg (rr_pos _).le _)] at hs
    refine IsBigO.trans_isLittleO ?_ hs
    exact O_of_le (.of_forall fun n =>
      root_sub (detune_pos allow c _).le (detune_pos allow c _).le)
  alpha_step := track_step timed valid (p := fun y => scr.a y) (a_bound allow)

end Years

theorem makeYearAPI : YearAPI where
  rr_tendsto := rr_limit
  rr_antitone := rr_anti
  rr_scale := rr_stride
  bounds h t a := Years.bounds t a h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.makeYearAPI

/-! ## Offset scale: from year index to reciprocal parameter

A bounded multiplicative comparison between year and ℓ suffices for
this change of indices. Both the next year and the reciprocal parameter
lie between this year and the computable overhead of this year.
The slow-tail hypothesis bridges the entire interval.
-/

lemma soon_pos : ∀ᶠ s in soon, 0 < s := self_mem_nhdsWithin

lemma ell_speed : ell =o[soon] speed :=
  (isLittleO_log_id_atTop.comp_tendsto (tendsto_log_atTop.comp tendsto_speed)).trans
    (isLittleO_log_id_atTop.comp_tendsto tendsto_speed)

lemma log_recip (s) : log (1 / s) = speed s := by rw [one_div, log_inv]; rfl

lemma o_le {α : Type} {l : Filter α} {p q : α → ℝ}
    (h : p =o[l] q) (hp : ∀ᶠ x in l, 0 < q x) : ∀ᶠ x in l, p x ≤ q x := by
  filter_upwards [uno h hp one_pos] with x hx
  exact (le_abs_self _).trans (hx.trans (one_mul _).le)

namespace SlowOffset

private def liftTwo (n : ℕ) := (2 : ℕ)^n

private lemma lift_log {x : ℝ → ℕ} (hx : Tendsto (fun s => (x s : ℝ)) soon atTop) :
    Tracks soon (fun s => log (liftTwo (x s))) (fun s => (x s : ℝ)) := by
  simp_rw [liftTwo, Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_comm _ (log 2)]
  exact (Tracks.refl hx).mul (log_pos (by norm_num))

private lemma lift_top {x : ℝ → ℕ} (hx : Tendsto (fun s => (x s : ℝ)) soon atTop) :
    Tendsto (fun s => (liftTwo (x s) : ℝ)) soon atTop :=
  tendsto_atTop_mono (fun _ => Nat.cast_le.mpr (Nat.lt_two_pow_self.le)) hx

variable {y : ℝ → ℕ} (hy : Tracks soon (fun s => (y s : ℝ)) ell)
include hy

private lemma ahead : ∀ᶠ s in soon, y s + 1 ≤ ⌊1 / s⌋₊ := by
  filter_upwards [soon_pos, o_le (hy.theta.trans_isLittleO ell_speed) speed_pos] with s hp h
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_one]
  rarith [h, log_recip s, log_le_sub_one_of_pos (one_div_pos.mpr hp)]

private lemma paid : ∀ᶠ s in soon, ⌊1 / s⌋₊ ≤ overhead (y s) := by
  let a s := y s ^ 2
  let b s := liftTwo (liftTwo (liftTwo (a s)))
  have h₀ : Tendsto (fun s => (a s : ℝ)) soon atTop := by
    simp_rw [a, Nat.cast_pow]
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hy.left
  have h₁ := lift_top h₀
  have h₂ := lift_top h₁
  have h₃ := lift_top h₂
  have tall : Tracks soon (fun s => log (log (log (b s)))) (fun s => (a s : ℝ)) :=
    (((lift_log h₂).logarithm.trans (lift_log h₁)).logarithm.trans (lift_log h₀))
  have small : (fun s => (y s : ℝ)) =o[soon] (fun s => (a s : ℝ)) := by
    apply makeo (high_pos h₀)
    refine (tendsto_inv_atTop_zero.comp hy.left).congr' ?_
    filter_upwards [hy.pos] with s hs
    unfold a
    rw [Function.comp_apply, Nat.cast_pow, sq, ← div_div, div_self hs.ne', one_div]
  have le := o_le ((hy.symm.theta.trans_isLittleO small).trans_isTheta tall.symm.theta) tall.pos
  have tl := tendsto_log_atTop.comp h₃
  filter_upwards [le, soon_pos, speed_pos, high_pos (tendsto_log_atTop.comp tendsto_speed),
    high_pos h₃, high_pos tl, high_pos (tendsto_log_atTop.comp tl)] with s hs hp hv hw hq hr ht
  rw [overhead_eq]
  refine Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (one_div_pos.mpr hp).le).trans ?_)
  refine (log_le_log_iff (one_div_pos.mpr hp) hq).mp ?_
  rw [log_recip]
  exact (log_le_log_iff hv hr).mp ((log_le_log_iff hw ht).mp hs)

variable {D : ℕ → ℝ}

private lemma reach (slow : SlowOffset D) {n : ℝ → ℕ}
    (h : ∀ᶠ s in soon, n s ∈ Icc (y s) (overhead (y s))) :
    (D ∘ n) ~[soon] (D ∘ y) := by
  apply IsLittleO.isEquivalent
  refine IsBigO.trans_isLittleO ?_ (slow.slow.comp_tendsto hy.nat).isLittleO
  apply IsBigO.of_bound'
  filter_upwards [h] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  change |D (n s) - D (y s)| ≤ |D (overhead (y s)) - D (y s)|
  rw [abs_of_nonpos (sub_nonpos.mpr (slow.anti hs.1)),
    abs_of_nonpos (sub_nonpos.mpr (slow.anti (hs.1.trans hs.2)))]
  exact neg_le_neg (sub_le_sub_right (slow.anti hs.2) _)

omit hy in
private lemma error_bound {x p q e : ℝ} (h : x ∈ Icc (min p q - e) (max p q + e)) (L t : ℝ) :
    |L - x - t| ≤ |L - p - t| + |L - q - t| + e := by
  have hp := abs_le.mp (le_refl |L - p - t|)
  have hq := abs_le.mp (le_refl |L - q - t|)
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq] at h
    rw [abs_le]
    constructor <;> rarith [hp, hq, h.1, h.2]
  · rw [min_eq_right hqp, max_eq_left hqp] at h
    rw [abs_le]
    constructor <;> rarith [hp, hq, h.1, h.2]

lemma transfer (slow : SlowOffset D) {L C : ℝ} {p : ℕ → ℝ}
    (target : (fun i => L - p i) ~[atTop] D)
    {x : ℝ → ℝ}
    (h : ∀ᶠ s in soon,
      x s ∈ Icc (min (p (y s)) (p (y s+1)) - C / √(y s))
        (max (p (y s)) (p (y s+1)) + C / √(y s))) :
    (fun s => L - x s) ~[soon] (fun s => D ⌊1 / s⌋₊) := by
  let next s := y s + 1
  have hn : (D ∘ next) ~[soon] (D ∘ y) := by
    apply reach hy slow
    filter_upwards [ahead hy, paid hy] with s ha hb
    exact ⟨Nat.le_succ _, ha.trans hb⟩
  have he : (fun s => D ⌊1 / s⌋₊) ~[soon] (D ∘ y) := by
    apply reach (n := fun s => ⌊1 / s⌋₊) hy slow
    filter_upwards [ahead hy, paid hy] with s ha hb
    exact ⟨(Nat.le_succ _).trans ha, hb⟩
  refine IsEquivalent.trans ?_ he.symm
  have here := target.comp_tendsto hy.nat
  have there := (target.comp_tendsto ((tendsto_add_atTop_nat 1).comp hy.nat)).trans hn
  have errors := here.isLittleO.abs_left.add there.isLittleO.abs_left
  refine IsLittleO.isEquivalent (IsBigO.trans_isLittleO ?_
    (errors.add ((slow.room.comp_tendsto hy.nat).const_mul_left C)))
  simp_rw [div_eq_mul_inv] at h
  apply O_of_le
  filter_upwards [h] with s hs
  exact error_bound hs L (D (y s))

end SlowOffset

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
