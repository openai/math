module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace PressureFeedback.Ports

open Analysis.AsymptoticField MovingDomain PressureFeedback Slot Set
open Real (exp log)
open scoped FastNormed FastCol

/-!
# Exterior port solver

Paper III, `RI.l3`. Invert exterior feedback recursively: if
one correction starts late, its child vanishes into the next
level, so the integrand does too and its primitive costs only the
short remaining time. This gain offsets high prices of the
feedback maps. After finitely many steps, the child vanishes
identically by final warp.
-/

variable [Scale] [Params]
  {V : Type} {V₀ : ℕ → Type} [Model V V₀] [NormedAddCommGroup V] [NormedSpace 𝓡 V]

/-- Admissible exterior feedback maps F (acting pointwise on the child)
and Q (acting pointwise on the integral). -/
structure Feedback (d : Dial) (F : 𝓡 → Jet → V) (Q : 𝓡 → V → Jet) (P : ℝ) : Prop where
  cost : exp 1 ≤ P
  feed_add : ∀ t ∈ hours, ∀ x y, F t (x + y) = F t x + F t y
  post_add : ∀ t ∈ hours, ∀ x y, Q t (x + y) = Q t x + Q t y
  feed : ∀ {A h}, LineExtensionBound d.clock h A → Mute h (phi startup) →
    LineExtensionBound d.clock (fun t => F t (h t)) (P * A)
  post : ∀ {A h}, LineExtensionBound d.clock h A → Mute h (phi startup) →
    LineExtensionBound d.clock (fun t => Q t (h t)) (P * A)
  post_pathExtensionBound : ∀ {A h}, PathExtensionBound d.clock h A → Mute h (phi startup) →
    PathExtensionBound d.clock (fun t => Q t (h t)) (P * A)

variable {d : Dial} {a b : 𝓡}

/-! ## Primitive -/

section

variable [ModelVectorSpace V V₀] {f : 𝓡 → V} {A : ℝ}

theorem Mute.prim (h : Mute f a) (hb : b ∈ hours) (hba : b ≤ a) :
    Mute (fun t => intervalIntegral b t f) a :=
  fun _ ht hta => intervalIntegral_eq_zero_of_uIcc fun _ hs =>
    h _ (hours_ord.uIcc_subset hb ht hs) (hs.2.trans (sup_le hba hta))

theorem deriv_prim (hn : NearlyInternalOn f hours) (hb : b ∈ hours) {t} (ht : t ∈ hours) :
    HasDerivAt (fun t => intervalIntegral b t f) (f t) t :=
  (hasDerivWithinAt_intervalIntegral hours_ord hn hb ht).hasDerivAt (hours_open.mem_nhds ht)

variable [FiniteDimensional 𝓡 V] [FarApart]

theorem Dial.OK.prim_pathExtensionBound (hd : d.OK)
    (hf : LineExtensionBound d.clock f A) (hb : b ∈ hours) :
    PathExtensionBound d.clock (fun t => intervalIntegral b t f) A := by
  refine ⟨(hf.intervalIntegral_clock hd.clock hours_ord hb ?_).mono (one_mul A).le,
    hf.congr fun _ ht => (deriv_prim hf.ni hb ht).deriv⟩
  intro t ht
  exact um_sub (norm_hours ht) (norm_hours hb)

/-- If the integrand starts late, the primitive costs only the
remaining time — also as a Loan. -/
theorem Dial.OK.prim_short (hd : d.OK) (hf : LineExtensionBound d.clock f A) (hb : b ∈ hours)
    (ha : a ∈ hours) (hba : b ≤ a) (hs : Mute f a) :
    LineExtensionBound d.clock (fun t => intervalIntegral b t f) (reach a * A) := by
  have hm := hs.prim hb hba
  have hn := (hd.prim_pathExtensionBound hf hb).val.ni
  have hpos := mul_nonneg (reach_pos a).le hf.nonneg
  refine .of_pages hd.clock hpos hn fun t ht => ?_
  by_cases h : ∀ s, d.clock.same t s → s ≤ a
  · exact ((LineExtensionBound.zero _).mono hpos).congr fun _ hs => hm _ hs.1 (h _ hs.2)
  -- This day meets the remaining time. Use such a point as center,
  -- paying for the value by integrating over just the short interval.
  push Not at h
  obtain ⟨u, hu, hl⟩ := h
  have hu' := hd.same_hours ht hu
  rw [← hd.clock.page_eq ht hu]
  refine ((hf.page u).prim_page hd.clock hu' (hn.mono (d.clock.page_sub u).dom)
    (fun _ hs => deriv_prim hf.ni hb hs.1)).mono (max_le ?_ ?_)
  · have hi := hours_ord.uIcc_subset ha hu'
    have e := intervalIntegral_add_adjacent (hf.ni.mono (hours_ord.uIcc_subset hb ha)) (hf.ni.mono hi)
    have h₀ : intervalIntegral b a f = 0 := hm a ha le_rfl
    change ‖intervalIntegral b u f‖ ≤ _
    rw [← e, h₀, zero_add]
    exact (norm_intervalIntegral_le (hf.ni.mono hi) fun _ hs => hf.bound (hi hs)).trans
      (mul_le_mul_of_nonneg_right (hours_norm_sub hu' hl.le) hf.nonneg)
  · exact mul_le_mul_of_nonneg_right
      ((hd.span_lt_reach u).le.trans (reach_le hu' hl.le)) hf.nonneg

end

/-! ## Price schedule

At step k allow a loan price
`exp (2 * log P * min k (log P)) * ε`.
Early steps can lose P² each; after k reaches log P,
short-time gains pay this in full. For the derivatives we simply
use the final price throughout.
-/

namespace Feedback

omit [Params]

private def Rates (P : ℝ) (X : ℕ → ℝ) (Y : ℝ) : Prop :=
  ∀ k, X k ≤ X (k + 1) ∧
    P * (P * X k) ≤ Y ∧
    P * (‖beat (k + 1)‖ * (P * X k)) ≤ X (k + 1)

private theorem rates {P ε : ℝ} (hP : exp 1 ≤ P) (he : 0 ≤ ε) :
    ∃ X, ε ≤ X 0 ∧ Rates P X (exp (20 * (log P) ^ 2) * ε) := by
  let r (k : ℕ) := 2 * log P * min (k : ℝ) (log P)
  have hp := (Real.exp_pos _).trans_le hP
  have hl := (Real.le_log_iff_exp_le hp).mpr hP
  have hl₀ := zero_le_one.trans hl
  refine ⟨fun k => exp (r k) * ε, by simp [r, min_eq_left hl₀], fun k => ?_⟩
  have mono : r k ≤ r (k + 1) :=
    mul_le_mul_of_nonneg_left (min_le_min_right _ (Nat.cast_le.mpr (Nat.le_succ k)))
      (by positivity)
  have peak : 2 * log P + r k ≤ 20 * (log P) ^ 2 := by
    unfold r
    nlinarith only [hl, min_le_right (k : ℝ) (log P)]
  have fee : 2 * log P + r k + ((k + 1 : ℕ) : ℝ) * (-2) ≤ r (k + 1) := by
    rcases le_total (log P) (↑(k + 1 : ℕ)) with h | h
    · linarith only [mono, h]
    unfold r
    rw [min_eq_left h, min_eq_left ((Nat.cast_le.mpr (Nat.le_succ k)).trans h)]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have duration : ‖beat (k + 1)‖ ≤ exp (↑(k + 1 : ℕ) * (-2)) := by
    rw [beat, norm_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by trop []) _
  refine ⟨by trop [lin% mono, he], ?_, ?_⟩
  · trop [lin% peak, Real.exp_log hp, he]
  · trop [lin% fee, duration, Real.exp_log hp, he]

end Feedback

/-! ## Feedback recursion -/

namespace Feedback

omit [Params] in
private theorem threshold (ha : a ∈ Icc startup last) (k) : startup ≤ phi^[k] a :=
  ha.1.trans (phi_iter_mono ha.2 (Nat.zero_le k))

variable {F : 𝓡 → Jet → V} {Q : 𝓡 → V → Jet} {P ε : ℝ}
  (h : Feedback d F Q P)
  {j l : Line} {A B : ℝ}

private def signal (F : 𝓡 → Jet → V) (j : Line) (t : 𝓡) :=
  F t (child j t)

include h

private theorem feed_zero {t} (ht : t ∈ hours) : F t 0 = 0 := by
  simpa using (h.feed_add t ht 0 0).symm

private theorem post_zero {t} (ht : t ∈ hours) : Q t 0 = 0 := by
  simpa using (h.post_add t ht 0 0).symm

private theorem signal_mute (hs : Mute j a) :
    Mute (signal F j) (phi a) := by
  intro t ht hl
  rw [signal, hs.child_eq_zero hl, h.feed_zero ht]

variable [ModelVectorSpace V V₀]

private def kickback (F : 𝓡 → Jet → V) (Q : 𝓡 → V → Jet) (u : 𝓡) (j : Line) (t : 𝓡) :=
  outward j t + Q t (intervalIntegral u t (signal F j))

variable {u : 𝓡} (hu : u ∈ hours ∩ Iic 1)

include hu in
private theorem cut (hs : Mute j (phi^[Ex.depth] startup)) {t} (ht : t ∈ hours) :
    kickback F Q u j t = 0 := by
  have he : intervalIntegral u t (signal F j) = 0 := intervalIntegral_eq_zero_of_uIcc fun _ hs' => by
    rw [signal, hs.child_final, h.feed_zero (hours_ord.uIcc_subset hu.1 ht hs')]
  rw [kickback, outward, hs.child_final, map_zero, he, h.post_zero ht, add_zero]

variable [FarApart] (hd : d.OK)
include hd

omit [ModelVectorSpace V V₀] in
private theorem signal_lineExtensionBound
    (hj : LineExtensionBound d.clock j A) (hs : Mute j startup) :
    LineExtensionBound d.clock (signal F j) (P * A) :=
  h.feed (hd.child_lineExtensionBound hj hs) hs.child

include hu

private theorem kickback_add (hj : LineExtensionBound d.clock j A) (hs : Mute j startup)
    (hl : LineExtensionBound d.clock l B) (hm : Mute l startup) {t} (ht : t ∈ hours) :
    kickback F Q u (j + l) t = kickback F Q u j t + kickback F Q u l t := by
  have hc s : child (j + l) s = child j s + child l s := by
    unfold child
    split
    · rfl
    · exact (add_zero _).symm
  have hi := hours_ord.uIcc_subset hu.1 ht
  have he : EqOn (signal F (j + l)) (fun s => signal F j s + signal F l s) (uIcc u t) :=
    fun s hs => by rw [signal, hc, h.feed_add _ (hi hs)]; rfl
  unfold kickback outward
  rw [intervalIntegral_congr he, intervalIntegral_add
    ((h.signal_lineExtensionBound hd hj hs).ni.mono hi)
    ((h.signal_lineExtensionBound hd hl hm).ni.mono hi),
      h.post_add _ ht, hc, map_add, add_add_add_comm]

/-- Recursion invariant. X is the price schedule, Y the overall cap. -/
private def Ready (d : Dial) (a : 𝓡) (X : ℕ → ℝ) (Y : ℝ) (k : ℕ) (j : Line) : Prop :=
  PathExtensionBound d.clock j Y ∧
  LineExtensionBound d.clock j (X k) ∧
  Mute j (phi^[k] a)

variable [FiniteDimensional 𝓡 V] [HarmColShift] (ha : a ∈ Icc startup last) {X : ℕ → ℝ} {Y : ℝ}
include ha

/-- Passing to the next correction: later, still affordable. -/
private theorem step (hr : Rates P X Y) {k} (hk : k < Ex.depth) (hj : Ready d a X Y k j) :
    Ready d a X Y (k + 1) (kickback F Q u j) := by
  obtain ⟨hy, hx, hs⟩ := hj
  let b := phi^[k + 1] a
  have hb : phi (phi^[k] a) = b := (Function.iterate_succ_apply' ..).symm
  have hb₀ : phi startup ≤ b := (phi_mono (threshold ha k)).trans_eq hb
  have hub : u ≤ b :=
    (show u ≤ 1 from hu.2).trans ((phi_zero.symm.trans_le (phi_mono startup_pos.le)).trans hb₀)
  have ha₀ := startup_pos.le.trans ha.1
  have hbh : b ∈ hours := phi_hours.iterate _ (Icc_subset_hours ⟨ha₀, ha.2⟩)
  have hs₀ := hs.mono (threshold ha k)
  -- Primitive
  have hl := h.signal_lineExtensionBound hd hx hs₀
  have hl' : Mute (signal F j) b := hb ▸ h.signal_mute hs
  have hm := hl'.prim hu.1 hub
  have hm₀ := hm.mono hb₀
  have hp := hd.prim_short hl hu.1 hbh hub hl'
  have ht := hd.prim_pathExtensionBound hl hu.1
  have hw : reach b ≤ ‖beat (k + 1)‖ :=
    (reach_le hbh (phi_mono.iterate _ ha₀)).trans_eq
      (reach_origin ((show k + 1 ≤ _ from hk).trans depth_le_suffix))
  have hp' := hp.mono (mul_le_mul_of_nonneg_right hw hl.nonneg)
  refine ⟨?_, ?_, fun t ht hl => ?_⟩
  · exact (hd.transfers.outward_pathExtensionBound hy hs₀).add_same
      ((h.post_pathExtensionBound ht hm₀).mono (hr k).2.1) hd.clock
  · refine ((hd.transfers.outward_lineExtensionBound hx hs₀).mono ?_).add_same
      ((h.post hp' hm₀).mono (hr k).2.2)
    exact (mul_le_of_le_one_left hx.nonneg (by trop [])).trans (hr k).1
  · have he : intervalIntegral u t (signal F j) = 0 := hm _ ht hl
    rw [kickback, he, h.post_zero ht, add_zero, outward, hs.child_eq_zero (hl.trans_eq hb.symm),
      map_zero]

private theorem invert (hr : Rates P X Y) {k} (hk : k ≤ Ex.depth) (hj : Ready d a X Y k j) :
    ∃ l, PathExtensionBound d.clock l Y ∧ Mute l (phi^[k] a) ∧
      ∀ t ∈ hours, l t = j t + kickback F Q u l t := by
  -- At k, solve l = j + K(l), i.e. l-j = K(j) + K(l-j), for kickback K.
  -- At final k, K(j)=0 so done directly. Otherwise solve the latter equation
  -- for the remainder by advancing to k+1.
  induction hk using Nat.decreasingInduction generalizing j with
  | self =>
    have hs := hj.2.2.mono (phi_mono.iterate _ ha.1)
    exact ⟨j, hj.1, hj.2.2, fun _ ht => by rw [h.cut hu hs ht, add_zero]⟩
  | of_succ k hk ih =>
    obtain ⟨l, hy, hs, hv⟩ := ih (h.step hu hd ha hr hk hj)
    refine ⟨j + l, hj.1.add_same hy hd.clock, fun t ht hl => ?_, fun t ht => ?_⟩
    · rw [Pi.add_apply, hj.2.2 _ ht hl, hs _ ht (hl.trans (phi_iter_mono ha.2 (Nat.le_succ k))),
        add_zero]
    · rw [h.kickback_add hu hd hj.1.val (hj.2.2.mono (threshold ha _)) hy.val
        (hs.mono (threshold ha _)) ht, ← hv t ht, Pi.add_apply]

/-- The exterior solver includes an integral feedback of the form
`Q ∫ F (child ·)`; estimates on F,Q are needed only on inputs
with delayed start. Can take lower integral endpoint u any hour ≤ 1
(equivalent by startup vanishing). Output, trimmed to hours, solves
the equation there and preserves startup vanishing, with final price
quadratic in exponents. -/
theorem solve (hj : PathExtensionBound d.clock j ε) (hs : Mute j a) :
    ∃ l : Line,
      PathExtensionBound d.clock l (exp (20 * (log P) ^ 2) * ε) ∧
      Mute l a ∧
      hours.indicator l = l ∧
      ∀ t ∈ hours, l t = j t + outward l t + Q t (intervalIntegral u t fun s => F s (child l s)) := by
  obtain ⟨X, h₀, hrates⟩ := rates h.cost hj.nonneg
  have hfinal : ε ≤ exp (20 * (log P) ^ 2) * ε :=
    le_mul_of_one_le_left hj.nonneg (Real.one_le_exp_iff.mpr (by positivity))
  obtain ⟨l, hy, hm, hv⟩ := h.invert hu hd ha hrates (Nat.zero_le _)
    ⟨hj.mono hfinal, hj.val.mono h₀, hs⟩
  have trim : child (hours.indicator l) = child l := by
    funext t
    unfold child
    split
    · rename_i ht
      exact indicator_of_mem (warp_psi_hours ht) _
    · rfl
  refine ⟨hours.indicator l, hy.congr hd.clock (fun _ ht => indicator_of_mem ht _),
    fun _ ht le => (indicator_of_mem ht _).trans (hm _ ht le),
    by rw [indicator_indicator, inter_self], fun t ht => ?_⟩
  rw [indicator_of_mem ht, outward, trim, add_assoc]
  exact hv t ht

end Feedback
end PressureFeedback.Ports

/-!
# Regular port solver

For `RI.l1`. Solve with no pin first by a Neumann series. Then
overwrite the pin using a command supported in a slightly larger
strip; being early enough, such a modification is invisible to the
inward transfer.
-/

namespace PressureFeedback.Ports

open Analysis.AsymptoticField MovingDomain PressureFeedback Slot Set
open Real (exp)
open scoped FastNormed FastCol

variable [Scale] [p : Params] [FarApart] {d : Dial}

private theorem mask (hd : d.OK) :
    ∃ f : 𝓡 → 𝓡, PathExtensionBound d.clock f (exp (p.B 300)) ∧
      (∀ t ∈ d.pin, f t = 1) ∧ (∀ t ∉ d.strip, f t = 0) := by
  let a := d.stop - 2 * spacer
  let f t := cramp 0.0035 0.0005 t * (1 - cramp a spacer t)
  have hf : Regular f := (cramp.reg _ _).mul ((RegularOn.const _).sub (cramp.reg _ _))
  have hw : (0 : 𝓡) < 0.0005 := by norm_num
  have jf t : JetBound {v | ‖v‖ ≤ sharpMargin} f t 1 := by
    have h : sharpMargin ≤ ‖(0.0005 : 𝓡)‖ := sharpMargin_lt_one.le.trans (by norm_num)
    exact ((cramp.jetNorm h).mul ((JetBound.const _).sub (cramp.jetNorm (by trop)))).mono (by simp)
  refine ⟨f, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [show exp (p.B 300) = sharpMargin⁻¹ * 1 by rw [sharpMargin, Real.exp_neg, inv_inv, mul_one]]
    exact (hd.smooth_pair (by trop []) (inv_inv _).symm.le hf (by rwa [inv_inv])).2
  · unfold f
    rw [cramp.right (a := 0.0035) hw (le_trans (by norm_num) ht.1),
      cramp.left spacer_pos ht.2, sub_zero, mul_one]
  · unfold f
    rcases le_total t 0.0035 with h | h
    · rw [cramp.left hw h, zero_mul]
    · have h' : d.stop - spacer ≤ t := le_of_not_ge fun h' => ht ⟨h, h'⟩
      rw [cramp.right (a := a) (t := t) spacer_pos (by dsimp [a]; linarith), sub_self, mul_zero]

variable [HarmColShift] {ε : ℝ}

private theorem neumann (hd : d.OK) {e : Line} (he : PathExtensionBound d.clock e ε) :
    ∃ h : Line, PathExtensionBound d.clock h ε ∧
      ∀ t ∈ hours, h t = e t + inward h t := by
  let u (k : ℕ) := inward^[k] e
  have eu k : u (k + 1) = inward (u k) := Function.iterate_succ_apply' ..
  have hu k : PathExtensionBound d.clock (u k) (‖Nscl‖⁻¹ ^ k * ε) := by
    induction k with
    | zero => rw [pow_zero, one_mul]; exact he
    | succ k ih =>
      rw [pow_succ', mul_assoc, eu]
      exact hd.transfers.inward_pathExtensionBound ih
  have ha : 0 ≤ ‖Nscl‖⁻¹ := by positivity
  have hb : ‖Nscl‖⁻¹ < 1 := by trop []
  have hs := (summable_geometric_of_lt_one ha hb).mul_right ε
  have hsum {t} (ht : t ∈ hours) : Summable (fun k => u k t) :=
    hs.of_norm_bounded (fun k => (hu k).val.bound ht)
  refine ⟨_, PathExtensionBound.tsum hd.clock he.nonneg hs
      (fun _ => mul_le_of_le_one_left he.nonneg (pow_le_one₀ ha hb.le)) hu,
    fun t ht => ?_⟩
  rw [(hsum ht).tsum_eq_zero_add, inward, ContinuousLinearMap.map_tsum
    _ (hsum (phi_hours ht))]
  simp_rw [eu]
  rfl

/-- Invert the regular feedback problem including pinning. -/
theorem regular_solve (hd : d.OK) {e : Line} (he : PathExtensionBound d.clock e ε) :
    ∃ h w : Line,
      PathExtensionBound d.clock h (exp (p.B 300) * ε) ∧
      PathExtensionBound d.clock w (exp (p.B 300) * ε) ∧
      hours.indicator h = h ∧
      EqOn h 0 d.pin ∧
      EqOn w 0 (hours \ d.strip) ∧
      ∀ t ∈ hours, h t = e t + w t + inward h t := by
  obtain ⟨g, hg, eg⟩ := neumann hd he
  obtain ⟨f, hf, of', zf⟩ := mask hd
  have hlarge : ε ≤ exp (p.B 300) * ε := le_mul_of_one_le_left he.nonneg (by trop [])
  let w t := -(f t • g t)
  have hw : PathExtensionBound d.clock w (exp (p.B 300) * ε) :=
    (hf.smul hg hd.clock).neg
  have zw : EqOn w 0 (hours \ d.strip) := by
    intro t ht
    simp [w, zf t ht.2]
  refine ⟨hours.indicator (g + w), w,
    ((hg.mono hlarge).add_same hw hd.clock).congr hd.clock fun _ ht => indicator_of_mem ht _,
    hw, by rw [indicator_indicator, inter_self], ?_, zw, ?_⟩
  · intro t ht
    rw [indicator_of_mem (hd.pin_hours ht)]
    simp [w, of' t ht]
  · intro t ht
    have hphi : w (phi t) = 0 :=
      zw ⟨phi_hours ht, fun h => hd.phi_not_window ht (d.strip_window h)⟩
    rw [indicator_of_mem ht, Pi.add_apply, inward, indicator_of_mem (phi_hours ht),
      Pi.add_apply, hphi, add_zero, eg t ht, add_right_comm]
    rfl

end PressureFeedback.Ports

end

end OAI.MathematicalPhysics.NavierStokes
