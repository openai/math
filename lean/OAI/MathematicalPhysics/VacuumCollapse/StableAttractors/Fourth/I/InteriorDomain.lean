module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Extension and smoothing with control of the start time

Common API for the interior (EInvert) and cavity lifting (EFill).
`Domain` packages a view with its exponential weight and CK extension
setup. We obtain regularity and a global extension, including estimates
on time prefixes. Domain structure is itself inherited by prefixes.
Finally we follow extension by smoothing with strict delay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open Ep (K globalV)

lemma through_sub {d e : View K (X 4)} (s : d.Sub e) {t : ℋ ℝ} :
    (d.through t).Sub (e.through t) := by
  intro x h
  have k := s x h.1
  exact ⟨⟨k.1, h.2⟩, k.2⟩

lemma through_mono {d : View K (X 4)} {s t : ℋ ℝ} (le : Ev (s ≤ t)) :
    (d.through s).Sub (d.through t) :=
  fun _ h => ⟨⟨h.1, (h.2.and le).mono fun k => k.1.trans k.2⟩, .refl⟩

lemma through_of (D : ℋ (Set (X 4))) (γ t : ℋ ℝ) :
    ((View.of K D).growth γ).through t =
      (View.of K (D ∩ {x | x 0 ≤ t})).growth γ := by
  simp only [View.through, View.restrict, View.growth, View.weigh, View.of]
  congr 1
  funext z
  exact propext Ev.and_iff.symm

/-! ## Domains and their extension operators -/

/-- A time-causal CK extension domain with exponential weights.
All working and wedge domains used by the inversion are of this type,
including their time prefixes. -/
structure Domain (γ : ℋ ℝ) (d : View K (X 4)) where
  nonneg : Ev (0 ≤ γ)
  H : ℋ (Harbor 4)
  safe : K.Safe H
  past : Ev (H.past = some 0)
  view : d = (View.of K H.D).growth γ

namespace Domain
open scoped Price

variable {γ : ℋ ℝ} {d : View K (X 4)}
variable (h : Domain γ d)

include h in
lemma sub : d.Sub (globalV γ) := by
  rw [h.view]
  exact fun _ _ => ⟨trivial, .refl⟩

private def slice (H : Harbor 4) (t : ℝ) : Harbor 4 where
  D := H.D ∩ {x | x 0 ≤ t}
  δ := H.δ * (1/2)
  past := some 0

private lemma slice_valid {H : Harbor 4} (hv : H.Valid) (hp : H.past = some 0) (t : ℝ) :
    (slice H t).Valid := by
  have cl : IsClosed (slice H t).D :=
    hv.closed.inter (isClosed_le (continuous_apply 0) continuous_const)
  have hd : (slice H t).δ < H.δ := by
    change H.δ * (1/2) < H.δ
    price only [hv.pos]
  refine ⟨cl, mul_pos hv.pos (by norm_num), hd.le.trans hv.le_one, ?_⟩
  intro x hx
  obtain ⟨v, vn, inward, past⟩ := hv.allows x hx.1
  rw [hp] at past
  refine ⟨v, vn, ?_, fun i hi => (past i hi).trans (neg_le_neg hd.le)⟩
  intro y hy dy w dw r hr
  rw [cl.closure_eq] at hy
  have w₀ : w 0 < 0 := by
    have h₀ : w 0 - v 0 ≤ dist (w 0) (v 0) := le_abs_self _
    have h₁ := h₀.trans ((dist_le_pi_dist w v 0).trans dw)
    price only [h₁, hd, past 0 rfl]
  change y + r • w ∈ interior (H.D ∩ {z | z 0 ≤ t})
  rw [interior_inter]
  refine ⟨inward _ (subset_closure hy.1) (dy.trans hd.le) _ (dw.trans hd.le) _
    ⟨hr.1, hr.2.trans hd.le⟩, ?_⟩
  have l : (y + r • w) 0 < t :=
    (add_lt_of_neg_right (y 0) (mul_neg_of_pos_of_neg hr.1 w₀)).trans_le hy.2
  exact interior_maximal (s := {z : X 4 | z 0 ≤ t}) (t := {z | z 0 < t})
    (fun z h => (show z 0 < t from h).le)
    (isOpen_lt (continuous_apply 0) continuous_const) l

/-- The inward cones are past-directed, so just narrow them a little
to work on a prefix. -/
def through (t : ℋ ℝ) : Domain γ (d.through t) where
  nonneg := h.nonneg
  H := slice h.H t
  safe := by
    refine ⟨?_, ?_⟩
    · evt [h.safe.1, h.past] with hv hp
      exact slice_valid hv hp t
    · have := h.safe.2.mul (K.const_mag (show (1/2 : ℝ) ≠ 0 by norm_num)).lo
      rw [zero_add] at this
      exact this
  past := Ev.all rfl
  view := (congrArg (·.through t) h.view).trans (through_of h.H.D γ t)

private lemma mem (x : ℋ (X 4)) : d.has x → Ev (x ∈ h.H.D) := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact id

private lemma access : (globalV γ).Access d h.H.picks := by
  obtain ⟨n, _, _, p, rfl⟩ := h
  exact View.picks_access.growth (View.picks_before p) n

private lemma access_through (t : ℋ ℝ) :
    ((globalV γ).through t).Access (d.through t) h.H.picks :=
  h.access.through (View.picks_before h.past) t

include h in
lemma reg {x : ℝ} : d.Reg x :=
  h.safe.reg_of_access h.mem (h.access.weaken h.sub .refl)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {u : ℋ (X 4 → F)} {n : ℕ} {x c : ℝ}

/-- CK extension with this choice of harbor. -/
@[expose] def extend (u : ℋ (X 4 → F)) : ℋ (X 4 → F) :=
  h.H.extend u

private lemma eq (z : ℋ (X 4)) (hz : d.has z) : Ev (h.extend u z = u z) :=
  (h.safe.1.and (h.mem z hz)).mono fun p => p.1.extend_eq _ p.2

lemma low (b : d.Low n c u) : (globalV γ).Low n c (h.extend u) :=
  b.ck_extend h.safe h.access

lemma low_past (t : ℋ ℝ) (b : (d.through t).Low n c u) :
    ((globalV γ).through t).Low n c (h.extend u) :=
  b.ck_extend h.safe (h.access_through t)

lemma low_error (b : d.Low n c u) (p : ℝ) : d.Low n p (h.extend u - u) :=
  b.ck_extend_error h.safe (h.access.weaken h.sub .refl) h.mem

lemma band (b : d.Band n x c u) : (globalV γ).Band n x c (h.extend u) :=
  fun m => h.low (b m)

lemma null (b : d.Null u) : (globalV γ).Null (h.extend u) :=
  fun m c => h.low (b m c)

lemma null_past {t : ℋ ℝ} (b : (d.through t).Null u) :
    ((globalV γ).through t).Null (h.extend u) :=
  fun m c => h.low_past t (b m c)

lemma error (hc : d.Cap x u) : d.Null (h.extend u - u) := by
  obtain ⟨_, b⟩ := hc
  exact fun m c => h.low_error (b m) c

private lemma zero (t : ℋ ℝ)
    (hu : ∀ z : ℋ (X 4), (d.through t).has z → Ev (u z = 0))
    (z : ℋ (X 4)) (hz : Ev (z 0 ≤ t)) : Ev (h.extend u z = 0) := by
  have s : Ev (∀ y ∈ h.H.picks z, u y = 0) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
      hu y (h.access_through t z ⟨trivial, hz⟩ y hy).1
  exact (h.safe.1.and s).mono fun p => p.1.extend_zero_if p.2

include h in
/-- Global extension with optional past start (if `ret`), made **exact** at values
despite being assumed only in powers. First subtract the negligible extension from
the prefix to obtain exact zeros there; then use causality. -/
lemma extend_zero (b : d.Band n x c u)
    (ret : Prop) {t : ℋ ℝ} (z : ret → (d.through t).Null u) :
    ∃ v : ℋ (X 4 → F), (globalV γ).Band n x c v ∧ d.Null (v - u) ∧
      Ev (ret → ∀ y : X 4, y 0 ≤ t → v y = 0) := by
  by_cases nr : ¬ ret
  · exact ⟨_, h.band b, h.error b.cap, Ev.all (fun r => (nr r).elim)⟩
  let e := h.through t
  have hw := (e.null (z (not_not.mp nr))).restrict h.sub
  have hu : d.Band n x c (u - e.extend u) := b.sub hw.band
  refine ⟨_, h.band hu, ?_, ?_⟩
  · exact (h.error hu.cap).trans (hw.congr (Ev.all (sub_sub_cancel ..).symm)).symm
  · refine Ev.imp_iff.mpr fun _ => Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr ?_
    apply h.zero
    exact fun z hz => (e.eq z hz).mono fun hz => sub_eq_zero.mpr hz.symm

end Domain

/-! ## Backward smoothing (on the whole space) -/

section

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Backward blur at frequency exponent a. -/
def soften [Cur] (a : ℝ) : (X 4 → E) → (X 4 → E) :=
  K.blur .back (K.val ^ (-a))

namespace soften

variable {n : ℕ} {γ : ℋ ℝ} {x c : ℝ}

private lemma pos (a : ℝ) : Ev (0 < K.val ^ (-a)) :=
  Ev.all (Real.rpow_pos_of_pos K.pos _)

private lemma before (a : ℝ) :
    Ev (∀ x : X 4, ∀ y ∈ BlurWindow.back.reach (K.val ^ (-a)) x, y 0 ≤ x 0) :=
  (pos a).mono fun hp _ _ hy => (BlurWindow.back_reach hp.le hy).2

private lemma access (w : Ev (0 ≤ γ)) (a : ℝ) :
    (globalV γ).Access (globalV γ) (BlurWindow.back.reach (K.val ^ (-a))) :=
  View.all_access.growth (before a) w

variable {u : ℋ (X 4 → E)} [CompleteSpace E]

private lemma smooth (h : (globalV γ).Low n c u) (a : ℝ) :
    Ev (ContDiff ℝ ∞ (soften a u)) :=
  h.blur_smooth K.blurry_back (pos a) View.all_access

private lemma band (w : Ev (0 ≤ γ)) (h : (globalV γ).Band n x c u) (a : ℝ) :
    (globalV γ).Band n x c (soften a u) :=
  h.blur K.blurry_back (pos a) (access w a).of_reach

lemma error (w : Ev (0 ≤ γ)) (h : (globalV γ).Cap x u) {a : ℝ} (lt : max x 0 < a) :
    (globalV γ).Null (soften a u - u) :=
  h.blur_error K.blurry_back (pos a) lt (K.pow_mag _).1 (access w a)

lemma low_band (w : Ev (0 ≤ γ)) (h : (globalV γ).Low n c u) (a : ℝ) :
    (globalV γ).Band n a c (soften a u) :=
  h.blur_band K.blurry_back (pos a) (K.pow_mag _).2 (access w a).of_reach

lemma low_error (w : Ev (0 ≤ γ)) (h : (globalV γ).Low n c u)
    {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : m ≤ n) :
    (globalV γ).Low m (c - ((n : ℝ)-m)*a) (soften a u - u) :=
  h.blur_error K.blurry_back (pos a) ha (K.pow_mag _).1 (access w a) hm

lemma low_past (w : Ev (0 ≤ γ)) {t : ℋ ℝ}
    (h : ((globalV γ).through t).Low n c u) (a : ℝ) :
    ((globalV γ).through t).Low n c (soften a u) :=
  h.blur K.blurry_back (pos a) ((access w a).through (before a) t).of_reach

/-- Strict delay from smoothing. -/
def delay (a : ℝ) : ℋ ℝ := K.val ^ (-a) / 8

lemma delay_pos (a : ℝ) : Ev (0 < delay a) :=
  (pos a).mono fun h => div_pos h (by norm_num)

omit [CompleteSpace E]

lemma lag {t : ℋ ℝ} (z : Ev (∀ y : X 4, y 0 ≤ t → u y = 0)) (a : ℝ) :
    Ev (tsupport (soften a u) ⊆ {y | t + delay a < y 0}) := by
  evt [z, pos a] with z hp
  intro y hy
  obtain ⟨x, hx, ne⟩ := K.blur_near BlurWindow.back_valid hp hy
  exact lt_sub_iff_add_lt.mp <|
    (lt_of_not_ge fun l => ne (z x l)).trans_le (BlurWindow.back_reads hp.le hx).2

lemma zero {t : ℋ ℝ}
    (z : Ev (∀ y : X 4, y 0 ≤ t → u y = 0)) (a : ℝ) :
    Ev (∀ y : X 4, y 0 ≤ t → soften a u y = 0) := by
  evt [lag z a, delay_pos a] with h p
  intro y hy
  exact image_eq_zero_of_notMem_tsupport fun e =>
    (hy.trans (le_add_of_nonneg_right p.le)).not_gt (h e)

end soften

/-- Extension followed by smoothing. If given a past start, get even
a strict delay in the support of the result. -/
lemma Domain.smooth_extend [CompleteSpace E]
    {γ : ℋ ℝ} {d : View K (X 4)} {n : ℕ} {x c : ℝ}
    (h : Domain γ d) {u : ℋ (X 4 → E)} (b : d.Band n x c u)
    (ret : Prop) {t : ℋ ℝ} (z : ret → (d.through t).Null u) {a : ℝ} (lt : max x 0 < a) :
    ∃ v : ℋ (X 4 → E), (globalV γ).Band n x c v ∧ Ev (ContDiff ℝ ∞ v) ∧
      d.Null (v - u) ∧ (ret → Ev (tsupport v ⊆ {y | t + soften.delay a < y 0})) := by
  obtain ⟨v, b, e, z⟩ := h.extend_zero b ret z
  have w := h.nonneg
  refine ⟨_, soften.band w b a, soften.smooth (b 0) a, ?_,
    fun r => soften.lag (z.mono fun z => z r) a⟩
  exact ((soften.error w b.cap lt).restrict h.sub).trans e

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
