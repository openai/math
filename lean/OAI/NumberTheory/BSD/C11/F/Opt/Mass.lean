module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.BSD.Prob.Label
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.BSD.Prob.Label.Cell
import Mathlib.Analysis.Calculus.MeanValue
import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.Topology.Algebra.Group.Order

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

namespace OAI.NumberTheory.BSD.C11

structure MassTest (L : Type*) [RankLat L] where
  b : L → ℝ
  bot : b ⊥ = 0
  mono : Monotone b
  val (x y) : b x + b y = b (x ⊓ y) + b (x ⊔ y)
  continuous : Continuous b

namespace MassTest

/-- Sign for pencil grades: false negative, true positive. -/
def sign (σ : Bool) : ℝ := if σ then 1 else -1

@[simp] lemma sign_true : sign true = 1 := rfl
@[simp] lemma sign_false : sign false = -1 := rfl
@[simp] lemma sign_not (σ : Bool) : sign (!σ) = -sign σ := by cases σ <;> simp

variable {L : Type*} [RankLat L] (M : MassTest L)

attribute [simp] MassTest.bot

lemma nonneg (x : L) : 0 ≤ M.b x :=
  M.bot ▸ M.mono bot_le

def deg (σ : Bool) : Degree L where
  reg _ := True
  d x := sign σ * M.b x
  reg_bot := trivial
  reg_top := trivial
  reg_inf _ _ := trivial
  reg_sup _ _ := trivial
  d_bot := by rw [M.bot, mul_zero]
  supermod _ _ := by rw [← mul_add, ← mul_add, M.val]
  d_eq_zero h := (h trivial).elim
  bdd := by
    cases σ
    · exact ⟨0, fun x _ => by simpa using M.nonneg x⟩
    · exact ⟨M.b ⊤, fun x _ => by simpa using M.mono (le_top (a := x))⟩

@[simp] lemma reg (σ) (x : L) : (M.deg σ).reg x := trivial

lemma d_deg (σ) (x : L) : (M.deg σ).d x = sign σ * M.b x := rfl

@[simp] lemma d_true (x : L) : (M.deg true).d x = M.b x :=
  one_mul _

@[simp] lemma d_false (x : L) : (M.deg false).d x = -M.b x :=
  neg_one_mul _

lemma continuous_d (σ) : Continuous (M.deg σ).d :=
  continuous_const.mul M.continuous

lemma closed (σ) : (M.deg σ).Closed := by
  refine Degree.closed_iff_levels.mpr fun s => ?_
  simp only [reg, true_and]
  exact isClosed_le continuous_const (M.continuous_d σ)

structure Bounded (a c : L) (r : ℝ) : Prop where
  le : a ≤ c
  nonneg : 0 ≤ r
  sub (x : L) : a ≤ x → x ≤ c → M.b x - M.b a ≤ r * (len x - len a)
  quo (x : L) : a ≤ x → x ≤ c → M.b c - M.b x ≤ r * (len c - len x)

/-- Criterion for splitting. -/
def Checked : Prop :=
  ∀ {a c : L} {r}, M.Bounded a c r →
    ∀ (σ : Bool) {t : ℝ} {x k : L},
      (M.deg σ).OptBetween a c t x → a ≤ k → k ≤ x →
      t * (len k - len a) ≤ (M.deg σ).d k - (M.deg σ).d a

/-! ## Removing slope bounds -/

lemma bounded_of_opt {a c h : L} {r s : ℝ}
    (hc : (M.deg false).OptOn h s c)
    (ha : (M.deg true).OptOn c r a)
    (hr : 0 ≤ r) (hs : -s ≤ r) :
    M.Bounded a c r := by
  refine ⟨ha.hi, hr, fun x _ hxc => ?_, fun x _ hxc => ?_⟩
  · have := ha.max (M.reg _ _) bot_le hxc
    rw [d_true, d_true] at this
    cash only [this]
  · have := hc.max (M.reg _ _) bot_le (hxc.trans hc.hi)
    rw [d_false, d_false] at this
    cash only [this, hs, len_mono hxc]

/-- Upward continuity of strict optimizers. -/
lemma tendsto_strictOn (σ) {C : ℝ → L} (hc : Monotone C) {h : L}
    (ht : Tendsto C atTop (𝓝 h)) (t : ℝ) :
    Tendsto (fun i => (M.deg σ).strictOn (C i) t)
      atTop (𝓝 ((M.deg σ).strictOn h t)) := by
  let Y i := (M.deg σ).strictOn (C i) t
  let y := ⨆ i, Y i
  have opt i : (M.deg σ).OptOn (C i) t (Y i) := (M.closed σ).opt_strictOn _ _
  have ty : Tendsto Y atTop (𝓝 y) :=
    tendsto_atTop_iSup fun _ _ hij => (M.closed σ).strictOn_mono (hc hij) t
  have ole : y ≤ h :=
    le_of_tendsto_of_tendsto' ty ht fun i => (opt i).hi
  have o : (M.deg σ).OptOn h t y := by
    refine Degree.OptBetween.of_max (M.reg _ _) bot_le ole fun x _ _ hx => ?_
    have tx := (tendsto_const_nhds (x := x)).inf_nhds ht
    rw [inf_eq_left.mpr hx] at tx
    exact le_of_tendsto_of_tendsto'
      ((((M.continuous_d σ).tendsto _).comp tx).sub (tx.len.const_mul t))
      ((((M.continuous_d σ).tendsto _).comp ty).sub (ty.len.const_mul t))
      fun i => (opt i).max (M.reg _ _) bot_le inf_le_right
  have e : (M.deg σ).strictOn h t = y := by
    refine o.strictOn_le.antisymm (iSup_le fun i => (M.closed σ).strictOn_mono ?_ _)
    exact hc.ge_of_tendsto ht i
  rw [e]
  exact ty

namespace Checked

variable {M} (H : M.Checked)
include H

/-- Removing the bottom bound on an interval ending at a negative-degree optimizer c
(so a top bound is guaranteed). We truncate at the bottom with a positive-degree
optimizer a, so we have both slope bounds on [a,c]. The strict optimizer at t
for [a,c] dominates that for [⊥,c] by monotonicity, so if k is below the latter,
then k ⊔ a is below the former. Apply the hypothesis to k ⊔ a, then take a ↓ ⊥. -/
lemma bound_of_top {σ} {h c k : L} {s t : ℝ}
    (hc : (M.deg false).OptOn h s c)
    (hk : k ≤ (M.deg σ).strictOn c t) :
    t * len k ≤ (M.deg σ).d k := by
  have ta := (M.closed true).tendsto_weakOn_atTop c
  have tk := (tendsto_const_nhds (x := k)).sup_nhds ta
  rw [sup_bot_eq] at tk
  rw [← sub_zero (len k), ← len_bot (L := L),
    ← sub_zero ((M.deg σ).d k), ← (M.deg σ).d_bot]
  refine le_of_tendsto_of_tendsto ((tk.len.sub ta.len).const_mul t)
    ((((M.continuous_d σ).tendsto _).comp tk).sub (((M.continuous_d σ).tendsto _).comp ta)) ?_
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-s)] with r hr hs
  have hb := M.bounded_of_opt hc ((M.closed true).opt_weakOn c r) hr hs
  have hy := (M.closed σ).opt_strictBetween (M.reg _ _) hb.le t
  have hle := (M.closed σ).strictBetween_mono (M.reg _ _) bot_le (M.reg _ _) hb.le bot_le le_rfl t
  exact H hb σ hy le_sup_right (sup_le (hk.trans hle) hy.lo)

/-- Removing the top bound by exhaustion from below, using upward continuity. -/
lemma bound_strict {σ} {h k : L} {t : ℝ}
    (hk : k ≤ (M.deg σ).strictOn h t) :
    t * len k ≤ (M.deg σ).d k := by
  let C s := (M.deg false).weakOn h (-s)
  have mc : Monotone C :=
    fun _ _ hh => (M.closed false).antitone_weakOn h (neg_le_neg hh)
  have tc : Tendsto C atTop (𝓝 h) :=
    ((M.closed false).tendsto_weakOn_atBot (M.reg false h)).comp tendsto_neg_atTop_atBot
  have tk := (tendsto_const_nhds (x := k)).inf_nhds (M.tendsto_strictOn σ mc tc t)
  rw [inf_eq_left.mpr hk] at tk
  exact le_of_tendsto_of_tendsto' (tk.len.const_mul t)
    (((M.continuous_d σ).tendsto _).comp tk)
    fun s => H.bound_of_top ((M.closed false).opt_weakOn h (-s)) inf_le_right

lemma bound {σ} {h k : L} {t : ℝ}
    (hk : k ≤ (M.deg σ).weakOn h t) :
    t * len k ≤ (M.deg σ).d k := by
  have ht : Tendsto id (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (ht.mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact H.bound_strict (hk.trans ((M.closed σ).weakOn_le_strictOn h hr))

/-! ## Disjointness -/

lemma inf_of_lt (h : L) {s t : ℝ} (hst : -t < s) :
    (M.deg true).weakOn h t ⊓ (M.deg false).weakOn h s = ⊥ := by
  let k := (M.deg true).weakOn h t ⊓ (M.deg false).weakOn h s
  have hl := H.bound (show k ≤ (M.deg true).weakOn h t from inf_le_left)
  have hr := H.bound (show k ≤ (M.deg false).weakOn h s from inf_le_right)
  rw [d_true] at hl
  rw [d_false] at hr
  suffices len k ≤ 0 by exact len_eq_zero.mp (this.antisymm (len_nonneg _))
  cash only [hl, hr, hst]

lemma inf_eq_bot (h : L) (t : ℝ) :
    (M.deg true).weakOn h t ⊓ (M.deg false).strictOn h (-t) = ⊥ := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.inf_nhds ((M.closed false).tendsto_weakOn_right h (-t)))
    tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using H.inf_of_lt h hs

lemma len_add (h : L) (t : ℝ) :
    len ((M.deg true).weakOn h t) + len ((M.deg false).strictOn h (-t)) =
      len ((M.deg true).weakOn h t ⊔ (M.deg false).strictOn h (-t)) := by
  rw [← len_val, H.inf_eq_bot, len_bot, zero_add]

/-! ## Complementarity -/

omit H in
private lemma fence {f : ℝ → ℝ} (hc : Continuous f)
    (ht : Tendsto f atTop (𝓝 0)) (hb : Tendsto f atBot (𝓝 0))
    (g : ℝ → ℝ) (hd : ∀ x, HasDerivWithinAt f (g x) (Ioi x) x)
    (h : ∀ x, g x ≤ 0) (x : ℝ) : g x = 0 := by
  have ha : Antitone f :=
    fun a b hab => image_le_of_deriv_right_le_deriv_boundary hc.continuousOn
      (fun x _ => hasDerivWithinAt_Ioi_iff_Ici.mp (hd x)) (B := fun _ => f a)
      le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const ..)
      (fun x _ => h x) (right_mem_Icc.mpr hab)
  have eq : f = fun _ => 0 :=
    funext fun y => (ha.ge_of_tendsto hb y).antisymm (ha.le_of_tendsto ht y)
  rw [eq] at hd
  exact (uniqueDiffWithinAt_Ioi x).eq_deriv _ (hd x) (hasDerivWithinAt_const ..)

omit H in
private lemma deriv (M : MassTest L) (h : L) (x : ℝ) :
    HasDerivWithinAt (fun t => (M.deg true).callOn h (-t) - (M.deg false).putOn h t)
      (len ((M.deg true).weakOn h (-x)) + len ((M.deg false).strictOn h x) - len h) (Ioi x) x := by
  have id' : HasDerivWithinAt (fun t => t) (1:ℝ) (Ioi x) x := hasDerivWithinAt_id ..
  have hc := ((M.closed true).hasDerivWithinAt_callOn_left h (-x)).comp x
    (h := fun t => -t) id'.neg (fun y ht => neg_lt_neg (show x < y from ht))
  have hp := ((((M.closed false).hasDerivWithinAt_callOn_right h x).sub_const ((M.deg false).d h)).add
    (id'.mul_const (len h)))
  simp only [Degree.putOn_eq]
  convert! hc.sub hp using 1
  cash only

/-- Rank equality from the rank inequality.

Subtract the minus-degree put from the (reflected) plus-degree call.
By disjointness the sum of threshold lengths is at most the total,
so the right derivative of this function is nonpositive. But both
limits at infinity vanish (at +∞ use put-call parity). Hence this
derivative is zero, giving equality of lengths. -/
lemma len_add_eq (h : L) (t : ℝ) :
    len ((M.deg true).weakOn h t) + len ((M.deg false).strictOn h (-t)) = len h := by
  obtain ⟨x, rfl⟩ : ∃ x, -x = t := ⟨-t, neg_neg _⟩
  rw [neg_neg, ← sub_eq_zero]
  refine fence ?_ ?_ ?_ _ (deriv M h) ?_ x
  · exact (((M.deg true).continuous_callOn h).comp continuous_neg).sub
      ((M.deg false).continuous_putOn h)
  · have e t : (M.deg true).callOn h (-t) - (M.deg false).putOn h t =
        (M.deg true).putOn h (-t) - (M.deg false).callOn h t := by
      rw [Degree.putOn_eq, Degree.putOn_eq, d_true, d_false]
      cash only
    rw [funext e, ← sub_self (0:ℝ)]
    exact (((M.closed true).tendsto_putOn (M.reg _ _)).comp tendsto_neg_atTop_atBot).sub
      ((M.closed false).tendsto_callOn h)
  · rw [← sub_self (0:ℝ)]
    exact (((M.closed true).tendsto_callOn h).comp tendsto_neg_atBot_atTop).sub
      ((M.closed false).tendsto_putOn (M.reg _ _))
  · intro y
    have e := H.len_add h (-y)
    rw [neg_neg] at e
    rw [e]
    exact sub_nonpos.mpr (len_mono (sup_le ((M.closed true).opt_weakOn ..).hi
      ((M.closed false).opt_strictOn ..).hi))

lemma sup_eq (h : L) (t : ℝ) :
    (M.deg true).weakOn h t ⊔ (M.deg false).strictOn h (-t) = h :=
  eq_of_len_eq
    (sup_le ((M.closed true).opt_weakOn ..).hi ((M.closed false).opt_strictOn ..).hi)
    ((H.len_add h t).symm.trans (H.len_add_eq h t))

/-! ## Central cells -/

/-- The binary splitting: greatest maximizer and least minimizer. -/
def threshold (H : M.Checked) (t : ℝ) : Cell L where
  yes := (M.deg true).weak t
  no := (M.deg false).strict (-t)
  inf_eq_bot := H.inf_eq_bot ⊤ t
  sup_eq_top := H.sup_eq ⊤ t

lemma preserves (t : ℝ) (h : L) : (H.threshold t).Preserves h := by
  rw [← H.sup_eq h t]
  exact Cell.preserves_sup ((M.closed true).weakOn_le_weak h t)
    ((M.closed false).strictOn_le_strict h (-t))

lemma inf_yes (h : L) (t : ℝ) :
    h ⊓ (H.threshold t).yes = (M.deg true).weakOn h t := by
  conv => lhs; rw [← H.sup_eq h t]
  exact Cell.sup_inf_yes ((M.closed true).weakOn_le_weak h t)
    ((M.closed false).strictOn_le_strict h (-t))

lemma anti : Antitone H.threshold :=
  fun _ _ h => ⟨(M.closed true).antitone_weak h,
    (M.closed false).antitone_strict (neg_le_neg h)⟩

lemma left (t : ℝ) : Tendsto H.threshold (𝓝[<] t) (𝓝 (H.threshold t)) :=
  Cell.tendsto_iff.mpr ⟨(M.closed true).tendsto_weak_left t,
    ((M.closed false).tendsto_strict_right (-t)).comp tendsto_neg_nhdsLT⟩

lemma top : Tendsto H.threshold atTop (𝓝 ⊥) :=
  Cell.tendsto_iff.mpr ⟨(M.closed true).tendsto_weak_atTop,
    (M.closed false).tendsto_strict_atBot.comp tendsto_neg_atTop_atBot⟩

lemma bot : Tendsto H.threshold atBot (𝓝 ⊤) :=
  Cell.tendsto_iff.mpr ⟨(M.closed true).tendsto_weak_atBot,
    (M.closed false).tendsto_strict_atTop.comp tendsto_neg_atBot_atTop⟩

end Checked

end MassTest

end OAI.NumberTheory.BSD.C11
