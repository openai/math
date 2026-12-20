module

public import OAI.NumberTheory.BSD.Prob.Degree.Call
import Mathlib.Topology.Order.AtTopBotIxx
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Analysis.SpecificLimits.Basic

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR Set Filter Topology

variable {L : Type*} [RankLat L]
  {D : Degree L} {a b x y : L} {s t r : ℝ}

/-- Approximate optimizer; last number is tolerated error. -/
structure NearBetween (D : Degree L) (a b : L) (s : ℝ) (x : L) (r : ℝ) : Prop where
  reg : D.reg x
  lo : a ≤ x
  hi : x ≤ b
  loss_le : D.lossBetween a b s x ≤ r

lemma NearBetween.mono (hx : D.NearBetween a b s x r) (h : r ≤ t) :
    D.NearBetween a b s x t :=
  ⟨hx.reg, hx.lo, hx.hi, hx.loss_le.trans h⟩

lemma OptBetween.near (hx : D.OptBetween a b s x) :
    D.NearBetween a b s x 0 :=
  ⟨hx.reg, hx.lo, hx.hi, hx.loss_eq_zero.le⟩

lemma NearBetween.opt (hx : D.NearBetween a b s x 0) :
    D.OptBetween a b s x :=
  OptBetween.of_loss_le hx.reg hx.lo hx.hi hx.loss_le

lemma exists_lossBetween_lt (D : Degree L) (ha : D.reg a) (hab : a ≤ b)
    (s : ℝ) (hr : 0 < r) :
    ∃ x, D.reg x ∧ a ≤ x ∧ x ≤ b ∧ D.lossBetween a b s x < r := by
  by_contra! hh
  have h : D.callBetween a b s ≤ D.callBetween a b s - r := by
    refine D.callBetween_le ha hab fun x hx hxa hxb => ?_
    cash only [hh x hx hxa hxb] unfold [lossBetween]
  cash only [hr, h]

lemma exists_nearBetween (D : Degree L) (ha : D.reg a) (hab : a ≤ b)
    (s : ℝ) (hr : 0 < r) :
    ∃ x, D.NearBetween a b s x r := by
  obtain ⟨x,hx,hxa,hxb,h⟩ := D.exists_lossBetween_lt ha hab s hr
  exact ⟨x,hx,hxa,hxb,h.le⟩

lemma NearBetween.sup (hx : D.NearBetween a b s x r) (hy : D.NearBetween a b s y t) :
    D.NearBetween a b s (x ⊔ y) (r + t) := by
  refine ⟨D.reg_sup hx.reg hy.reg, hx.lo.trans le_sup_left, sup_le hx.hi hy.hi, ?_⟩
  cash only [hx.loss_le, hy.loss_le, D.lossBetween_uncross hx.reg hy.reg a b a b s s,
    D.lossBetween_nonneg (D.reg_inf hx.reg hy.reg) (le_inf hx.lo hy.lo) (inf_le_left.trans hx.hi) s]

lemma NearBetween.inf (hx : D.NearBetween a b s x r) (hy : D.NearBetween a b s y t) :
    D.NearBetween a b s (x ⊓ y) (r + t) := by
  refine ⟨D.reg_inf hx.reg hy.reg, le_inf hx.lo hy.lo, inf_le_left.trans hx.hi, ?_⟩
  cash only [hx.loss_le, hy.loss_le, D.lossBetween_uncross hx.reg hy.reg a b a b s s,
    D.lossBetween_nonneg (D.reg_sup hx.reg hy.reg) (hx.lo.trans le_sup_left) (sup_le hx.hi hy.hi) s]

namespace Closed
variable (h : D.Closed)
include h

lemma limit_nearBetween (ha : D.reg a) (hab : a ≤ b)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {X : ι → L} {S R : ι → ℝ}
    (hS : Tendsto S l (𝓝 s)) (hX : Tendsto X l (𝓝 x)) (hR : Tendsto R l (𝓝 r))
    (hm : ∀ᶠ i in l, D.NearBetween a b (S i) (X i) (R i)) :
    D.NearBetween a b s x r := by
  have hh : D.reg x ∧ D.callBetween a b s - r + s * (len x - len a) + D.d a ≤ D.d x := by
    have hc : Tendsto (fun i => D.callBetween a b (S i)) l _ :=
      ((D.continuous_callBetween ha hab).tendsto s).comp hS
    refine h.limit hX (((hc.sub hR).add (hS.mul (hX.len.sub_const _))).add_const _) ?_
    filter_upwards [hm] with i hi
    exact ⟨hi.reg, by cash only [hi.loss_le] unfold [lossBetween]⟩
  refine ⟨hh.1, ge_of_tendsto hX (hm.mono fun _ hi => hi.lo),
    le_of_tendsto hX (hm.mono fun _ hi => hi.hi), ?_⟩
  cash only [hh.2] unfold [lossBetween]

lemma limit_optBetween (ha : D.reg a) (hab : a ≤ b)
    {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → L} {S : ι → ℝ}
    (hS : Tendsto S l (𝓝 s)) (hX : Tendsto X l (𝓝 x))
    (hm : ∀ᶠ i in l, D.OptBetween a b (S i) (X i)) :
    D.OptBetween a b s x :=
  (h.limit_nearBetween ha hab hS hX tendsto_const_nhds (hm.mono fun _ hi => hi.near)).opt

theorem exists_optBetween (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    ∃ x, D.OptBetween a b s x := by
  choose x hx using fun n : ℕ =>
    D.exists_nearBetween ha hab s (show 0 < (1/2 : ℝ)^(n+1) from by positivity)
  -- Running join of k+1 terms starting at n.
  let z : ℕ → ℕ → L := Nat.rec x fun _ u n => x n ⊔ u (n+1)
  have hz k n : D.NearBetween a b s (z k n) ((1/2)^n) := by
    induction k generalizing n with
    | zero =>
      refine (hx n).mono ?_
      rw [pow_succ]
      cash only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]
    | succ k ih =>
      refine ((hx n).sup (ih (n+1))).mono ?_
      rw [pow_succ]
      cash only
  have mono n : Monotone (fun k => z k n) := by
    refine monotone_nat_of_le_succ fun k => ?_
    induction k generalizing n with
    | zero => exact le_sup_left
    | succ k ih => exact sup_le_sup le_rfl (ih (n+1))
  -- Tail joins.
  let y n := ⨆ k, z k n
  have anti : Antitone y :=
    antitone_nat_of_succ_le fun n => iSup_le fun k => le_iSup_of_le (k+1) le_sup_right
  have hy n : D.NearBetween a b s (y n) ((1/2)^n) :=
    h.limit_nearBetween ha hab tendsto_const_nhds (tendsto_atTop_iSup (mono n))
      tendsto_const_nhds (.of_forall fun k => hz k n)
  exact ⟨_, (h.limit_nearBetween ha hab tendsto_const_nhds (tendsto_atTop_iInf anti)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (.of_forall hy)).opt⟩

lemma exists_optOn (b : L) (s : ℝ) : ∃ x, D.OptOn b s x :=
  h.exists_optBetween D.reg_bot bot_le s

lemma exists_opt (s : ℝ) : ∃ x, D.Opt s x :=
  h.exists_optOn _ s

end Closed

/-! ## Optimizer flags -/

lemma antitone_of_optBetween {X : ℝ → L} (hX : ∀ s, D.OptBetween a b s (X s)) : Antitone X :=
  antitone_iff_forall_lt.mpr fun _ _ ht => (hX _).le (hX _) ht

lemma tendsto_nhdsLT_iInf {X : ℝ → L} (hX : Antitone X) (s : ℝ) :
    Tendsto X (𝓝[<] s) (𝓝 (⨅ t < s, X t)) := by
  rw [← tendsto_comp_coe_Iio_atTop]
  have h := tendsto_atTop_iInf (f := fun t : Iio s => X t) (fun _ _ ht => hX ht)
  rwa [iInf_subtype] at h

lemma tendsto_nhdsGT_iSup {X : ℝ → L} (hX : Antitone X) (s : ℝ) :
    Tendsto X (𝓝[>] s) (𝓝 (⨆ t > s, X t)) := by
  rw [← tendsto_comp_coe_Ioi_atBot]
  have h := tendsto_atBot_iSup (f := fun t : Ioi s => X t) (fun _ _ ht => hX ht)
  rwa [iSup_subtype] at h

namespace Closed
variable (h : D.Closed)
include h

section Between
variable (ha : D.reg a) (hab : a ≤ b) {X : ℝ → L} (hX : ∀ s, D.OptBetween a b s (X s))
include ha hab

section
include hX

lemma opt_iInf (s : ℝ) : D.OptBetween a b s (⨅ t < s, X t) :=
  h.limit_optBetween ha hab (tendsto_id.mono_left nhdsWithin_le_nhds)
    (tendsto_nhdsLT_iInf (antitone_of_optBetween hX) s) (.of_forall hX)

lemma opt_iSup (s : ℝ) : D.OptBetween a b s (⨆ t > s, X t) :=
  h.limit_optBetween ha hab (tendsto_id.mono_left nhdsWithin_le_nhds)
    (tendsto_nhdsGT_iSup (antitone_of_optBetween hX) s) (.of_forall hX)

lemma weakBetween_eq_iInf (s : ℝ) : D.weakBetween a b s = ⨅ t < s, X t :=
  le_antisymm (sSup_le fun _ hx => le_iInf₂ fun _ ht => OptBetween.le hx (hX _) ht)
    (h.opt_iInf ha hab hX s).le_weakBetween

lemma strictBetween_eq_iSup (s : ℝ) : D.strictBetween a b s = ⨆ t > s, X t :=
  le_antisymm (h.opt_iSup ha hab hX s).strictBetween_le
    (le_sInf fun _ hx => iSup₂_le fun _ ht => (hX _).le hx ht)

lemma tendsto_optBetween_left (s : ℝ) : Tendsto X (𝓝[<] s) (𝓝 (D.weakBetween a b s)) := by
  rw [h.weakBetween_eq_iInf ha hab hX]
  exact tendsto_nhdsLT_iInf (antitone_of_optBetween hX) s

lemma tendsto_optBetween_right (s : ℝ) : Tendsto X (𝓝[>] s) (𝓝 (D.strictBetween a b s)) := by
  rw [h.strictBetween_eq_iSup ha hab hX]
  exact tendsto_nhdsGT_iSup (antitone_of_optBetween hX) s

end

theorem opt_weakBetween (s : ℝ) : D.OptBetween a b s (D.weakBetween a b s) := by
  choose Y hY using h.exists_optBetween ha hab
  rw [h.weakBetween_eq_iInf ha hab hY s]
  exact h.opt_iInf ha hab hY s

theorem opt_strictBetween (s : ℝ) : D.OptBetween a b s (D.strictBetween a b s) := by
  choose Y hY using h.exists_optBetween ha hab
  rw [h.strictBetween_eq_iSup ha hab hY s]
  exact h.opt_iSup ha hab hY s

lemma strictBetween_le_weakBetween (s : ℝ) : D.strictBetween a b s ≤ D.weakBetween a b s :=
  (h.opt_strictBetween ha hab s).le_weakBetween

lemma weakBetween_le_strictBetween (hst : t < s) : D.weakBetween a b s ≤ D.strictBetween a b t :=
  (h.opt_weakBetween ha hab s).le (h.opt_strictBetween ha hab t) hst

end Between

lemma opt_weakOn (b : L) (s : ℝ) : D.OptOn b s (D.weakOn b s) :=
  h.opt_weakBetween D.reg_bot bot_le s

lemma opt_strictOn (b : L) (s : ℝ) : D.OptOn b s (D.strictOn b s) :=
  h.opt_strictBetween D.reg_bot bot_le s

lemma strictOn_le_weakOn (b : L) (s : ℝ) : D.strictOn b s ≤ D.weakOn b s :=
  h.strictBetween_le_weakBetween D.reg_bot bot_le s

lemma weakOn_le_strictOn (b : L) (hst : t < s) : D.weakOn b s ≤ D.strictOn b t :=
  h.weakBetween_le_strictBetween D.reg_bot bot_le hst

lemma opt_weak (s : ℝ) : D.Opt s (D.weak s) :=
  h.opt_weakBetween D.reg_bot bot_le s

lemma opt_strict (s : ℝ) : D.Opt s (D.strict s) :=
  h.opt_strictBetween D.reg_bot bot_le s

lemma strict_le_weak (s : ℝ) : D.strict s ≤ D.weak s :=
  h.strictBetween_le_weakBetween D.reg_bot bot_le s

lemma weak_le_strict (hst : t < s) : D.weak s ≤ D.strict t :=
  h.weakBetween_le_strictBetween D.reg_bot bot_le hst

lemma antitone_weakBetween (ha : D.reg a) (hab : a ≤ b) :
    Antitone (D.weakBetween a b) :=
  antitone_of_optBetween (h.opt_weakBetween ha hab)

lemma tendsto_weakBetween_left (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    Tendsto (D.weakBetween a b) (𝓝[<] s) (𝓝 (D.weakBetween a b s)) :=
  h.tendsto_optBetween_left ha hab (h.opt_weakBetween ha hab) s

lemma tendsto_weakBetween_right (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    Tendsto (D.weakBetween a b) (𝓝[>] s) (𝓝 (D.strictBetween a b s)) :=
  h.tendsto_optBetween_right ha hab (h.opt_weakBetween ha hab) s

lemma antitone_strictBetween (ha : D.reg a) (hab : a ≤ b) :
    Antitone (D.strictBetween a b) :=
  antitone_of_optBetween (h.opt_strictBetween ha hab)

lemma tendsto_strictBetween_left (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    Tendsto (D.strictBetween a b) (𝓝[<] s) (𝓝 (D.weakBetween a b s)) :=
  h.tendsto_optBetween_left ha hab (h.opt_strictBetween ha hab) s

lemma tendsto_strictBetween_right (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    Tendsto (D.strictBetween a b) (𝓝[>] s) (𝓝 (D.strictBetween a b s)) :=
  h.tendsto_optBetween_right ha hab (h.opt_strictBetween ha hab) s

lemma antitone_weakOn (b : L) :
    Antitone (D.weakOn b) :=
  antitone_of_optBetween (h.opt_weakBetween D.reg_bot bot_le)

lemma tendsto_weakOn_left (b : L) (s : ℝ) :
    Tendsto (D.weakOn b) (𝓝[<] s) (𝓝 (D.weakOn b s)) :=
  h.tendsto_optBetween_left D.reg_bot bot_le (h.opt_weakBetween D.reg_bot bot_le) s

lemma tendsto_weakOn_right (b : L) (s : ℝ) :
    Tendsto (D.weakOn b) (𝓝[>] s) (𝓝 (D.strictOn b s)) :=
  h.tendsto_optBetween_right D.reg_bot bot_le (h.opt_weakBetween D.reg_bot bot_le) s

lemma antitone_strictOn (b : L) :
    Antitone (D.strictOn b) :=
  antitone_of_optBetween (h.opt_strictBetween D.reg_bot bot_le)

lemma tendsto_strictOn_left (b : L) (s : ℝ) :
    Tendsto (D.strictOn b) (𝓝[<] s) (𝓝 (D.weakOn b s)) :=
  h.tendsto_optBetween_left D.reg_bot bot_le (h.opt_strictBetween D.reg_bot bot_le) s

lemma tendsto_strictOn_right (b : L) (s : ℝ) :
    Tendsto (D.strictOn b) (𝓝[>] s) (𝓝 (D.strictOn b s)) :=
  h.tendsto_optBetween_right D.reg_bot bot_le (h.opt_strictBetween D.reg_bot bot_le) s

lemma antitone_weak :
    Antitone (D.weak) :=
  antitone_of_optBetween (h.opt_weakBetween D.reg_bot bot_le)

lemma tendsto_weak_left (s : ℝ) :
    Tendsto (D.weak) (𝓝[<] s) (𝓝 (D.weak s)) :=
  h.tendsto_optBetween_left D.reg_bot bot_le (h.opt_weakBetween D.reg_bot bot_le) s

lemma tendsto_weak_right (s : ℝ) :
    Tendsto (D.weak) (𝓝[>] s) (𝓝 (D.strict s)) :=
  h.tendsto_optBetween_right D.reg_bot bot_le (h.opt_weakBetween D.reg_bot bot_le) s

lemma antitone_strict :
    Antitone (D.strict) :=
  antitone_of_optBetween (h.opt_strictBetween D.reg_bot bot_le)

lemma tendsto_strict_left (s : ℝ) :
    Tendsto (D.strict) (𝓝[<] s) (𝓝 (D.weak s)) :=
  h.tendsto_optBetween_left D.reg_bot bot_le (h.opt_strictBetween D.reg_bot bot_le) s

lemma tendsto_strict_right (s : ℝ) :
    Tendsto (D.strict) (𝓝[>] s) (𝓝 (D.strict s)) :=
  h.tendsto_optBetween_right D.reg_bot bot_le (h.opt_strictBetween D.reg_bot bot_le) s

/-! ## Change of interval -/

variable {a' b' : L}

lemma weakBetween_mono (ha : D.reg a) (hab : a ≤ b) (ha' : D.reg a') (hab' : a' ≤ b')
    (h₁ : a ≤ a') (h₂ : b ≤ b') (s : ℝ) :
    D.weakBetween a b s ≤ D.weakBetween a' b' s :=
  le_sup_left.trans
    ((h.opt_weakBetween ha hab s).uncross (h.opt_weakBetween ha' hab' s) h₁ h₂).2.le_weakBetween

lemma strictBetween_mono (ha : D.reg a) (hab : a ≤ b) (ha' : D.reg a') (hab' : a' ≤ b')
    (h₁ : a ≤ a') (h₂ : b ≤ b') (s : ℝ) :
    D.strictBetween a b s ≤ D.strictBetween a' b' s :=
  ((h.opt_strictBetween ha hab s).uncross (h.opt_strictBetween ha' hab' s)
    h₁ h₂).1.strictBetween_le.trans inf_le_right

lemma weakOn_mono (hbb : b ≤ b') (s : ℝ) :
    D.weakOn b s ≤ D.weakOn b' s :=
  h.weakBetween_mono D.reg_bot bot_le D.reg_bot bot_le le_rfl hbb s

lemma weakOn_le_weak (b : L) (s : ℝ) : D.weakOn b s ≤ D.weak s :=
  h.weakOn_mono le_top s

lemma weak_le_weakBetween (ha : D.reg a) (s : ℝ) : D.weak s ≤ D.weakBetween a ⊤ s :=
  h.weakBetween_mono D.reg_bot bot_le ha le_top bot_le le_rfl s

lemma strictOn_mono (hbb : b ≤ b') (s : ℝ) :
    D.strictOn b s ≤ D.strictOn b' s :=
  h.strictBetween_mono D.reg_bot bot_le D.reg_bot bot_le le_rfl hbb s

lemma strictOn_le_strict (b : L) (s : ℝ) : D.strictOn b s ≤ D.strict s :=
  h.strictOn_mono le_top s

lemma strict_le_strictBetween (ha : D.reg a) (s : ℝ) : D.strict s ≤ D.strictBetween a ⊤ s :=
  h.strictBetween_mono D.reg_bot bot_le ha le_top bot_le le_rfl s

lemma weakBetween_restrict (ha : D.reg a) (ha' : D.reg a') (haa : a ≤ a') (hbb : b' ≤ b)
    (lo : a' ≤ D.weakBetween a b s) (hi : D.weakBetween a b s ≤ b') :
    D.weakBetween a' b' s = D.weakBetween a b s := by
  have hx := h.opt_weakBetween ha (haa.trans (lo.trans (hi.trans hbb))) s
  have hy := h.opt_weakBetween ha' (lo.trans hi) s
  exact le_antisymm (hx.trans hy haa lo hi hbb).le_weakBetween
    (hx.restrict haa lo hi hbb).le_weakBetween

lemma strictBetween_restrict (ha : D.reg a) (ha' : D.reg a') (haa : a ≤ a') (hbb : b' ≤ b)
    (lo : a' ≤ D.strictBetween a b s) (hi : D.strictBetween a b s ≤ b') :
    D.strictBetween a' b' s = D.strictBetween a b s := by
  have hx := h.opt_strictBetween ha (haa.trans (lo.trans (hi.trans hbb))) s
  have hy := h.opt_strictBetween ha' (lo.trans hi) s
  exact le_antisymm (hx.restrict haa lo hi hbb).strictBetween_le
    (hx.trans hy haa lo hi hbb).strictBetween_le

end Closed

/-! ## Exact splitting -/

variable {c : L}

/-- Split a global optimizer when the call bound is exact (at just one strike). -/
lemma OptBetween.split (hx : D.OptBetween a b s x) (hc : D.reg c) (hac : a ≤ c) (hcb : c ≤ b)
    (he : D.callBetween a b s = D.callBetween a c s + D.callBetween c b s) :
    D.OptBetween a c s (x ⊓ c) ∧ D.OptBetween c b s (x ⊔ c) ∧
      D.d x + D.d c = D.d (x ⊓ c) + D.d (x ⊔ c) := by
  have hi := D.reg_inf hx.reg hc
  have hu := D.reg_sup hx.reg hc
  have lo := le_inf hx.lo hac
  have up := sup_le hx.hi hcb
  have ei := D.le_callBetween hi lo inf_le_right s
  have eu := D.le_callBetween hu le_sup_right up s
  refine ⟨of_ge hi lo inf_le_right ?_, of_ge hu le_sup_right up ?_, ?_⟩ <;>
    cash only [hx.eqBetween, D.supermod hx.reg hc, len_val x c, ei, eu, he]

namespace Closed
variable (h : D.Closed)
include h

section Split
variable (ha : D.reg a) (hc : D.reg c) (hac : a ≤ c) (hcb : c ≤ b)
  (he : ∀ t, D.callBetween a b t = D.callBetween a c t + D.callBetween c b t)
include ha hc hac hcb he

lemma weakBetween_inf (s : ℝ) :
    D.weakBetween a b s ⊓ c = D.weakBetween a c s := by
  have hab := hac.trans hcb
  exact le_antisymm
    ((h.opt_weakBetween ha hab s).split hc hac hcb (he s)).1.le_weakBetween
    (le_inf (h.weakBetween_mono ha hac ha hab le_rfl hcb s) (h.opt_weakBetween ha hac s).hi)

lemma strictBetween_sup (s : ℝ) :
    D.strictBetween a b s ⊔ c = D.strictBetween c b s := by
  have hab := hac.trans hcb
  exact le_antisymm
    (sup_le (h.strictBetween_mono ha hab hc hcb hac le_rfl s) (h.opt_strictBetween hc hcb s).lo)
    ((h.opt_strictBetween ha hab s).split hc hac hcb (he s)).2.1.strictBetween_le

lemma strictBetween_inf (s : ℝ) :
    D.strictBetween a b s ⊓ c = D.strictBetween a c s :=
  tendsto_nhds_unique_of_eventuallyEq
    ((h.tendsto_weakBetween_right ha (hac.trans hcb) s).inf_nhds tendsto_const_nhds)
    (h.tendsto_weakBetween_right ha hac s)
    (.of_forall (h.weakBetween_inf ha hc hac hcb he))

lemma weakBetween_sup (s : ℝ) :
    D.weakBetween a b s ⊔ c = D.weakBetween c b s :=
  tendsto_nhds_unique_of_eventuallyEq
    ((h.tendsto_strictBetween_left ha (hac.trans hcb) s).sup_nhds tendsto_const_nhds)
    (h.tendsto_strictBetween_left hc hcb s)
    (.of_forall (h.strictBetween_sup ha hc hac hcb he))

end Split

lemma weakBetween_inf_opt (ha : D.reg a) (hc : D.OptBetween a b s c) (t : ℝ) :
    D.weakBetween a b t ⊓ c = D.weakBetween a c t :=
  h.weakBetween_inf ha hc.reg hc.lo hc.hi (hc.callBetween_eq_add ha) t

lemma weakBetween_sup_opt (ha : D.reg a) (hc : D.OptBetween a b s c) (t : ℝ) :
    D.weakBetween a b t ⊔ c = D.weakBetween c b t :=
  h.weakBetween_sup ha hc.reg hc.lo hc.hi (hc.callBetween_eq_add ha) t

lemma weak_inf_opt (hc : D.Opt s c) (t : ℝ) :
    D.weak t ⊓ c = D.weakOn c t :=
  h.weakBetween_inf_opt D.reg_bot hc t

lemma weak_sup_opt (hc : D.Opt s c) (t : ℝ) :
    D.weak t ⊔ c = D.weakBetween c ⊤ t :=
  h.weakBetween_sup_opt D.reg_bot hc t

lemma strictBetween_inf_opt (ha : D.reg a) (hc : D.OptBetween a b s c) (t : ℝ) :
    D.strictBetween a b t ⊓ c = D.strictBetween a c t :=
  h.strictBetween_inf ha hc.reg hc.lo hc.hi (hc.callBetween_eq_add ha) t

lemma strictBetween_sup_opt (ha : D.reg a) (hc : D.OptBetween a b s c) (t : ℝ) :
    D.strictBetween a b t ⊔ c = D.strictBetween c b t :=
  h.strictBetween_sup ha hc.reg hc.lo hc.hi (hc.callBetween_eq_add ha) t

lemma strict_inf_opt (hc : D.Opt s c) (t : ℝ) :
    D.strict t ⊓ c = D.strictOn c t :=
  h.strictBetween_inf_opt D.reg_bot hc t

lemma strict_sup_opt (hc : D.Opt s c) (t : ℝ) :
    D.strict t ⊔ c = D.strictBetween c ⊤ t :=
  h.strictBetween_sup_opt D.reg_bot hc t

lemma weakBetween_clip (hx : D.Opt s x) (hy : D.Opt t y) (hxy : x ≤ y) (r : ℝ) :
    D.weakBetween x y r = D.weak r ⊓ y ⊔ x := by
  rw [h.weak_inf_opt hy]
  exact (h.weakBetween_sup_opt D.reg_bot (hx.restrict le_rfl bot_le hxy le_top) r).symm

lemma strictBetween_clip (hx : D.Opt s x) (hy : D.Opt t y) (hxy : x ≤ y) (r : ℝ) :
    D.strictBetween x y r = D.strict r ⊓ y ⊔ x := by
  rw [h.strict_inf_opt hy]
  exact (h.strictBetween_sup_opt D.reg_bot (hx.restrict le_rfl bot_le hxy le_top) r).symm

/-! ## Passing to an interval as subtype -/

variable [Fact (a ≤ b)] (ha : D.reg a) (hb : D.reg b)
  {u v : Icc a b}

lemma weakBetween_interval (hu : D.reg u.val) (huv : u ≤ v) (s : ℝ) :
    ((D.interval ha hb).weakBetween u v s).val = D.weakBetween u.val v.val s := by
  refine le_antisymm
    ((D.optBetween_interval ha hb hu huv).mp ((h.interval ha hb).opt_weakBetween hu huv s)).le_weakBetween
    (sSup_le fun x hx => ?_)
  let w : Icc a b := ⟨x,u.2.1.trans hx.lo,hx.hi.trans v.2.2⟩
  exact ((D.optBetween_interval (w := w) ha hb hu huv).mpr hx).le_weakBetween

lemma strictBetween_interval (hu : D.reg u.val) (huv : u ≤ v) (s : ℝ) :
    ((D.interval ha hb).strictBetween u v s).val = D.strictBetween u.val v.val s := by
  refine le_antisymm (le_sInf fun x hx => ?_)
    ((D.optBetween_interval ha hb hu huv).mp
      ((h.interval ha hb).opt_strictBetween hu huv s)).strictBetween_le
  let w : Icc a b := ⟨x,u.2.1.trans hx.lo,hx.hi.trans v.2.2⟩
  exact ((D.optBetween_interval (w := w) ha hb hu huv).mpr hx).strictBetween_le

lemma weakOn_interval (v : Icc a b) (s : ℝ) :
    ((D.interval ha hb).weakOn v s).val = D.weakBetween a v.val s :=
  h.weakBetween_interval ha hb (u := ⊥) ha bot_le s

lemma weak_interval (s : ℝ) :
    ((D.interval ha hb).weak s).val = D.weakBetween a b s :=
  h.weakOn_interval ha hb ⊤ s

lemma strictOn_interval (v : Icc a b) (s : ℝ) :
    ((D.interval ha hb).strictOn v s).val = D.strictBetween a v.val s :=
  h.strictBetween_interval ha hb (u := ⊥) ha bot_le s

lemma strict_interval (s : ℝ) :
    ((D.interval ha hb).strict s).val = D.strictBetween a b s :=
  h.strictOn_interval ha hb ⊤ s

end Closed

/-! ## Direct sums -/

section

/-- Call additivity in a direct sum (with lower endpoint the intersection). -/
lemma callBetween_sup_of_disjoint (D : Degree L) (ha : D.reg a) (hb : D.reg b)
    (hd : a ⊓ b = c)
    (he : D.d a + D.d b = D.d c + D.d (a ⊔ b))
    (s : ℝ) :
    D.callBetween c (a ⊔ b) s = D.callBetween c a s + D.callBetween c b s := by
  subst c
  have hc := D.reg_inf ha hb
  apply le_antisymm
  · rw [D.callBetween_diamond_eq ha hb he, add_comm]
    exact D.callBetween_le_add hc hb inf_le_right le_sup_right s
  · simpa only [D.callBetween_self hc, zero_add] using
      D.callBetween_supermod hc inf_le_left inf_le_right s

lemma callOn_sup_of_disjoint (D : Degree L) (ha : D.reg a) (hb : D.reg b)
    (hd : Disjoint a b) (he : D.d (a ⊔ b) = D.d a + D.d b)
    (s : ℝ) :
    D.callOn (a ⊔ b) s = D.callOn a s + D.callOn b s :=
  D.callBetween_sup_of_disjoint ha hb hd.eq_bot (by rw [he, d_bot, zero_add]) s

variable (h : D.Closed)
  (hc : D.reg c) (hca : c ≤ a) (hcb : c ≤ b)
  (he : ∀ t, D.callBetween c a t + D.callBetween c b t =
    D.callBetween c (a ⊓ b) t + D.callBetween c (a ⊔ b) t)

lemma OptBetween.uncross_right (hx : D.OptBetween c a s x) (hy : D.OptBetween c b s y)
    (he : D.callBetween c a s + D.callBetween c b s =
      D.callBetween c (a ⊓ b) s + D.callBetween c (a ⊔ b) s) :
    D.OptBetween c (a ⊓ b) s (x ⊓ y) ∧ D.OptBetween c (a ⊔ b) s (x ⊔ y) ∧
      D.d x + D.d y = D.d (x ⊓ y) + D.d (x ⊔ y) := by
  have ri := D.reg_inf hx.reg hy.reg
  have rs := D.reg_sup hx.reg hy.reg
  have l := le_inf hx.lo hy.lo
  have u := inf_le_inf hx.hi hy.hi
  have l' : c ≤ x ⊔ y := hx.lo.trans le_sup_left
  have u' := sup_le_sup hx.hi hy.hi
  have h₁ := D.le_callBetween ri l u s
  have h₂ := D.le_callBetween rs l' u' s
  refine ⟨of_ge ri l u ?_, of_ge rs l' u' ?_, ?_⟩ <;>
    cash only [h₁, h₂, hx.eqBetween, hy.eqBetween, he, len_val x y, D.supermod hx.reg hy.reg]

namespace Closed

include h hc hca hcb he

lemma strictBetween_sup_right (s : ℝ) :
    D.strictBetween c (a ⊔ b) s = D.strictBetween c a s ⊔ D.strictBetween c b s :=
  le_antisymm
    ((h.opt_strictBetween hc hca s).uncross_right (h.opt_strictBetween hc hcb s)
      (he s)).2.1.strictBetween_le
    (sup_le (h.strictBetween_mono hc hca hc (hca.trans le_sup_left) le_rfl le_sup_left s)
      (h.strictBetween_mono hc hcb hc (hca.trans le_sup_left) le_rfl le_sup_right s))

lemma weakBetween_inf_right (s : ℝ) :
    D.weakBetween c (a ⊓ b) s = D.weakBetween c a s ⊓ D.weakBetween c b s :=
  le_antisymm
    (le_inf (h.weakBetween_mono hc (le_inf hca hcb) hc hca le_rfl inf_le_left s)
      (h.weakBetween_mono hc (le_inf hca hcb) hc hcb le_rfl inf_le_right s))
    ((h.opt_weakBetween hc hca s).uncross_right (h.opt_weakBetween hc hcb s)
      (he s)).1.le_weakBetween

lemma weakBetween_sup_right (s : ℝ) :
    D.weakBetween c (a ⊔ b) s = D.weakBetween c a s ⊔ D.weakBetween c b s :=
  tendsto_nhds_unique_of_eventuallyEq (h.tendsto_strictBetween_left hc (hca.trans le_sup_left) s)
    ((h.tendsto_strictBetween_left hc hca s).sup_nhds (h.tendsto_strictBetween_left hc hcb s))
    (.of_forall (h.strictBetween_sup_right hc hca hcb he))

lemma strictBetween_inf_right (s : ℝ) :
    D.strictBetween c (a ⊓ b) s = D.strictBetween c a s ⊓ D.strictBetween c b s :=
  tendsto_nhds_unique_of_eventuallyEq (h.tendsto_weakBetween_right hc (le_inf hca hcb) s)
    ((h.tendsto_weakBetween_right hc hca s).inf_nhds (h.tendsto_weakBetween_right hc hcb s))
    (.of_forall (h.weakBetween_inf_right hc hca hcb he))

end Closed
end

lemma Closed.weakBetween_sup_of_disjoint (h : D.Closed) (ha : D.reg a) (hb : D.reg b)
    (hd : a ⊓ b = c) (he : D.d a + D.d b = D.d c + D.d (a ⊔ b))
    (s : ℝ) :
    D.weakBetween c (a ⊔ b) s = D.weakBetween c a s ⊔ D.weakBetween c b s := by
  subst c
  have hc := D.reg_inf ha hb
  refine h.weakBetween_sup_right hc inf_le_left inf_le_right (fun t => ?_) s
  rw [D.callBetween_self hc, zero_add, D.callBetween_sup_of_disjoint ha hb rfl he]

lemma Closed.weakOn_sup_of_disjoint (h : D.Closed) (ha : D.reg a) (hb : D.reg b)
    (hd : Disjoint a b) (he : D.d (a ⊔ b) = D.d a + D.d b) (s : ℝ) :
    D.weakOn (a ⊔ b) s = D.weakOn a s ⊔ D.weakOn b s :=
  h.weakBetween_sup_of_disjoint ha hb hd.eq_bot (by rw [he, d_bot, zero_add]) s

lemma Closed.strictBetween_sup_of_disjoint (h : D.Closed) (ha : D.reg a) (hb : D.reg b)
    (hd : a ⊓ b = c) (he : D.d a + D.d b = D.d c + D.d (a ⊔ b))
    (s : ℝ) :
    D.strictBetween c (a ⊔ b) s = D.strictBetween c a s ⊔ D.strictBetween c b s := by
  subst c
  have hc := D.reg_inf ha hb
  refine h.strictBetween_sup_right hc inf_le_left inf_le_right (fun t => ?_) s
  rw [D.callBetween_self hc, zero_add, D.callBetween_sup_of_disjoint ha hb rfl he]

lemma Closed.strictOn_sup_of_disjoint (h : D.Closed) (ha : D.reg a) (hb : D.reg b)
    (hd : Disjoint a b) (he : D.d (a ⊔ b) = D.d a + D.d b) (s : ℝ) :
    D.strictOn (a ⊔ b) s = D.strictOn a s ⊔ D.strictOn b s :=
  h.strictBetween_sup_of_disjoint ha hb hd.eq_bot (by rw [he, d_bot, zero_add]) s

end OAI.NumberTheory.BSD.Degree
