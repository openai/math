module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Order
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DProduction

/-!
# Frequency bookkeeping for the statistical construction

Throughout the soft error estimates (V.D4–7) we'll quantify
frequency and cost by their **orders** (standard real exponents).
For example, `rate i` is the order of the frequency at dyadic index `i`.
This file sets up the arithmetic and parameters, the dyadic ranges,
and payment tests on orders.

This also contains the deterministic cleanup of the final residual.
In particular we give criteria `Safe` for a realized scene; if these hold
then, with an angular divider at hand, we can pay even for the critical
cross terms of that scene.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Render Ultra

open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
local notation "N" => Freq.N

/-! ## Parameters -/

def target (δ : ℝ) : ℝ := -1 - 1.5 * δ

def slotFee (δ α : ℝ) : ℝ := -1 - δ - (1 + sExp) * α

def slotEq (δ α : ℝ) : ℝ := -1 - δ + dExp * α

def ceiling (δ : ℝ) : ℝ := 1 + δ / 10000

def Delta (δ : ℝ) : Prop := 0 < δ ∧ δ < gap / 1000000000

def Span (α : ℝ) : Prop := 0 ≤ α ∧ α ≤ 10

def Loud (α : ℝ) : Prop := 0 < α ∧ α ≤ 10

def Cap (δ t : ℝ) : Prop := 1 ≤ t ∧ t ≤ ceiling δ

def Zone (α : ℝ) : Prop := 0.46 ≤ α ∧ α ≤ 1

/-- LP arithmetic for price calculations: `rlinear` after unfolding parameters.
Optionally include more global names to unfold. -/
scoped syntax &"fees" (" [" term,* "]")? (&" unfolding " "[" ident,* "]")? : tactic

meta section
open Lean Elab Tactic

elab_rules : tactic
| `(tactic| fees $[[$hs,*]]? $[unfolding [$ns,*]]?) => do
  let names := #[``theta, ``gap, ``sExp, ``dExp, ``GoodAg, ``GoodDelta,
    ``target, ``slotFee, ``slotEq, ``ceiling, ``Delta, ``Span, ``Loud, ``Cap, ``Zone]
  let extra ← (ns.map (·.getElems) |>.getD #[]).mapM fun id =>
    realizeGlobalConstNoOverloadWithInfo id
  closeMainGoalUsing `fees fun goal _ => do
    let hints ← (hs.map (·.getElems) |>.getD #[]).mapM fun stx => elabTerm stx none
    RealLinear.prove goal hints (names ++ extra)

end

variable {ag δ α β t : ℝ}

theorem delta (ha : GoodAg ag) (hd : GoodDelta ag δ) : Delta δ := by fees [ha, hd]

theorem Loud.span (h : Loud α) : Span α := ⟨h.1.le, h.2⟩

theorem Loud.one : Loud 1 := by fees

theorem Span.one : Span 1 := Loud.one.span

theorem Span.zero : Span 0 := by fees

theorem Span.max (h : Span α) (g : Span β) : Span (max α β) := by fees [h, g]

theorem Cap.loud (h : Cap δ t) (hd : Delta δ) : Loud t := by fees [h, hd]

theorem Zone.loud (h : Zone α) : Loud α := by fees [h]

theorem Zone.one : Zone 1 := by fees

theorem Cap.one (hd : Delta δ) : Cap δ 1 := by fees [hd]

theorem Cap.ceiling (hd : Delta δ) : Cap δ (ceiling δ) := by fees [hd]

/-! ## Order arithmetic -/

variable [Freq] {p q : Hy ℝ}

theorem Span.at (h : Span α) (hp : HasOrder p α) : Scale p := hp.scale_iff.mpr h

theorem Span.scale (h : Span α) : Scale (Npow α) := h.at (Npow.order _)

theorem span (h : Scale (Npow α)) : Span α := (Npow.order _).scale_iff.mp h

theorem Loud.at (h : Loud α) (hp : HasOrder p α) : High p := hp.high_iff.mpr h

theorem Loud.high (h : Loud α) : High (Npow α) := h.at (Npow.order _)

theorem knee_order : HasOrder (knee N) (1 - gap) := Npow.order _

theorem top_order (δ : ℝ) : HasOrder (topFreq N δ) (ceiling δ) := Npow.order _

theorem radius_order (δ : ℝ) : HasOrder (radius N δ) (-1 - δ) := Npow.order _

theorem target_order (δ : ℝ) :
    HasOrder (radius N δ * N ^ (-δ / 2)) (target δ) :=
  ((radius_order δ).mul (Npow.order (-δ / 2))).congr (by fees)

theorem slotFee_order (hp : HasOrder p α) (δ : ℝ) :
    HasOrder (radius N δ * p ^ (-1 - sExp)) (slotFee δ α) :=
  ((radius_order δ).mul (hp.rpow (-1 - sExp))).congr (by fees)

theorem slotEq_order (hp : HasOrder p α) (δ : ℝ) :
    HasOrder (radius N δ * p ^ dExp) (slotEq δ α) :=
  ((radius_order δ).mul (hp.rpow dExp)).congr (by fees)

theorem cut_order (ha : GoodAg ag) (hd : GoodDelta ag δ) (h : SlotCut δ p) :
    ∃ t, HasOrder p t ∧ Cap δ t :=
  let ⟨t, ht⟩ := (h.high ha hd).exists_order
  ⟨t, ht, Freq.order.of_le ht (h.mono And.left), ht.of_le (top_order δ) (h.mono And.right)⟩

theorem hard_mag : N ≐ₛ Npow 1 := Freq.order.mag

variable {r : Prop}

theorem widen_in (hp : HasOrder p α) (h : Scale p) : Widen r p r (Npow α) :=
  .same h (Span.scale (hp.scale_iff.mp h)) hp.mag

theorem widen_out (hp : HasOrder p α) (h : Span α) : Widen r (Npow α) r p :=
  .same h.scale (h.at hp) hp.mag.symm

theorem Span.widen (h : Span α) (le : β ≤ α) :
    Widen r (Npow β) False (Npow α) := .low h.scale (Npow.le le)

abbrev Mix (r : Prop) (α : ℝ) (s : Prop) (β : ℝ) (u : Prop) (t : ℝ) :=
  BandMix r (Npow α) s (Npow β) u (Npow t)

variable {s : Prop}

theorem Span.mix (h : Span t) (h₁ : α ≤ t) (h₂ : β ≤ t) :
    Mix r α s β False t :=
  BandMix.low h.scale (Npow.le h₁) (Npow.le h₂)

theorem mix_max (h : Span α) (g : Span β) : Mix r α s β False (max α β) :=
  (h.max g).mix (le_max_left ..) (le_max_right ..)

theorem Span.left (h : Span α) (lt : β < α) :
    Mix r α s β r α := BandMix.left h.scale (Npow.lt lt)

theorem Span.right (h : Span β) (lt : α < β) :
    Mix r α s β s β := BandMix.right h.scale (Npow.lt lt)

/-! ## Dyadic blocks -/

/-- Order of dyad. Used on `blocks`. -/
def rate (i : Hy ℕ) : ℝ :=
  Classical.epsilon (HasOrder (dyFreq i))

/-- Effective order in second-order fields. -/
def level (i : Hy ℕ) : ℝ := min (rate i) 1

def Dyad (i : Hy ℕ) := Ev (i ∈ blocks N)
def Active (i : Hy ℕ) := Ev (i ∈ active N)
def Lower (i : Hy ℕ) := Ev (i ∈ lower N)
def Upper (i : Hy ℕ) := Ev (i ∈ upper N)

variable {i : Hy ℕ}

namespace Dyad

theorem scale (h : Dyad i) : Scale (dyFreq i) := block_scale h

theorem order (h : Dyad i) : HasOrder (dyFreq i) (rate i) :=
  Classical.epsilon_spec h.scale.exists_order

theorem span (h : Dyad i) : Span (rate i) := h.order.scale_iff.mp h.scale

theorem width (h : Dyad i) : HasOrder (width N i) (level i) :=
  h.order.min Freq.order

/-- Inactive dyads: low, or well beyond the effective frequencies. -/
theorem split (h : Dyad i) : Active i ∨ rate i ≤ 0.46 ∨ 1 + gap ≤ rate i := by
  have e₁ := Npow.order 0.46
  have e₂ := Npow.order (1 + gap)
  have : Ev (i ∈ active N ∨ dyFreq i ≤ Npow 0.46 ∨ Npow (1 + gap) ≤ dyFreq i) := by
    filter_upwards [h] with _ h
    rcases le_total (dyFreq i) (Npow 0.46) with a | a
    · exact .inr (.inl a)
    rcases le_total (dyFreq i) (Npow (1 + gap)) with b | b
    · exact .inl (mem_active.mpr ⟨h, a, b⟩)
    · exact .inr (.inr b)
  rw [ev_or, ev_or] at this
  exact this.imp_right (Or.imp (h.order.of_le e₁) (e₂.of_le h.order))

end Dyad

theorem level_le_rate (i : Hy ℕ) : level i ≤ rate i := min_le_left ..

theorem level_full (h : rate i ≤ 1) : level i = rate i := min_eq_left h

namespace Active

theorem dyad (h : Active i) : Dyad i :=
  Ev.mono h fun hi => (mem_active.mp hi).1

theorem order (h : Active i) : HasOrder (width N i) (level i) := h.dyad.width

theorem bounds (h : Active i) : 0.46 ≤ rate i ∧ rate i ≤ 1 + gap :=
  ⟨(Npow.order _).of_le h.dyad.order (Ev.mono h fun hi => (mem_active.mp hi).2.1),
   h.dyad.order.of_le (Npow.order _) (Ev.mono h fun hi => (mem_active.mp hi).2.2)⟩

theorem zone (h : Active i) : Zone (level i) := by fees [h.bounds] unfolding [level]

theorem loud (h : Active i) : Loud (level i) := h.zone.loud

theorem loud_dyad (h : Active i) : Loud (rate i) := by fees [h.bounds]

end Active

theorem Lower.active (h : Lower i) : Active i :=
  Ev.mono h fun hi => lower_subset _ hi

theorem Lower.le (h : Lower i) : level i ≤ 1 - gap :=
  (level_le_rate i).trans
    (h.active.dyad.order.of_le knee_order (Ev.mono h fun hi => (mem_lower.mp hi).2))

theorem Upper.active (h : Upper i) : Active i :=
  Ev.mono h fun hi => upper_subset _ hi

theorem Upper.ge (h : Upper i) : 1 - gap ≤ level i :=
  le_min
    (knee_order.of_le h.active.dyad.order (Ev.mono h fun hi => (mem_upper.mp hi).2.le))
    (by fees)

/-! ## Input ranges -/

omit [Freq] in
theorem active_subset (N₀ : ℝ) : active N₀ ⊆ blocks N₀ :=
  fun _ hi => (mem_active.mp hi).1

def inside (N₀ p : ℝ) : Finset ℕ :=
  (blocks N₀).filter (dyFreq · ≤ p)

def between (N₀ p q : ℝ) : Finset ℕ :=
  inside N₀ q \ inside N₀ p

def Inside (q : Hy ℝ) (i : Hy ℕ) := Ev (i ∈ inside N q)
def Between (p q : Hy ℝ) (i : Hy ℕ) := Ev (i ∈ between N p q)

theorem Inside.dyad (h : Inside q i) : Dyad i :=
  Ev.mono h fun hi => (Finset.mem_filter.mp hi).1

theorem Inside.le (h : Inside q i) (hq : HasOrder q α) : rate i ≤ α :=
  h.dyad.order.of_le hq (Ev.mono h fun hi => (Finset.mem_filter.mp hi).2)

theorem Between.inside (h : Between p q i) : Inside q i :=
  Ev.mono h fun hi => (Finset.mem_sdiff.mp hi).1

theorem Between.dyad (h : Between p q i) : Dyad i :=
  h.inside.dyad

theorem Between.le (h : Between p q i) (hq : HasOrder q α) : rate i ≤ α :=
  h.inside.le hq

theorem Between.ge (h : Between p q i) (hp : HasOrder p α) : α ≤ rate i := by
  apply hp.of_le h.dyad.order
  filter_upwards [h] with _ hi
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
  exact le_of_not_gt fun hl =>
    hn (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hl.le⟩)

variable {d : Hy Core} {u : Hy Parts}

omit [Freq] in
theorem inside_sum (N₀ p : ℝ) (u : Parts) :
    (∑ i ∈ inside N₀ p, u.1 i) = Parts.through N₀ p u :=
  (Parts.through_apply ..).symm

theorem v_sum (h : Allowed d δ p u) :
    Ev ((∑ i ∈ inside N p, u.1 i) = Parts.v N u) := by
  filter_upwards [h.stop] with _ hs
  rw [Parts.v_apply]
  apply Finset.sum_subset (Finset.filter_subset ..)
  exact fun i hi hn => hs i (lt_of_not_ge fun le => hn (Finset.mem_filter.mpr ⟨hi, le⟩))

theorem between_sum (hpq : Ev (p ≤ q)) (u : Hy Parts) :
    Ev ((∑ i ∈ between N p q, u.1 i) = Parts.through N q u - Parts.through N p u) := by
  filter_upwards [hpq] with _ h
  have le : inside N p ⊆ inside N q := fun i hi =>
    let ⟨h₁, h₂⟩ := Finset.mem_filter.mp hi
    Finset.mem_filter.mpr ⟨h₁, h₂.trans h⟩
  rw [← inside_sum, ← inside_sum]
  exact Finset.sum_sdiff_eq_sub le

theorem v_sub_sum (h : Allowed d δ q u) (hpq : Ev (p ≤ q)) :
    Ev ((∑ i ∈ between N p q, u.1 i) = Parts.v N u - Parts.through N p u) := by
  filter_upwards [between_sum hpq u, v_sum h] with _ he hv
  rw [he, ← hv, inside_sum]

/-! ## Counting -/

variable {I : Hy Type}

def Few (s : Family (Finset I)) : Prop := Nat.cast s.card ≲ₛ 1

namespace Few

theorem subset {s t : Family (Finset I)} (ht : Few t) (h : Ev (s ⊆ t)) : Few s :=
  have h : Ev (0 ≤ (s.card : ℝ) ∧ (s.card : ℝ) ≤ t.card) :=
    h.mono fun he => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Finset.card_le_card he)⟩
  by unfold Few at *; fgrow [ht, h]

theorem blocks : Few (blocks N) := blocks_card

theorem active : Few (active N) := blocks.subset (.of_forall fun [_] => active_subset _)

theorem lower : Few (lower N) := active.subset (.of_forall fun [_] => lower_subset _)

theorem upper : Few (upper N) := active.subset (.of_forall fun [_] => upper_subset _)

theorem inside (q : Hy ℝ) : Few (inside N q) :=
  blocks.subset (.of_forall fun [_] => Finset.filter_subset ..)

theorem between (p q : Hy ℝ) : Few (between N p q) :=
  (inside q).subset (.of_forall fun [_] => Finset.sdiff_subset)

end Few

/-! ## Deterministic prices -/

/-- Cost at order `α`, with sup price `b` (i.e. order at most `b`). -/
def Crest (tight : Prop) (α : ℝ) (f : Hy Tensor) (b : ℝ) : Prop :=
  CStamp tight (Npow α) f (Npow b)

/-- Analog with slice price. -/
def Strip (tight : Prop) (α : ℝ) (f : Hy Tensor) (b : ℝ) : Prop :=
  CSlip tight (Npow α) f (Npow b)

/-- Passes at ceiling order `t` with price `b`. -/
def Paid (d : Hy Core) (t : ℝ) (f : Hy Tensor) (b : ℝ) : Prop :=
  ∀ π : Penalty d (Npow t), π.Cost f (Npow b)

variable {f g : Hy Tensor} {a b : ℝ}

namespace Paid

theorem zero : Paid d t 0 a := fun π => π.zero

theorem congr (h : Paid d t f a) (e : Ev (f = g)) : Paid d t g a :=
  fun π => π.congr (h π) e

theorem mono (h : Paid d t f a) (le : a ≤ b) : Paid d t f b :=
  fun π => π.trans (h π) (Npow.le le)

def restrict (π : Penalty d q) (le : p ≲ₛ q) : Penalty d p where
  Cost := π.Cost
  zero := π.zero
  congr := π.congr
  add := π.add
  trans := π.trans
  smul := π.smul
  sum := π.sum
  direct h bound := π.direct h (bound.trans le)
  gradient := π.gradient
  packet h bound := π.packet h (bound.trans le)

theorem up (h : Paid d α f a) (le : α ≤ t) : Paid d t f a :=
  fun π => h (restrict π (Npow.le le))

theorem apply (h : Paid d t f a) (π : Penalty d q) (le : Npow t ≲ₛ q) :
    π.Cost f (Npow a) :=
  h (restrict π le)

theorem finish (h : Paid d t f (target δ)) (π : Penalty d q) (hq : HasOrder q t) :
    π.Cost f (radius N δ * N ^ (-δ / 2)) :=
  π.trans (h.apply π hq.mag.2) (target_order δ).mag.2

theorem neg (h : Paid d t f a) : Paid d t (-f) a :=
  fun π => π.neg (h π)

theorem add (hf : Paid d t f a) (hg : Paid d t g a) : Paid d t (f + g) a :=
  fun π => π.add (hf π) (hg π)

theorem sub (hf : Paid d t f a) (hg : Paid d t g a) : Paid d t (f - g) a :=
  fun π => π.sub (hf π) (hg π)

theorem smul (h : Paid d t f a) (c : ℝ) : Paid d t (c • f) a :=
  fun π => π.const_smul c (h π)

theorem sum {s : Family (Finset I)} [Micro.Testable I] {f : Family (I → Tensor)}
    (hs : Few s) (h : ∀ i : Family I, Ev (i ∈ s) → Paid d t (f i) a) :
    Paid d t (∑ i ∈ s, f i) a :=
  fun π => π.sum hs (fun i hi => h i hi π)

end Paid

namespace Strip

theorem slip (h : Strip r α f a) : CSlip r (Npow α) f (Npow a) := h

theorem span (h : Strip r α f a) : Span α := Err.span h.slip.scale

theorem of_slip (h : CSlip r p f q) (hp : HasOrder p α) (hq : HasOrder q a) :
    Strip r α f a :=
  (h.freq (widen_in hp h.scale)).adjust hq.mag

theorem out (h : Strip r α f a) (hp : HasOrder p α) :
    CSlip r p f (Npow a) :=
  h.slip.freq (widen_out hp h.span)

theorem show_at (h : Strip r α f a) (hp : HasOrder p α) (hq : HasOrder q b) (hab : a ≤ b) :
    CSlip r p f q :=
  (h.out hp).trans ((Npow.order _).le hq hab) hq.tame

theorem mono (h : Strip r α f a) (le : a ≤ b) : Strip r α f b :=
  h.slip.trans (Npow.le le) (Npow.tame _)

theorem wide (h : Strip r α f a) (hβ : Span β) (le : α ≤ β) : Strip False β f a :=
  h.slip.freq (hβ.widen le)

theorem congr (h : Strip r α f a) (e : Ev (f = g)) : Strip r α g a :=
  h.slip.congr e

theorem neg (h : Strip r α f a) : Strip r α (-f) a :=
  h.slip.neg

theorem add (hf : Strip r α f a) (hg : Strip r α g a) : Strip r α (f + g) a :=
  hf.slip.add hg.slip

theorem sub (hf : Strip r α f a) (hg : Strip r α g a) : Strip r α (f - g) a :=
  hf.slip.sub hg.slip

theorem rsmul (h : Strip r α f a) {z : Hy ℝ} (hz : z ≲ₛ Npow b) :
    Strip r α (z • f) (b + a) :=
  of_slip (h.slip.rsmul hz (Npow.tame _))
    (Npow.order _) ((Npow.order _).mul (Npow.order _))

theorem smul (h : Strip r α f a) (c : ℝ) : Strip r α (c • f) a :=
  h.slip.rsmul₁ (.const c)

theorem zero (h : Span α) : Strip r α 0 a :=
  CSlip.zero h.scale (Npow.tame _)

theorem envelope (h : Strip r α f a) (hp : HasOrder p b) (le : a ≤ b) :
    CSlice subpow f p :=
  fun j L u => (h.slip.slice j L u).trans ((Npow.order _).le hp le)

theorem pay (h : Strip r α f a) (top : α ≤ t) (le : a + sExp * α ≤ b) :
    Paid d t f b :=
  fun π => π.direct h.slip.scale (Npow.le top) (Npow.tame _) h.slip.bundle.low
    (h.envelope ((Npow.order _).mul ((Npow.order _).rpow _)) (by fees [le]))

/-- Use the improved payment test for a pair: with correction `g`,
the normalized correction and improved forcing have price `b`. -/
theorem improved {c : ℝ}
    (h : Strip True α f a) (pos : 0 < α) (top : α ≤ t)
    (hg : Strip r α g (b - α)) (hd : Strip s α (f - lhs d g) b)
    (le : a - dExp * α ≤ c ∧ b + sExp * α ≤ c) : Paid d t f c := by
  intro π
  have high := Loud.high ⟨pos, h.span.2⟩
  have ord := fun x : ℝ => (Npow.order c).mul ((Npow.order α).rpow x)
  exact π.packet high (Npow.le top) (Npow.tame _) (h.slip.bundle.packet trivial high)
    (h.envelope (ord _) (by fees [le])) hg.slip.bundle.low (hg.envelope (ord _) (by fees [le]))
    hd.slip.bundle.low (hd.envelope (ord _) (by fees [le]))

end Strip

namespace Crest

theorem stamp (h : Crest r α f a) : CStamp r (Npow α) f (Npow a) := h

theorem span (h : Crest r α f a) : Span α := Err.span h.stamp.scale

theorem of_stamp (h : CStamp r p f q) (hp : HasOrder p α) (hq : HasOrder q a) :
    Crest r α f a :=
  (h.freq (widen_in hp h.scale)).adjust hq.mag

theorem out (h : Crest r α f a) (hp : HasOrder p α) :
    CStamp r p f (Npow a) :=
  h.stamp.freq (widen_out hp h.span)

theorem show_at (h : Crest r α f a) (hp : HasOrder p α) (hq : HasOrder q b) (hab : a ≤ b) :
    CStamp r p f q :=
  (h.out hp).trans ((Npow.order _).le hq hab) hq.tame

theorem mono (h : Crest r α f a) (le : a ≤ b) : Crest r α f b :=
  h.stamp.trans (Npow.le le) (Npow.tame _)

theorem wide (h : Crest r α f a) (hβ : Span β) (le : α ≤ β) : Crest False β f a :=
  h.stamp.freq (hβ.widen le)

theorem congr (h : Crest r α f a) (e : Ev (f = g)) : Crest r α g a :=
  h.stamp.congr e

theorem neg (h : Crest r α f a) : Crest r α (-f) a :=
  h.stamp.neg

theorem add (hf : Crest r α f a) (hg : Crest r α g a) : Crest r α (f + g) a :=
  hf.stamp.add hg.stamp

theorem sub (hf : Crest r α f a) (hg : Crest r α g a) : Crest r α (f - g) a :=
  hf.stamp.sub hg.stamp

theorem rsmul (h : Crest r α f a) {z : Hy ℝ} (hz : z ≲ₛ Npow b) :
    Crest r α (z • f) (b + a) :=
  of_stamp (h.stamp.rsmul hz (Npow.tame _))
    (Npow.order _) ((Npow.order _).mul (Npow.order _))

theorem smul (h : Crest r α f a) (c : ℝ) : Crest r α (c • f) a :=
  h.stamp.rsmul₁ (.const c)

theorem zero (h : Span α) : Crest r α 0 a :=
  CStamp.zero h.scale (Npow.tame _)

end Crest

/-! ## More deterministic operations -/

theorem square_order (hp : HasOrder p a) : HasOrder (p^2) (2 * a) :=
  (hp.pow 2).congr (by rw [Nat.cast_ofNat, mul_comm])

-- Internal steps: use common package hypotheses from here through cleanup.

variable [Later] [PacketAPI] [SliceFeeAPI] [BridgeAPI]
set_option linter.unusedSectionVars false

theorem Crest.nice (hf : Crest r α f a)
    (hp : HasOrder p α) (hq : HasOrder q b) (le : a ≤ b) :
    CNice subpow p q f :=
  (hf.show_at hp hq le).nice

theorem Crest.strip (hf : Crest r α f a) : Strip r α f a :=
  hf.stamp.slip

theorem Strip.crest (hf : Strip r α f a) : Crest r α f (a + 1.5 * α) :=
  Crest.of_stamp hf.slip.stamp (Npow.order _)
    ((((Npow.order _).rpow _).mul (Npow.order _)).congr (by fees))

theorem Crest.sum {S : Family (Finset I)} [Micro.Testable I] {F : Family (I → Tensor)}
    (hs : Few S) (ha : Span α)
    (h : ∀ i : Family I, Ev (i ∈ S) → Crest r α (F i) a) :
    Crest r α (∑ i ∈ S, F i) a :=
  CStamp.hsum ha.scale (Npow.tame _) hs h

theorem Strip.sum {S : Family (Finset I)} [Micro.Testable I] {F : Family (I → Tensor)}
    (hs : Few S) (ha : Span α)
    (h : ∀ i : Family I, Ev (i ∈ S) → Strip r α (F i) a) :
    Strip r α (∑ i ∈ S, F i) a :=
  CSlip.hsum ha.scale (Npow.tame _) hs h

theorem Strip.quad (hf : Strip r α f a) (hg : Crest s β g b) (hd : Background d) :
    Strip False (max α β) (Q d f g) (a + b + 2 * max α β) :=
  of_slip (hf.slip.quadOp hg.stamp hd (mix_max hf.span hg.span)) (Npow.order _)
    (((Npow.order _).mul (Npow.order _)).mul (square_order ((Npow.order _).max (Npow.order _))))

theorem Strip.cubic {v : Prop} {h : Hy Tensor} {c : ℝ}
    (hf : Strip r α f a) (hg : Crest s α g b) (hh : Crest v α h c) (hd : Background d) :
    Strip False α (T d f g h) (a + b + c + 2 * α) :=
  of_slip (hf.slip.cubicOp hg.stamp hh.stamp hd
      (hf.span.mix le_rfl le_rfl) (hf.span.mix le_rfl le_rfl))
    (Npow.order _)
    (by simp only [max_self]
        exact (((Npow.order _).mul (Npow.order _)).mul
          (Npow.order _)).mul (square_order (Npow.order _)))

theorem slot_strip (hp : HasOrder p α) (ha : Span α) (hf : Slot d δ p f) :
    Strip True α f (slotFee δ α) :=
  Strip.of_slip ⟨ha.at hp, (slotFee_order hp δ).tame, hf.bundle, hf.slice⟩ hp
    (slotFee_order hp δ)

theorem slot_eq (hp : HasOrder p α) (ha : Span α) (hf : Slot d δ p f) (hd : Background d) :
    Strip True α (L d f) (slotEq δ α) :=
  Strip.of_slip ⟨ha.at hp, (slotEq_order hp δ).tame,
    (((slot_strip hp ha hf).out hp).lhs hd).bundle, hf.eqn⟩ hp (slotEq_order hp δ)

theorem Paid.fuzz (ht : 0 ≤ t) (hf : CReg f) (e : f ≋ 0) : Paid d t f b := by
  have h : Strip False 0 f b :=
    (CSlip.zero Span.zero.scale (Npow.tame _)).fuzz hf e.symm
  exact h.pay ht (by fees)

/-- To pay for `f` (with offsets `g`), it suffices to pay dyadwise.
Offsets need not be frequency localized. -/
theorem Paid.reconstruct {S : Hy (Finset ℕ)} {g : Hy (ℕ → Tensor)}
    (hf : Strip r α f a) (ha : α ≤ 2) (ht : α ≤ t) (hs : Ev (S ⊆ blocks N))
    (on_ : ∀ i : Hy ℕ, Ev (i ∈ S) → Paid d t (lp i f + g i) b)
    (off : ∀ i : Hy ℕ, Dyad i → ¬ Ev (i ∈ S) → rate i ≤ α → Paid d t (lp i f) b) :
    Paid d t (f + ∑ i ∈ S, g i) b := by
  have k := hf.slip.bundle
  have sc := hf.span.scale
  have τ := hf.span.1.trans ht
  have tail : Paid d t (f - ∑ i ∈ blocks N, lp i f) b := by
    refine .fuzz τ (k.sub (k.sum_cLP sc (.of_forall (by intro; exact le_rfl)))).low.reg ?_
    refine Fuzz.sub_zero_iff.mpr (k.low.sum_cLP ?_).symm
    exact (Npow.order _).lt (Freq.order.pow 3) (by rw [Nat.cast_ofNat]; fees [ha])
  have outside : Paid d t (∑ i ∈ blocks N \ S, lp i f) b := by
    refine .sum (Few.blocks.subset (.of_forall fun [_] => Finset.sdiff_subset)) fun i hi => ?_
    have h := hi.mono Finset.mem_sdiff.mp
    have hi' : Dyad i := h.mono And.left
    by_cases le : rate i ≤ α
    · exact off i hi' (ev_not.mp (h.mono And.right)) le
    · have di := block_scale hi'
      exact .fuzz τ (k.cLP sc di).low.reg (k.cLP_fuzz sc di fun g =>
        le ((hi'.order.le_iff (Npow.order _)).mp g.1))
  have inside_ : Paid d t (∑ i ∈ S, (lp i f + g i)) b := .sum (Few.blocks.subset hs) on_
  refine (tail.add (outside.add inside_)).congr (hs.mono fun hs => ?_)
  rw [Finset.sum_add_distrib, ← add_assoc (∑ _ ∈ _, _), Finset.sum_sdiff hs,
    ← add_assoc, sub_add_cancel]

theorem Paid.simple
    (hf : Strip r α f a) (ha : α ≤ 2) (ht : α ≤ t)
    (h : ∀ i : Hy ℕ, Dyad i → rate i ≤ α → Paid d t (lp i f) b) :
    Paid d t f b := by
  refine (Paid.reconstruct (S := ∅) (g := 0) hf ha ht
    (.of_forall fun [_] => Finset.empty_subset _) ?_ (fun i hi _ => h i hi)).congr ?_
  · exact fun i hi => (Finset.notMem_empty _ hi.exists.choose_spec).elim
  · exact .of_forall (by intro; rw [Finset.sum_empty, add_zero])

/-! ## Deterministic angular test -/

theorem strong (hp : HasOrder p α) (ha : 0.1 ≤ α ∧ α ≤ 2) : Division.Strong p where
  pos := hp.pos
  lower := (Npow.order _).le hp ha.1
  upper := hp.le (square_order Freq.order) (by fees [ha])

/-- Realized wave quantities at the hard scale. `a` is the normalized exponent. -/
structure HardWave (d : Hy Core) (f : Hy Tensor) (a : ℝ) : Prop where
  wave : Crest True 1 f (a - 1)
  eqn : Crest True 1 (L d f) a

theorem HardWave.mono (hf : HardWave d f a) (le : a ≤ b) : HardWave d f b :=
  ⟨hf.wave.mono (by fees [le]), hf.eqn.mono le⟩

theorem HardWave.add (hf : HardWave d f a) (hg : HardWave d g a) :
    HardWave d (f + g) a :=
  ⟨hf.wave.add hg.wave, by simp only [map_add]; exact hf.eqn.add hg.eqn⟩

variable {op : Hy Divider}

/-- The second input is tightly controlled. Allow some loss
`σ` on the equation quantity of the first input; balance testing
direct for low output against testing with improvement for higher
output. The loss is charged with weight `.505`. -/
theorem Strip.angular
    (hf : Strip True α f a) (hg : HardWave d g b)
    (hd : Background d) (ho : Divider.Good op)
    (hδ : Delta δ) (ht : Cap δ t) (ha : 1 - gap ≤ α ∧ α ≤ t)
    (σ : ℝ) (hs : 0 ≤ σ)
    (hl : Strip True α (L d f) (a + σ + α))
    (price : a + (b - 1) + 2 * max α 1 + 0.505 * σ ≤ -1.002) :
    Paid d t (Q d f g) (target δ) := by
  refine .simple (hf.quad hg.wave hd)
    (by fees [ht, hδ, ha]) (by fees [ht, ha]) ?_
  intro i hi he
  have sa := strong (Npow.order α) (by fees [ht, hδ, ha])
  have sb := strong (Npow.order 1) (by fees)
  have fee (x : ℝ) := ((Npow.order x).mul (Npow.order (b - 1))).mul
    (square_order ((Npow.order α).max (Npow.order 1)))
  have raw := Strip.of_slip
    (ho.right hd sa sb hi.scale hf.slip hg.wave.stamp).raw hi.order (fee a)
  have top : rate i ≤ t := by fees [he, ht, ha]
  rcases le_or_gt (rate i) σ with low | hi'
  · exact raw.pay top (by fees [low, price, hδ])
  have split := ho.right hd sa sb hi.scale
    (hf.mono (by fees [hs] : a ≤ a + σ)).slip hg.wave.stamp
  have high := hi.order.high (hs.trans_lt hi') hi.span.2

  have gain := (Npow.order α).min ((Npow.order 1).min hi.order)
  have cut := Strip.of_slip (split.cost high) hi.order
    ((fee _).div (hi.order.mul gain))
  have improved := Strip.of_slip (split.error high
    (hl.show_at (Npow.order _) ((Npow.order _).mul (Npow.order _)) le_rfl)
    (hg.eqn.show_at (Npow.order _) ((Npow.order _).mul (Npow.order _)) (by fees)))
    hi.order ((fee _).div gain)
  exact raw.improved (hs.trans_lt hi') top (cut.mono (by fees)) improved
    (by fees [ht, hδ, ha, he, price, hs, hi'])

theorem HardWave.angular (hf : HardWave d f a) (hg : HardWave d g b)
    (hd : Background d) (ho : Divider.Good op)
    (hδ : Delta δ) (ht : Cap δ t) (price : a + b ≤ -1.002) :
    Paid d t (Q d f g) (target δ) :=
  hf.wave.strip.angular hg hd ho hδ ht (by fees [ht]) 0 le_rfl
    (hf.eqn.strip.mono (by fees)) (by fees [price])

/-! ## More direct tests -/

theorem Strip.damped
    (hf : Strip r α f a) (hg : Crest s β g b) (hd : Background d)
    (hδ : Delta δ) (ht : Cap δ t)
    (ha : 0.39 ≤ α ∧ α ≤ t ∧ a ≤ -1.29 - 0.7 * α)
    (hb : 0.39 ≤ β ∧ β ≤ t ∧ b ≤ -1.29 - 0.7 * β) :
    Paid d t (Q d f g) (target δ) :=
  (hf.quad hg hd).pay (by fees [ha, hb]) (by fees [ha, hb, hδ, ht])

omit [Freq] [Later] [PacketAPI] [SliceFeeAPI] [BridgeAPI] in
theorem cube_sub (d : Core) (y z : Tensor) :
    cube d y - cube d z =
      T d (y-z) y y + T d (y-z) y z + T d (y-z) z z := by
  simp only [cube, map_sub, LinearMap.sub_apply]
  rw [T_rotate d z y y, T_rotate d z y z]
  abel

theorem cube_step
    (hf : Crest r t f (-1)) (hg : Crest s t g (-1))
    (hs : Strip False t (f - g) (-1.58))
    (hd : Background d) (hδ : Delta δ) (ht : Cap δ t) :
    Paid d t (cube d f - cube d g) (target δ) := by
  simp only [cube_sub]
  exact (((hs.cubic hf hf hd).add (hs.cubic hf hg hd)).add
    (hs.cubic hg hg hd)).pay le_rfl (by fees [hδ, ht])

theorem Paid.swap (h : Paid d t (Q d f g) a) : Paid d t (Q d g f) a :=
  h.congr (.of_forall (Q_comm ..))

theorem Paid.quadSum {S : Family (Finset I)} [Micro.Testable I] {F : Family (I → Tensor)}
    (hs : Few S) (e : Ev ((∑ i ∈ S, F i) = g))
    (h : ∀ i : Family I, Ev (i ∈ S) → Paid d t (Q d f (F i)) a) :
    Paid d t (Q d f g) a :=
  (.congr (.sum hs h) (e.mono fun e => by rw [← e, map_sum]))

theorem Paid.mixed {S : Family (Finset I)} [Micro.Testable I] {F : Family (I → Tensor)}
    (hs : Few S) (e : Ev ((∑ i ∈ S, F i) = f))
    (h : ∀ i : Family I, Ev (i ∈ S) → Paid d t (Q d (F i) g) a) :
    Paid d t (Q d f g) a :=
  .swap (.quadSum hs e fun i hi => (h i hi).swap)

/-! ## Inputs -/

theorem strip_slot (hu : Allowed d δ p u) (hi : Dyad i) :
    Strip True (rate i) (u.1 i) (slotFee δ (rate i)) :=
  slot_strip hi.order hi.span (hu.slot hi)

theorem crest_slot (hu : Allowed d δ p u) (hi : Dyad i) :
    Crest True (rate i) (u.1 i) (-1 - δ) :=
  (strip_slot hu hi).crest.mono (by fees [hi.span])

theorem crest_through (hu : Allowed d δ p u) (hq : HasOrder q α) (ha : Span α) :
    Crest False α (Parts.through N q u) (-1 - δ) := by
  simp only [← inside_sum]
  exact Crest.sum (Few.inside _) ha fun _ hi =>
    (crest_slot hu (Inside.dyad hi)).wide ha (Inside.le hi hq)

theorem crest_w (hu : Allowed d δ p u) :
    Crest False (1-gap) (Parts.w N u) (-1 - δ) :=
  crest_through hu knee_order (by fees)

theorem crest_o (hu : Allowed d δ p u) :
    Crest False 0.39 (cool N u) (-1 - δ) :=
  crest_through hu (Npow.order 0.39) (by fees)

theorem crest_v (hu : Allowed d δ p u) (hp : HasOrder p α) (ha : Span α) :
    Crest False α (Parts.v N u) (-1 - δ) :=
  (crest_through hu hp ha).congr ((v_sum hu).mono fun e => by rw [← e, inside_sum])

theorem ord_le (hp : HasOrder p α) (hq : HasOrder q β) (h : α < β) : Ev (p ≤ q) := by
  -- else forces reverse
  by_contra hn
  exact h.not_ge (hq.of_le hp ((ev_not.mpr hn).mono le_of_not_ge))

theorem strip_between {m : Hy ℝ} (hu : Allowed d δ m u)
    (hp : HasOrder p α) (hq : HasOrder q β) (hb : Span β) :
    Strip False β (∑ i ∈ between N p q, u.1 i) (slotFee δ α) :=
  Strip.sum (Few.between ..) hb fun _ hi =>
    ((strip_slot hu (Between.dyad hi)).wide hb (Between.le hi hq)).mono
      (by fees [Between.ge hi hp])

/-! ## The deterministic finish -/

/-- Estimates and payments to be achieved on a good draw.
Everything involving an active dyad is quantified over the
whole active range. -/
structure Safe (d : Hy Core) (ag δ : ℝ) (u : Hy Parts) (e : Hy Scene) : Prop where
  A : HardWave d e.A 0
  H : HardWave d e.H (-0.73)
  W : HardWave d e.W (-1.19)
  z {i : Hy ℕ} : Active i → Crest True (level i) (e.z i) (-1.5 - 0.5 * level i)
  v {i : Hy ℕ} : Active i → Crest True (level i) (e.v i) (-1.99)
  mean : CLow N (fog N ag d u) → Paid d 1 (fog N ag d u + e.M) (target δ)
  payA : Paid d 1 (e.debtA N d u) (target δ)
  payZ : Paid d 1 (e.debtZ N d u) (target δ)
  payH : Paid d 1 (e.debtH N d u) (target δ)
  payV : Paid d 1 (e.debtV N d u) (target δ)
  payW : Paid d 1 (e.debtW N d u) (target δ)
  crossH : Paid d 1 (Q d e.A e.H) (target δ)
  crossZ : Paid d 1 (Q d e.A (e.Z N - e.r N - e.J)) (target δ)
  crossV : Paid d 1 (Q d e.A (e.V N)) (target δ)

variable {e : Hy Scene}

namespace Safe

variable (he : Safe d ag δ u e)

include he

theorem B : HardWave d e.B (-0.73) :=
  he.H.add (he.W.mono (by fees))

theorem front : HardWave d (e.A + e.B) 0 :=
  he.A.add (he.B.mono (by fees))

theorem there (hi : Active i) :
    Crest True (level i) (e.z i + e.v i) (-1.29 - 0.7 * level i) :=
  ((he.z hi).mono (by fees [hi.zone])).add ((he.v hi).mono (by fees [hi.zone]))

theorem V : Crest False 1 (e.V N) (-1.99) :=
  Crest.sum Few.active .one fun _ hi => (he.v hi).wide .one (Active.zone hi).2

theorem Dsum : Crest False 1 (e.Dsum N) (-1.73) :=
  .add (.sum Few.active .one fun _ hi =>
    ((he.z hi).wide .one (Active.zone hi).2).mono (by fees [Active.zone hi]))
    (he.V.mono (by fees))

theorem far : Crest False 1 (e.Dsum N - e.r N) (-1.99) := by
  have ee : Ev ((e.Dsum N - e.r N) =
      (∑ i ∈ upper N, e.z i) + e.V N) :=
    .of_forall (by
      intro; rw [Scene.Dsum, Scene.Z, ← sum_lower_add_sum_upper, add_assoc, Scene.r,
        add_sub_cancel_left])
  refine .congr (.add ?_ he.V) (ee.mono Eq.symm)
  exact Crest.sum Few.upper .one fun _ hi =>
    ((he.z (Upper.active hi)).wide .one (Upper.active hi).zone.2).mono (by fees [Upper.ge hi])

theorem X : Crest False 1 (e.X N) (-1) :=
  ((he.front.wave.wide .one le_rfl).mono (by fees)).add (he.Dsum.mono (by fees))

theorem rest : Crest False 1 (e.X N - e.A) (-1.73) := by
  simp only [Scene.X, add_assoc, add_sub_cancel_left]
  exact ((he.B.wave.wide .one le_rfl).mono (by fees)).add he.Dsum

end Safe

/-- Context for deterministic payment at order `t`. -/
structure Play (op : Hy Divider) (d : Hy Core) (ag δ : ℝ) (u : Hy Parts) (e : Hy Scene)
    (p : Hy ℝ) (t : ℝ) : Prop where
  divider : Divider.Good op
  bg : Background d
  delta : Delta δ
  safe : Safe d ag δ u e
  input : Allowed d δ p u
  ord : HasOrder p t
  cap : Cap δ t

namespace Play

variable (h : Play op d ag δ u e p t)

local notation "v" => Parts.v N u
local notation "w" => Parts.w N u
local notation "o" => cool N u

include h

theorem span : Span t := (h.cap.loud h.delta).span

theorem knee : Ev (D.knee N ≤ p) := ord_le knee_order h.ord (by fees [h.cap])

theorem low : Ev (Npow 0.39 ≤ p) := ord_le (Npow.order _) h.ord (by fees [h.cap])

/-- The direct slot-slot term: put the larger slot in slice L². -/
theorem slots : Paid d t (Q d v v) (target δ) := by
  have price (i j : Hy ℕ) (hi : Inside p i) (hj : Inside p j)
      (he : rate j ≤ rate i) : Paid d t (Q d (u.1 i) (u.1 j)) (target δ) := by
    have bill := (strip_slot h.input hi.dyad).quad (crest_slot h.input hj.dyad) h.bg
    rw [max_eq_left he] at bill
    exact bill.pay (hi.le h.ord) (by fees [h.delta, h.cap, hi.le h.ord])
  refine .mixed (Few.inside _) (v_sum h.input) fun i hi => ?_
  refine .quadSum (Few.inside _) (v_sum h.input) fun j hj => ?_
  rcases le_total (rate j) (rate i) with he|he
  · exact price i j hi hj he
  · exact (price j i hj hi he).swap

omit h in
theorem Dsum :
    Ev ((∑ i ∈ active N, (e.z i + e.v i)) = e.Dsum N) :=
  .of_forall Finset.sum_add_distrib

theorem self : Paid d t (Q d (e.Dsum N) (e.Dsum N)) (target δ) := by
  refine .mixed Few.active Dsum fun i hi => ?_
  refine .quadSum Few.active Dsum fun j hj => ?_
  exact (h.safe.there hi).strip.damped (h.safe.there hj) h.bg h.delta h.cap
    (by fees [h.cap, Active.zone hi]) (by fees [h.cap, Active.zone hj])

theorem temper : Paid d t (Q d (v - o) (e.Dsum N)) (target δ) := by
  refine .mixed (Few.between ..) (v_sub_sum h.input h.low) fun i hi => ?_
  refine .quadSum Few.active Dsum fun j hj => ?_
  exact (strip_slot h.input (Between.dyad hi)).damped (h.safe.there hj) h.bg h.delta h.cap
    (by fees [h.delta, Between.le hi h.ord, Between.ge hi (Npow.order _)])
    (by fees [h.cap, Active.zone hj])

/-- Slot-wave interaction above the hard threshold. -/
theorem hot : Paid d t (Q d (v - w) (e.A + e.B)) (target δ) := by
  refine .mixed (Few.between ..) (v_sub_sum h.input h.knee) fun i hi => ?_
  have band := Between.dyad hi
  have lo := Between.ge hi knee_order
  have top := Between.le hi h.ord
  have cost := slot_eq band.order band.span (h.input.slot band) h.bg
  exact (strip_slot h.input band).angular h.safe.front h.bg h.divider h.delta h.cap
    ⟨lo, top⟩ 0.971 (by fees) (cost.mono (by fees [h.cap, h.delta, top]))
    (by fees [h.cap, h.delta, lo, top])

theorem highCubes :
    Paid d t (cube d (v + e.X N) - cube d (w + e.A) + cube d w) (target δ) := by
  have hδ := h.delta
  have hw : Crest False t w (-1) :=
    ((crest_w h.input).wide h.span (by fees [h.cap])).mono (by fees [hδ])
  have hv := (crest_v h.input h.ord h.span).mono (by fees [hδ] : -1 - δ ≤ -1)
  have hvw := (strip_between h.input knee_order h.ord h.span).congr (v_sub_sum h.input h.knee)
  have hwo := (strip_between h.input (Npow.order 0.39) knee_order (by fees)).congr
    (between_sum (ord_le (Npow.order _) knee_order (by fees)) _)
  have ho := (crest_o h.input).mono (by fees [hδ] : -1 - δ ≤ -1)
  have hoo : Paid d t (cube d o) (target δ) :=
    (ho.strip.cubic ho ho h.bg).pay (by fees [h.cap]) (by fees [hδ])
  have hw3 := (cube_step hw (ho.wide h.span (by fees [h.cap]))
    ((hwo.wide h.span (by fees [h.cap])).mono (by fees [hδ])) h.bg hδ h.cap).add hoo
  simp only [sub_add_cancel] at hw3
  have hx := h.safe.X.wide h.span h.cap.1
  have ha := h.safe.A.wave.wide h.span h.cap.1
  refine (cube_step (hv.add hx) (hw.add (ha.mono (by fees))) ?_ h.bg hδ h.cap).add hw3
  simp only [add_sub_add_comm]
  exact (hvw.mono (by fees [hδ])).add
    ((h.safe.rest.strip.wide h.span h.cap.1).mono (by fees))

theorem total (mist : CLow N (fog N ag d u)) :
    Paid d t (residue N ag d u (e.X N)) (target δ) := by
  have he := h.safe
  have eqs := (((((he.mean mist).add he.payA).add he.payZ).add he.payH).add he.payV).add he.payW
  have cross := ((he.crossH.add he.crossZ).add he.crossV).smul 2
  have top : max 1 1 ≤ t := max_le h.cap.1 h.cap.1
  have hd : Paid d t (Q d e.H (e.Dsum N - e.r N)) (target δ) :=
    (he.H.wave.strip.quad he.far h.bg).pay top (by fees [h.delta])
  have wd : Paid d t (Q d e.W (e.Dsum N)) (target δ) :=
    (he.W.wave.strip.quad he.Dsum h.bg).pay top (by fees [h.delta])
  have bb := he.B.angular he.B h.bg h.divider h.delta h.cap (by fees)
  have aw := he.A.angular he.W h.bg h.divider h.delta h.cap (by fees)
  have a := (h.slots.add (h.temper.smul 2)).add h.self
  have b := (hd.smul 2).add (wd.smul 2)
  have c := (bb.add (aw.smul 2)).add (h.hot.smul 2)
  have rest := ((a.add b).add c).add h.highCubes
  refine (((eqs.add cross).up h.cap.1).add rest).congr ?_
  exact .of_forall ((balance d v w o (fog N ag d u)
    e.A e.μ (e.Z N) e.M (e.r N) e.J e.H (e.V N) e.W).symm)

end Play

theorem Safe.yield (he : Safe d ag δ u e) {base : Hy Tensor}
    (hj : Crest True 1 (e.A - base) (-1 - δ))
    (ha : GoodAg ag) (hδ : GoodDelta ag δ)
    (hd : Background d) (ho : Divider.Good op)
    (hp : SlotCut δ p) (hu : Allowed d δ p u) :
    Yield d ag δ p u (e.X N) e.A base where
  packet := (he.A.wave.out Freq.order).bundle.packet trivial Division.Strong.N.high
  amplitude := he.A.wave.nice Freq.order Freq.order.inv (by fees)
  eqn := he.A.eqn.nice Freq.order HasOrder.one le_rfl
  rest := he.rest.nice Freq.order (Npow.order _) (by fees)
  jump := hj.nice Freq.order (Npow.order _) (by fees [hδ])
  pass mist π := by
    obtain ⟨t, ht, ct⟩ := cut_order ha hδ hp
    have h : Play op d ag δ u e p t := ⟨ho, hd, delta ha hδ, he, hu, ht, ct⟩
    exact (h.total mist).finish π ht

theorem Engine.readout {e : Family (Engine NoiseSlot)} {g : Family Dice}
    (he : Safe d ag δ u (e.scene N d u g))
    (hj : Crest True 1 ((e.scene N d u g).A - (e.scene N d 0 g).A) (-1 - δ))
    (ha : GoodAg ag) (hδ : GoodDelta ag δ)
    (hd : Background d) (ho : Divider.Good op) :
    Readout ag δ (e.master N) d u g where
  zread i hi := (he.z hi).show_at (Active.order hi)
    ((Npow.order _).mul ((Active.order hi).rpow _)) (by fees)
  yield := by
    intro _ hp hu
    simp only [Engine.image_X]
    exact he.yield hj ha hδ hd ho hp hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err
