module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Pay

/-!
# Score ladders

`Ladder X f` means `f` gives the levels of a finite flag between
bottom and `X`. Keep these completely unbundled, including for
sheet applications (`X` a cut).

For a lower bound on scores we usually just use `f a = X`,
and for an upper bound `Ceil f b`.
Shift notation `bump f a`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Filter

variable {α β ι : Type*}

/-- Add to each score. -/
def bump (f : ℝ → α) (a : ℝ) (t : ℝ) : α := f (t-a)

theorem bump_apply (f : ℝ → α) (a t) : bump f a t = f (t-a) := rfl

@[simp] theorem bump_zero (f : ℝ → α) : bump f 0 = f := by
  ext; rw [bump, sub_zero]

theorem bump_bump (f : ℝ → α) (a b : ℝ) : bump (bump f a) b = bump f (a+b) := by
  ext; simp only [bump, sub_sub, add_comm b a]

@[simp] theorem bump_add (f : ℝ → α) (a t : ℝ) : bump f a (t+a) = f t := by
  rw [bump, add_sub_cancel_right]

/-- Multiply each score by a positive real. -/
def stretch (f : ℝ → α) (a : ℝ) (t : ℝ) : α := f (t/a)

theorem stretch_apply (f : ℝ → α) (a t) : stretch f a t = f (t/a) := rfl

theorem bump_mono [Preorder α] {f g : ℝ → α} (h : f ≤ g) (a : ℝ) :
    bump f a ≤ bump g a :=
  fun _ => h _

section
variable [Bot α]

/-- Constant score. -/
def rung (X : α) (a : ℝ) (t : ℝ) : α := if t ≤ a then X else ⊥

/-- Upper bound on scores. -/
def Ceil (f : ℝ → α) (a : ℝ) : Prop := ∀ ⦃t⦄, a < t → f t = ⊥

variable {X : α} {f : ℝ → α} {a b t : ℝ}

theorem Ceil.mono (h : Ceil f a) (hle : a ≤ b) : Ceil f b :=
  fun _ ht => h (hle.trans_lt ht)

theorem Ceil.after (h : Ceil f a) (hf : Stepped f) : after f a = ⊥ := by
  obtain ⟨_,h',e⟩ := hf.exists_after a
  exact e.symm.trans (h h')

theorem Ceil.comp (h : Ceil f a) {k r : ℝ → ℝ} (hk : GaloisConnection k r) :
    Ceil (fun t => f (k t)) (r a) :=
  fun _ ht => h (lt_of_not_ge fun h' => ht.not_ge ((hk _ _).mp h'))

theorem Ceil.bump (h : Ceil f a) (b : ℝ) : Ceil (bump f b) (a+b) :=
  fun _ ht => h (lt_sub_iff_add_lt.mpr ht)

theorem Ceil.stretch (h : Ceil f a) (hb : 0 < b) : Ceil (stretch f b) (a*b) :=
  fun _ ht => h ((lt_div_iff₀ hb).mpr ht)

theorem rung_of_le (X : α) (h : t ≤ a) : rung X a t = X := ite_eq_left h

@[simp] theorem rung_self (X : α) (a) : rung X a a = X := rung_of_le X le_rfl

theorem ceil_rung (X : α) (a) : Ceil (rung X a) a :=
  fun _ h => ite_eq_right h.not_ge

end

/-- Levels of a finite flag from `X` to `⊥`. -/
structure Ladder [PartialOrder α] [OrderBot α] (X : α) (f : ℝ → α) : Prop where
  step : Stepped f
  anti : Antitone f
  full : ∀ᶠ t in atBot, f t = X
  nil : ∀ᶠ t in atTop, f t = ⊥

section Order
variable [PartialOrder α] [OrderBot α] {X : α} {f g : ℝ → α} {a b t : ℝ}

namespace Ladder

theorem le (hf : Ladder X f) (t) : f t ≤ X := by
  obtain ⟨_,e,h⟩ := (hf.full.and (eventually_le_atBot t)).exists
  exact (hf.anti h).trans_eq e

theorem floor (hf : Ladder X f) (h : f a = X) (ht : t ≤ a) : f t = X :=
  (hf.le _).antisymm (h ▸ hf.anti ht)

theorem eventually_ceil (hf : Ladder X f) : ∀ᶠ a in atTop, Ceil f a :=
  hf.nil.mono fun _ h _ ht => bot_unique ((hf.anti ht.le).trans_eq h)

theorem jump_lower (hf : Ladder X f) (h : f a = X) (ht : t ∈ jumps f) : a ≤ t :=
  hf.step.jump_lower (fun _ => hf.floor h) ht

theorem jump_upper (hf : Ladder X f) (h : Ceil f a) (ht : t ∈ jumps f) : t ≤ a :=
  hf.step.jump_upper (fun _ h' => h h') ht

theorem pick (hf : Ladder X f) (h : f t ≠ ⊥) : ∃ u ∈ jumps f, t ≤ u ∧ f t = f u :=
  hf.step.pick hf.nil h

theorem mesh (hf : Ladder X f) (a : ℝ) :
    ∃ s : Finset ℝ, ∀ t ≤ a, ∃ u ∈ s, t ≤ u ∧ f t = f u := by
  refine ⟨insert a (jumps f), fun t ht => ?_⟩
  by_cases h : f t = ⊥
  · exact ⟨a, Finset.mem_insert_self _ _, ht,
      le_antisymm (h.trans_le bot_le) (hf.anti ht)⟩
  obtain ⟨u,hu,h'⟩ := hf.pick h
  exact ⟨u, Finset.mem_insert_of_mem hu, h'⟩

theorem after_le (hf : Ladder X f) (t) : after f t ≤ f t := hf.step.after_le hf.anti _

theorem le_after (hf : Ladder X f) (h : a < t) : f t ≤ after f a :=
  hf.step.le_after hf.anti h

theorem jump_lt (hf : Ladder X f) (ht : t ∈ jumps f) : after f t < f t :=
  (hf.after_le t).lt_of_ne (hf.step.mem_jumps.mp ht).symm

theorem jump_ne (hf : Ladder X f) (ht : t ∈ jumps f) : f t ≠ ⊥ :=
  ne_of_gt (bot_le.trans_lt (hf.jump_lt ht))

theorem map [PartialOrder β] [OrderBot β] (hf : Ladder X f) {Y : β} (k : α → β)
    (h : ∀ ⦃x y⦄, x ≤ y → y ≤ X → k x ≤ k y)
    (h1 : k X = Y) (h0 : k ⊥ = ⊥) : Ladder Y (fun t => k (f t)) where
  step := hf.step.map k
  anti := fun _ _ ht => h (hf.anti ht) (hf.le _)
  full := hf.full.mono fun _ e => (congrArg k e).trans h1
  nil := hf.nil.mono fun _ e => (congrArg k e).trans h0

theorem eval {β : ι → Type*} [∀ i, PartialOrder (β i)] [∀ i, OrderBot (β i)]
    {f : ℝ → ∀ i, β i} {X} (hf : Ladder X f) (i : ι) :
    Ladder (X i) (fun t => f t i) :=
  hf.map (· i) (fun _ _ h _ => h i) rfl rfl

theorem comp_floor (hf : Ladder X f) (h : f a = X) {k r : ℝ → ℝ}
    (hk : GaloisConnection k r) (ht : t ≤ r a) : f (k t) = X :=
  hf.floor h ((hk _ _).mpr ht)

theorem comp (hf : Ladder X f) {k : ℝ → ℝ} (r : ℝ → ℝ) (hk : GaloisConnection k r) :
    Ladder X (fun t => f (k t)) where
  step := hf.step.comp_adj _ hk
  anti := fun _ _ h => hf.anti (hk.monotone_l h)
  full := by
    obtain ⟨a,h⟩ := hf.full.exists
    exact (eventually_le_atBot (r a)).mono fun _ => hf.comp_floor h hk
  nil := by
    obtain ⟨a,h⟩ := hf.eventually_ceil.exists
    exact (eventually_gt_atTop (r a)).mono fun _ h' => h.comp hk h'

theorem stretch_ok (hf : Ladder X f) (ha : 0 < a) : Ladder X (stretch f a) :=
  hf.comp (· * a) (fun _ _ => div_le_iff₀ ha)

theorem bump_le (hf : Ladder X f) (h : a ≤ b) : bump f a ≤ bump f b :=
  fun _ => hf.anti (sub_le_sub_left h _)

theorem le_bump (hf : Ladder X f) (h : 0 ≤ a) : f ≤ bump f a :=
  fun _ => hf.anti (sub_le_self _ h)

theorem bump_ok (hf : Ladder X f) (a : ℝ) : Ladder X (bump f a) :=
  hf.comp (· + a) (fun _ _ => sub_le_iff_le_add)

theorem le_rung (hf : Ladder X f) (h : Ceil f a) : f ≤ rung X a := by
  intro t
  rcases le_or_gt t a with ht|ht
  · rw [rung_of_le _ ht]; exact hf.le t
  · rw [h ht]; exact bot_le

theorem rung_le (hf : Ladder X f) (h : f a = X) : rung X a ≤ f := by
  intro t
  rcases le_or_gt t a with ht|ht
  · rw [rung_of_le _ ht, hf.floor h ht]
  · rw [ceil_rung _ _ ht]; exact bot_le

theorem full_of_le (hf : Ladder X f) (h : g ≤ f) (h' : g a = X) : f a = X :=
  (hf.le a).antisymm (h' ▸ h a)

end Ladder

theorem Ceil.of_le (h : Ceil f a) (hle : g ≤ f) : Ceil g a :=
  fun _ ht => bot_unique ((hle _).trans_eq (h ht))

theorem ladder_rung (X : α) (a) : Ladder X (rung X a) where
  step := (Stepped.const X).cases_le (Stepped.const ⊥) a
  anti := by
    intro t u h
    rcases le_or_gt u a with hu|hu
    · rw [rung_of_le _ hu, rung_of_le _ (h.trans hu)]
    · rw [ceil_rung _ _ hu]; exact bot_le
  full := (eventually_le_atBot a).mono fun _ => rung_of_le X
  nil := (eventually_gt_atTop a).mono fun _ h => ceil_rung _ _ h

theorem ladder_nil : Ladder (α := α) ⊥ (fun _ => ⊥) where
  step := .const _
  anti := antitone_const
  full := .of_forall fun _ => rfl
  nil := .of_forall fun _ => rfl

end Order

section Sup
variable [SemilatticeSup α] [OrderBot α] {X Y : α} {f g : ℝ → α}

theorem Ladder.sup (hf : Ladder X f) (hg : Ladder Y g) :
    Ladder (X ⊔ Y) (fun t => f t ⊔ g t) where
  step := hf.step.sup hg.step
  anti := fun _ _ h => sup_le_sup (hf.anti h) (hg.anti h)
  full := by
    filter_upwards [hf.full,hg.full] with _ hx hy
    rw [hx,hy]
  nil := by
    filter_upwards [hf.nil,hg.nil] with _ hx hy
    rw [hx,hy,sup_idem]

theorem ladder_sup {s : Finset ι} {X : ι → α} {f : ι → ℝ → α}
    (hf : ∀ i ∈ s, Ladder (X i) (f i)) :
    Ladder (s.sup X) (fun t => s.sup fun i => f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact ladder_nil
  | insert i s _ ih =>
    simp only [Finset.sup_insert]
    exact (hf _ (Finset.mem_insert_self ..)).sup (ih fun j h => hf j (Finset.mem_insert_of_mem h))

end Sup

section Pay
variable [PartialOrder α] [OrderBot α] {X : α} {f g : ℝ → α} {a b : ℝ}

theorem pay_rung (k : α → ℝ) (X : α) (a : ℝ) :
    pay (fun t => k (rung X a t)) = a * (k X - k ⊥) := by
  rw [← pay_le_ite]
  have h (t) : k (rung X a t) = k ⊥ + if t ≤ a then k X - k ⊥ else 0 := by
    by_cases ht : t ≤ a <;> simp [rung,ht]
  rw [pay_congr h, pay_add, pay_const, zero_add]

theorem Ladder.pay_bump (hf : Ladder X f) (k : α → ℝ) (a : ℝ) :
    pay (fun t => k (bump f a t)) = pay (fun t => k (f t)) + a * (k X - k ⊥) :=
  (hf.step.map k).pay_shift
    (hf.full.mono fun _ h => congrArg k h)
    (hf.nil.mono fun _ h => congrArg k h) _

theorem Ladder.pay_stretch (hf : Ladder X f) (k : α → ℝ) (ha : 0 < a) :
    pay (fun t => k (stretch f a t)) = a * pay (fun t => k (f t)) :=
  (hf.step.map k).pay_dilate ha

theorem Ladder.pay_formula (hf : Ladder X f) (ha : f a = X) (hb : Ceil f b) (k : α → ℝ) :
    pay (fun t => k (f t)) = a * k X + (∫ t in a..b, k (f t)) - b * k ⊥ :=
  OAI.NumberTheory.BSD.RADCOM.C14.pay_eq (hf.step.map k).ii (fun _ h => congrArg k (hf.floor ha h))
    (fun _ h => congrArg k (hb h))

theorem Ladder.pay_mono (hf : Ladder X f) (hg : Ladder X g) (k : α → ℝ)
    (h : ∀ t, k (f t) ≤ k (g t)) :
    pay (fun t => k (f t)) ≤ pay (fun t => k (g t)) := by
  apply (hf.step.map k).pay_le (hg.step.map k) _ _ h
  · filter_upwards [hf.full,hg.full] with _ h1 h2
    rw [h1,h2]
  · filter_upwards [hf.nil,hg.nil] with _ h1 h2
    rw [h1,h2]

theorem Ladder.pay_le_nonneg {β : Type*} [PartialOrder β] [OrderBot β]
    {Y : β} {g : ℝ → β}
    (hf : Ladder X f) (hg : Ladder Y g) (h0 : f 0 = X) (h0' : g 0 = Y)
    (k : α → ℝ) (k' : β → ℝ) (hk : k ⊥ = k' ⊥) (h : ∀ t, 0 < t → k (f t) ≤ k' (g t)) :
    pay (fun t => k (f t)) ≤ pay (fun t => k' (g t)) := by
  obtain ⟨b,hb,h1,h2⟩ :=
    ((eventually_ge_atTop 0).and (hf.eventually_ceil.and hg.eventually_ceil)).exists
  rw [hf.pay_formula h0 h1 k, hg.pay_formula h0' h2 k', zero_mul, zero_mul,
    zero_add, zero_add, hk]
  gcongr
  exact intervalIntegral.integral_mono_on_of_le_Ioo hb
    (hf.step.map k).ii (hg.step.map k').ii (fun t ht => h t ht.1)

theorem Ladder.pay_jumps (hf : Ladder X f) (k : α → ℝ) :
    pay (fun t => k (f t)) = ∑ t ∈ jumps f, t * (k (f t) - k (after f t)) :=
  hf.step.grid.pay_map k

theorem Ladder.telescope (hf : Ladder X f) (k : α → ℝ) :
    ∑ t ∈ jumps f, (k (f t) - k (after f t)) = k X - k ⊥ :=
  hf.step.grid.telescope hf.full hf.nil k

/-- Recover a pay from the values at rejigged thresholds. -/
theorem Ladder.pay_reindex (hf : Ladder X f) (k : α → ℝ) {u v : ℝ → ℝ}
    (h : GaloisConnection u v) :
    pay (fun t => k (f (u t))) =
      ∑ t ∈ jumps f, v t * (k (f t) - k (after f t)) := by
  rw [pay_congr (fun t => hf.step.grid.expand hf.nil k (u t)), pay_add, pay_const, zero_add]
  simp only [h _ _, pay_sum, pay_le_ite]

end Pay

end OAI.NumberTheory.BSD.RADCOM.C14
