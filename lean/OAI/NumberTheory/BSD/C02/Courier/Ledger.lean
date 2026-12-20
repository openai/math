module

public import OAI.NumberTheory.BSD.C02.Charge.Run

/-!
# Bookkeeping lemmas for carts

`C.Gives D` means `D.run ≤ C.run`.
`C.Pays D t` means `(C+D).run ≤ C.run * cash t`.

For implication (Gives), use `.trans`. For sequential payment, `.step`.
To strengthen the paying input via a Gives, use `.of_gives`; to weaken the
purchase, `.gives`; to use both input and purchase, `.then_gives`.

For horizontal composition (`Gives` or `Pays`) use `.join` / `.collect` to
combine only right sides while keeping a single left side;
`.add` / `.sum` to combine both sides.

`apply Gives.of_le` or specific constructors `.left`, `.right`, `.single`,
`.fst`, `.snd`, `.pick`, `.zero` extract.
Prepends: `.inl`, `.inr` compose `Gives` or `Pays` with `.left`, `.right`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Cart
open Filter RankCircuits

variable [Timbre] {p : Nat.Primes} {α β : Type}
  {A B C D : Cart p α} {r s t : ℝ}

lemma Gives.le (h : A.Gives B) : B.run ≤ A.run := h
lemma Equiv.eq (h : A.Equiv B) : A.run = B.run := h
lemma Pays.le (h : A.Pays B t) : (A+B).run ≤ A.run * Bell.cash t := h

lemma Gives.refl : A.Gives A := le_rfl
lemma Equiv.refl : A.Equiv A := rfl

lemma Equiv.symm (h : A.Equiv B) : B.Equiv A := h.eq.symm

lemma Gives.trans (h : A.Gives B) (i : B.Gives C) : A.Gives C := i.le.trans h.le
lemma Equiv.trans (h : A.Equiv B) (i : B.Equiv C) : A.Equiv C := h.eq.trans i.eq

lemma Equiv.gives (h : A.Equiv B) : A.Gives B := h.eq.ge
lemma Equiv.given (h : A.Equiv B) : B.Gives A := h.eq.le
lemma Equiv.of (h : A.Gives B) (i : B.Gives A) : A.Equiv B := i.le.antisymm h.le

lemma equiv_iff : A.Equiv B ↔ A.Gives B ∧ B.Gives A :=
  ⟨fun h => ⟨h.gives, h.given⟩, fun ⟨h, i⟩ => .of h i⟩

lemma Pays.mono (h : A.Pays B t) (i : t ≤ s) : A.Pays B s :=
  h.le.trans (mul_le_mul_right (Bell.cash_le i) _)

lemma Pays.of_eps (h : ∀ ε : ℝ, 0 < ε → A.Pays B (t+ε)) : A.Pays B t :=
  Bell.le_of_cash fun ε he => by rw [mul_assoc, ← Bell.cash_add]; exact h ε he

lemma Pays.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℝ}
    (ht : Tendsto u l (nhds t)) (h : ∀ᶠ i in l, A.Pays B (u i)) : A.Pays B t := by
  refine .of_eps fun ε he => ?_
  obtain ⟨i, hi, hi'⟩ := (h.and (ht.eventually
    (gt_mem_nhds (lt_add_of_pos_right t he)))).exists
  exact hi.mono hi'.le

variable [RunFacts] [Finite α] [Finite β]

lemma one_le_run (A : Cart p α) : 1 ≤ A.run := A.stock.pos

lemma run_mono : Monotone (Cart.run (p:=p) (α:=α)) := by
  intro A B h
  calc
    _ ≤ A.run * B.run := le_mul_of_one_le_right' B.stock.pos
    _ = B.run := by rw [←run_add, add_eq_right.mpr h]

lemma gives_iff : A.Gives B ↔ A.run.Absorbs B.run :=
  ⟨fun h => A.stock.absorbs.mono h.le,
   fun h => (le_mul_of_one_le_left' A.stock.pos).trans h.le⟩

lemma Gives.absorbs (h : A.Gives B) : A.run.Absorbs B.run := gives_iff.mp h

lemma Gives.equiv (h : A.Gives B) : A.Equiv (A+B) := by
  rw [Equiv, run_add, h.absorbs.eq B.stock.pos]

lemma Gives.of_le (h : B ≤ A) : A.Gives B := run_mono h
lemma Gives.zero : A.Gives 0 := .of_le bot_le
lemma Gives.left : (A+B).Gives A := .of_le le_sup_left
lemma Gives.right : (A+B).Gives B := .of_le le_sup_right

lemma Gives.fst (h : A.Gives (B+C)) : A.Gives B := h.trans .left
lemma Gives.snd (h : A.Gives (B+C)) : A.Gives C := h.trans .right

lemma Gives.inl (h : A.Gives B) : (A+C).Gives B := .trans .left h
lemma Gives.inr (h : A.Gives B) : (C+A).Gives B := .trans .right h

lemma Gives.join (h : A.Gives B) (i : A.Gives C) : A.Gives (B+C) := by
  rw [Gives, run_add]; exact A.stock.combine h.le i.le

lemma Gives.add (h : A.Gives B) (i : C.Gives D) : (A+C).Gives (B+D) :=
  .join h.inl i.inr

lemma gives_add : A.Gives (B+C) ↔ A.Gives B ∧ A.Gives C :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun ⟨h, i⟩ => h.join i⟩

lemma Equiv.add (h : A.Equiv B) (i : C.Equiv D) : (A+C).Equiv (B+D) := by
  rw [Equiv, run_add, run_add, h.eq, i.eq]

lemma pays_iff : A.Pays B t ↔ A.run * B.run ≤ A.run * Bell.cash t := by
  rw [Pays, run_add]

lemma pays_zero_iff : A.Pays B 0 ↔ A.Gives B := by
  rw [pays_iff, Bell.cash_zero, mul_one, gives_iff]; rfl

lemma Pays.mul_le (h : A.Pays B t) : A.run * B.run ≤ A.run * Bell.cash t :=
  pays_iff.mp h

lemma Pays.run_le (h : A.Pays B t) : B.run ≤ A.run * Bell.cash t :=
  Gives.right.le.trans h.le

lemma Gives.pays (h : A.Gives B) : A.Pays B 0 := pays_zero_iff.mpr h

/-- Use a cart payment in a Bell context. -/
lemma Pays.context {x : Bell p (α → Cp p)}
    (h : A.Pays B t) (hx : x.Absorbs A.run) :
    x * B.run ≤ x * Bell.cash t := by
  rw [← hx.eq A.stock.pos, mul_assoc, mul_assoc]
  exact mul_le_mul_right h.mul_le _

lemma Pays.of_gives (h : A.Pays B t) (i : C.Gives A) : C.Pays B t :=
  pays_iff.mpr (h.context i.absorbs)

lemma Pays.inl (h : A.Pays B t) : (A+C).Pays B t := h.of_gives .left
lemma Pays.inr (h : A.Pays B t) : (C+A).Pays B t := h.of_gives .right

lemma Pays.then_gives (h : A.Pays B t) (i : (A+B).Gives C) : A.Pays C t :=
  (Gives.join .left i).le.trans h.le

lemma Pays.gives (h : A.Pays B t) (i : B.Gives C) : A.Pays C t := h.then_gives i.inr

lemma Pays.keep (h : A.Pays B t) : A.Pays (A+B) t := h.then_gives .refl
lemma Pays.fst (h : A.Pays (B+C) t) : A.Pays B t := h.gives .left
lemma Pays.snd (h : A.Pays (B+C) t) : A.Pays C t := h.gives .right

lemma Pays.congr (h : A.Pays B t) (i : A.Equiv C) (j : B.Equiv D) (k : t = s) :
    C.Pays D s := k ▸ (h.of_gives i.given).gives j.gives

lemma Pays.step (h : A.Pays B r) (i : (A+B).Pays C s) : A.Pays C (r+s) := by
  rw [Pays, Bell.cash_add, ←mul_assoc]
  exact (Gives.add .left .refl).le.trans (i.le.trans (mul_le_mul_left h.le _))

lemma Pays.trans (h : A.Pays B r) (i : B.Pays C s) : A.Pays C (r+s) := h.step i.inr

lemma Pays.step_join (h : A.Pays B r) (i : (A+B).Pays C s) : A.Pays (B+C) (r+s) :=
  (h.step i.keep).gives (.add .right .refl)

lemma Pays.join (h : A.Pays B r) (i : A.Pays C s) : A.Pays (B+C) (r+s) :=
  h.step_join i.inl

lemma Pays.add (h : A.Pays B r) (i : C.Pays D s) : (A+C).Pays (B+D) (r+s) :=
  .join h.inl i.inr

section Sum

variable {ι : Type*} {s : Finset ι} {f g : ι → Cart p α} {u : ι → ℝ}

lemma run_sum (s : Finset ι) (f : ι → Cart p α) :
    (∑ i ∈ s, f i).run = ∏ i ∈ s, (f i).run := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, run_zero, Finset.prod_empty]
  | insert _ _ hi ih => rw [Finset.sum_insert hi, run_add, ih, Finset.prod_insert hi]

lemma Gives.single {i : ι} (hi : i ∈ s) : (∑ i ∈ s, f i).Gives (f i) :=
  .of_le (sum_le_iff.mp le_rfl i hi)

lemma Gives.pick (h : A.Gives (∑ i ∈ s, f i)) {i : ι} (hi : i ∈ s) : A.Gives (f i) :=
  h.trans (.single hi)

lemma Gives.collect (h : ∀ i ∈ s, A.Gives (f i)) : A.Gives (∑ i ∈ s, f i) := by
  rw [gives_iff, run_sum]
  exact .prod fun i hi => (h i hi).absorbs

lemma gives_sum : A.Gives (∑ i ∈ s, f i) ↔ ∀ i ∈ s, A.Gives (f i) :=
  ⟨fun h _ hi => h.pick hi, fun h => .collect h⟩

lemma Gives.sum (h : ∀ i ∈ s, (f i).Gives (g i)) :
    (∑ i ∈ s, f i).Gives (∑ i ∈ s, g i) :=
  .collect fun i hi => .trans (.single hi) (h i hi)

lemma Equiv.sum (h : ∀ i ∈ s, (f i).Equiv (g i)) :
    (∑ i ∈ s, f i).Equiv (∑ i ∈ s, g i) := by
  rw [Equiv, run_sum, run_sum]
  exact Finset.prod_congr rfl fun i hi => (h i hi).eq

lemma Pays.pick (h : A.Pays (∑ i ∈ s, f i) t) {i : ι} (hi : i ∈ s) :
    A.Pays (f i) t := h.gives (.single hi)

lemma Pays.collect (h : ∀ i ∈ s, A.Pays (f i) (u i)) :
    A.Pays (∑ i ∈ s, f i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Gives.zero.pays
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact .join (h _ (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Pays.sum (h : ∀ i ∈ s, (f i).Pays (g i) (u i)) :
    (∑ i ∈ s, f i).Pays (∑ i ∈ s, g i) (∑ i ∈ s, u i) :=
  .collect fun i hi => (h i hi).of_gives (.single hi)

end Sum

lemma Gives.pull (h : A.Gives B) (f : β → α) : (A.pull f).Gives (B.pull f) := by
  rw [Gives, run_pull, run_pull]
  exact (Bell.pull p f).monotone' h.le

lemma Pays.pull (h : A.Pays B t) (f : β → α) : (A.pull f).Pays (B.pull f) t := by
  rw [Pays, ← pull_add, run_pull, run_pull, ← Bell.pull_cash p f, ← map_mul]
  exact (Bell.pull p f).monotone' h.le

lemma Equiv.pull (h : A.Equiv B) (f : β → α) : (A.pull f).Equiv (B.pull f) := by
  rw [Equiv, run_pull, run_pull, h.eq]

lemma Gives.shift (h : A.Gives B) (d : Plane) : (A.shift d).Gives (B.shift d) := by
  rw [Gives, run_shift, run_shift]
  exact (Bell.slide d).monotone' h.le

lemma Pays.shift (h : A.Pays B t) (d : Plane) : (A.shift d).Pays (B.shift d) t := by
  have e : Bell.slide d (Bell.cash t : Bell p (α → Cp p)) = Bell.cash t :=
    Bell.move_cash ..
  rw [Pays, ← shift_add, run_shift, run_shift, ← e, ← map_mul]
  exact (Bell.slide d).monotone' h.le

lemma Equiv.shift (h : A.Equiv B) (d : Plane) : (A.shift d).Equiv (B.shift d) := by
  rw [Equiv, run_shift, run_shift, h.eq]

/-! ### Holding rules -/

variable {x : Plane} {X Y : Type} {f : α → X} {g : α → Y}

lemma Gives.record (h : ∀ a b, f a = f b → g a = g b) :
    (hold p x f).Gives (hold p x g) := by
  rw [Gives, run_hold, run_hold]
  exact Bell.record_le p _ h

lemma Equiv.record (h : ∀ a b, f a = f b ↔ g a = g b) :
    (hold p x f).Equiv (hold p x g) := by
  rw [Equiv, run_hold, run_hold]
  exact Bell.record_congr p _ h

lemma hold_const (h : ∀ a b, f a = f b) : (hold p x f).Equiv 0 := by
  rw [Equiv, run_hold, run_zero]
  exact Bell.record_eq_one p _ h

lemma hold_pair (p : Nat.Primes) (x : Plane) (f : α → X) (g : α → Y) :
    (hold p x (fun a => (f a, g a))).Equiv (hold p x f + hold p x g) := by
  rw [Equiv, run_add, run_hold, run_hold, run_hold]
  exact Bell.record_pair p _ _ _

lemma hold_id (h : Function.Injective f) : (hold p x f).Equiv (hold p x id) :=
  .record fun _ _ => h.eq_iff

lemma hold_pi (p : Nat.Primes) (x : Plane)
    {ι : Type} [Fintype ι] {X : ι → Type} (f : α → ∀ i, X i) :
    (hold p x f).Equiv (∑ i, hold p x (fun a => f a i)) := by
  simp only [Equiv, run_sum, run_hold]
  exact Bell.record_pi p _ (fun i a => f a i)


lemma Gives.held (hf : A.Gives (hold p x f)) (h : ∀ a b, f a = f b → g a = g b) :
    A.Gives (hold p x g) := hf.trans (.record h)

lemma Gives.held_pair (hf : A.Gives (hold p x f)) (hg : A.Gives (hold p x g)) :
    A.Gives (hold p x (fun a => (f a, g a))) :=
  (hf.join hg).trans (hold_pair p x f g).given

lemma Gives.held_pi {ι : Type} [Finite ι] {X : ι → Type} {f : α → ∀ i, X i}
    (h : ∀ i, A.Gives (hold p x (fun a => f a i))) :
    A.Gives (hold p x f) := by
  let := Fintype.ofFinite ι
  exact .trans (.collect fun i _ => h i) (hold_pi p x f).given

lemma Gives.held_const (h : ∀ a b, f a = f b) : A.Gives (hold p x f) :=
  .trans .zero (hold_const h).given

end OAI.NumberTheory.BSD.C02.Cart
