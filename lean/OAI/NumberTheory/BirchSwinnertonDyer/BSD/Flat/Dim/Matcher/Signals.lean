module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Matcher.Perm
import Mathlib.Tactic.Linarith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Width
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.HCompose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BitSeen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Matcher certificates

For peeling times we can just charge the cost of verifying a claimed
fixed point (`Honors.feedback`). This is O(log n + 1) per arc, using
a linear-cost computation of all leave-one-out maxima in a fiber.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Dim.Matcher
open Finset

variable {Ω I J A α β : Type} [View α] [View β] {b : ℕ}

private lemma sum_fiber_cards [Fintype A] [Fintype J] [DecidableEq J] (g : A → J) :
    ∑ j, (fiber g j).card = Fintype.card A := by
  simp [fiber, sum_card_fiberwise_eq_card_filter]

private lemma if_pre (x : Ω → α) {p : α → Bool × β × β}
    (th : Thin b β) (w : Wired p) :
    Honors (3*b) x (fun a ↦ if (p a).1 then (p a).2.1 else (p a).2.2) :=
  Honors.pre x w (Honors.ite _ (th.fits _))

private lemma eq_pre [DecidableEq β] (x : Ω → α) {p : α → β × β}
    (th : Thin b β) (w : Wired p) :
    Honors (2*b) x (fun a ↦ decide ((p a).1 = (p a).2)) :=
  Honors.pre x w (Honors.eq (th.fits _))

private lemma max_pre (x : Ω → α) {p q : α → ℕ}
    (wp : Wired p) (wq : Wired q)
    (hp : ∀ ω, p (x ω) < 2^b) (hq : ∀ ω, q (x ω) < 2^b) :
    Honors (64*(b+1)) x (fun a ↦ max (p a) (q a)) :=
  Honors.pre x (wp.pair wq) (Honors.nat_max hp hq)

private lemma map_save {γ : Type} [View γ] {c : ℕ}
    {x : Ω → α} {u : α → β} (h : Honors c x u) {p : α × β → γ} (w : Wired p) :
    Honors c x (fun a ↦ p (a,u a)) :=
  h.both.map w

private lemma wire_if (c : Prop) [Decidable c] {u v : α → β}
    (wu : Wired u) (wv : Wired v) :
    Wired (fun a ↦ if c then u a else v a) := by
  by_cases h : c <;> simp [h,wu,wv]

section LeaveOneOut

variable [DecidableEq A]

private abbrev Args (A : Type) := ℕ × (A → ℕ)

/-- Total max, and all leave-one-out maxima joined with a given outside value. -/
private def loo (s : Finset A) (x : Args A) : Args A :=
  (s.sup x.2, fun a ↦ max x.1 ((s.erase a).sup x.2))

private def before (a : A) (x : Args A) : Args A :=
  (max x.1 (x.2 a), x.2)

private def after (a : A) (y : Args A × Args A) : Args A :=
  (max (y.1.2 a) y.2.1,
   fun c ↦ if c = a then max y.1.1 y.2.1 else y.2.2 c)

private lemma loo_rec (s : Finset A) (a : A) (ha : a ∉ s) (x : Args A) :
    after a (x, loo s (before a x)) = loo (insert a s) x := by
  unfold after loo before
  refine Prod.ext ?_ (funext ?_)
  · dsimp only; rw [sup_insert]
  · intro c
    dsimp only; split
    · subst c; rw [erase_insert ha]
    next h => rw [erase_insert_of_ne (Ne.symm h),sup_insert,max_assoc]

private def FitsArgs (b : ℕ) (x : Args A) : Prop :=
  x.1 < 2^b ∧ ∀ a, x.2 a < 2^b

omit [DecidableEq A] in
private lemma honors_before (a : A) (x : Ω → Args A) (hx : ∀ ω, FitsArgs b (x ω)) :
    Honors (64*(b+1)) x (before a) :=
  (max_pre x Wired.id.fst (Wired.id.snd.app a) (fun ω ↦ (hx ω).1)
    (fun ω ↦ (hx ω).2 a)).pair (.wired x Wired.id.snd)

private lemma honors_after (a : A) (y : Ω → Args A × Args A)
    (hy : ∀ ω, FitsArgs b (y ω).1) (h : ∀ ω, (y ω).2.1 < 2^b) :
    Honors (64*(b+1) + 64*(b+1)) y (after a) :=
  (max_pre y (Wired.id.fst.snd.app a) Wired.id.snd.fst
      (fun ω ↦ (hy ω).2 a) h).pair
    (map_save (max_pre y Wired.id.fst.fst Wired.id.snd.fst (fun ω ↦ (hy ω).1) h)
      (.pi fun c ↦ wire_if (c = a) Wired.id.snd (Wired.id.fst.snd.snd.app c)))

private lemma honors_loo (s : Finset A) (x : Ω → Args A) (hx : ∀ ω, FitsArgs b (x ω)) :
    Honors (s.card * (192*(b+1))) x (loo s) := by
  induction s using Finset.induction generalizing x with
  | empty =>
    rw [card_empty, zero_mul]
    refine (Honors.wired x ((Wired.const 0).pair (.pi fun _ ↦ Wired.id.fst))).congr ?_
    intro; simp [loo]
  | @insert a s ha ih =>
    have fit (ω) : FitsArgs b (before a (x ω)) :=
      ⟨max_lt (hx ω).1 ((hx ω).2 a), (hx ω).2⟩
    have fit' (ω) : (loo s (before a (x ω))).1 < 2^b :=
      (Finset.sup_lt_iff (show (0:ℕ) < _ from Nat.two_pow_pos b)).mpr fun i _ ↦ (hx ω).2 i
    refine (((honors_before a x hx).trans (ih _ fit)).bind
      (honors_after a _ hx fit')).congr (loo_rec s a ha) |>.mono ?_
    rw [card_insert_of_notMem ha, add_mul]
    omega

end LeaveOneOut

private lemma honors_delay [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (g : I × Fin 4 → J) (x : Ω → I → ℕ) (hx : ∀ ω i, x ω i < 2^b) :
    Honors (Fintype.card I * (768*(b+1))) x (delay g) := by
  let arg (t : I → ℕ) : Args (I × Fin 4) := (0, fun a ↦ t a.1)
  have wire : Wired arg := (Wired.const 0).pair (.pi fun a ↦ Wired.id.app a.1)
  have fit (ω) : FitsArgs b (arg (x ω)) := ⟨Nat.two_pow_pos _,fun _ ↦ hx _ _⟩
  have all := Honors.pi (fun j ↦ Honors.pre x wire (honors_loo (fiber g j) _ fit))
  rw [← sum_mul, sum_fiber_cards, Fintype.card_prod, Fintype.card_fin, mul_assoc,
      ← mul_assoc 4] at all
  refine (all.map (.pi fun a ↦ ((Wired.id.app (g a)).snd.app a))).congr ?_
  intro t; funext a; simp [loo,arg,delay]

private lemma honors_nat_if (y : Ω → Bool × ℕ × ℕ)
    (hy : ∀ ω, (y ω).2.1 < 2^b) (hz : ∀ ω, (y ω).2.2 < 2^b) :
    Honors (3*b) y (fun a ↦ if a.1 then a.2.1 else a.2.2) :=
  Honors.ite (x := fun ω ↦ (y ω).2.1) (y := fun ω ↦ (y ω).2.2) (fun ω ↦ (y ω).1)
    (Fits.nat <| by rintro (ω|ω); exact hy ω; exact hz ω)

private lemma honors_min (x : Ω → ℕ × ℕ)
    (hl : ∀ ω, (x ω).1 < 2^b) (hr : ∀ ω, (x ω).2 < 2^b) :
    Honors (67*(b+1)) x (fun a ↦ min a.1 a.2) := by
  have cmp : Honors (64*(b+1)) x (fun a ↦ decide (a.1 ≤ a.2)) := Honors.nat_le hl hr
  refine ((cmp.pair (.id x)).trans (honors_nat_if _ hl hr)).congr ?_ |>.mono (by omega)
  intro a
  by_cases h : a.1 ≤ a.2
  · simp [h]
  · simp [h,min_eq_right (le_of_not_ge h)]

private lemma honors_min4 (x : Ω → Fin 4 → ℕ) (h : ∀ ω i, x ω i < 2^b) :
    Honors (201*(b+1)) x min4 := by
  have H (i j : Fin 4) : Honors (67*(b+1)) x (fun a ↦ min (a i) (a j)) :=
    Honors.pre x ((Wired.id.app i).pair (Wired.id.app j))
      (honors_min _ (fun ω ↦ h ω i) (fun ω ↦ h ω j))
  have lt (i j) (ω) : min (x ω i) (x ω j) < 2^b :=
    lt_of_le_of_lt (min_le_left ..) (h _ _)
  exact (((H 0 1).pair (H 2 3)).trans (honors_min _ (lt 0 1) (lt 2 3))).mono (by omega)

private lemma honors_succ (x : Ω → ℕ) (h : ∀ ω, x ω < 2^b) (one : 1 < 2^b) :
    Honors (64*(b+1)) x (fun a ↦ a + 1) :=
  Honors.pre x (Wired.id.pair (.const 1)) (Honors.nat_add h (fun _ ↦ one))

/-- Compute a deadline given activity and four delays. -/
private def deadline (n : ℕ) (a : Bool × (Fin 4 → ℕ)) : ℕ :=
  if a.1 then min (n+1) (min4 a.2 + 1) else 0

private lemma honors_deadline (n : ℕ) (h : n+2 < 2^b)
    (x : Ω → Bool × (Fin 4 → ℕ)) (hx : ∀ ω i, (x ω).2 i ≤ n+1) :
    Honors (512*(b+1)) x (deadline n) := by
  have nb : n+1 < 2^b := by omega
  have a := Honors.pre x Wired.id.snd
    (honors_min4 _ (fun ω i ↦ (hx ω i).trans_lt nb))
  have le (ω) : min4 (x ω).2 ≤ n+1 := (min4_le_iff ..).mpr ⟨0,hx ω 0⟩
  have add := a.trans (honors_succ _ (fun ω ↦ (le ω).trans_lt nb) (by omega))
  have bound (ω) : min4 (x ω).2 + 1 < 2^b := by have := le ω; omega
  have clamp := ((Honors.const x (n+1)).pair add).trans (honors_min _ (fun _ ↦ nb) bound)
  have inp := (Honors.wired x Wired.id.fst).pair (clamp.pair (.const x 0))
  exact (inp.trans (honors_nat_if _
    (fun _ ↦ (min_le_left ..).trans_lt nb) (fun _ ↦ Nat.two_pow_pos _))).mono (by omega)

section Peel

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (g : I × Fin 4 → J)

omit [DecidableEq I] in
private lemma honors_deadlines (h : Fintype.card I + 2 < 2^b)
    (y : Ω → (I → Bool) × (I × Fin 4 → ℕ))
    (hy : ∀ ω a, (y ω).2 a ≤ Fintype.card I + 1) :
    Honors (Fintype.card I * (512*(b+1))) y
      (fun u i ↦ deadline (Fintype.card I) (u.1 i, fun d ↦ u.2 (i,d))) :=
  Honors.pi_const fun i ↦
    Honors.pre y ((Wired.id.fst.app i).pair (.pi fun d ↦ Wired.id.snd.app (i,d)))
      (honors_deadline _ h _ (fun ω d ↦ hy ω (i,d)))

private lemma honors_tick (h : Fintype.card I + 2 < 2^b)
    (x : Ω → (I → Bool) × (I → ℕ))
    (hx : ∀ ω i, (x ω).2 i ≤ Fintype.card I + 1) :
    Honors (Fintype.card I * (1280*(b+1))) x (fun a ↦ tick g a.1 a.2) := by
  have nb : Fintype.card I + 1 < 2^b := by omega
  have ready := (Honors.wired x Wired.id.fst).pair (Honors.pre x Wired.id.snd
    (honors_delay g _ (fun ω i ↦ (hx ω i).trans_lt nb)))
  exact (ready.trans (honors_deadlines h _ (fun ω a ↦ delay_bound _ (hx ω) a))).mono (by
    rw [zero_add, ← mul_add, ← add_mul])

/-- Verify peeling times as unique fixed point. -/
private lemma honors_peelTime (h : Fintype.card I + 2 < 2^b) (x : Ω → I → Bool) :
    Honors (Fintype.card I * (1280*(b+1))) x (peelTime g) := by
  refine Honors.feedback (HasReadings.pi fun _ ↦ .bool _) ?_
    (fun ω ↦ tick_peelTime g (x ω)) (fun a t ↦ peelTime_unique g a t)
    (honors_tick g h _ (fun ω i ↦ peelTime_bound g (x ω) i))
  refine HasReadings.pi fun i f ↦ ?_
  have le : Fintype.card I + 1 < 2^b := by omega
  obtain ⟨t,_,ht⟩ := f.sees_nat_exists (fun ω ↦ (peelTime_bound g (x ω) i).trans_lt le)
  exact ⟨t,ht⟩

omit [DecidableEq I] in
private lemma honors_marks (x : Ω → (I → ℕ) × (I × Fin 4 → ℕ))
    (ht : ∀ ω i, (x ω).1 i < 2^b)
    (hd : ∀ ω a, (x ω).2 a < 2^b) :
    Honors (Fintype.card I * (256*(b+1))) x
      (fun z i d ↦ decide (z.2 (i,d) < z.1 i)) := by
  refine Honors.pi_const fun i ↦ ?_
  rw [show 256 = Fintype.card (Fin 4)*64 by simp, mul_assoc]
  exact Honors.pi_const fun d ↦
    Honors.pre x ((Wired.id.snd.app (i,d)).pair (Wired.id.fst.app i))
      (Honors.nat_lt (fun ω ↦ hd ω (i,d)) (fun ω ↦ ht ω i))

private lemma honors_available (h : Fintype.card I + 2 < 2^b)
    (x : Ω → I → ℕ) (hx : ∀ ω i, x ω i ≤ Fintype.card I + 1) :
    Honors (Fintype.card I * (1024*(b+1))) x (available g) := by
  have nb : Fintype.card I + 1 < 2^b := by omega
  have ht (ω i) := (hx ω i).trans_lt nb
  exact ((honors_delay g x ht).bind (honors_marks _ ht
    (fun ω a ↦ (delay_bound g (hx ω) a).trans_lt nb))).mono (by rw [← mul_add, ← add_mul])

omit [DecidableEq I] in
private lemma honors_earliest (x : Ω → I → Fin 4 → Bool) :
    Honors (Fintype.card I * 32) x
      (fun y (a : I × Fin 4) ↦ earliest (y a.1) a.2) := by
  have thin : Thin 4 (Fin 4 → Bool) := by
    simpa using Thin.pi (fun _ : Fin 4 ↦ Thin.bool)
  rw [show Fintype.card I * 32 = Fintype.card (I × Fin 4) * (2*4) by simp [mul_assoc]]
  refine Honors.pi_const fun a ↦ ?_
  simp only [earliest_eq]
  exact eq_pre x thin
    ((Wired.pi (fun e ↦ wire_if (e ≤ a.2)
      (((Wired.id (α := I → Fin 4 → Bool)).app a.1).app e) (.const false))).pair
      (.const (fun e ↦ decide (e = a.2))))

private lemma bits_bound (n : ℕ) : n + 2 < 2^(n.log2 + 2) := by
  have h := @Nat.lt_log2_self n
  rw [Nat.pow_succ] at h
  rw [Nat.pow_succ,Nat.pow_succ]
  have := Nat.two_pow_pos n.log2
  omega

private lemma honors_selected (x : Ω → I → Bool) :
    Honors (Fintype.card I * (8192*((Fintype.card I).log2+1))) x (selected g) := by
  have h := bits_bound (Fintype.card I)
  exact (((honors_peelTime g h x).trans
    (honors_available g h _ (fun ω i ↦ peelTime_bound g (x ω) i))).trans
    (honors_earliest _)).mono (by
      rw [← mul_add, ← mul_add]
      exact Nat.mul_le_mul_left _ (by omega))

end Peel

private lemma honors_pick (es : List A) (th : Thin b α)
    (x : Ω → (A → Bool) × (A → α) × α) :
    Honors (es.length * (3*b)) x (fun z ↦ pick z.1 z.2.1 z.2.2 es) := by
  induction es with
  | nil =>
    rw [List.length_nil, zero_mul]
    exact Honors.wired x Wired.id.snd.snd
  | cons a es ih =>
    exact (ih.bind (if_pre _ th
      ((Wired.id.fst.fst.app a).pair
       ((Wired.id.fst.snd.fst.app a).pair Wired.id.snd)))).mono (by
        rw [List.length_cons, add_mul, one_mul])

private lemma honors_move [Fintype A] [Fintype J] [DecidableEq J]
    (src : A → I) (dst : A → J) (th : Thin b α)
    (x : Ω → (A → Bool) × (I → α) × (J → α)) :
    Honors (Fintype.card A * (3*b)) x (fun z ↦ move src dst z.1 z.2.1 z.2.2) := by
  rw [← sum_fiber_cards dst, sum_mul]
  refine Honors.pi fun j ↦ ?_
  rw [← length_toList]
  exact Honors.pre x
    (Wired.id.fst.pair
      ((Wired.pi (fun a ↦ Wired.id.snd.fst.app (src a))).pair (Wired.id.snd.snd.app j)))
    (honors_pick (fiber dst j).toList th _)

private lemma thin_color : Thin 2 Color := Thin.bool.prod Thin.bool

private lemma honors_lit [Fintype I] (x : Ω → I → Color) :
    Honors (Fintype.card I) x lit := by
  rw [← mul_one (Fintype.card I)]
  exact Honors.pi_const fun i ↦
    Honors.pre x (Wired.id.app i) (Honors.binary active _)

/-! ### Local edge switch -/

private lemma honors_accept (e : I × I) (x : Ω → I → Color) :
    Honors 8 x (accept e) :=
  eq_pre x (thin_color.prod thin_color)
    (((Wired.id.app e.1).pair (Wired.id.app e.2)).pair (.const (red,blue)))

variable [DecidableEq I]

private def patch (e : I × I) (z : Bool × (I → α) × (I → α)) (i : I) : α :=
  if z.1 = true ∧ (i = e.1 ∨ i = e.2) then z.2.1 i else z.2.2 i

private lemma honors_patch (e : I × I) (th : Thin b α)
    (x : Ω → Bool × (I → α) × (I → α)) :
    Honors (3*(b+b)) x (patch e) := by
  have ends := if_pre x (th.prod th) (Wired.id.fst.pair
    (((Wired.id.snd.fst.app e.1).pair (Wired.id.snd.fst.app e.2)).pair
     ((Wired.id.snd.snd.app e.1).pair (Wired.id.snd.snd.app e.2))))
  refine (map_save ends (.pi fun i ↦ wire_if (i = e.1) Wired.id.snd.fst
    (wire_if (i = e.2) Wired.id.snd.snd (Wired.id.fst.snd.snd.app i)))).congr ?_
  intro z; funext i
  by_cases h : i = e.1
  · subst i; cases k : z.1 <;> simp [patch,k]
  by_cases h' : i = e.2
  · subst i; cases k : z.1 <;> simp [patch,k,h]
  simp [patch,h,h']

private lemma honors_mute (e : I × I) (x : Ω → I → Color) :
    Honors 20 x (mute e) :=
  ((honors_accept e x).pair (.wired x ((Wired.const (fun _ ↦ blank)).pair Wired.id))).trans
    (honors_patch e thin_color _)

private lemma honors_switch (e : I × I) (th : Thin b α)
    (x : Ω → (I → Color) × (I → α)) :
    Honors (8 + 3*(b+b)) x (fun z i ↦ z.2 (switch e z.1 i)) := by
  refine (((Honors.pre x Wired.id.fst (honors_accept e _)).pair
    (.wired x ((Wired.pi fun i ↦ Wired.id.snd.app (Equiv.swap e.1 e.2 i)).pair
      Wired.id.snd))).trans (honors_patch e th _)).congr ?_
  intro z; funext i
  exact (apply_ite z.2 (Touched e z.1 i) _ _).symm

end BSD.Flat.Dim.Matcher

/-! ## Recursion

We reason for arbitrary payload type of width b (and supplying a default
value for dummies). Charge for the action. The outer theorem will only
ask for Boolean vectors as payloads. -/

namespace BSD.Flat.Dim.Matcher

variable {I J α : Type} [View α] {b k : ℕ}

private abbrev Input (I α : Type) := (I → Color) × (I → α)

private def act (f : Action I) (z : Input I α) : I → α :=
  fun i ↦ z.2 (f z.1 i)

/-- Cost of action on payloads of type α. -/
private def Cost (α : Type) [View α] (f : Action I) (k : ℕ) : Prop :=
  Honors k (fun z : Input I α ↦ z) (act f)

private lemma Cost.mono {f : Action I} (h : Cost α f k) {k' : ℕ} (le : k ≤ k') :
    Cost α f k' := Honors.mono h le

private lemma Cost.greedy [DecidableEq I] {f : Action I}
    (h : Cost α f k) (th : Thin b α) (es : List (I × I)) :
    Cost α (Matcher.greedy f es) (k + es.length * (28+6*b)) := by
  induction es with
  | nil => simpa [Matcher.greedy] using h
  | cons e es ih =>
    let x (z : Input I α) := z
    have permuted := ((Honors.pre x Wired.id.fst (honors_mute e _)).pair
      (Honors.wired _ Wired.id.snd)).full_after ih
    exact (((Honors.wired _ Wired.id.fst).pair permuted).trans
      (honors_switch e th _)).mono (by rw [List.length_cons, add_mul, one_mul]; omega)

section

variable {A : Type} [Fintype A]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private lemma Cost.around {f : Action J} (h : Cost α f k)
    (src : A → I) (dst : A → J) (d : J → α) (th : Thin b α) :
    Honors (k + Fintype.card A * (6+6*b))
      (fun z : Input I α × (A → Bool) ↦ z)
      (fun z ↦ Matcher.around src dst z.2 (f (packed src dst z.2 z.1.1)) z.1.2 d) := by
  let x (z : Input I α × (A → Bool)) := z
  have color := Honors.pre x
    (Wired.id.snd.pair (Wired.id.fst.fst.pair (.const (fun _ : J ↦ blank))))
    (honors_move src dst thin_color _)
  have payload := Honors.pre x (Wired.id.snd.pair (Wired.id.fst.snd.pair (.const d)))
    (honors_move src dst th _)
  have permuted := (color.pair payload).full_after h
  exact ((map_save permuted
    (Wired.id.fst.snd.pair (Wired.id.snd.pair Wired.id.fst.fst.snd))).trans
    (honors_move dst src th _)).mono (by linarith)

private lemma Cost.peel (g : I × Fin 4 → J) {f : Action J} (h : Cost α f k)
    (hf : Sound f) (th : Thin b α) (dum : α) :
    Cost α (viaPeel g f)
      (k + 10000 * Fintype.card I * (b + (Fintype.card I).log2 + 1)) := by
  let x (z : Input I α) := z
  have sel := (Honors.pre x Wired.id.fst (honors_lit _)).trans (honors_selected g _)
  have routed := sel.both.full_after (h.around Prod.fst g (fun _ ↦ dum) th)
  refine (routed.congr ?_).mono ?_
  · intro z; funext i
    exact (viaPeel_act g hf z.1 z.2 _ i).symm
  · rw [Fintype.card_prod, Fintype.card_fin]
    linarith [Nat.zero_le (Fintype.card I * b), Nat.zero_le (Fintype.card I * (Fintype.card I).log2)]

end

private def factor (D : ℕ) := 10000 + 28*D

private lemma budget (D b m n : ℕ) (hm : 0 < m) (mn : 2*m ≤ n) :
    (2*factor D*m*(b+m.log2+1) + 10000*n*(b+n.log2+1)) + D*n*(28+6*b) ≤
      2*factor D*n*(b+n.log2+1) := by
  have ml : m.log2 ≤ n.log2 :=
    Nat.lt_succ_iff.mp ((Nat.log2_lt hm.ne').mpr
      (lt_of_le_of_lt (show m ≤ n by omega) Nat.lt_log2_self))
  have u : 2*factor D*m*(b+m.log2+1) ≤ factor D*n*(b+n.log2+1) := by
    rw [mul_comm 2, mul_assoc _ 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ mn) (by omega)
  have v : D*n*(28+6*b) ≤ D*n*(28*(b+n.log2+1)) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold factor at *
  linarith

private theorem exists_solver :
    ∃ C : ℕ, ∀ (I : Type) [Fintype I],
      ∃ f : Action I, Sound f ∧
        ∀ (α : Type) [View α] (b : ℕ), Thin b α → α →
          Cost α f (C * Fintype.card I * (b + (Fintype.card I).log2 + 1)) := by
  classical
  obtain ⟨D,hD⟩ := exists_connecting
  refine ⟨2*factor D, ?_⟩
  intro I _
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases nt : n ≤ 1
    · refine ⟨_, sound_tiny (hn ▸ nt), fun _ _ _ _ _ ↦ ?_⟩
      exact Honors.mono (Honors.wired (fun z ↦ z) Wired.id.snd) (Nat.zero_le _)
    let J := Fin (n/2)
    have size : Fintype.card J = n/2 := Fintype.card_fin _
    have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨es,len,conn⟩ := hD I
    obtain ⟨g,hg⟩ := exists_peelable (I := I) (J := J) (by omega)
    obtain ⟨f,hf,cost⟩ := ih (Fintype.card J) (by omega) J rfl
    refine ⟨_, greedy_sound (viaPeel_sound g hg hf) conn, ?_⟩
    intro α _ b th dum
    refine (((cost _ b th dum).peel g hf th dum).greedy th es).mono ?_
    rw [len, hn]
    exact budget _ _ _ _ (by omega) (by omega)

/-- Matcher exists, with low cost on Boolean-vector payloads. -/
public theorem exists_matcher :
    ∃ C : ℕ, ∀ (I : Type) [Fintype I], ∃ m : (I → Bool) → (I → Bool) → Equiv.Perm I,
      (∀ a b, Function.Involutive (m a b)) ∧
      (∀ a b : I → Bool, (∑ i, (a i).toNat) = ∑ i, (b i).toNat →
        ∀ i, a i = b (m a b i)) ∧
      (∀ (K : Type) [Fintype K] (Ω : Type) (a b : Ω → I → Bool) (x : Ω → I → K → Bool),
        Honors (C * Fintype.card I * (Fintype.card K + (Fintype.card I).log2 + 1))
          (fun ω ↦ (a ω,b ω,x ω))
          (fun u i ↦ u.2.2 (m u.1 u.2.1 i))) := by
  obtain ⟨C,h⟩ := exists_solver
  refine ⟨C, fun I _ ↦ ?_⟩
  obtain ⟨f,hf,cost⟩ := h I
  let color (a b : I → Bool) (i) : Color := (a i,b i)
  let m (a b) := Function.Involutive.toPerm _ (hf.safe (color a b)).inv
  refine ⟨m, fun a b ↦ (hf.safe (color a b)).inv, ?_, ?_⟩
  · intro a b he i
    exact congrArg Prod.fst (hf.rev (color a b) (balanced_of_sum _ he) i)
  · intro K _ Ω a b x
    have th : Thin (Fintype.card K) (K → Bool) := by
      simpa using Thin.pi (fun _ : K ↦ Thin.bool)
    exact Honors.pre (fun ω ↦ (a ω,b ω,x ω))
      ((Wired.pi fun i ↦ (Wired.id.fst.app i).pair (Wired.id.snd.fst.app i)).pair
        Wired.id.snd.snd)
      (Honors.of_full (cost _ _ th (fun _ ↦ false)) _)

end BSD.Flat.Dim.Matcher

end OAI.NumberTheory.BirchSwinnertonDyer
