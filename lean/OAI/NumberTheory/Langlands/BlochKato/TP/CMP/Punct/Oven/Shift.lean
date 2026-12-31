module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Stripe
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Row

/-!
# Moving poles to towers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

open Finset
omit [Stabilizers K]

abbrev plus (A : Finset ℕ) := insert F.z A

variable {F}

theorem Good.perm (h : F.Good A d) : F.Good (F.plus A) d :=
  h.widen (subset_insert ..) (insert_subset F.perm h.sub)

theorem Row.perm (h : F.Row A) : F.plus A ⊆ F.I := insert_subset F.perm h.sub

theorem Row.flag (h : F.Row A) (g : F.Good (F.plus A) d) (hi : i ∈ A) : F.Flag (F.plus A) d i :=
  ⟨g,mem_insert_self ..,mem_insert_of_mem hi,h.ne hi⟩

theorem Row.pair (h : F.Row A) (g : F.Good (F.plus A) d) (hi : i ∈ A) (hj : j ∈ A) (ij : i ≠ j) :
    F.Pair (F.plus A) d i j :=
  ⟨h.flag g hi,h.flag g hj,ij⟩

end Oven

namespace Oven.Stripe
open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} (S : Stripe O)
  {A B : Finset ℕ} {i j k l : ℕ} {a b r t : ℝ} {d e : ℕ → Paint K} {x : F.Y}

theorem keeps_box (g : F.Good A d) : (S.band A).Keeps (F.box A d) := by
  rw [←g.with_perm]
  simpa using S.keeps g.perm (mem_insert_self ..)

theorem keeps_folio (p : F.Row A) (m) : (S.band A).Keeps (F.folio m A) := by
  intro x hx
  obtain ⟨a,u,v⟩ := F.pages hx
  exact F.page_le u (S.keeps_box (p.good _) v)

theorem sharp_folio (p : F.Row A)
    (hx : x ∈ F.folio .laurent A) (hy : S.all.op x = 0) : (S.band A).op x = 0 := by
  obtain ⟨a,_,u⟩ := F.pages hx
  simpa using S.sharp (p.good a).perm (mem_insert_self ..)
    (by rwa [(p.good a).with_perm]) hy

structure Shift (A : Finset ℕ) (d e : ℕ → Paint K) : Prop where
  lo : F.Pass A d
  hi : F.Pass A e
  box ⦃c⦄ : F.Good A c → (S.band A).part (F.box A (c+d)) ≤ (S.band A).part (F.box A (c+e))

theorem shift (l : F.Pass A d) (h : F.Pass A e)
    (g : ∀ ⦃c⦄, F.Good A c → (S.band A).part (F.box A (c+d)) ≤ F.box A (c+e)) : S.Shift A d e :=
  ⟨l,h,fun _ f _ x => ⟨_,g f x,(S.band A).shows x⟩⟩

theorem Shift.refl (l : F.Pass A d) : S.Shift A d d := ⟨l,l,fun _ _ => le_rfl⟩

variable {S}

theorem Shift.add {d' e'} (h : S.Shift A d e) (k : S.Shift A d' e') :
    S.Shift A (d+d') (e+e') := by
  refine ⟨h.lo.add k.lo,h.hi.add k.hi,fun _ f => ?_⟩
  rw [←add_assoc,←add_assoc]
  apply (k.box (f.plus h.lo)).trans
  rw [add_right_comm _ d,add_right_comm _ e]
  exact h.box (f.plus k.hi)

theorem shift_sum (u : Finset ℕ) (d e : ℕ → ℕ → Paint K)
    (g : ∀ i ∈ u, S.Shift A (d i) (e i)) :
    S.Shift A (∑ i ∈ u, d i) (∑ i ∈ u, e i) := by
  induction u using Finset.induction with
  | empty => simpa using Shift.refl S (A := A) pass_zero
  | @insert _ _ hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (g _ (mem_insert_self ..)).add (ih (fun _ h => g _ (mem_insert_of_mem h)))

theorem Shift.cast (h : S.Shift A d e) (p : A ⊆ F.I) (hx : x ∈ F.box A d) :
    (S.band A).op x ∈ F.box A e := by
  have g := h.box (good_zero p)
  rw [zero_add,zero_add] at g
  exact (S.keeps_box (F.of_pass p h.hi)).le (g (Key.mem_part _ hx))

theorem Shift.less (h : S.Shift A d e) {c} (f : F.Pass A c) : S.Shift A (d-c) (e-c) :=
  by rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add (Shift.refl S f.neg)

variable (S)

abbrev lift (A) (a : ℝ) := ∑ i ∈ A, S.post i a

omit [F.Oiled] in
@[simp] theorem lift_zero (A) : S.lift A 0 = 0 := by simp [lift]

variable (p : F.Row A)
include p

theorem lift_pass (a) : F.Pass (F.plus A) (S.lift A a) :=
  F.pass_sum _ _ fun i hi => (S.tile i).post_pass' (p.flag p.zero.perm hi) a

theorem lift_good (a) : F.Good (F.plus A) (S.lift A a) :=
  F.of_pass p.perm (S.lift_pass p a)

private theorem raise_pos (ha : 0 < a) : ∃ r, 0 ≤ r ∧ S.Shift (F.plus A) (F.spray A a) (S.lift A r) := by
  have : ∀ᶠ r in atTop, ∀ i ∈ A, a ≤ r * (S.tile i).ratio (S.tile i).hi :=
    (eventually_all_finset _).mpr fun i _ =>
      (eventually_ge_atTop _).mono fun _ => (div_le_iff₀ ((S.tile i).ratio_pos _)).mp
  obtain ⟨r,g,h⟩ := (this.and (eventually_ge_atTop 0)).exists
  refine ⟨r,h,?_⟩
  rw [F.spray_sum]
  refine shift_sum _ _ _ fun i hi => ?_
  have m := p.flag p.zero.perm hi
  have l := F.nail_pass m.here (p.sub hi) m.ne a
  have u := (S.tile i).post_pass' m r
  apply S.shift l u
  intro c f
  have z := post_low (p.flag ((f.plus l).plus u) hi) h ha (g i hi)
  rw [add_sub_cancel_right,add_right_comm c,add_sub_cancel_right] at z
  exact ((S.keeps_box (f.plus l)).le_part (S.through m.here m.ne)).trans z

theorem lower_post (hr : 0 ≤ r) : ∃ a, 0 ≤ a ∧ S.Shift (F.plus A) (S.lift A r) (F.spray A a) := by
  have : ∀ᶠ a in atTop, ∀ i ∈ A, r * (S.tile i).ratio (S.tile i).lo < a :=
    (eventually_all_finset _).mpr fun _ _ => eventually_gt_atTop _
  obtain ⟨a,g,h⟩ := (this.and (eventually_gt_atTop 0)).exists
  refine ⟨a,h.le,?_⟩
  rw [F.spray_sum]
  refine shift_sum _ _ _ fun i hi => ?_
  have m := p.flag p.zero.perm hi
  have l := (S.tile i).post_pass' m r
  have u := F.nail_pass m.here (p.sub hi) m.ne a
  apply S.shift l u
  intro c f
  have z := post_high (p.flag ((f.plus l).plus u) hi) (S.tile i).refl hr h
    (fun _ hx => lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((S.tile i).ratio_anti hx.1) hr) (g i hi))
  rw [add_sub_cancel_right,add_right_comm c,add_sub_cancel_right] at z
  exact ((S.keeps_box (f.plus l)).le_part (S.through m.here m.ne)).trans z

theorem raise_pole (ha : 0 ≤ a) : ∃ r, 0 ≤ r ∧ S.Shift (F.plus A) (F.spray A a) (S.lift A r) := by
  rcases ha.eq_or_lt with e|h
  · exact ⟨0,le_rfl,by rw [←e,F.spray_zero,lift_zero]; exact Shift.refl _ pass_zero⟩
  exact S.raise_pos p h

theorem hoist (hx : x ∈ F.folio .laurent A) :
    ∃ r, 0 ≤ r ∧ (S.band A).op x ∈ F.box (F.plus A) (S.lift A r) := by
  obtain ⟨a,h,t⟩ := F.pages hx
  obtain ⟨r,hr,z⟩ := S.raise_pole p (Mode.nn h)
  exact ⟨r,hr,by simpa using z.cast p.perm ((p.good a).with_perm.ge t)⟩

omit p in
abbrev perch (A r) := S.pane (F.plus A) (S.lift A r)

theorem perch_folio (m) :
    x ∈ S.all.part (F.folio m A) ↔ ∃ r, m.ok r ∧ x ∈ S.perch A r := by
  cases m with
  | disk =>
    simp only [Mode.ok,exists_eq_left,perch,lift_zero,pane]
    rw [p.zero.with_perm,F.disk_page]
  | laurent =>
    constructor
    · rintro ⟨y,h,rfl⟩
      obtain ⟨r,u,t⟩ := S.hoist p h
      exact ⟨r,u,_,t,Key.through (S.anti p.sub) _⟩
    · rintro ⟨r,u,y,h,rfl⟩
      obtain ⟨a,g,z⟩ := S.lower_post p (Mode.nn u)
      exact ⟨_,F.page_le (show Mode.laurent.ok a from g) ((p.good _).with_perm.le (z.cast p.perm h)),Key.through (S.anti p.perm) _⟩

end Oven.Stripe
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
