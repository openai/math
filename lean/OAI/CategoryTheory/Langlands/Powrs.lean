module

public import OAI.NumberTheory.Langlands.Tau
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Linarith

/-!
# Laurent extension by central τ

Construction: an arrow times a real power can be viewed as a germ
of arrows (multiply further by a sufficiently high power).
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Powrs

open NumberTheory.Langlands
open scoped Ac
open Filter

variable {C : Ac} [Tau C] {X Y Z V : C}

namespace Impl

abbrev Space (X Y : C) := Germ (atTop (α := ℝ)) (Mor X Y)

def rep (s : ℝ) (f : Mor X Y) : Space X Y :=
  ↑(fun t : ℝ => tau (t+s) X ≫ₐ f)

lemma rep_add (s) (f g : Mor X Y) :
    rep s (f + g) = rep s f + rep s g := by
  rw [rep, rep, rep, ← Germ.coe_add]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun _ => Mor.seq_add ..

lemma rep_zero (X Y : C) (s) :
    rep s (0 : Mor X Y) = 0 :=
  add_left_cancel (show rep s (0 : Mor X Y) + _ = _ from by rw [add_zero, ← rep_add, add_zero])

lemma rep_shift {s t : ℝ} (h : t ≤ s) (f : Mor X Y) :
    rep s f = rep t (tau (s-t) X ≫ₐ f) := by
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_ge_atTop (-t)] with u hu
  rw [← Mor.seq_assoc, ← tau_add (by linarith : 0 ≤ u+t) (sub_nonneg.mpr h), add_assoc,
    add_sub_cancel]

def Arr (X Y : C) : AddSubgroup (Space X Y) where
  carrier := {z | ∃ s f, rep s f = z}
  zero_mem' := ⟨0, 0, rep_zero ..⟩
  neg_mem' := by
    rintro _ ⟨s,f,rfl⟩
    exact ⟨s, -f, eq_neg_of_add_eq_zero_left (by rw [← rep_add, neg_add_cancel, rep_zero])⟩
  add_mem' := by
    rintro _ _ ⟨s,f,rfl⟩ ⟨t,g,rfl⟩
    rw [rep_shift (min_le_left s t), rep_shift (min_le_right s t), ← rep_add]
    exact ⟨_,_,rfl⟩

def r (s : ℝ) (f : Mor X Y) : Arr X Y :=
  ⟨rep s f, s, f, rfl⟩

lemma r_add (s) (f g : Mor X Y) :
    r s (f + g) = r s f + r s g := Subtype.ext (rep_add ..)

lemma r_zero (X Y : C) (s) : r s (0 : Mor X Y) = 0 :=
  Subtype.ext (rep_zero ..)

lemma r_shift {s t : ℝ} (h : t ≤ s) (f : Mor X Y) :
    r s f = r t (tau (s-t) X ≫ₐ f) := Subtype.ext (rep_shift h f)

lemma r_tilt {u : ℝ} (hu : 0 ≤ u) (s : ℝ) (f : Mor X Y) :
    r (u+s) f = r s (tau u _ ≫ₐ f) := by
  rw [r_shift (by linarith : s ≤ u+s), add_sub_cancel_right]

lemma r_eq {s t : ℝ} {f g : Mor X Y} (h : r s f = r t g) :
    ∃ d, 0 ≤ d+s ∧ 0 ≤ d+t ∧ tau (d+s) X ≫ₐ f = tau (d+t) X ≫ₐ g := by
  have e : rep s f = rep t g := congrArg Subtype.val h
  have he := Germ.coe_eq.mp e
  obtain ⟨d,h1,h2,h3⟩ := ((eventually_ge_atTop (-s)).and ((eventually_ge_atTop (-t)).and he)).exists
  exact ⟨d, by linarith only [h1], by linarith only [h2], h3⟩

lemma respect {s t : ℝ} {f g : Mor X Y} (h : r s f = r t g)
    {s' t' : ℝ} {f' g' : Mor Y Z} (h' : r s' f' = r t' g') :
    r (s+s') (f ≫ₐ f') = r (t+t') (g ≫ₐ g') := by
  trans r (t+s') (g ≫ₐ f')
  · obtain ⟨d,hd1,hd2,e⟩ := r_eq h
    have w u : u + s' = d + u + (s'-d) := by linarith only
    rw [w s, w t, r_tilt hd1, r_tilt hd2, ← Mor.seq_assoc, ← Mor.seq_assoc, e]
  · obtain ⟨d,hd1,hd2,e⟩ := r_eq h'
    have w u : t + u = d + u + (t-d) := by linarith only
    rw [w s', w t', r_tilt hd1, r_tilt hd2,
      ← Mor.seq_assoc, ← Mor.seq_assoc, tau_nat _ g, tau_nat (d+t') g,
      Mor.seq_assoc, Mor.seq_assoc, e]

lemma as_r (a : Arr X Y) : ∃ s f, a = r s f := by
  obtain ⟨s,f,h⟩ := a.property
  exact ⟨s,f,Subtype.ext h.symm⟩

lemma as_pair (a b : Arr X Y) :
    ∃ s f g, a = r s f ∧ b = r s g := by
  obtain ⟨s,f,rfl⟩ := as_r a
  obtain ⟨t,g,rfl⟩ := as_r b
  exact ⟨_, _, _, r_shift (min_le_left s t) _, r_shift (min_le_right s t) _⟩

def seq (a : Arr X Y) (b : Arr Y Z) : Arr X Z :=
  r ((as_r a).choose + (as_r b).choose)
    ((as_r a).choose_spec.choose ≫ₐ (as_r b).choose_spec.choose)

lemma seq_r (s t : ℝ) (f : Mor X Y) (g : Mor Y Z) :
    seq (r s f) (r t g) = r (s+t) (f ≫ₐ g) :=
  respect (as_r _).choose_spec.choose_spec.symm (as_r _).choose_spec.choose_spec.symm

lemma r_seq (f : Mor X Y) (g : Mor Y Z) :
    r 0 (f ≫ₐ g) = seq (r 0 f) (r 0 g) := by
  rw [seq_r, add_zero]

end Impl
open Impl

def cat (C : Ac) [Tau C] : Ac where
  Carrier := C
  Hom X Y := Arr X Y
  id X := r 0 (aid X)
  seq := seq
  id_seq a := by
    obtain ⟨s,f,rfl⟩ := as_r a
    rw [seq_r, zero_add, Mor.aid_seq]
  seq_id a := by
    obtain ⟨s,f,rfl⟩ := as_r a
    rw [seq_r, add_zero, Mor.seq_aid]
  seq_assoc a b c := by
    obtain ⟨s,f,rfl⟩ := as_r a
    obtain ⟨t,g,rfl⟩ := as_r b
    obtain ⟨u,h,rfl⟩ := as_r c
    rw [seq_r, seq_r, seq_r, seq_r, add_assoc, Mor.seq_assoc]
  add_seq a b c := by
    obtain ⟨s,f,g,rfl,rfl⟩ := as_pair a b
    obtain ⟨t,h,rfl⟩ := as_r c
    rw [← r_add, seq_r, seq_r, seq_r, Mor.add_seq, r_add]
  seq_add a b c := by
    obtain ⟨s,f,rfl⟩ := as_r a
    obtain ⟨t,g,h,rfl,rfl⟩ := as_pair b c
    rw [← r_add, seq_r, seq_r, seq_r, Mor.seq_add, r_add]
  zero := 0
  id_zero := by rw [Mor.aid_zero, r_zero]
  plus := bip
  fst := r 0 bip.fst
  snd := r 0 bip.snd
  inl := r 0 bip.inl
  inr := r 0 bip.inr
  inl_fst _ _ := by rw [← r_seq, bip.inl_fst]
  inl_snd _ _ := by rw [← r_seq, bip.inl_snd, r_zero]
  inr_fst _ _ := by rw [← r_seq, bip.inr_fst, r_zero]
  inr_snd _ _ := by rw [← r_seq, bip.inr_snd]
  total _ _ := by rw [← r_seq, ← r_seq, ← r_add, bip.total]

def inCat : AF C (cat C) where
  obj X := X
  map := r 0
  map_aid _ := rfl
  map_add := r_add 0
  map_seq := r_seq

def mono (s : ℝ) (f : Mor X Y) : Mor (inCat X) (inCat Y) := r s f

lemma mono_zero (f : Mor X Y) : mono 0 f = inCat.map f := rfl

lemma mono_seq (s t : ℝ) (f : Mor X Y) (g : Mor Y Z) :
    mono s f ≫ₐ mono t g = mono (s+t) (f ≫ₐ g) := seq_r ..

lemma mono_add (s : ℝ) (f g : Mor X Y) :
    mono s (f + g) = mono s f + mono s g := r_add ..

lemma mono_shift {s t : ℝ} (h : t ≤ s) (f : Mor X Y) :
    mono s f = mono t (tau (s-t) X ≫ₐ f) := r_shift h f

lemma mono_eq {s t : ℝ} {f g : Mor X Y} (h : mono s f = mono t g) :
    ∃ d, 0 ≤ d+s ∧ 0 ≤ d+t ∧ tau (d+s) X ≫ₐ f = tau (d+t) X ≫ₐ g := r_eq h

lemma as_mono (a : Mor (inCat X) (inCat Y)) : ∃ s f, a = mono s f := as_r a

def powr (s : ℝ) (X : cat C) : Mor X X := mono s (aid (show C from X))

lemma powr_zero (X : cat C) : powr 0 X = aid X := rfl

private lemma powr_in (s : ℝ) (X : C) :
    powr s (inCat X) = mono s (aid X) := rfl

lemma powr_add (s t : ℝ) (X : cat C) :
    powr s X ≫ₐ powr t X = powr (s+t) X := by
  suffices ∀ x : C, powr s (inCat x) ≫ₐ powr t (inCat x) = powr (s+t) (inCat x) from this X
  intro x
  rw [powr_in, powr_in, mono_seq, Mor.aid_seq, powr_in]

lemma powr_mono (s t : ℝ) (f : Mor X Y) :
    powr s (inCat X) ≫ₐ mono t f = mono (s+t) f := by
  rw [powr_in, mono_seq, Mor.aid_seq]

lemma powr_inCat (s : ℝ) (f : Mor X Y) :
    powr s (inCat X) ≫ₐ inCat.map f = mono s f := by rw [← mono_zero, powr_mono, add_zero]

lemma powr_nat (s : ℝ) {X Y : cat C} (a : Mor X Y) :
    powr s X ≫ₐ a = a ≫ₐ powr s Y := by
  suffices ∀ {x y : C} (a : Mor (inCat x) (inCat y)),
    powr s (inCat x) ≫ₐ a = a ≫ₐ powr s (inCat y) from this a
  intro x y a
  obtain ⟨t,f,rfl⟩ := as_mono a
  rw [powr_mono, powr_in, mono_seq, Mor.seq_aid, add_comm]

lemma powr_eq {s : ℝ} (hs : 0 ≤ s) (X : C) :
    powr s (inCat X) = inCat.map (tau s X) := by
  rw [powr_in, mono_shift hs, sub_zero, Mor.seq_aid, mono_zero]

end OAI.CategoryTheory.Langlands.Powrs
