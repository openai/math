module
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Algebra.Group.Pi.Basic

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Multiset

/-- `Splits X Y Z` models a short exact sequence with middle object `X`
and subobject/quotient `Y`, `Z`, in the additive monoid of isomorphism classes. -/
class SplitRel (S : Type*) [AddCommMonoid S] where
  Splits : S → S → S → Prop
  trivial (X Y : S) : Splits (X + Y) X Y
  add {X Y Z X' Y' Z' : S} : Splits X Y Z → Splits X' Y' Z' →
    Splits (X + X') (Y + Y') (Z + Z')

export SplitRel (Splits)

variable {S T : Type*} [AddCommMonoid S] [SplitRel S]
  [AddCommMonoid T] [SplitRel T]

namespace SplitRel.Splits

theorem trivial (X Y : S) : Splits (X + Y) X Y := SplitRel.trivial _ _

theorem add {X Y Z X' Y' Z' : S} (h : Splits X Y Z) (h' : Splits X' Y' Z') :
    Splits (X + X') (Y + Y') (Z + Z') :=
  SplitRel.add h h'

theorem zero : Splits (0 : S) 0 0 := by simpa using trivial (0 : S) 0

theorem nsmul {X Y Z : S} (h : Splits X Y Z) (m : ℕ) :
    Splits (m • X) (m • Y) (m • Z) := by
  induction m with
  | zero => simpa using (@zero S _ _)
  | succ m ih => simpa only [succ_nsmul] using ih.add h

end SplitRel.Splits

/-- A tree of splits from a root to a multiset of leaves. -/
inductive GradesTo : S → Multiset S → Prop
  | nil : GradesTo 0 0
  | single (X) : GradesTo X {X}
  | split {X Y Z t t'} : Splits X Y Z → GradesTo Y t → GradesTo Z t' →
      GradesTo X (t + t')

namespace GradesTo

variable {X Y Z : S} {t t' : Multiset S}

theorem two (h : Splits X Y Z) : GradesTo X ({Y} + {Z}) :=
  .split h (.single Y) (.single Z)

theorem add (h : GradesTo X t) (h' : GradesTo Y t') : GradesTo (X + Y) (t + t') :=
  .split (.trivial _ _) h h'

theorem of_sum (t : Multiset S) : GradesTo t.sum t := by
  induction t using Multiset.induction with
  | empty => simpa only [Multiset.sum_zero] using (nil (S := S))
  | cons X t ih =>
    rw [Multiset.sum_cons, ← singleton_add]
    exact (single X).add ih

theorem nsmul (h : GradesTo X t) (m : ℕ) : GradesTo (m • X) (m • t) := by
  induction m with
  | zero => rw [zero_nsmul, zero_nsmul]; exact nil
  | succ m ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem map (h : GradesTo X t) (f : S → T) (hf : f 0 = 0)
    (hs : ∀ {A B C}, Splits A B C → Splits (f A) (f B) (f C)) :
    GradesTo (f X) (t.map f) := by
  induction h with
  | nil => rw [hf, map_zero]; exact nil
  | single X => rw [map_singleton]; exact single _
  | split h _ _ i j => rw [map_add]; exact split (hs h) i j

end GradesTo

section Pi
variable {ι : Type*} {R : ι → Type*} [∀ i, AddCommMonoid (R i)] [∀ i, SplitRel (R i)]

instance : SplitRel (∀ i, R i) where
  Splits X Y Z := ∀ i, Splits (X i) (Y i) (Z i)
  trivial _ _ _ := .trivial _ _
  add h h' i := (h i).add (h' i)

theorem GradesTo.eval {X : ∀ i, R i} {t} (h : GradesTo X t) (i : ι) :
    GradesTo (X i) (t.map (· i)) :=
  h.map (· i) rfl (fun h => h i)

end Pi

namespace GradesTo
variable {ι : Type*}

private lemma of_map_eq_add {κ : Type*} {t : Multiset ι} {f : ι → κ} {u v : Multiset κ}
    (h : t.map f = u + v) :
    ∃ a b, t = a + b ∧ a.map f = u ∧ b.map f = v := by
  classical
  induction u using Multiset.induction generalizing t with
  | empty => exact ⟨0, t, (zero_add _).symm, map_zero _, by simpa using h⟩
  | cons x u ih =>
    rw [cons_add] at h
    obtain ⟨i, hi, rfl, h'⟩ := (map_eq_cons ..).mpr h
    obtain ⟨a, b, hab, ha, hb⟩ := ih h'
    exact ⟨i ::ₘ a, b, by rw [cons_add, ← hab, cons_erase hi],
      by rw [map_cons, ha], hb⟩

/-- Induct retaining labels for the leaves. -/
lemma induction_map {f : ι → S} {X : S} {t : Multiset ι}
    (h : GradesTo X (t.map f)) (P : S → Multiset ι → Prop)
    (nil : P 0 0)
    (single : ∀ i, P (f i) {i})
    (split : ∀ {A B C u v}, Splits A B C →
      GradesTo B (u.map f) → GradesTo C (v.map f) →
      P B u → P C v → P A (u + v)) :
    P X t := by
  generalize ht : t.map f = r at h
  induction h generalizing t with
  | nil => rw [map_eq_zero.mp ht]; exact nil
  | single X =>
    obtain ⟨i, rfl, rfl⟩ := map_eq_singleton.mp ht
    exact single i
  | split hs hl hr ih jh =>
    obtain ⟨a, b, rfl, rfl, rfl⟩ := of_map_eq_add ht
    exact split hs hl hr (ih rfl) (jh rfl)

end GradesTo
end OAI.NumberTheory.BSD.RADCOM.C11
