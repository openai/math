module

public import OAI.CategoryTheory.Langlands.GeneratorMap.ProjectiveCover
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# A scaled map on epi generators

Suppose $T$ is an additive assignment on generators and all arrows among them,
scaling rank by fixed $r$. We'll extend it (in `Test.GeneratorExtend`).

Represent an object as quotient of a generator by the range of a map of
generators; assign the cokernel in $B$. A "line" is a map into the object
from a generator by composing a map (of generators) with the quotient.
Here we show $T$ extends to these lines, scaling rank. This uses
preservation of order on ranges (by refinement) and sums of ranges
(because $T$ is additive).
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.GeneratorMap

open NumberTheory.Langlands

open Mor
open scoped Ac

variable {A B : Ac} [Abel A] [Abel B] [Measured A] [Measured B]
variable {ι : Type*} {P : ι → A} {T : GeneratorMap P B} {r : ℝ}

structure Test (T : GeneratorMap P B) (r : ℝ) : Prop where
  cover : EpiGenerates P
  rk {i j} (f : Mor (P i) (P j)) : (len B).rk (T.map f) = r * (len A).rk f

variable (h : Test T r)
variable {i j k : ι}

namespace Test

include h

theorem size (i) : len B (T.obj i) = r * len A (P i) := by
  simpa only [map_aid, Length.rk_aid] using h.rk (aid (P i))

theorem epic {f : Mor (P i) (P j)} (e : f.Epic) : (T.map f).Epic :=
  (len_faithful B).epic_of_rk (by rw [h.rk, h.size, (len A).rk_epic e])

theorem le {a : Mor (P i) (P k)} {b : Mor (P j) (P k)} (e : a.range ≤ b.range) :
    (T.map a).range ≤ (T.map b).range := by
  obtain ⟨c, hc⟩ := b.range.incl_monic.exists_lift a (by simpa using e)
  obtain ⟨_, s, t, hs, k⟩ := h.cover.refine c b.factor_epic
  have key : s ≫ₐ a = t ≫ₐ b := by
    rw [← hc, ← seq_assoc, k, seq_assoc, factor_incl]
  rw [← (h.epic hs).range_seq, ← T.map_seq, key, T.map_seq]
  exact range_seq_le ..

theorem sup (a : Mor (P i) (P k)) (b : Mor (P j) (P k)) :
    (len B).sb ((T.map a).range ⊔ (T.map b).range) =
      r * (len A).sb (a.range ⊔ b.range) := by
  obtain ⟨n, p, hp⟩ := h.cover (bip (P i) (P j))
  let c := p ≫ₐ bip.desc a b
  have e : c.range = a.range ⊔ b.range := (hp.range_seq _).trans (bip.range_desc ..)
  have s : (T.map a).range ⊔ (T.map b).range = (T.map c).range := by
    refine le_antisymm (sup_le (h.le (by rw [e]; exact le_sup_left))
      (h.le (by rw [e]; exact le_sup_right))) ?_
    have split : c = ((p ≫ₐ bip.fst) ≫ₐ a) + ((p ≫ₐ bip.snd) ≫ₐ b) := by
      rw [← bip.lift_desc, bip.lift_eta]
    rw [split, map_add, T.map_seq, T.map_seq, ← bip.lift_desc, ← bip.range_desc]
    exact range_seq_le ..
  rw [s, ← e]
  exact h.rk c

end Test

structure Chart (T : GeneratorMap P B) (X : A) where
  i : ι
  p : Mor (P i) X
  epi : p.Epic
  obj : B
  q : Mor (T.obj i) obj
  epi' : q.Epic
  rel : ∃ j, ∃ k : Mor (P j) (P i), ExactA k p ∧ ExactA (T.map k) q

namespace Test

include h in
theorem chart (X : A) : Nonempty (Chart T X) := by
  obtain ⟨i, p, hp⟩ := h.cover X
  obtain ⟨j, k, e⟩ := h.cover.rel p
  exact ⟨⟨i, p, hp, _, _, (T.map k).range.proj_epic, j, k, e, (T.map k).exact_range⟩⟩

private theorem formula {X Y Z V : A} (a : Mor X Y) {b : Mor V Y} {p : Mor Y Z}
    (k : ExactA b p) :
    (len A).rk (a ≫ₐ p) = (len A).sb (a.range ⊔ b.range) - (len A).rk b := by
  have e := (len A).rk_seq_add a p
  rw [← k.range] at e
  have t := (len A).modular a.range b.range
  unfold Length.rk at *
  -- rearrange
  rw [← e] at t
  rw [add_right_comm _ ((len A).sb (a.range ⊓ b.range)) ((len A).sb b.range)] at t
  exact eq_sub_of_add_eq (add_right_cancel t.symm)

variable {X : A} (x : Chart T X)
include h

theorem line (a : Mor (P j) (P x.i)) :
    (len B).rk (T.map a ≫ₐ x.q) = r * (len A).rk (a ≫ₐ x.p) := by
  obtain ⟨_, k, e, g⟩ := x.rel
  rw [formula _ g, formula _ e, h.sup, h.rk, mul_sub]

theorem len_obj : len B x.obj = r * len A X := by
  simpa only [T.map_aid, aid_seq, (len B).rk_epic x.epi', (len A).rk_epic x.epi]
    using h.line x (aid _)

theorem zero {a : Mor (P j) (P x.i)} (e : a ≫ₐ x.p = 0) :
    T.map a ≫ₐ x.q = 0 := by
  rw [← (len_faithful B).rk_eq_zero, h.line, e, Length.rk_zero, mul_zero]

theorem equal {a b : Mor (P j) (P x.i)} (e : a ≫ₐ x.p = b ≫ₐ x.p) :
    T.map a ≫ₐ x.q = T.map b ≫ₐ x.q := by
  have k := h.zero x (a := a-b) (by rw [sub_seq, e, sub_self])
  rw [← sub_add_cancel a b, map_add, add_seq, k, zero_add]

theorem exact {a : Mor (P j) (P x.i)} {b : Mor (P k) (P j)}
    (e : ExactA b (a ≫ₐ x.p)) : ExactA (T.map b) (T.map a ≫ₐ x.q) := by
  apply (len_faithful B).exact_of_rk_add
  · rw [← seq_assoc, ← T.map_seq]
    exact h.zero _ (by rw [seq_assoc, e.seq_eq_zero])
  rw [h.line, h.rk, ← mul_add, (len A).rk_add e, h.size]

end Test
end OAI.CategoryTheory.Langlands.GeneratorMap
