module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Layer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
Elementary API for relative programs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L M : Type}


variable {c : LocalScene p N} {K J H : Kit c.s p N L}
variable {B : Set Var} {P : Policy c L} {e : Equiv.Perm Var} {S : Set (Offer c.s p N L)}

lemma Append.of_stock (h : J.stock = K.stock) : Append c K J :=
  ⟨_,Program.nil,by simpa⟩

lemma Append.refl : Append c K K := .of_stock rfl

lemma Append.trans (h : Append c K J) (k : Append c J H)
    (s : J.Sub H) (hj : J.Good) (hh : H.Good) :
    Append c K H := by
  obtain ⟨_,h,a⟩ := h
  obtain ⟨_,k,b⟩ := k
  exact ⟨_,(h.extend s hj hh).union k,by rw [b,a,Set.union_assoc]⟩

lemma Append.printed (h : Append c K J) (s : K.Sub J)
    (hk : K.Good) (hj : J.Good) (p : Printed c K) :
    Printed c J := by
  obtain ⟨_,h,a⟩ := h
  rw [Printed,a]
  exact (Program.extend p s hk hj).union h

lemma Append.add (h : Program c K S) : Append c K (K.add S) :=
  ⟨_,h.mono fun _ x => x, rfl⟩

lemma Append.union_printed (h : Printed c J)
    (hk : K.Good) (hj : J.Good) (hc : K.Compat J) :
    Append c K (K.union J) :=
  ⟨_,Program.extend h hc.sub_union_right hj (hk.union hj hc),rfl⟩

lemma Append.pull (h : Append c K J) (g : M → L) :
    Append c (K.pull g) (J.pull g) :=
  let ⟨_,h,a⟩ := h
  ⟨_,h.pull g,by simp [a,Set.image_union]⟩

lemma Append.rename (h : Append c K J) (hj : J.Good) (e) :
    Append c (K.rename e) (J.rename e) :=
  let ⟨_,h,a⟩ := h
  ⟨_,h.rename hj e,by simp [a,Set.image_union]⟩

lemma Append.union (h : Append c K J) (s : K.Sub H)
    (hh : H.Good) (hj : J.Good) (hc : H.Compat J) :
    Append c H (H.union J) :=
  let ⟨_,h,a⟩ := h
  ⟨_,h.extend hc.sub_union_right hj (hh.union hj hc),
    by rw [Kit.union_stock,a,← Set.union_assoc,Set.union_eq_self_of_subset_right s.stock]⟩

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
