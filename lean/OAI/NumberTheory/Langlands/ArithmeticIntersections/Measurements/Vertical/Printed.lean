module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive

/-!
# Finite stock specification: closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L M : Type}

variable {c : LocalScene p N} {K H : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)}

lemma Program.mono (h : Program c K S) (f : ∀ ⦃Z⦄, K.Open Z → H.Open Z) :
    Program c H S := by
  induction h with
  | nil => exact .nil
  | bit => exact .bit ..
  | step _ h _ _ => exact .step _ (f h) _ _
  | span _ h _ => exact .span _ (f h) _
  | union _ _ ih ik => exact ih.union ik

lemma Program.extend (h : Program c K S) (g : K.Sub H) (hk : K.Good) (hh : H.Good) :
    Program c H S :=
  h.mono fun _ x => x.extend g hk hh

lemma printed_empty : Printed c (Kit.empty (L := L)) := Program.nil

lemma Printed.union (h : Printed c K) (k : Printed c H) (hc : K.Compat H)
    (g : K.Good) (g' : H.Good) :
    Printed c (K.union H) :=
  (Program.extend h Kit.sub_union_left g (g.union g' hc)).union
    (Program.extend k hc.sub_union_right g' (g.union g' hc))

lemma Printed.add (h : Printed c K) (hs : Program c K S) :
    Printed c (K.add S) :=
  (Program.union h hs).mono fun _ x => x
lemma Program.pull (h : Program c K S) (e : M → L) :
    Program c (K.pull e) ((fun a => a.pull e) '' S) := by
  induction h with
  | nil => rw [Set.image_empty]; exact .nil
  | bit => rw [Set.image_singleton]; rw [Offer.pull_record]; exact .bit ..
  | step _ h _ _ =>
    rw [Set.image_singleton]; rw [Offer.pull_step]
    exact .step _ (h.pull e) _ _
  | span _ h _ =>
    rw [pull_full]
    exact .span _ (h.pull e) _
  | union _ _ ih ik => rw [Set.image_union]; exact ih.union ik

lemma Printed.pull (h : Printed c K) (e : M → L) :
    Printed c (K.pull e) :=
  Program.pull h e

lemma Program.rename (h : Program c K S) (hk : K.Good) (e : Equiv.Perm Var) :
    Program c (K.rename e) ((fun a => a.rename e) '' S) := by
  induction h with
  | nil => rw [Set.image_empty]; exact .nil
  | bit => rw [Set.image_singleton]; rw [Offer.rename_record]; exact .bit ..
  | step _ h _ _ =>
    rw [Set.image_singleton]; rw [Offer.rename_step]
    exact .step _ (h.rename hk e) _ _
  | span _ h _ =>
    rw [rename_full]
    exact .span _ (h.rename hk e) _
  | union _ _ ih ik => rw [Set.image_union]; exact ih.union ik

lemma Printed.rename (h : Printed c K) (hk : K.Good) (e : Equiv.Perm Var) :
    Printed c (K.rename e) :=
  Program.rename h hk e

lemma Program.shift (h : Program c K S) (e : ℝ) :
    Program c (K.shift e) ((fun a => a.shift e) '' S) := by
  induction h with
  | nil => rw [Set.image_empty]; exact .nil
  | bit => rw [Set.image_singleton]; rw [Offer.shift_record]; exact .bit ..
  | step _ h _ _ =>
    rw [Set.image_singleton]; rw [Offer.shift_step]
    exact .step _ (h.shift e) _ _
  | span _ h _ =>
    rw [shift_full]
    exact .span _ (h.shift e) _
  | union _ _ ih ik => rw [Set.image_union]; exact ih.union ik

lemma Printed.shift (h : Printed c K) (e : ℝ) :
    Printed c (K.shift e) :=
  Program.shift h e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
