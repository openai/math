module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Test

/-!
# Test closure lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Kaleid

namespace Tape
variable {D : Tube} {T : Tape D} {n : ℕ} {x y : Air D}


lemma mul_left (x) (hy : y ∈ T.grade n) : x*y ∈ T.grade n := by
  simpa using Tape.mul (T.init x) hy

lemma mul_right (hx : x ∈ T.grade n) (y) : x*y ∈ T.grade n := by
  simpa using Tape.mul hx (T.init y)

lemma At.of_mem (h : x ∈ T.grade n) : T.At n x := fun _ => Tape.gate h _ _

lemma At.zero : T.At n 0 := .of_mem (zero_mem _)

lemma At.add (hx : T.At n x) (hy : T.At n y) : T.At n (x+y) :=
  fun d => by rw [map_add]; exact add_mem (hx d) (hy d)

lemma At.neg (hx : T.At n x) : T.At n (-x) :=
  fun d => by rw [map_neg]; exact neg_mem (hx d)

lemma At.sub (hx : T.At n x) (hy : T.At n y) : T.At n (x-y) :=
  fun d => by rw [map_sub]; exact sub_mem (hx d) (hy d)

lemma At.one : T.At n 1 := fun d => by rw [d.op_one]; exact zero_mem _

lemma At.lower {m} (hx : T.At n x) (hm : m ≤ n) : T.At m x := fun d => Tape.lower (hx d) hm

end Tape

namespace Test
variable {O : Type} [CommRing O] {P : Params O} {Ω : Type} (t : Test P Ω)

def hushed : Subring (Ω → O) where
  carrier := {x | t.Quiet x}
  zero_mem' := by change t.level.Hush (t.ev 0); rw [map_zero]; exact fun _ => .zero
  one_mem' := by change t.level.Hush (t.ev 1); rw [map_one]; exact fun _ => .one
  neg_mem' {x} hx n := by rw [map_neg]; exact (hx n).neg
  add_mem' {x y} hx hy n := by rw [map_add]; exact (hx n).add (hy n)
  mul_mem' hx hy := (t.hush _).mpr (t.quiet_mul ((t.hush _).mp hx) ((t.hush _).mp hy))

def sectorial : Subring (Ω → O) :=
  sector.comap t.ev

variable {t} {x y : Ω → O}

lemma quiet_iff : t.Quiet x ↔ x ∈ t.hushed := Iff.rfl

lemma good_iff : t.Good x ↔ x ∈ t.sectorial := Iff.rfl

namespace Quiet

lemma zero : t.Quiet 0 := t.hushed.zero_mem

lemma add (hx : t.Quiet x) (hy : t.Quiet y) : t.Quiet (x+y) := t.hushed.add_mem hx hy

lemma neg (hx : t.Quiet x) : t.Quiet (-x) := t.hushed.neg_mem hx

lemma sub (hx : t.Quiet x) (hy : t.Quiet y) : t.Quiet (x-y) := t.hushed.sub_mem hx hy

lemma mul (hx : t.Quiet x) (hy : t.Quiet y) : t.Quiet (x*y) := t.hushed.mul_mem hx hy

lemma recode (hx : t.Quiet x) (f : O → O) : t.Quiet (fun w => f (x w)) :=
  t.recode_quiet hx f

lemma const (a : O) : t.Quiet (fun _ => a) :=
  recode (t := t) zero (fun _ => a)

lemma smul_nat (hx : t.Quiet x) (n : ℕ) : t.Quiet (n • x) :=
  hx.recode (n • ·)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Ω → O}
    (h : ∀ i ∈ s, t.Quiet (f i)) : t.Quiet (∑ i ∈ s, f i) := by
  change (∑ i ∈ s, f i) ∈ t.hushed
  exact sum_mem h

end Quiet

namespace Good

lemma zero : t.Good 0 := t.sectorial.zero_mem

lemma add (hx : t.Good x) (hy : t.Good y) : t.Good (x+y) := t.sectorial.add_mem hx hy

lemma neg (hx : t.Good x) : t.Good (-x) := t.sectorial.neg_mem hx

lemma sub (hx : t.Good x) (hy : t.Good y) : t.Good (x-y) := t.sectorial.sub_mem hx hy

lemma mul (hx : t.Good x) (hy : t.Good y) : t.Good (x*y) := t.sectorial.mul_mem hx hy

lemma recode (hx : t.Good x) (f : O → O) : t.Good (fun w => f (x w)) :=
  t.recode_sector hx f

lemma const (a : O) : t.Good (fun _ => a) :=
  recode (t := t) zero (fun _ => a)

lemma smul_nat (hx : t.Good x) (n : ℕ) : t.Good (n • x) :=
  hx.recode (n • ·)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Ω → O}
    (h : ∀ i ∈ s, t.Good (f i)) : t.Good (∑ i ∈ s, f i) := by
  change (∑ i ∈ s, f i) ∈ t.sectorial
  exact sum_mem h

end Good

namespace Tagged

variable {a b : ℝ} {n : ℕ}

lemma const (u : O) : t.Tagged a b n (fun _ => u) := by
  intro d _ _
  have h := t.op_scalar d u 1
  rw [mul_one, d.op_one, mul_zero] at h
  rw [h]; exact zero_mem _

lemma zero : t.Tagged a b n 0 := const 0

lemma add (hx : t.Tagged a b n x) (hy : t.Tagged a b n y) : t.Tagged a b n (x+y) := by
  intro d l r
  rw [map_add, map_add]
  exact add_mem (hx d l r) (hy d l r)

lemma sub (hx : t.Tagged a b n x) (hy : t.Tagged a b n y) : t.Tagged a b n (x-y) := by
  intro d l r
  rw [map_sub, map_sub]
  exact sub_mem (hx d l r) (hy d l r)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Ω → O}
    (h : ∀ i ∈ s, t.Tagged a b n (f i)) : t.Tagged a b n (∑ i ∈ s, f i) := by
  intro d l r
  rw [map_sum, map_sum]
  exact sum_mem (fun i hi => h i hi d l r)

lemma const_mul (hx : t.Tagged a b n x) (u : O) :
    t.Tagged a b n ((fun _ : Ω => u) * x) := by
  intro d l r
  rw [map_mul, t.op_scalar]
  exact Tape.mul_left _ (hx d l r)

lemma lower {m} (hx : t.Tagged a b n x) (hm : m ≤ n) :
    t.Tagged a b m x := fun d l r => Tape.lower (hx d l r) hm

lemma shrink {a' b'} (hx : t.Tagged a b n x) (hl : a ≤ a') (hr : b' ≤ b) :
    t.Tagged a' b' n x := fun d l r => hx d (hl.trans_lt l) (r.trans_le hr)

end Tagged

end Test

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
