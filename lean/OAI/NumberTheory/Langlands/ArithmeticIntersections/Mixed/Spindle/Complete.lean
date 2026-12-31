module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Box
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lane

/-!
# Scalar completion, data

`Spindle.complete` provides an emitter tape whose source and source radix agree
definitionally with the spindle. We choose a completion with the desired properties
when possible. The theorem will guarantee existence under hypotheses, by two-prime
offsets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac

variable {R : Arith}

structure Parts (s : Spindle R) where
  S : Box 0.54 → ℝ → R.Bundle
  ev (B w) : Mor (S B w).obj (s.X w).obj
  res (B C w) : Mor (S C w).obj (S B w).obj
  rad (p : Nat.Primes) (B u w) : Mor (S B w).obj (S B u).obj

namespace Parts

variable {s : Spindle R} (d : Parts s) (P : PrimePlaces R) (r : ℝ)

instance : Nonempty (Parts s) :=
  ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0⟩⟩

@[instance_reducible] def lane (B : Box 0.54) : Lane (fun w => (s.X w).obj) :=
  ⟨fun w => (d.S B w).obj, d.ev B, fun p => d.rad p B⟩

@[instance_reducible] def tape : ETape P 0.54 where
  mult := r
  T := s.X
  radT p u w := s.rad w u (Finsupp.single p (w-u))
  S := d.S
  ev := d.ev
  res := d.res
  radS := d.rad
  cross p B C w a b := (d.lane C).cross (d.lane B) (P.place p) a b w

structure Good : Prop where
  laws : (d.tape P r).Laws
  ev {w} (B) : 0 ≤ w → ((d.tape P r).evG B w).range = s.box w B
  deg (B w) {v} : B.mass < v →
    (d.S B w).deg = ((s.X v).d (s.box v B)).toReal - r * B.moment * (w-v)

end Parts

variable (s : Spindle R) (P : PrimePlaces R) (r : ℝ)

@[irreducible] def parts : Parts s :=
  open Classical in
  if h : ∃ d : Parts s, d.Good P r then h.choose else Classical.ofNonempty

/-- Completion to an emitter tape. -/
@[instance_reducible] def complete : ETape P 0.54 := (s.parts P r).tape P r

theorem parts_good (h : ∃ d : Parts s, d.Good P r) : (s.parts P r).Good P r := by
  rw [parts, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
