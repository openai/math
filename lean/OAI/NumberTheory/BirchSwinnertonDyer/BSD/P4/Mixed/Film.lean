module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate

/-!
# A band in which we develop a mixed seed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Mixed
open P2 Log

/-- Common-cutoff unary words. -/
abbrev UW := WW Unit

abbrev twig (a : Letter) : UW := .atom a ()
abbrev UW.plus (A : Primary) := twig (.plus A)
abbrev UW.minus (A : Primary) := twig (.minus A)

lemma margin_focus (a : UW) (f : Letter → ℝ) (c : ℝ) :
    (a.focus () c).margin f () = (a.focus () 0).margin f () * Real.exp c := by
  induction a using WW.ind <;> simp_all [add_mul]

structure Band where
  x : ℝ
  /-- Log cutoff. -/
  c : ℝ
  /-- Arch height. -/
  h : ℝ
  /-- Right endpoint. -/
  t : ℝ

namespace Band

variable (r : Band) (R : Realization) [R.World] {m n : BSD.Shape}

/-- Left endpoint. -/
abbrev s := -r.h
/-- Pure arch profile. -/
abbrev D := r.h • Pole.H
/-- Word. -/
abbrev w (a : UW) := a.focus () r.c

/-- Slot. -/
abbrev slot := (R.arch r.x r.s r.t).raw

/-- Amplified slot. -/
abbrev roll (m : BSD.Shape) := R.archL r.x m r.s r.t

/-- Integral matrix on the slot. -/
abbrev mat (A : Matrix n m ℤ) : r.roll R m ⟶ r.roll R n :=
  R.archInt r.x r.s r.t A

/-- Crop down to `z`. -/
abbrev crop (m : BSD.Shape) (z : ℝ) := R.cropL r.x m r.s r.t r.s z
/-- Crop up from `z`. -/
abbrev back (m : BSD.Shape) (z : ℝ) := R.cropL r.x m r.s z r.s r.t


open P3

/-- Wire and reading it. -/
abbrev wire := ((R.sWire (realAxis r.x)).obj r.D).raw

abbrev read : r.wire R ⟶ r.slot R :=
  ((Pane.band (.infinite ()) r.s r.t).read (R.sWire (realAxis r.x)) r.D).raw

end Band

/-- A test at a band. -/
structure Test (R : Realization) where
  r : Band
  p : Nat.Primes
  n : ℕ

namespace Test

variable {R : Realization} [R.World] (u : Test R) {a b : BSD.Shape}

abbrev eye := R.eye u.p u.n

abbrev reel (a : BSD.Shape) := u.eye.obj (u.r.roll R a)

abbrev mat (A : Matrix b a ℤ) : u.reel a ⟶ u.reel b :=
  u.eye.map (u.r.mat R A)

abbrev V (X : UW) : Subobject (u.reel X.ι) :=
  R.plate u.r.x (u.r.w X) u.r.D u.r.s u.r.t u.p u.n

abbrev read (a : BSD.Shape) := u.eye.map ((Raw.copies a).map (u.r.read R))

end BSD.P4.Mixed.Test

end OAI.NumberTheory.BirchSwinnertonDyer
