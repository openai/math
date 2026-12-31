module

public import Mathlib.SetTheory.Cardinal.Continuum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Link
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.WindowBack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WinSpan

/-!
# Specialization crossing equation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

variable [LimitSpecAPI] [GoodModelAPI]

variable {U : UFrame ℕ} {R S L : Arith} {n : Map S L} {l : ALim U (fun _ => R) n}
variable {m : Map R S} {κ}
variable {δ : Diagonal l.pass m} {b : ReturnFilter m κ}
variable [S.IsDense]

theorem Link.window (big : 𝔠 < κ) {A B : R.Bundle} {X Y x y}
    (hx : Link δ b A X x) (hy : Link δ b B Y y)
    {v : R.Place} (s : Specialization v) [s.Good] (a c)
    (f : Mor (v.reduce a c A.obj) (v.reduce a c B.obj))
    (e : ∀ i, f.push (s.sp a c A (X i)) = s.sp a c B (Y i)) :
    ∀ᶠ r in b.l, f.push (s.sp a c A (x r)) = s.sp a c B (y r) := by
  obtain ⟨X', Xc, Xe⟩ := hx
  obtain ⟨Y', Yc, Ye⟩ := hy
  let w := m.place v
  let h : m.place v = w := rfl
  let br := δ.place h
  obtain ⟨t, good, sp⟩ := LimitSpecAPI.spec br (fun _ => s)
  have eq : (br.mor (δ.bridge A) (δ.bridge B) (fun _ => f)).push
      (t.sp a c (m.bundle A) X') = t.sp a c (m.bundle B) Y' := by
    rw [← sp _ Xc, ← sp _ Yc, ← br.win_push, funext e]
  filter_upwards [Xe, Ye, windowBack b h big A B (δ.carries br h A B f) s t _ _ eq]
    with r x y g
  rwa [← x, ← y]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
