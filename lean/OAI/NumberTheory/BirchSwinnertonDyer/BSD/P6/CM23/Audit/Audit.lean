module
public import Mathlib.Algebra.Group.Basic

/-!
Kernel arithmetic for one level-32 modular-symbol sum.
Interpretation in OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/CM23/Symbol.lean; uses direct Nat operations for speed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

namespace Audit

def packed : ℕ := 19827074276358200175534542865

def lookup (i : ℕ) : ℕ := Nat.mod (Nat.div packed (Nat.pow 8 i)) 8

def index (c d : ℕ) : ℕ := Nat.mod (Nat.mul c (Nat.pow d 7)) 32

def edge (c d : ℕ) : ℕ :=
  if Nat.mod d 2 = 1 then lookup (index c d) else Nat.sub 4 (lookup (index d c))

def route : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ => 1) fun n recCall c d =>
    match d with
    | 0 => 2*(n+1) + 1
    | t+1 => let d' := t.succ; Nat.add (edge c d') (recCall d' (Nat.mod c d'))

def digit (p x : ℕ) : ℕ := x ^ (p / 2) % p

def term (x : ℕ) : ℕ :=
  if digit 17 x = 0 ∨ digit 137 x = 0 then 61
  else
    let v := route 30 18632 ((2329+8*x)^271 % 18632)
    if (digit 17 x = 1 ↔ digit 137 x = 1) then v+1 else 121-v

def total : ℕ → ℕ → ℕ :=
  Nat.rec (fun n => if n < 2329 then term n else 0) fun k f n => Nat.add (f n) (f (Nat.add n (2^k)))

theorem value : total 12 0 = 142325 := by decide +kernel

end Audit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
