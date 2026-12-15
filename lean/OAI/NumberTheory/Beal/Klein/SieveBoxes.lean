module

public import OAI.NumberTheory.Beal.Klein.SieveCommon
import OAI.NumberTheory.Beal.Tactic.InlineNat

/-!
# Search the boxes

At fixed z, take 201×201 bits for the full (x,y) square; test vanishing
of q(x,y,z) modulo p by a p×p tile. At survivors try extracting a
Solution. See BoxGoal for what this means.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

namespace Boxes

def width := 201
def size := width*width

def coord (i : ℕ) : ℤ := (i : ℤ) - 100

/-! ### Modular sieve -/

def lineSlow (p : ℕ) (A : Form ℕ) (offset y z : ℕ) : ℕ :=
  bits p fun x => A.q ⟨x+offset,y+offset,z⟩ % p == 0

def line : ℕ → Form ℕ → ℕ → ℕ → ℕ → ℕ :=
  inline_nat [] lineSlow

theorem line_eq : line = lineSlow := by inline_nat_rfl

def plane (p : ℕ) (A : Form ℤ) (z : ℤ) : ℕ :=
  memo (fun r =>
    let block := unionBits p fun j =>
      let row := line p (A.map (residue p)) (residue p (-100)) j r
      (tile p width row) <<< (width*j)
    tile (width*p) size block)
    (residue p z)

def sieve (A : Form ℤ) (z : ℤ) : ℕ :=
  sift (fun p => plane (max 1 p) A z) [5,7,11,13,17] (low size)

/-! ### Exact test -/

/-- If divisible with nonzero quotient, provide this quotient. -/
def ifQuot (x d : ℤ) (k : ℤ → Bool) : Bool :=
  (d != 0) && (x == 0 || x % d != 0 || k (x/d))

def reject (b : Box) (P : Vec ℤ) : Bool :=
  (b.d % P.content != 0) ||
  (b.A.q P != 0) ||
  ifQuot (b.A.h P * b.d ^ 2) (b.g ^ 3) fun z =>
    ifQuot (b.A.t9 P * b.d ^ 6) (9 * b.g ^ 8) fun v =>
      ifPower 4 96 (z^7 - v^3) fun u =>
        u == 0 || u.gcd v.natAbs != 1

/-! ### Run -/

def checkPlane (b : Box) (z : ℤ) : Bool :=
  allBits
    (fun i => reject b ⟨coord (i%width), coord (i/width), z⟩)
    16 0 (sieve b.A z)

def check (b : Box) : Bool :=
  loop width fun i => checkPlane b (coord i)

def Run : Prop := tasks check boxes

end Boxes
end OAI.NumberTheory.Beal.Klein.Sieve
