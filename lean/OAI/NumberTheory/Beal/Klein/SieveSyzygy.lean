module

public import OAI.NumberTheory.Beal.Klein.SieveCommon
import OAI.NumberTheory.Beal.Tactic.InlineNat

/-!
# Sieve the syzygy

Our small-invariant box contains about 850 million choices of (q,h,t).
At fixed (q,h), we take a row of 262144 bits for the full t range.

* Apply the local masks mod 4,5,9.
* Test whether the syzygy RHS is a square modulo each sieve modulus p.
* Compute integer square roots for any survivors; look up the results
  in the candidate/exception tables.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

namespace Syzygy

def width := 262144

/-- Row index → value of t. -/
def tval (i : ℕ) : ℤ := (i : ℤ) - 163840

/-! ### Local masks -/

def localRow (n k mask : ℕ) (q h : ℤ) : ℕ :=
  memo (fun r =>
    tile k width (bits k fun i => maskTest n k mask q r (tval i)))
    (residue n h)

def initial (q h : ℤ) : ℕ :=
  localRow 4 4 mask4 q h &&& localRow 5 5 mask5 q h &&& localRow 9 3 mask9 q h

/-! ### Square sieve -/

def squares (p : ℕ) : ℕ :=
  unionBits p fun i => 1 <<< (i^2 % p)

/-- Like InvData.rhs, with negation via multiplication by `m`. -/
def poly (m q h t : ℕ) : ℕ :=
  let a := h^7 + 938*h^5*q^3 + 9288*h^3*q^6 + 23328*h*q^9
  let b := 21*h^4*q + m * (612*h^2*q^4 + 3888*q^7)
  let c := 66*h*q^2
  a + (b + m * ((c + t)*t))*t

def cellSlow (p m q h offset : ℕ) : ℕ :=
  bits p fun i =>
    (squares p).testBit (poly m q h (i+offset) % p)

/-- Optimized tile, by inlining. -/
def cell : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  inline_nat [squares] cellSlow

theorem cell_eq : cell = cellSlow := by inline_nat_rfl

def row (p : ℕ) (q h : ℤ) : ℕ :=
  memo (fun r =>
    tile p width (cell p (residue p (-1)) (residue p q) r (residue p (-163840))))
    (residue p h)

def sieve (q h : ℤ) : ℕ :=
  sift (fun p => row (max 1 p) q h)
    [7,11,13,16,17,19,23,25,29,31,37,41,43,47,53] (initial q h)

/-! ### Candidate lookup

Rightmost leaf of each left subtree serves as a pivot. No correctness of
the key order or uniqueness is needed; test for equality at the leaf.
-/

def key (a : InvData ℤ) : ℤ :=
  (a.q*249 + a.h)*width + a.t

def pivot : Tree (InvData ℤ) → ℤ :=
  Tree.rec key (fun _ _ _ r => r)

def lookup (a : InvData ℤ) : Tree (InvData ℤ) → Bool :=
  Tree.rec
    (fun b => decide (a = b))
    (fun l _ left right => if key a ≤ pivot l then left else right)

def known (a : InvData ℤ) : Bool :=
  lookup a candidates || decide (a ∈ exceptions)

/-! ### Run -/

def exactTest (q h t : ℤ) : Bool :=
  ifPower 2 32 (InvData.rhs q h t) fun j =>
    known ⟨q,h,t,j⟩

def checkRow (q h : ℤ) : Bool :=
  allBits (fun i => exactTest q h (tval i)) 18 0 (sieve q h)

def checkQ (k : ℕ) : Bool :=
  loop 249 fun i => checkRow ((k : ℤ) - 6) ((i : ℤ) - 124)

def Run : Prop := tasks checkQ (List.range 13)

end Syzygy
end OAI.NumberTheory.Beal.Klein.Sieve
