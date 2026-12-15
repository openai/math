module

public import OAI.NumberTheory.Beal.Pair.Sieve
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.TwoCubes.Sieve

open Pair

/-- OR over complete blocks covering [0,len). -/
def pool (len : ℕ) (f : ℕ → ℕ) : ℕ :=
  unionBits (len / 32 + 1) fun i =>
    unionBits 32 fun j => f (j.add (Nat.mul 32 i))

structure Modulus where
  p : ℕ
  w : ℕ

namespace Modulus

variable (q : Modulus)

def valid : Bool := 1 ≤ q.p && (q.w^2 + q.w + 1) % q.p == 0

/-- Substitute w for ω. Write r = 1+2w, D = −1 mod p.
Enumerate the targets t ↦ D · 3^(e(n−1)) · t^n. -/
def target (n e t : ℕ) : ℕ :=
  (((q.p - 1) * 3^(e*(n-1))).mul (t.pow n)).mod q.p

def targets (n e : ℕ) : ℕ :=
  pool q.p fun t => Nat.shiftLeft 1 (q.target n e t)

/-- For a solution with (A,B) ≡ (a,b), the following residue
must be one of the targets (take t ≡ 2s). -/
def lhs (n e a b : ℕ) : ℕ :=
  let D := q.p - 1
  let r := 1 + 2*q.w
  let v := b.mul r
  let x := (a.add v).pow n
  let y := (a.add (D.mul v)).pow n
  ((r^e).mul (x.add ((D^e).mul y))).mod q.p

/-- Periodic mask covering candidates k for the free coordinate up to L.
The sparse coordinate is m. -/
def mask (n e L m : ℕ) : ℕ :=
  let word := pool (min (L+1) q.p) fun k =>
    let bit := q.lhs n e (bif e == 0 then m else k) (bif e == 0 then k else m)
    let read := Nat.land 1 ((q.targets n e).shiftRight bit)
    read.shiftLeft k
  copies q.p (L / q.p + 1) (word &&& low q.p)

end Modulus

/-- Test that only diagonal candidates (A=B) can remain after sieving. -/
def checkRow (n e L : ℕ) (qs : List Modulus) (m : ℕ) : Bool :=
  L < m ||
    sift (fun q => q.mask n e L m) qs (low (L+1) ^^^ (1 <<< m)) == 0

def check (n L : ℕ) (qs : List Modulus) : Bool :=
  (4^n * 2^177 ≤ L^(2*n)) &&
  L < n^9 && L < 16^n && qs.all Modulus.valid &&
  [0,1].all fun e =>
    (List.range 9).all fun i =>
      (List.range 15).all fun d =>
        checkRow n e L qs (3^(e*(n-2)) * (n^i * (d+1)^n))

def params : ℕ → ℕ × List Modulus
  | 5 => (425855, [⟨31, 5⟩, ⟨61, 13⟩, ⟨151, 32⟩, ⟨181, 132⟩, ⟨211, 14⟩, ⟨241, 15⟩,
    ⟨271, 28⟩, ⟨331, 31⟩, ⟨421, 20⟩, ⟨541, 129⟩, ⟨571, 109⟩, ⟨601, 24⟩, ⟨631, 43⟩])
  | 7 => (12792, [⟨43, 6⟩, ⟨127, 19⟩, ⟨211, 14⟩, ⟨337, 208⟩, ⟨379, 51⟩, ⟨421, 20⟩, ⟨463, 21⟩])
  | 11 => (529, [⟨67, 37⟩, ⟨199, 106⟩, ⟨331, 31⟩, ⟨397, 34⟩, ⟨463, 21⟩])
  | 13 => (225, [⟨79, 55⟩, ⟨157, 12⟩, ⟨313, 214⟩, ⟨547, 40⟩, ⟨859, 598⟩])
  | 17 => (74, [⟨103, 56⟩, ⟨307, 17⟩, ⟨409, 53⟩, ⟨613, 65⟩])
  | 19 => (51, [⟨229, 134⟩, ⟨457, 323⟩, ⟨571, 109⟩, ⟨1483, 38⟩, ⟨1597, 222⟩])
  | 23 => (29, [⟨139, 96⟩, ⟨277, 160⟩, ⟨691, 437⟩])
  | 29 => (17, [⟨349, 226⟩, ⟨523, 60⟩, ⟨1567, 1031⟩])
  | 31 => (15, [⟨373, 88⟩, ⟨1117, 120⟩, ⟨1303, 95⟩])
  | 37 => (11, [⟨223, 39⟩, ⟨1777, 1147⟩])
  | 41 => (9, [⟨739, 418⟩, ⟨1231, 126⟩])
  | 43 => (9, [⟨1033, 195⟩, ⟨1291, 944⟩])
  | 47 => (8, [⟨283, 44⟩, ⟨1129, 741⟩])
  | 53 => (7, [⟨3181, 440⟩, ⟨3499, 156⟩])
  | 59 => (6, [⟨709, 481⟩, ⟨1063, 719⟩, ⟨2833, 1532⟩])
  | 61 => (6, [⟨367, 83⟩, ⟨733, 425⟩, ⟨1831, 1158⟩])
  | _ => (0, [])

def checks : Bool :=
  (List.range 64).all fun n =>
    !(decide (5 ≤ n ∧ n.Prime)) || check n (params n).1 (params n).2

set_option maxHeartbeats 0 in
theorem verified : checks = true := by decide +kernel

end OAI.NumberTheory.Beal.TwoCubes.Sieve
