module

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair

/-! ### Combinators and bit operations -/

-- We often use explicit recursors (and sometimes spell out primitive Nat
-- operations) to get good reduction behavior.
def unionBits (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun a s => Nat.lor (f a) s) n

/-- Low `n` bits set. -/
def low (n : Nat) : Nat :=
  (Nat.shiftLeft 1 n).sub 1

/-- `n` copies of a `q`-bit word, via multiplication by
`1 + 2^q + 2^(2q) + ...`. -/
def copies (q n word : Nat) : Nat :=
  ((low (q*n)).div (low q)).mul word

/-! ### Initial masks -/

/-- Sparse column: one bit (stride `q`) for each signed `i`th-power
residue, repeated for a second period. -/
def dots (i q : Nat) : Nat :=
  let d := unionBits q fun a =>
    let r := (a.pow i).mod q
    let s := (q.sub r).mod q
    Nat.lor (Nat.shiftLeft 1 (r.mul q)) (Nat.shiftLeft 1 (s.mul q))
  d ||| (d <<< (q*q))

/-- Table: bit `z*q+t` (`z,t<q`) if `z - (step*t-bias)^j` is a signed
`i`th power mod `q`. OR shifted copies of the dots column. -/
def table (i j q step bias : Nat) : Nat :=
  unionBits q fun t =>
    let y := (step.mul t).add (q.sub (bias.mod q))
    let r := (y.pow j).mod q
    let shift := ((q.sub r).mul q).sub t
    (dots i q).shiftRight shift

/-- One table row. -/
def row (i j q step bias z : Nat) : Nat :=
  ((table i j q step bias).shiftRight (z.mul q)).land (low q)

/-- Basic mask, covering indices `t < count` on the progression
`step*t-bias`. -/
def basic (i j q step bias count Z : Nat) : Nat :=
  copies q (count/q + 1) (row i j q step bias (Z.mod q))

/-- Intersect an initial set of bits with masks supplied by `f`. -/
def sift {α : Type} (f : α → Nat) : List α → Nat → Nat :=
  List.rec
    (fun m => m)
    (fun q _ next m =>
      Bool.rec (next (m.land (f q))) 0 (m.beq 0))

/-! ### Exact test -/

/-- Guess integer root (checked on use). -/
def bisect (i d : Nat) : Nat → Nat → Nat :=
  Nat.rec
    (fun a => a)
    (fun b next a =>
      let m := a.add (Nat.shiftLeft 1 b)
      next (Bool.rec a m ((m.pow i).ble d)))

/-- Rule out a point individually. -/
def reject (i j Z : Nat) (y : Int) : Bool :=
  let d := ((Z : Int) - y^j).natAbs
  (y.natAbs == 0) || (d == 0) || (Nat.gcd Z y.natAbs != 1) ||
  let a := bisect i d 48 0
  (a^i < d && d < (a+1)^i)

/-- Run `p` on all set bit positions (plus `start`), splitting the set
by binary recursion; also checks that fuel suffices. -/
def allBits (p : Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec
    (fun start m => m.beq 0 || (m.beq 1 && p start))
    (fun b next start m =>
      let width := Nat.shiftLeft 1 b
      m.beq 0 ||
        (next start (m.land (low width)) &&
          next (start.add width) (m.shiftRight width)))

def finish (i j Z : Nat) (read : Nat → Int) : Nat → Bool :=
  allBits (fun t => reject i j Z (read t)) 20 0

/-! ### Direct sieve -/

-- In addition to y=0, remove y=z (irrelevant when checking points with
-- coprime |y| and z, except z=1; we then know Z=y^j=1).
def initial (bias count z : Nat) : Nat :=
  let m := low count
  let rm := (1 <<< bias) ||| (1 <<< (bias+z))
  m &&& (m ^^^ rm)

/-- Search one row on the interval `y = t - bias`, `0 ≤ t < count`. -/
def direct (i j k : Nat) (mods : List Nat) (bias count z : Nat) : Bool :=
  let Z := z^k
  let m := sift (fun q => basic i j (max 1 q) 1 bias count Z) mods (initial bias count z)
  finish i j Z (fun t => (t : Int) - bias) m

end OAI.NumberTheory.Beal.Pair
