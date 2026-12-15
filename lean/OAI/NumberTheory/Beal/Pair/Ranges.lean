module
public import OAI.NumberTheory.Beal.Pair.Wheel

/-!
# Sieve ranges

Define the tasks for the finite verification. The `Run` predicate is
partitioned into many Boolean-test leaves, allowing each test to be
verified in the kernel separately (so memory use stays bounded).

For a fixed pair `(i,j)`, each batch takes `z` in one residue class,
trying all `k`. This allows sharing modulus tables across different k.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair.Ranges

/-! ### Batches -/

/-- Conjunction over start ≤ n < start + 2^depth. -/
def Split (test : Nat → Bool) : Nat → Nat → Prop :=
  Nat.rec
    (fun start => test start = true)
    (fun b next start => next start ∧ next (start + 2^b))

/-- Check `runRow z` if `z^k < limit`, in an arithmetic progression
of length 2^depth. Stop early once the upper bound kicks in. -/
def scan (runRow : Nat → Bool) (k limit stride : Nat) : Nat → Nat → Bool :=
  Nat.rec
    (fun z => limit.ble (z.pow k) || runRow z)
    (fun b next z =>
      limit.ble (z.pow k) ||
        (next z && next (z.add (stride * 2^b))))

/-- Check `runRow k z` for every positive z with z^k below the limit,
for all specified k. Use 2^depth batches. -/
def Batches (runRow : Nat → Nat → Bool) (ks : List Nat) (limit depth : Nat) : Prop :=
  Split
    (fun r => ks.all fun k =>
      -- Check global cutoff z < 2^15.
      limit.ble ((2^15)^k) && scan (runRow k) k limit (2^depth) 15 (r+1))
    depth 0

/-- Conjunction over a list. -/
def Each (l : List Nat) (f : Nat → Prop) : Prop :=
  List.rec True (fun n _ rest => f n ∧ rest) l

/-! ### Direct sieve tuning -/

/-- Sieve moduli chosen based on i. Can be empty if both spacings and
exponents are large and it's easy to test the remaining pairs individually. -/
def mods : Nat → List Nat
  | 3 => [63,13,19,31,37,43,61,67,73,79,97,103,109,127]
  | 4 => [80,17,41,73,89,97,113,137,193,233,241,257,281]
  | 5 => [11,25,31,41,61,71,101,131,151,181,191,211]
  | 7 => [29,43,49,71,113,127,197,211]
  | 11 => [23,67,89,199]
  | 13 => [53,79,131]
  | 17 => [103,137]
  | 19 => [191]
  | 23 => [47]
  | _ => []

def depth (i j : Nat) : Nat :=
  if j == 4 then 5
  else if j == 5 || (i == 3 && j == 7) then 4
  else 0

/-- Direct-sieve task with a fixed pair of exponents. -/
def Job (i j : Nat) (ks : List Nat) (yLimit zLimit : Nat) : Prop :=
  let radius := bisect j yLimit 20 0
  let bias := if j == 4 then 0 else radius
  yLimit.ble ((radius+1)^j) = true ∧
  Batches (fun k => direct i j k (mods i) bias (bias+radius+1))
    ks zLimit (depth i j)

/-! ### Verification goals -/

/-- A list containing the required exponents in [lo,hi], all ≥4:
keep 4, 5, 7, then those not divisible by 2,3,5 or 7. -/
def exps (lo hi : Nat) : List Nat :=
  (List.range (hi+1)).filter fun e =>
    lo ≤ e && (e == 4 || e == 5 || e == 7 ||
      (e % 2 != 0 && e % 3 != 0 && e % 5 != 0 && e % 7 != 0))

/-- The kernel computation, as a tree of goals. The bounds are strict:
|y|^j < yLimit and z^k < zLimit. -/
def Run : Prop :=
  -- i,j,k ≥ 4; bound 74 bits. Exclude k=4 (signature 444).
  (Each (exps 4 73) fun i =>
    Each (exps i 73) fun j =>
      Job i j (exps (max j 5) 73) (2^74) (2^74)) ∧
  -- i=3, j,k ≥ 7; bound 102 bits.
  (Each (exps 7 103) fun j =>
    Job 3 j (exps j 103) (2^102) (2^102)) ∧
  -- i=3, j=5, k ≥ 7; two rectangles, bits (75,102) or (129,99).
  Job 3 5 (exps 7 103) (2^75) (2^102) ∧
  Batches (fun k z => Wheel.check (z^k)) (exps 7 103) (2^99) 8

end OAI.NumberTheory.Beal.Pair.Ranges
