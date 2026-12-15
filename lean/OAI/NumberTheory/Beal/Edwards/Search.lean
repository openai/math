module

public import OAI.NumberTheory.Beal.Edwards.Form
public import OAI.NumberTheory.Beal.Pair.Sieve
public import OAI.NumberTheory.Beal.IntegerDifference
meta import OAI.NumberTheory.Beal.Tactic.InlineNat

/-!
# Checker for nonexistence of obstructions

See Form for context/credits, Spec for the obstruction specification we target,
and Pair.Sieve for a kernel-friendly bit sieve.

Here just the algorithm. Soundness proof and concrete kernel computation separately,
so this can import little.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards.Search

/-! ## Infrastructure -/

/-- Loop, indices < n. -/
def loop (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun k prev => Bool.rec false prev (p k)) n

/-- Test both signs (skip the second for k = 0). -/
def both (k : ℕ) (p : Diff → Bool) : Bool :=
  p (.nat k) && (k == 0 || p (-Diff.nat k))

/-- Guess of an integer fourth root. First bit search for approximate size via powers
of 16, then monotone Newton iteration. Results always checked, so accuracy is irrelevant
to soundness. -/
def root : ℕ → ℕ :=
  inline_nat [] (fun n =>
    let bit (w x : ℕ) := x + w * (1 - (16 ^ (x+w) - n))
    let log := 0 |> bit 128 |> bit 64 |> bit 32 |> bit 16 |> bit 8 |> bit 4 |> bit 2 |> bit 1
    let step (x : ℕ) := x - (x+3 - n / x^3) / 4
    2^(log+1) |> step |> step |> step |> step |> step |> step |> step |> step |> step |> step)

/-! ## Final tests on recovered forms -/

def eval : Form Diff → Diff → ℕ → Diff × Diff := inline_nat [] Form.eval

lemma eval_eq : eval = Form.eval := by inline_nat_rfl

def slots : List Slot :=
  [.i0, .i1, .i2, .i3, .i4, .i5, .i6, .i7, .i8, .i9, .i10, .i11, .i12]

def content (v : Form Diff) : ℕ :=
  slots.foldr (fun i => Nat.gcd (v.get i).mag) 0

def ht (zy : Diff × Diff) : ℕ := max (zy.1.mag ^ 5) (zy.2.mag ^ 3)

/-- Reject a value if it's degenerate, not primitive, or -(z^5+y^3) cannot be a
positive fourth power. -/
def rejectBody (zy : Diff × Diff) : Bool :=
  let z := zy.1
  let y := zy.2
  let d := (-(z^5 + y^3)).pos
  let r := root d
  z.mag.gcd y.mag != 1 || z.mag == 0 || y.mag == 0 || d == 0 ||
    (!(d.ble (r^4)) && !(((r+1)^4 : ℕ).ble d))

def reject : Diff × Diff → Bool := inline_nat [root] rejectBody
lemma reject_eq : reject = rejectBody := by inline_nat_rfl

/-- Box search after cheap tests. -/
def finish (v : Form Diff) : Bool :=
  let q := ht (eval v 0 1)
  content v != 1 ||
    16*q < ht (eval v (.nat 1) 0) ||
    16*ht (eval v (.nat 1) 1) < q ||
    16*ht (eval v (-Diff.nat 1) 1) < q ||
  loop 51 fun k =>
    let m : Diff := ⟨k,25⟩
    loop 16 fun n =>
      m.mag.gcd n != 1 || reject (eval v m n)

/-! ## Reconstructing from chart data -/

def shear : Form Diff → Diff → Form Diff := inline_nat [] Form.shear
lemma shear_eq : shear = Form.shear := by inline_nat_rfl

/-- Undo scaling by d (when exact). -/
def unscale (v : Form Diff) (d : Diff) : Form Diff :=
  Form.ofFn fun i => (v.get i).quot (d^i.deg)

/-- Shear a chart form and undo scaling. We check exact division on two slots as a
cheap way to prune most of the extraneous candidates. -/
def recover (v : Form Diff) (d k : Diff) : Bool :=
  let w := shear v k
  w.a11.mag % d.mag^11 != 0 ||
  w.a12.mag % d.mag^12 != 0 ||
  finish (unscale w d)

/-! ## z = 0

Write b,c for slots 1 and 2. In this case we must have
1 ≤ b ≤ 300, y = -b², x = b³, |c| ≤ b and 4b ∣ 3c².
Use chart Y to recover the form.
-/

def frameYBody (b : ℕ) : Form Diff :=
  (chartY (.nat (b^3)) (-Diff.nat (b^2)) 0).scale (.nat 2)

def frameY : ℕ → Form Diff := inline_nat [] frameYBody
lemma frameY_eq : frameY = frameYBody := by inline_nat_rfl

def zeroCase (b : ℕ) : Bool :=
  let v := frameY b
  let d := -Diff.nat (2*b^2)
  loop (b+1) fun c =>
    (3*c^2) % (4*b) != 0 ||
    both c fun k => recover v d (-(b • k))

/-! ## z ≠ 0

For each Z₀ = |z|, sieve y' (equal to y if z < 0; -y otherwise) using
Z₀⁵ - y'³ = ±x². Since z ≠ 0, we can recover the form from chart Z and
b (slot 1) alone. Prune b using z*c = y+b² and the bound on |c|.
-/

def frameZ : Diff → Diff → Diff → Form Diff := inline_nat [] chartZ
lemma frameZ_eq : frameZ = chartZ := by inline_nat_rfl

def candidatesBody (x : ℕ) (y z : Diff) : Bool :=
  let v := frameZ (.nat x) y z
  let d := z.mag
  loop ((600+d)/2+1) fun b =>
    let t := (y + Diff.nat (b^2)).mag
    t % d != 0 || !(t.ble (d * (b+2*d))) ||
      both b (recover v z)

def candidates : ℕ → Diff → Diff → Bool :=
  inline_nat [frameZ, loop, both, recover] candidatesBody
lemma candidates_eq : candidates = candidatesBody := by inline_nat_rfl

def test (y z : Diff) : Bool :=
  let a := -(z^5 + y^3)
  let d := a.pos
  let x := root (d^2)
  a.neg != 0 ||
    (x^2 < d && d < (x+1)^2) ||
    (x^2 == d && candidates x y z)

def mods : List ℕ :=
  [32,25,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197]

def mask (z : ℕ) : ℕ :=
  Pair.sift (fun q => Pair.basic 2 3 (max 1 q) 1 90000 180001 (z^5))
    mods (Pair.low 180001)

def bothTests (z t : ℕ) : Bool :=
  let y : Diff := ⟨t,90000⟩
  test y (-Diff.nat z) && test (-y) (.nat z)

def nonzeroCase (z : ℕ) : Bool :=
  Pair.allBits (bothTests z) 18 0 (mask z)

end OAI.NumberTheory.Beal.Edwards.Search
