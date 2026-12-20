module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall
public import OAI.NumberTheory.BSD.RADCOM.C15.Brkt

/-!
# Comparison and alignment brackets

`d.bracket E i j q r` is the test of thickness r matching low coordinate
with high to the q-th power. In particular
`q = 1` is the ordinary diagonal bracket and
`j = i` is the single-coordinate prime-field test.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult.Coord

variable (d : Coord) (E : Curve)

def bracket (i j q : ℕ) (r : ℚ) : LitMult E :=
  bake (brkt (d.pencil E i) (d.pencil E j ^ q)) r

def brWidth (i j q : ℕ) (r : ℚ) : HMat ℕ :=
  d.width i r + d.width j (r*q)

theorem bracket_apply (i j q r D) :
    d.bracket E i j q r D = brkt (d.pencil E i) (d.pencil E j ^ q) ^ k r D := rfl

theorem bracket_one (i j r) :
    d.bracket E i j 1 r = bake (brkt (d.pencil E i) (d.pencil E j)) r := by
  rw [bracket, pow_one]

theorem brWidth_eq (i j q r) :
    d.brWidth i j q r = r • (d.baseWidth i + q • d.baseWidth j) := by
  rw [brWidth, width_eq, width_eq, smul_add, mul_smul, Nat.cast_smul_eq_nsmul]

theorem brWidth_one (i j r) :
    d.brWidth i j 1 r = d.width i r + d.width j r := by
  rw [brWidth, Nat.cast_one, mul_one]

theorem brWidth_self (i q r) :
    d.brWidth i i q r = d.width i (r*(1+q)) := by
  rw [brWidth, width_eq, width_eq, width_eq, mul_add, mul_one, add_smul]

end OAI.NumberTheory.BSD.RADCOM.LitMult.Coord
