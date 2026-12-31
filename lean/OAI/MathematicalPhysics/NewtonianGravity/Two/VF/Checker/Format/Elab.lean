module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Algorithm
public meta import Lean.Elab.Term

/-!
# Writing fold certificates

Term syntax to save space in the Lean source when specifying
certificates for the fold computation. Writes down the *data*
only: applications (including `Compression.decode`), naturals, bools.
No proofs.

Payload format:

* Ignoring newlines, a stream of naturals. Each is zero or more
  tokens, little endian, then an exclamation mark. Tokens are
  bytes ASCII 35 through 126; first 64 carry six bits each,
  next 16 carry an eight-bit field (value 0 to 15), last 12
  give 12, 18, …, 78 zero bits.
* For polynomials we use the compression format in `Poly`.
  In the header we give the number of groups, then one tuple
  (n, w, levels, metadata) for each group. An individual
  polynomial takes three naturals: zero-based group index, shift,
  compressed data. (If data is 0 we just use 0.)
* After the header, fields as in `cell` (ending before the two
  edges; these get passed separately), `segment` or `bridge` below.
  Hint arrays use only as many entries as needed. Fields are
  flattened (e.g. matrices in row-major order); see
  `cellE`, `segmentE`, `bridgeE` for which use polynomial encoding.

As with the checker itself, intended only for our data. Arbitrary
inputs could lead to e.g. huge bit shifts in the resulting terms.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Format

@[expose] public section

abbrev Seven := State ℕ

def pick {α : Type} (a b c d e f g : α) : Fin 7 → α :=
  fun i ↦
    let k := i.val
    cond (Nat.ble k 2)
      (cond (Nat.beq k 0) a (cond (Nat.beq k 1) b c))
      (cond (Nat.ble k 4)
        (cond (Nat.beq k 3) d e) (cond (Nat.beq k 5) f g))

def vec := pick (α := ℕ)
def rows := pick (α := Seven)

def asHints {b} (h : Seven) : Hints b := fun i ↦ ⟨h (Fin.ofNat 7 i)⟩

def cell (m y : ℕ) (h : Seven) (lower upper : Edge) : Cell :=
  ⟨lower, upper, ⟨m⟩, ⟨y⟩, asHints h⟩

def segment (hi lo : Box) (tail : Bool)
    (dt : ℕ) (rate left right force r defect exp dx h : Seven)
    (p q : Mat ℕ) : Segment :=
  ⟨hi, lo, tail, ⟨dt⟩, (fun i ↦ ⟨rate i⟩), left, right, force, r, defect, exp,
   (fun i ↦ ⟨dx i⟩), asHints h, (fun i j ↦ ⟨p i j⟩), (fun i j ↦ ⟨q i j⟩)⟩

def bridge (m y s : ℕ) (lo : Box)
    (u H du dH : ℕ) (x h : Seven) (b : Mat ℕ) (radius : Seven)
    (flip : Bool) (qL qR sqL sqR sqSlope : ℕ) : Bridge :=
  ⟨m, y, s, lo, ⟨u⟩, ⟨H⟩, du, dH, (fun i ↦ ⟨x i⟩), asHints h,
   (fun i j ↦ ⟨b i j⟩), radius,
   (fun w ↦ if w = .incoming then flip else false),
   ⟨⟨qL⟩, ⟨qR⟩, ⟨sqL⟩, ⟨sqR⟩, ⟨sqSlope⟩⟩⟩

def chunk (x : ℕ) := x >>> 32

def join (k x y : ℕ) := x + (y <<< k)

end

open Lean

public meta section

private def app (n : Name) (args : Array Expr) := mkAppN (.const n []) args

/-! ### Reading -/

private structure Cursor where
  bytes : ByteArray
  pos : Nat := 0
  bases : Array Expr := #[]

private abbrev M := StateT Cursor CoreM

private def many {α} (n : Nat) (read : M α) : M (Array α) := do
  let mut xs := #[]
  for _ in [:n] do
    xs := xs.push (← read)
  return xs

private def tokens : Array (Nat × Nat) :=
  (Array.range 256).map fun c ↦
    let i := c - 35
    if i < 64 then (6, i)
    else if i < 80 then (8, i - 64)
    else (6 * (i - 78), 0)

/-- Read little-endian tokens; return bit count and value.
Divide and conquer to avoid quadratic cost for long numbers. -/
private partial def digits (b : ByteArray) (start len : Nat) : Nat × Nat := Id.run do
  if len > 128 then
    let k := len / 2
    let (m, x) := digits b start k
    let (n, y) := digits b (start + k) (len - k)
    return (m + n, x + (y <<< m))
  let mut m := 0
  let mut x := 0
  let last := start + len - 1
  for i in [:len] do
    let (n, y) := tokens[b[last - i]!.toNat]!
    m := m + n
    x := y + (x <<< n)
  return (m, x)

private def number : M Nat := do
  let c ← get
  let some stop := c.bytes.findIdx? (· == 33) c.pos | throwError "missing delimiter"
  set { c with pos := stop + 1 }
  return (digits c.bytes c.pos (stop - c.pos)).2

private def natE : M Expr := mkRawNatLit <$> number

private def boolE : M Expr := do return toExpr ((← number) != 0)

private def boxE : M Expr := app ``Box.mk <$> many 4 natE

private def vecE : M Expr := app ``vec <$> many 7 natE

/-- Use chunks for more manageable literal sizes; ignored bits
for hash distribution. -/
private partial def chunks (x : Nat) : Expr :=
  let n := x.log2 + 1
  if n ≤ 13200 then
    app ``chunk #[mkRawNatLit ((x <<< 32) + x % 4294967291)]
  else
    let k := n / 2
    app ``join #[mkRawNatLit k, chunks (x &&& ((1 <<< k) - 1)), chunks (x >>> k)]

private def header : M Unit := do
  let bases ← many (← number) do
    let args ← many 3 natE -- n, w, levels
    return app ``Compression.decode (args.push (chunks (← number)))
  modify fun c ↦ { c with bases }

private def polyE : M Expr := do
  let some basis := (← get).bases[(← number)]? | throwError "bad group index"
  let shift ← natE
  let data ← number
  if data == 0 then return mkRawNatLit 0
  return mkApp2 basis shift (chunks data)

private def polys (n : Nat) : M Expr := do
  let xs ← many n polyE
  return app ``vec (xs ++ Array.replicate (7 - n) (mkRawNatLit 0))

private def matrixE : M Expr :=
  app ``rows <$> many 7 (polys 7)

private def cellE : M Expr := do
  return app ``cell #[← polyE, ← polyE, ← polys 7]

private def segmentE : M Expr := do
  let fields := #[← boxE, ← boxE, ← boolE, ← polyE, ← polys 7]
  let radii ← many 6 vecE
  return app ``segment (fields ++ radii ++
    #[← polys 7, ← polys 3, ← matrixE, ← matrixE])

private def bridgeE : M Expr := do
  let dims ← many 3 natE
  let fields := #[← boxE, ← polyE, ← polyE, ← natE, ← natE,
    ← polys 7, ← polys 6, ← matrixE, ← vecE, ← boolE]
  return app ``bridge (dims ++ fields ++ (← many 5 polyE))

private def parse (read : M Expr) (payload : String) : CoreM Expr := do
  let (e, cursor) ← (header *> read).run { bytes := (payload.replace "\n" "").toUTF8 }
  if cursor.pos != cursor.bytes.size then throwError "extra input"
  return e

elab "vf_cell% " payload:str : term => parse cellE payload.getString

elab "vf_segment% " payload:str : term => parse segmentE payload.getString

elab "vf_bridge% " payload:str : term => parse bridgeE payload.getString

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Format
