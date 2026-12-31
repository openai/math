module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.System

/-!
# Packed polynomial arithmetic for the Euler fold calculation

Here are definitions on the computational side. They are designed to make the
finite verification practical with ordinary Lean kernel reduction. We need bulk
operations with low overhead: for example, a panel check can involve many polynomial
multiplications and each polynomial may have thousands of coefficients. Big-integer
arithmetic, including logical operations ("SIMD within a register"), is key here.
We write hot-path code using notation for the underlying `Nat` functions.

## Enclosure arithmetic

The analogue of the manuscript's `P` is `Poly`. As there, a polynomial aims to
capture dependence on several parameters; in particular we can check *parametric*
residuals, not just at a single point. Our representation consists of

* a natural number packing signed fixed-point coefficients,
* an absolute error (integer, same units),
* and a status (`bound`). A status above `2^126` denotes failure; otherwise
  the status is used as an upper bound on the sum of absolute values of
  the coefficients (as integers). It's especially cheap to maintain in
  addition.

Only when extracting a guarantee from an enclosure (for instance, to check
a sign or establish regularity) do we have to check for success (`ok`).
`Packed` represents a polynomial *exactly*, no error or status; it is used to specify
input data (see also compression format below).

Semantics and proof layout:

* `Signed`: packing signed integers and manipulating them in bulk.
  Kronecker substitution with slots of `128` bits. `Tensor`:
  multidimensional indexing, correctness of coefficient-array operations
  and alias cost bounds.
* `Eval`: Jet-valued evaluation (`Packed.eval`); error and regularity lemmas.
  A `Jet` is a complex dual number (norm = sum of moduli). The error here
  is pointwise in that algebra, as opposed to over a whole series.
  We use enclosures on the sweep *disk*, so Cauchy estimates give
  derivative bounds too; see `DensitySound`.
* `Enclosure`: the worker relation `Encl v p x` says (roughly) that
  `x` is enclosed by `p` at arguments `v`. Its hypotheses include that the
  arguments have norm ≤1 and the last one is square-zero.
  For input data we can enclose even the value after a tiny shift of the
  last argument, at the cost of one unit of error (`Packed.encl_shift`).
* `Evaluator`: verification of inverse and square root via residuals;
  enclosure evaluation for well-formed formulas, including a simultaneous
  secant construction for two tube states. See `Reg` for the formula
  abstraction (`Code`); `System` gives the actual formulas.

## Directional error charges

We use monomials throughout, not Chebyshev transforms. Like the manuscript
("Error bounds for the certificate") we can multiply with aliasing and use
one-dimensional tails of convolutions for error charges. In our case aliasing
is due to packing (mixed radix for the degree index, no padding).

For example, take a box with just two variables, of lengths `m` and `n`.
A degree `(m+i,j)` generated in full polynomial multiplication
would alias to degree `(i,j+1)` or be dropped in the packed convolution.
With arguments in unit balls, to cover both terms we can charge
twice the magnitude of the coefficient product that generated it. The total
charge due to such first-coordinate overflow thus uses twice a convolution
tail (indices ≥`m`): convolve the first-coordinate marginals of the two
arrays with absolute values. We add such charges over the four ordinary axes of
our box (multiple charges for one term give overestimation, which is fine).
No need to charge for the last (nilpotent) axis: a term with degree ≥2
there gives a true zero and is dropped.

Unlike the manuscript verification, this has no floating point. For example,
the arithmetic can add exactly, while for multiplication we carry out the
packed convolution and round once for each output coefficient. All guards
and error formulas are integer computations; there are no assumed rounding
bounds or range bounds. Operations are designed for actual computation
only at reasonable sizes, e.g., to bound bit shifts and memory usage.

## Arithmetic definitions

In the routines below, descriptions are for intended parameters/ranges
and successful checks; see later files for precise specifications.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

/-- Side lengths of the coefficient tensor. Fastest axis first; `m` and `y` for
mass parameters, `s` for the sweep, `t` for panel time. The slowest axis (`h`)
always has length 2 for the transverse jet. -/
structure Box where
  m : ℕ
  y : ℕ
  s : ℕ
  t : ℕ

/-- Packed signed fixed-point coefficients (scale `2^58`). -/
structure Packed (b : Box) where
  bits : ℕ

/-- A polynomial enclosure. -/
structure Poly (b : Box) where
  bits : ℕ
  err : ℕ
  bound : ℕ

namespace Kronecker

scoped infixl:65 " +ₙ " => Nat.add
scoped infixl:65 " -ₙ " => Nat.sub
scoped infixl:70 " *ₙ " => Nat.mul
scoped infixl:70 " /ₙ " => Nat.div
scoped infixl:70 " %ₙ " => Nat.mod
scoped infixl:55 " ∧ₙ " => Nat.land
scoped infixl:53 " ⊻ₙ " => Nat.xor
scoped infixl:60 " ≪ₙ " => Nat.shiftLeft
scoped infixl:60 " ≫ₙ " => Nat.shiftRight

def prec := 58
def scale := 2 ^ prec

def width := 128
def base (n : ℕ) := 1 ≪ₙ width *ₙ n
def mask (n : ℕ) := base n -ₙ 1
def repeatSlot (n x : ℕ) := x *ₙ (mask n /ₙ mask 1)

def bias := 2 ^ (width - 1)
def productLimit := 2 ^ 126
def tiny := 2 ^ 88

end Kronecker

open Kronecker

def Box.ok (b : Box) : Bool :=
  let good (n : ℕ) := Nat.ble 1 n && Nat.ble n 32
  good b.m && good b.y && good b.s && good b.t

def Box.n₂ (b : Box) := b.m *ₙ b.y
def Box.n₃ (b : Box) := b.n₂ *ₙ b.s
def Box.n₄ (b : Box) := b.n₃ *ₙ b.t
def Box.size (b : Box) := b.n₄ *ₙ 2

namespace Kronecker

/-- Status from a guard and a bound. -/
def guarded (success : Bool) (w : ℕ) := cond success w (productLimit + 1)

/-- Use residues modulo `base n`. We don't in general require canonical
representatives; we mask high bits where needed or for speed. -/
def lo (n x : ℕ) := x ∧ₙ mask n
def negBlock (n x : ℕ) := base n -ₙ lo n x
def mulBlocks (n x y : ℕ) := lo n x *ₙ lo n y

/-- Check that decoded coefficients are small (at most `tiny` in magnitude). -/
def tinySlots (n p : ℕ) :=
  let offset := p +ₙ repeatSlot n tiny
  Nat.beq (offset ∧ₙ repeatSlot n (base 1 - 2 * tiny)) 0

/-- Absolute value slot by slot. `u` has 1 for each negative slot.
Xoring a biased slot with `bias` removes the bias (mod slot base);
xoring with `bias - 1` also complements. -/
def absSlots (n p : ℕ) :=
  let top := repeatSlot n bias
  let z := p +ₙ top
  let u := (top -ₙ (z ∧ₙ top)) ≫ₙ (width - 1)
  ((z ⊻ₙ (top -ₙ u)) +ₙ u) ∧ₙ mask n

/-- Sum of absolute values; must fit (< radix minus one). -/
def normSlots (n p : ℕ) := absSlots n p %ₙ mask 1

/-- Divide coefficients by `2 ^ k` rounding to nearest.
`0 < k ≤ 58`; assumes small coefficients (we use it for sums of absolute
values at most `2^126`). -/
def roundSlots (n k p : ℕ) :=
  let z := p +ₙ repeatSlot n (bias + 2 ^ (k - 1))
  let y := z ∧ₙ repeatSlot n (base 1 - 2 ^ k)
  (y ≫ₙ k) +ₙ (base n -ₙ repeatSlot n (bias ≫ₙ k))

/-! ### Marginals -/

section

variable {α : Type} (leaf : ℕ → α) (join : ℕ → ℕ → α → α → α)

def branch (rec : ℕ → ℕ → α) (start n : ℕ) :=
  cond (Nat.ble 2 n)
    (let k := n /ₙ 2
     let j := n -ₙ k
     join k j (rec start k) (rec (start +ₙ k) j))
    (leaf start)

def treeAux (fuel : ℕ) : ℕ → ℕ → α :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → α) (fun i _ ↦ leaf i)
    (fun _ ↦ branch leaf join) fuel

/-- Balanced tree with leaves 0 through `n-1`, for 1 ≤ n ≤ 32; the first two
arguments of `join` are subtree leaf counts. We use this with structures holding
functions to help share computations independent of the input data. -/
def balance := treeAux leaf join 5 0

end

structure Sums where
  cols : ℕ → ℕ
  rows : ℕ → ℕ

def singleRow : Sums := ⟨fun x ↦ x, fun x ↦ x %ₙ mask 1⟩

def joinSums (stride k _ : ℕ) (f g : Sums) : Sums :=
  let cut := stride *ₙ k
  let l x := x ∧ₙ mask cut
  let r x := x ≫ₙ width *ₙ cut
  ⟨fun x ↦ f.cols (l x) +ₙ g.cols (r x),
   fun x ↦ f.rows (l x) +ₙ (g.rows (r x) ≪ₙ width *ₙ k)⟩

/-- A vector of slots, viewed as a matrix (`stride` columns, `n` rows).
Return column sums and row sums. Nonnegative digits, sum < radix minus one. -/
def sums (stride n : ℕ) := balance (fun _ ↦ singleRow) (joinSums stride) n

structure Margins where
  m : ℕ
  y : ℕ
  s : ℕ
  t : ℕ

/-- Marginals of the coefficient magnitudes. First collapse the last
axis, then take other axes in reverse order. -/
def margins (b : Box) (p : ℕ) : Margins :=
  let t := sums b.n₃ b.t
  let s := sums b.n₂ b.s
  let y := sums b.m b.y
  let v₄ := (sums b.n₄ 2).cols (absSlots b.size p)
  let v₃ := t.cols v₄
  let v₂ := s.cols v₃
  ⟨y.cols v₂, y.rows v₂, s.rows v₃, t.rows v₄⟩

def total (m : Margins) := m.m %ₙ mask 1

/-- Sum of tail of convolution of two marginals. -/
def high (n x y : ℕ) :=
  (x *ₙ y ≫ₙ width *ₙ n) %ₙ mask 1

def highSum (b : Box) (x y : Margins) :=
  high b.m x.m y.m +ₙ high b.y x.y y.y +ₙ high b.s x.s y.s +ₙ high b.t x.t y.t

end Kronecker

/-! ### Enclosure operations -/

variable {b : Box}

/-- Create an enclosure from exact data. -/
def Packed.poly (x : Packed b) : Poly b :=
  ⟨x.bits, 0, guarded (tinySlots b.size x.bits) (b.size *ₙ tiny)⟩

namespace Poly

def center (x : Poly b) : Packed b := ⟨x.bits⟩

def ok (x : Poly b) := Nat.ble x.bound productLimit

/-- Enlarge the error by `e` units. -/
def pad (x : Poly b) (e : ℕ) : Poly b := ⟨x.bits, x.err +ₙ e, x.bound⟩

/-- Upper bound on norm (in units). -/
def mag (x : Poly b) := normSlots b.size x.bits +ₙ x.err

/-- Nonnegative literal in fixed-point units. -/
def lit (n : ℕ) : Poly b := ⟨n, 0, n⟩

def indet (length stride : ℕ) : Poly b :=
  ⟨scale * base stride, 0, guarded (Nat.ble 2 length) scale⟩

def varM : Poly b := indet b.m 1
def varY : Poly b := indet b.y b.m
def varS : Poly b := indet b.s b.n₂
def varT : Poly b := indet b.t b.n₃
def varH : Poly b := indet 2 b.n₄

instance : Zero (Poly b) := ⟨lit 0⟩
instance : One (Poly b) := ⟨lit scale⟩

def add (x y : Poly b) : Poly b :=
  ⟨x.bits +ₙ y.bits, x.err +ₙ y.err, x.bound +ₙ y.bound⟩

def neg (x : Poly b) : Poly b :=
  ⟨negBlock b.size x.bits, x.err, x.bound⟩

def half (x : Poly b) : Poly b :=
  ⟨roundSlots b.size 1 x.bits, (x.err +ₙ 1) /ₙ 2 +ₙ b.n₄, x.bound⟩

/-- Multiply. Error terms:
* Products involving one or both input errors (`cross`)
* Aliasing cost (`2 * highSum`)
* Integer rounding in the error itself
* Half a unit of rounding per output coefficient -/
def mul (x y : Poly b) : Poly b :=
  let m := margins b x.bits
  let n := margins b y.bits
  let cross := x.err *ₙ total n +ₙ y.err *ₙ (total m +ₙ x.err)
  let e := ((cross +ₙ 2 *ₙ highSum b m n) ≫ₙ prec) +ₙ 1 +ₙ b.n₄
  let pass := x.ok && y.ok && Nat.ble (total m *ₙ total n) productLimit
  ⟨roundSlots b.size prec (mulBlocks b.size x.bits y.bits), e, guarded pass tiny⟩

instance : Add (Poly b) := ⟨add⟩
instance : Sub (Poly b) := ⟨fun x y ↦ add x (neg y)⟩
instance : Neg (Poly b) := ⟨neg⟩
instance : Mul (Poly b) := ⟨mul⟩

/-- Lower bound candidate for positive real part (units, truncated at zero). -/
def lower (x : Poly b) :=
  let pos := ((bias +ₙ x.bits) ∧ₙ mask 1) -ₙ bias
  2 *ₙ pos -ₙ x.mag

def pos (x : Poly b) := x.ok && Nat.ble 1 x.lower

/-- Use candidate `y` for a reciprocal, verified via residual. -/
def inv (x : Poly b) (y : Packed b) : Poly b :=
  let c := y.poly
  let r := 1 - x * c
  let d := scale - r.mag
  let e := c.mag * r.mag / d + 1
  ⟨c.bits, e, guarded (r.ok && Nat.ble 1 d) c.bound⟩

/-- Square root verified via residual. Ideally the candidate has real part
at least some `z > 0`, is a unit, and has inverse norm at most `1/z`.
For residual norm bounded by `R < z²` we use the error bound
`z * R / (2 * z² - R)`. -/
def sqrt (x : Poly b) (y : Packed b) : Poly b :=
  let c := y.poly
  let r := x - c * c
  let a := scale * r.mag
  let z := c.lower
  let e := z * a / (2 * (z * z) - a) + 1
  ⟨c.bits, e, guarded (r.ok && Nat.ble (a + 1) (z * z)) c.bound⟩

/-- Hint-dependent evaluator for elementary formulas. -/
@[implicit_reducible] def ops (hints : ℕ → Packed b) : Ops (Poly b) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    half, fun i x ↦ inv x (hints i), fun i x ↦ sqrt x (hints i)⟩

end Poly

/-! ### Secants -/

/-- Simultaneous value and secant evaluation.

This resembles forward AD, but is used as a secant method between two states
enclosed by the same polynomial models. Thus e.g. for the secant of a reciprocal
we multiply by minus a product of *two* reciprocal values, enclosed just as we would
enclose the square. Secant entries are tagged with `none` for sparse zeros.
-/
structure AD (ι : Type) (b : Box) where
  val : Poly b
  slope : ι → Option (Poly b)

namespace AD

variable {ι : Type}

def d (x : AD ι b) (i : ι) := (x.slope i).getD 0

def const (x : Poly b) : AD ι b := ⟨x, fun _ ↦ none⟩

def seed [DecidableEq ι] (x : Poly b) (i : ι) : AD ι b :=
  ⟨x, fun j ↦ if j = i then some 1 else none⟩

def plus : Option (Poly b) → Option (Poly b) → Option (Poly b)
  | none, y => y
  | x, none => x
  | some x, some y => some (x + y)

def add (x y : AD ι b) : AD ι b :=
  ⟨x.val + y.val, fun i ↦ plus (x.slope i) (y.slope i)⟩

def sub (x y : AD ι b) : AD ι b :=
  ⟨x.val - y.val, fun i ↦ plus (x.slope i) ((y.slope i).map (- ·))⟩

def half (x : AD ι b) : AD ι b :=
  ⟨x.val.half, fun i ↦ (x.slope i).map Poly.half⟩

def mul (x y : AD ι b) : AD ι b :=
  ⟨x.val * y.val,
    fun i ↦ plus ((x.slope i).map (y.val * ·)) ((y.slope i).map (x.val * ·))⟩

def inv (x : AD ι b) (h : Packed b) : AD ι b :=
  let y := x.val.inv h
  ⟨y, fun i ↦ (x.slope i).map ((-(y * y)) * ·)⟩

def sqrt (x : AD ι b) (h h' : Packed b) : AD ι b :=
  let y := x.val.sqrt h
  ⟨y, fun i ↦ (x.slope i).map ((y.inv h').half * ·)⟩

@[implicit_reducible] def ops (h h' : ℕ → Packed b) : Ops (AD ι b) :=
  ⟨⟨add⟩, ⟨sub⟩, ⟨mul⟩, ⟨const 0⟩, ⟨const 1⟩, half,
    fun i x ↦ inv x (h i), fun i x ↦ sqrt x (h i) (h' i)⟩

end AD

/-! ### Block operations -/

namespace Kronecker

/-!
More routines on signed coefficient arrays for resizing and linear operations.
A pack for length `n` is used modulo `base n`, storing `∑ i, coeff i * base i`.
In the internal operations here there is no need for a canonical representative.
When dropping low slots we round to nearest (small signed coefficients); when
concatenating, use the centered lift of the low block by the same principle.
-/

def mid (n : ℕ) := base n ≫ₙ 1
def hi (n x : ℕ) := (x +ₙ mid n) ≫ₙ width *ₙ n
def catBlocks (n m x y : ℕ) :=
  lo n (x +ₙ mid n) +ₙ (y ≪ₙ width *ₙ n) +ₙ (base (n +ₙ m) -ₙ mid n)

/-- Operation on arrays of signed coefficients. -/
structure Transform where
  run : ℕ → ℕ

def rowJoin (stride : ℕ) (node : ℕ → ℕ → ℕ → ℕ → ℕ) (k j : ℕ)
    (a b : Transform) : Transform :=
  let split := stride *ₙ k
  ⟨fun x ↦ node k j (a.run (lo split x)) (b.run (hi split x))⟩

/-- Map-reduce on balanced tree of `n` blocks of length `stride`, `1 ≤ n ≤ 32`. -/
def tree (stride : ℕ) (leaf : ℕ → Transform) (node : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  balance leaf (rowJoin stride node)

def catStride (stride n m : ℕ) :=
  catBlocks (stride *ₙ n) (stride *ₙ m)

/-- Apply to both halves (the two h-parts). -/
def both (n m : ℕ) (f : Transform) :=
  tree n (fun _ ↦ f) (catStride m) 2

/-- Differentiate in outer dimension (each h-part separately). -/
def dOuter (stride n : ℕ) :=
  let total := stride *ₙ n
  let weight := tree stride (fun i ↦ ⟨Nat.mul i⟩) (catStride stride) n
  let f x := catBlocks (total -ₙ stride) stride (hi stride (weight.run x)) 0
  (both total total ⟨f⟩).run

/-- Evaluate at endpoint (+1 or -1). -/
def atOuter (stride n : ℕ) (positive : Bool) :=
  let pos : Transform := ⟨fun x ↦ x⟩
  let neg : Transform := ⟨negBlock stride⟩
  let leaf i := cond (positive || Nat.beq (i %ₙ 2) 0) pos neg
  let f := tree stride leaf (fun _ _ ↦ Nat.add) n
  (both (stride *ₙ n) stride f).run

/-- Truncate or pad with zeros. -/
def padTop (fromLen toLen : ℕ) : Transform :=
  cond (Nat.ble toLen fromLen)
    ⟨lo toLen⟩
    ⟨fun x ↦ catBlocks fromLen (toLen -ₙ fromLen) x 0⟩

/-- Resize a list of arrays, given resize operation on one array.
Fast path for unchanged inner dimensions. -/
def resizeOuter (same : Bool) (l l' : ℕ) (f : Transform) (n n' : ℕ) : Transform :=
  cond same (padTop (l *ₙ n) (l' *ₙ n')) <|
    let k := min n n'
    let resize := tree l (fun _ ↦ f) (catStride l') k
    let pad := padTop (l' *ₙ k) (l' *ₙ n')
    ⟨fun x ↦ pad.run (resize.run (lo (l *ₙ k) x))⟩

def resizeBits (b c : Box) :=
  let e := Nat.beq b.m c.m
  let f := e && Nat.beq b.y c.y
  let g := f && Nat.beq b.s c.s
  let m := padTop b.m c.m
  let y := resizeOuter e b.m c.m m b.y c.y
  let s := resizeOuter f b.n₂ c.n₂ y b.s c.s
  let t := resizeOuter g b.n₃ c.n₃ s b.t c.t
  (both b.n₄ c.n₄ t).run

end Kronecker

/-! ### Linear transformations -/

def Box.edge (b : Box) := { b with t := 1 }

def Box.fitsIn (b c : Box) :=
  Nat.ble b.m c.m && Nat.ble b.y c.y && Nat.ble b.s c.s && Nat.ble b.t c.t

/-- Differentiate exact data on `t` axis. -/
def Packed.dt (p : Packed b) : Poly b :=
  ⟨dOuter b.n₃ b.t p.bits, 0, b.t *ₙ p.poly.bound⟩

namespace Poly

/-- Evaluate at ±1 on `t` axis. -/
def edge (p : Poly b) (positive : Bool) : Poly b.edge :=
  ⟨atOuter b.n₃ b.t positive p.bits, p.err, p.bound⟩

/-- Slice by h degree, shifting it to degree zero. -/
def slice (p : Poly b) (second : Bool) : Poly b :=
  let a := b.n₄
  let src := cond second (hi a p.bits) p.bits
  ⟨catBlocks a a src 0, p.err, p.bound⟩

/-- Flip the sign of the `h` argument. -/
def flipH (p : Poly b) : Poly b :=
  let a := b.n₄
  let upper := negBlock a (hi a p.bits)
  ⟨catBlocks a a p.bits upper, p.err, p.bound⟩

/-- Resize (truncate with error charge, or zero pad). -/
def resize (p : Poly b) (c : Box) : Poly c :=
  let q := resizeBits b c p.bits
  let e := cond (b.fitsIn c) p.err (p.mag -ₙ normSlots c.size q)
  ⟨q, e, p.bound⟩

end Poly
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF

/-!
## Density sign checker

Input: polynomial enclosures of data `B, J, G` on the sweep disk.
For each, the first component of the jet models an ordinary value, the second
its transverse derivative. Write `'` for derivative with respect to the
sweep variable and `Δ` for the second component.

The formula matches the simple-zero test in the manuscript
("Locating the fold"), in our coordinates (cf. `ValSpec`),
using the `u` sweep across the board. We check opposite endpoint
signs and strictly negative slope for

  `G' * ΔB - B' * ΔG + du * dH * J^3`

at the ends of and throughout (respectively) the interval `[-1/2,1/2]`.
Bounds on derivatives needed here use
Cauchy's estimate on the difference between actual data and model
polynomial (factors 4/3 and 4 for first and second derivatives).

To prove positive sign, we can subtract the square of an extra input
polynomial. For endpoint tests we can also subtract multiples of the
corresponding linear equation.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Density

variable {b : Box}

/-- Rename the sweep variable from s to t. -/
def sweep {m y s : ℕ} (p : Poly ⟨m, y, s, 1⟩) : Poly ⟨m, y, 1, s⟩ :=
  ⟨p.bits, p.err, p.bound⟩

/-- First derivative enclosure. -/
def first (p : Poly b) := p.center.dt.pad ((4 * p.err + 2) / 3)
/-- Second derivative enclosure. -/
def second (p : Poly b) := p.center.dt.center.dt.pad (4 * p.err)

/-- Success needed for Cauchy estimates and repeated differentiation. -/
def valid (p : Poly b) := p.ok && (first p).ok

def fst (p : Poly b) := p.slice false
def snd (p : Poly b) := p.slice true

def triple (p : Poly b) := p + p + p
def half : Poly b := Poly.lit (Kronecker.scale / 2)

def value (du dH : ℕ) (B J G : Poly b) :=
  let j := fst J
  fst (first G) * snd B - fst (first B) * snd G +
    (Poly.lit du * (j * j)) * (Poly.lit dH * j)

def slope (du dH : ℕ) (B J G : Poly b) :=
  let j := fst J
  (fst (second G) * snd B + fst (first G) * snd (first B)) -
    (fst (second B) * snd G + fst (first B) * snd (first G)) +
    triple ((Poly.lit du * (j * j)) * (Poly.lit dH * fst (first J)))

structure Hints (b : Box) where
  qL : Packed b
  qR : Packed b
  sqL : Packed b
  sqR : Packed b
  sqSlope : Packed b

def positive (p : Poly b) (sq : Packed b) :=
  (p - sq.poly * sq.poly).pos

def checkCore (du dH : ℕ) (B J G : Poly b) (h : Hints b) :=
  let p := value du dH B J G
  valid B && valid J && valid G &&
    positive (p - (Poly.varT + half) * h.qL.poly) h.sqL &&
    positive ((Poly.varT - half) * h.qR.poly - p) h.sqR &&
    positive (-(slope du dH B J G)) h.sqSlope

/-- Check, after renaming to axis `t` to reuse differentiation. -/
def check {m y s : ℕ} (du dH : ℕ) (data : Fin 3 → Poly ⟨m, y, s, 1⟩)
    (h : Hints ⟨m, y, 1, s⟩) :=
  checkCore du dH (sweep (data 0)) (sweep (data 1)) (sweep (data 2)) h

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Density

/-!
## Compression for the Euler fold certificates

To make it practical to store the witnesses (approximate solutions etc.) as Lean
terms, we use a bit-packed format and a kernel-friendly decompression algorithm.
This is just a compact way of specifying integers; there is no requirement for
the correctness of the proof that the algorithm satisfy a particular specification.

A group of polynomials uses one shared bit width per coefficient index.
Coefficients tend to be largest near the low-degree corner, with rapid decay,
so we can use narrower fields (even width zero) in the higher degrees.

Here is the format:

* Use `n` positions with n odd (allow padding). For index
  0 ≤ i < n, write dᵢ for the width used, and cᵢ for the coefficient as an integer.
  Each cᵢ should fit in a signed slot of 128 bits. `shift` is the number of trailing
  zero bits omitted (same for all coefficients of one polynomial), so we actually
  represent `aᵢ = cᵢ / 2^shift`.
* The widths must be less than `w`, chosen from {32,64}; we need `w*n < 2^w`.
  Write m = 8.
* Metadata is the dᵢ in m-bit fields (field 0 least significant,
  no extra high bits); index i uses field ((128/m) * i) % n.
* Data fields are concatenated densely, each using dᵢ bits.
  Store aᵢ signed two's complement (with aᵢ = 0 when dᵢ = 0).
  Concatenate in order of j = ((128/w) * i) % n (j=0 least significant).

For decoding efficiency we first work in smaller numbers, with slots of w bits.
Slot j corresponds to index i as above; the permutation allows final expansion to the
full-size polynomial by a simple repeat-and-mask operation.

The main decoding step (`deposit`) is a parallel bit deposit into the low bits
(dᵢ of them) of each smaller slot; call these the active bits. It's an O(log n)
step butterfly-like network of copies. At step k (counting down) we use a mask
marking positions that need to read from 2^k positions lower. To justify the mask,
fix any active destination bit, ultimately at position p. Write H for the number
of holes (inactive bits) below it. We need this bit to be in position

    q = p - H % 2^k

at the end of step k; so we need mask bit q to equal bit k of H.

We use the hole counts before/after each slot to make the mask. Specifically,
if q itself is in an active position, use the hole count before its slot.
This is also the count of holes below q, which is between H - (p-q)
and H. So bit k of this count is correct. If q is in an inactive position,
use the hole count through the end of that slot. This is also in that interval:
p is active so is in a later slot in this case.

We have `H < w*n`; take minimal `levels` with `2^levels ≥ w*n`, so before the first step
the position is p-H as desired.

As usual this is only meant to be run on well-formed parameters of modest size,
to keep bit shifts and memory usage in bounds.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Compression
open Kronecker

/-- Start with `x`, apply `f i` for i from 0 through n-1. -/
def loop (n x : ℕ) (f : ℕ → ℕ → ℕ) :=
  Nat.rec (motive := fun _ ↦ ℕ) x f n

def pow2 (k : ℕ) := 1 ≪ₙ k
def low (k : ℕ) := pow2 k -ₙ 1
def bitLen (x : ℕ) := Nat.log2 x + 1

/-- Bits in `pick` come from `y`, the rest from `x`. -/
def selectBits (pick x y : ℕ) := x ⊻ₙ (pick ∧ₙ (x ⊻ₙ y))

/-- Spread slots: each new slot (width b) takes one old slot (width a).
Here `a ∣ b`, and this also permutes the slots since we repeat the old number and pick every
(b/a)-th slot (ratio coprime to `n`). -/
def spread (n a b x : ℕ) :=
  let repeatMask := low (b * n) / low b * low a
  let y := loop (bitLen (b / a - 1)) x fun k t ↦ t +ₙ (t ≪ₙ (a * n * pow2 k))
  y ∧ₙ repeatMask

/-- Extract bit k of each slot and broadcast within that slot. `ones` has a 1
in each slot. -/
def broadcast (w ones k x : ℕ) := ((x ≫ₙ k) ∧ₙ ones) *ₙ low w

/-- Inclusive prefix sums. `total` should be the sum of digits. -/
def prefixSums (w n total x : ℕ) := ((total <<< (w * n)) - x) / low w

/-- Parallel bit deposit into active positions, zeros elsewhere.
`counts` holds inclusive prefix sums of hole counts. -/
def deposit (w levels ones active counts x : ℕ) :=
  active ∧ₙ loop levels x fun i t ↦
    let k := levels -ₙ i -ₙ 1
    let post := broadcast w ones k counts
    let pick := selectBits active post (post ≪ₙ w)
    selectBits pick t (t ≪ₙ pow2 k)

/-- Active mask, from the widths. -/
def activeMask (w ones widths : ℕ) :=
  -- Move the low bit in each slot up by dᵢ
  let y := loop (bitLen w) ones fun k t ↦
    let move := t ∧ₙ broadcast w ones k widths
    (t ⊻ₙ move) +ₙ (move ≪ₙ pow2 k)
  y - ones

/-- Decode a polynomial's packed integer (lift not necessarily canonical). -/
def decode (n w levels metadata shift payload : ℕ) :=
  let m := 8
  let ones := low (w * n) / low w
  let widths := spread n m w metadata
  let gaps := w * ones - widths
  let active := activeMask w ones widths
  -- Bias is the mask of the highest active bits
  let bias := active - (active &&& (active >>> 1))
  -- Gap sum ≤ w*n < 2^w-1 since w*n even
  let counts := prefixSums w n (gaps % low w) gaps
  let signed := deposit w levels ones active counts payload
  let data := signed ⊻ₙ bias
  (spread n w width data + (base n - spread n w width bias)) <<< shift

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Compression
