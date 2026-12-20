module

public import OAI.NumberTheory.BSD.QMx.Cert

public meta section

namespace OAI.NumberTheory.BSD.QMx

open Lean

/-- A dimension. `e` is a `Cert.Shape`. -/
structure Dim where
  id : Nat
  u : Level
  ty : Expr
  e : Expr
  empty? : Option Expr := none
  deriving Inhabited

/-- A rectangular matrix. -/
structure Mat where
  i : Dim
  j : Dim
  e : Expr
  deriving Inhabited

/-- A proved equality between matrices. -/
structure Step where
  src : Mat
  dst : Mat
  pf : Expr
  deriving Inhabited

local instance : Coe Dim Expr := ⟨Dim.e⟩
local instance : Coe Mat Expr := ⟨Mat.e⟩

/-- Calling convention for certificate operations: initial arguments are
the shapes (`Shape.mk`-expressions), in the order of the level parameters
(one level per shape). -/
def app (n : Name) (args : Array Expr) : Expr := Id.run do
  let mut rev := []
  for x in args do
    unless x.isAppOfArity ``Cert.Shape.mk 2 do break
    let [u] := x.getAppFn.constLevels! | break
    rev := u :: rev
  return mkAppN (mkConst n rev.reverse) args

namespace Mat

def z (i j : Dim) : Mat := ⟨i, j, app ``Cert.z #[i, j]⟩

def unit (i : Dim) : Mat := ⟨i, i, app ``Cert.unit #[i]⟩

def plus (x y : Mat) : Mat := ⟨x.i, x.j, app ``Cert.plus #[x.i, x.j, x, y]⟩

def scale (c : Expr) (x : Mat) : Mat := ⟨x.i, x.j, app ``Cert.scale #[x.i, x.j, c, x]⟩

def mul (x y : Mat) : Mat := ⟨x.i, y.j, app ``Cert.mul #[x.i, x.j, y.j, x, y]⟩

def adj (x : Mat) : Mat := ⟨x.j, x.i, app ``Cert.adj #[x.i, x.j, x]⟩

def rflProof (x : Mat) : Expr := app ``Cert.refl #[x.i, x.j, x]

def refl (x : Mat) : Step := ⟨x, x, x.rflProof⟩

end Mat

namespace Step

def symm (s : Step) : Step :=
  ⟨s.dst, s.src, app ``Cert.sym #[s.src.i, s.src.j, s.src, s.dst, s.pf]⟩

def trans (s t : Step) : Step :=
  ⟨s.src, t.dst, app ``Cert.trans #[s.src.i, s.src.j, s.src, s.dst, t.dst, s.pf, t.pf]⟩

def plus (s t : Step) : Step :=
  ⟨.plus s.src t.src, .plus s.dst t.dst, app ``Cert.plusCong
    #[s.src.i, s.src.j, s.src, s.dst, t.src, t.dst, s.pf, t.pf]⟩

def scale (c : Expr) (s : Step) : Step :=
  ⟨.scale c s.src, .scale c s.dst, app ``Cert.scaleCong
    #[s.src.i, s.src.j, c, s.src, s.dst, s.pf]⟩

def mul (s t : Step) : Step :=
  ⟨.mul s.src t.src, .mul s.dst t.dst, app ``Cert.mulCong
    #[s.src.i, s.src.j, t.src.j, s.src, s.dst, t.src, t.dst, s.pf, t.pf]⟩

def adj (s : Step) : Step :=
  ⟨s.src.adj, s.dst.adj, app ``Cert.adjCong #[s.src.i, s.src.j, s.src, s.dst, s.pf]⟩

end Step

/-- Letter order used for deglex leading words: earlier-introduced atoms are smaller;
an atom comes before its adjoint. -/
structure Letter where
  code : Nat
  m : Mat
  deriving Inhabited

instance : BEq Letter := ⟨fun a b => a.code == b.code⟩
instance : Ord Letter := ⟨fun a b => compare a.code b.code⟩

def word (j : Dim) (w : List Letter) : Mat :=
  w.foldr (fun a m => .mul a.m m) (.unit j)

namespace Sc

open Qq

def z : Expr := q((0 : ℝ))
def one : Expr := q((1 : ℝ))
def minusOne : Expr := q((-1 : ℝ))

structure Result where
  c : Expr
  pf : Expr
  deriving Inhabited

def unchanged (c : Expr) : Result :=
  ⟨c, app ``Cert.S.refl #[c]⟩

def negArg? (a : Expr) : Option Expr :=
  if a.isAppOfArity ``Neg.neg 3 then some a.appArg! else none

def neg (a : Q(ℝ)) : Result :=
  if a == z then ⟨z, mkConst ``Cert.S.negZ⟩
  else if let some b := negArg? a then ⟨b, app ``Cert.S.double #[b]⟩
  else unchanged q(-$a)

def add (a b : Q(ℝ)) : Result :=
  if (negArg? a).any (· == b) then ⟨z, app ``Cert.S.oppL #[b]⟩
  else if (negArg? b).any (· == a) then ⟨z, app ``Cert.S.oppR #[a]⟩
  else unchanged q($a + $b)

partial def mul (a b : Q(ℝ)) : CoreM Result := withIncRecDepth do
  if a == one then return ⟨b, app ``Cert.S.oneL #[b]⟩
  if b == one then return ⟨a, app ``Cert.S.oneR #[a]⟩
  if a == z then return ⟨z, app ``Cert.S.zL #[b]⟩
  if b == z then return ⟨z, app ``Cert.S.zR #[a]⟩
  if let some a' := negArg? a then
    let r ← mul a' b
    let s := neg r.c
    return ⟨s.c, app ``Cert.S.negL #[a', b, r.c, s.c, r.pf, s.pf]⟩
  if let some b' := negArg? b then
    let r ← mul a b'
    let s := neg r.c
    return ⟨s.c, app ``Cert.S.negR #[a, b', r.c, s.c, r.pf, s.pf]⟩
  return unchanged q($a * $b)

end Sc

/-- Trie. At a node the child is nonzero; if the tail starts with
another node it has a strictly smaller first letter. -/
inductive Poly where
  | zero (m : Mat)
  | leaf (m : Mat) (c : Expr)
  | node (m : Mat) (a : Letter) (child tail : Poly)
  deriving Inhabited

namespace Poly

@[inline] def m : Poly → Mat
  | .zero m | .leaf m .. | .node m .. => m

@[inline] def i (p : Poly) := p.m.i
@[inline] def j (p : Poly) := p.m.j

@[inline] def isZero : Poly → Bool
  | .zero .. => true
  | _ => false

end Poly

local instance : Coe Poly Expr := ⟨fun p => p.m.e⟩

namespace Poly

def z (i j : Dim) : Poly := .zero (.z i j)

def mkLeaf (i : Dim) (c : Expr) : Poly :=
  .leaf ⟨i, i, app ``Cert.leaf #[i, c]⟩ c

def mkNode (a : Letter) (p t : Poly) : Poly :=
  .node ⟨a.m.i, t.j, app ``Cert.node #[a.m.i, p.i, p.j, a.m, p, t]⟩ a p t

end Poly

/-- Arithmetic subroutine result: polynomial and proof
that the input evaluates to this polynomial. -/
structure Done where
  p : Poly
  pf : Expr
  deriving Inhabited

def Done.step (r : Done) (src : Mat) : Step := ⟨src, r.p.m, r.pf⟩

def Done.before (r : Done) (s : Step) : Done :=
  ⟨r.p, (s.trans (r.step s.dst)).pf⟩

namespace Poly

def refl (p : Poly) : Done := ⟨p, p.m.rflProof⟩

def smartLeaf (i : Dim) (c : Expr) : Done :=
  if c == Sc.z then ⟨z i i, app ``Cert.dropLeaf #[i]⟩
  else (mkLeaf i c).refl

def smartNode (a : Letter) (p t : Poly) : Done :=
  if p.isZero then ⟨t, app ``Cert.dropNode #[t.i, p.i, t.j, a.m, t]⟩
  else (mkNode a p t).refl

partial def add (x y : Poly) : CoreM Done := withIncRecDepth do
  Core.checkSystem "qmx"
  let i := x.i
  let k := x.j
  let left (a : Letter) (p t : Poly) : CoreM Done := do
    let r ← add t y
    return ⟨mkNode a p r.p, app ``Cert.addL #[i, p.i, k, a.m, p, t, y, r.p, r.pf]⟩
  let right (b : Letter) (q u : Poly) : CoreM Done := do
    let r ← add x u
    return ⟨mkNode b q r.p, app ``Cert.addR #[i, q.i, k, b.m, q, x, u, r.p, r.pf]⟩
  match x, y with
  | .zero _, _ => return ⟨y, app ``Cert.zAdd #[i, k, y]⟩
  | _, .zero _ => return ⟨x, app ``Cert.addZ #[i, k, x]⟩
  | .leaf _ a, .leaf _ b =>
    let s := Sc.add a b
    let r := smartLeaf i s.c
    return ⟨r.p, app ``Cert.addLeaf #[i, a, b, s.c, r.p, s.pf, r.pf]⟩
  | .node _ a p t, .leaf .. => left a p t
  | .leaf .., .node _ b q u => right b q u
  | .node _ a p t, .node _ b q u =>
    match compare a b with
    | .gt => left a p t
    | .lt => right b q u
    | .eq =>
      let v ← add p q
      let w ← add t u
      let r := smartNode a v.p w.p
      return ⟨r.p, app ``Cert.addBoth
        #[i, p.i, k, a.m, p, q, v.p, t, u, w.p, r.p, v.pf, w.pf, r.pf]⟩

partial def scale (c : Expr) (x : Poly) : CoreM Done := withIncRecDepth do
  Core.checkSystem "qmx"
  let i := x.i
  let k := x.j
  if c == Sc.z then return ⟨z i k, app ``Cert.scaleZero #[i, k, x]⟩
  if c == Sc.one then return ⟨x, app ``Cert.scaleOne #[i, k, x]⟩
  match x with
  | .zero _ => return ⟨z i k, app ``Cert.scaleZ #[i, k, c]⟩
  | .leaf _ a =>
    let s ← Sc.mul c a
    let r := smartLeaf i s.c
    return ⟨r.p, app ``Cert.scaleLeaf #[i, c, a, s.c, r.p, s.pf, r.pf]⟩
  | .node _ a p t =>
    let v ← scale c p
    let w ← scale c t
    let r := smartNode a v.p w.p
    return ⟨r.p, app ``Cert.scaleNode
      #[i, p.i, k, c, a.m, p, v.p, t, w.p, r.p, v.pf, w.pf, r.pf]⟩

structure Fac where
  w : Mat
  x : Poly
  y : Poly
  pf : Expr
  deriving Inhabited

/-- Find and split off the subtree starting with a given word.
Result expresses the polynomial as `w*x + y`. -/
partial def factor? (s : Poly) (w : List Letter) : CoreM (Option Fac) := withIncRecDepth do
  Core.checkSystem "qmx"
  if s.isZero then return none
  let i := s.i
  let l := s.j
  let a::rest := w | return some ⟨.unit i, s, z i l, app ``Cert.splitHere #[i, l, s]⟩
  let .node _ b p t := s | return none
  match compare a b with
  | .gt => return none
  | .lt =>
    let some f ← factor? t w | return none
    return some ⟨f.w, f.x, mkNode b p f.y, app ``Cert.splitLater
      #[i, p.i, f.x.i, l, b.m, f.w, p, t, f.x, f.y, f.pf]⟩
  | .eq =>
    let some f ← factor? p rest | return none
    let y := smartNode b f.y t
    return some ⟨.mul b.m f.w, f.x, y.p, app ``Cert.splitFirst
      #[i, p.i, f.x.i, l, b.m, f.w, p, t, f.x, f.y, y.p, f.pf, y.pf]⟩

/-- The leading (longest, then lex-greatest) word.
Called on a nonzero polynomial. -/
partial def leading (s : Poly) : CoreM (List Letter) := withIncRecDepth do
  Core.checkSystem "qmx"
  let .node _ a p t := s | return []
  let l := a :: (← leading p)
  let r ← leading t
  return if l.length < r.length then r else l

end Poly

structure Rule where
  head : Letter
  tail : List Letter
  rhs : Poly
  pf : Expr -- lhs = rhs
  deriving Inhabited

def Rule.lhs (r : Rule) : List Letter := r.head :: r.tail

mutual
  /-- Multiply and rewrite. Requires right argument in normal form. -/
  partial def mul (rs : Array Rule) (p q : Poly) : CoreM Done := withIncRecDepth do
    Core.checkSystem "qmx"
    let i := p.i
    let k := p.j
    let l := q.j
    if q.isZero then return ⟨.z i l, app ``Cert.mulZ #[i, k, l, p]⟩
    match p with
    | .zero _ => return ⟨.z i l, app ``Cert.zMul #[i, k, l, q]⟩
    | .leaf _ c =>
      let r ← q.scale c
      return ⟨r.p, app ``Cert.leafMul #[i, l, c, q, r.p, r.pf]⟩
    | .node _ a x t =>
      let u ← mul rs x q
      let v ← prepend rs a u.p
      let w ← mul rs t q
      let r ← v.p.add w.p
      return ⟨r.p, app ``Cert.nodeMul
        #[i, x.i, k, l, a.m, x, t, q, u.p, v.p, w.p, r.p, u.pf, v.pf, w.pf, r.pf]⟩

  partial def prepend (rs : Array Rule) (a : Letter) (p : Poly) : CoreM Done := withIncRecDepth do
    Core.checkSystem "qmx"
    let i := a.m.i
    let j := p.i
    let l := p.j
    if p.isZero then return ⟨.z i l, app ``Cert.mulZ #[i, j, l, a.m]⟩
    for r in rs do
      if r.head == a then
        if let some f ← p.factor? r.tail then
          -- Rewrite reduces words (deglex); the rest processes strictly fewer terms.
          let u ← mul rs r.rhs f.x
          let v ← prepend rs a f.y
          let s ← u.p.add v.p
          return ⟨s.p, app ``Cert.consRewrite
            #[i, j, f.x.i, l, a.m, p, f.w, f.x, f.y, r.rhs, u.p, v.p, s.p,
              f.pf, r.pf, u.pf, v.pf, s.pf]⟩
    return ⟨.mkNode a p (.z i l), app ``Cert.consBase #[i, j, l, a.m, p]⟩
end

/-! ## Polynomial normalization and critical pairs -/

structure Atom where
  id : Nat
  m : Mat
  deriving Inhabited

def Atom.letter (a : Atom) (starred : Bool) : Letter :=
  if starred then ⟨2*a.id + 1, a.m.adj⟩ else ⟨2*a.id, a.m⟩

inductive Form where
  | atom (a : Atom)
  | zero (m : Mat)
  | one (m : Mat)
  | plus (m : Mat) (x y : Form)
  | mul (m : Mat) (x y : Form)
  | scale (m : Mat) (c : Expr) (x : Form)
  | adj (m : Mat) (x : Form)
  deriving Inhabited

def Form.m : Form → Mat
  | .atom a => a.m
  | .zero m | .one m | .plus m .. | .mul m .. | .scale m .. | .adj m .. => m

def Form.mkAdj (x : Form) : Form := .adj x.m.adj x

def starIf (b : Bool) (x : Mat) : Mat := if b then x.adj else x

abbrev NormM := StateT (Std.HashMap (Expr × Bool) Done) CoreM

def unitNorm (i : Dim) : Done :=
  ⟨.mkLeaf i Sc.one, app ``Cert.unitLeaf #[i]⟩

partial def normAux (rs : Array Rule) (x : Form) (b : Bool) : NormM Done := Core.withIncRecDepth do
  Core.checkSystem "qmx"
  let key := (x.m.e, b)
  if let some r := (← get)[key]? then return r
  let i := x.m.i
  let j := x.m.j
  let src := starIf b x.m
  let r ← match x with
  | .atom a =>
    let l := a.letter b
    let p := Poly.mkLeaf src.j Sc.one
    let r ← prepend rs l p
    pure <| r.before ⟨src, .mul src p.m, app ``Cert.atomExpand #[src.i, src.j, src]⟩
  | .zero _ =>
    if b then pure ⟨.z j i, app ``Cert.adjZ #[i, j]⟩
    else pure (Poly.z i j).refl
  | .one m =>
    pure <| if b then (unitNorm i).before ⟨src, m, app ``Cert.adjUnit #[i]⟩ else unitNorm i
  | .adj _ y =>
    let r ← normAux rs y (!b)
    pure <| if b then r.before ⟨src, y.m, app ``Cert.adjAdj #[j, i, y.m]⟩ else r
  | .plus _ y z =>
    let u ← normAux rs y b
    let v ← normAux rs z b
    let s := (u.step (starIf b y.m)).plus (v.step (starIf b z.m))
    let r := (← u.p.add v.p).before s
    pure <| if b then r.before ⟨src, s.src, app ``Cert.adjPlus #[i, j, y.m, z.m]⟩ else r
  | .scale _ c y =>
    let u ← normAux rs y b
    let s := (u.step (starIf b y.m)).scale c
    let r := (← u.p.scale c).before s
    pure <| if b then r.before ⟨src, s.src, app ``Cert.adjScale #[i, j, c, y.m]⟩ else r
  | .mul _ y z =>
    let (y', z') := if b then (z, y) else (y, z)
    let u ← normAux rs y' b
    let v ← normAux rs z' b
    let s := (u.step (starIf b y'.m)).mul (v.step (starIf b z'.m))
    let r := (← mul rs u.p v.p).before s
    pure <| if b then r.before ⟨src, s.src, app ``Cert.adjMul #[i, y.m.j, j, y.m, z.m]⟩ else r
  modify (·.insert key r)
  return r

def diffMat (x y : Mat) : Mat := .plus x (.scale Sc.minusOne y)

/-- Normalized difference from normalizations of both sides. -/
def diffDone (x y : Mat) (u v : Done) : CoreM Done := do
  let w := (← v.p.scale Sc.minusOne).before ((v.step y).scale Sc.minusOne)
  return (← u.p.add w.p).before ((u.step x).plus (w.step (.scale Sc.minusOne y)))

def diff (rs : Array Rule) (x y : Form) : CoreM Done := do
  let (u, c) ← normAux rs x false {}
  let (v, _) ← normAux rs y false c
  diffDone x.m y.m u v

structure Relation where
  lhs : Form
  rhs : Form
  pf : Expr
  deriving Inhabited

def Relation.adj (r : Relation) : Relation :=
  ⟨r.lhs.mkAdj, r.rhs.mkAdj, (Step.adj ⟨r.lhs.m, r.rhs.m, r.pf⟩).pf⟩

def wordStr (w : List Letter) : String :=
  if w.isEmpty then "ε" else
  String.intercalate " " <| w.map fun a =>
    s!"#{a.code/2}" ++ if a.code % 2 == 1 then "ᴴ" else ""

/-- Given a normalization of x-y and a proof of equality x=y, try
to orient as a rewrite rule. -/
def orient? (s : Step) (d : Done) (verbose : Bool) : CoreM (Option Rule) := do
  if d.p.isZero then return none
  let i := s.src.i
  let j := s.src.j
  let w ← d.p.leading
  let a::tail := w | do
    if verbose then logInfo "qmx: relation reduced to scalar; skipping"
    return none
  let some f ← d.p.factor? w | throwError "qmx: bad lead"
  let .leaf _ c := f.x | throwError "qmx: bad lead subtree"
  let z := Mat.z i j
  let src := diffMat s.src s.dst
  let h : Step := ⟨src, z, app ``Cert.toDiff #[i, j, s.src, s.dst, s.pf]⟩
  let fact : Step := ⟨d.p.m, .plus (.mul f.w f.x.m) f.y.m, f.pf⟩
  let hz := ((d.step src).trans fact).symm.trans h
  if c == Sc.one then
    let sol : Step := ⟨f.w, .scale Sc.minusOne f.y.m,
      app ``Cert.solvePos #[i, j, f.w, f.y, hz.pf]⟩
    let r := (← f.y.scale Sc.minusOne).before sol
    return some ⟨a, tail, r.p, r.pf⟩
  else if c == Sc.minusOne then
    return some ⟨a, tail, f.y, app ``Cert.solveNeg #[i, j, f.w, f.y, hz.pf]⟩
  else
    if verbose then logInfo m!"qmx: leading coeff of {wordStr w} not recognized as ±1; skipping"
    return none

def addRelation (rs : Array Rule) (rel : Relation) (verbose : Bool) : CoreM (Array Rule) := do
  let d ← diff rs rel.lhs rel.rhs
  let some r ← orient? ⟨rel.lhs.m, rel.rhs.m, rel.pf⟩ d verbose | return rs
  return rs.push r

/-! ### Completion -/

/-- Prepend several letters. The result certifies the normalization
of `a₁ * (… * src)`. -/
def prepends (rs : Array Rule) (w : List Letter) (src : Mat) (d : Done) : CoreM Done := do
  let mut src := src
  let mut d := d
  for a in w.reverse do
    let s := a.m.refl.mul (d.step src)
    d := (← prepend rs a d.p).before s
    src := s.src
  return d

/-- Factor right-associated product into two. -/
def factorWord (w : List Letter) (y : Mat) : Step := Id.run do
  let mut x := Mat.unit y.i
  let mut s : Step := ⟨y, .mul x y, app ``Cert.appendNil #[y.i, y.j, y]⟩
  for a in w.reverse do
    let ax := Mat.mul a.m x
    s := ⟨.mul a.m s.src, .mul ax y, app ``Cert.appendCons
      #[a.m.i, x.i, y.i, y.j, a.m, x, y, s.src, s.pf]⟩
    x := ax
  return s

structure Branch where
  left : List Letter
  rule : Rule
  right : List Letter

def Branch.path (b : Branch) := b.left ++ b.rule.lhs ++ b.right

def Branch.endDim (b : Branch) : Dim :=
  if let some a := b.right.getLast? then a.m.j else b.rule.rhs.j

/-- Reduce a word, forcing a specified rule at a specified position. -/
def Branch.reduce (b : Branch) (rs : Array Rule) : CoreM Done := do
  let r := b.rule
  let j := b.endDim
  let x := word r.rhs.j r.lhs
  let y := word j b.right
  let h := factorWord r.lhs y
  let v ← prepends rs b.right (.unit j) (unitNorm j)
  let s := h.trans (Step.mul ⟨x, r.rhs.m, r.pf⟩ (v.step y))
  let d := (← mul rs r.rhs v.p).before s
  prepends rs b.left h.src d

def critical? (rs : Array Rule) (a b : Branch) (verbose : Bool) : CoreM (Option Rule) := do
  let u ← a.reduce rs
  let v ← b.reduce rs
  if u.p.m.e == v.p.m.e then return none
  let w := word a.endDim a.path
  orient? w.refl (← diffDone w w u v) verbose

/-- Overlaps where the second rule starts within the first. -/
def overlaps (rs : Array Rule) (r s : Rule) (verbose : Bool) : CoreM (Array Rule) := do
  let x := r.lhs
  let y := s.lhs
  let mut rs := rs
  for d in [:x.length] do
    let n := min (x.length - d) y.length
    if (x.drop d).take n == y.take n then
      -- No duplicate left sides; at equal start only consider a
      -- proper inclusion of second in first.
      if d != 0 || x.length > y.length then
        let a := { left := [], rule := r, right := y.drop n }
        let b := { left := x.take d, rule := s, right := x.drop (d+n) }
        if let some t ← critical? rs a b verbose then
          rs := rs.push t
  return rs

/-- Some rounds of critical-pair completion, assuming an initial
segment of the rules doesn't require internal overlaps. -/
def complete (rs : Array Rule) (rounds base : Nat) (verbose : Bool) : CoreM (Array Rule) := do
  let mut rs := rs
  let mut start := base
  for _ in [:rounds] do
    let stop := rs.size
    if start >= stop then break
    for i in [start:stop] do
      for j in [:i+1] do
        Core.checkSystem "qmx"
        let r := rs[i]!
        let s := rs[j]!
        rs ← overlaps rs r s verbose
        if i != j then rs ← overlaps rs s r verbose
    start := stop
  return rs

/-! ### Finishing -/

open Meta

structure FinishState where
  solved : Std.HashMap Expr Expr := {}
  goals : Array MVarId := #[]

abbrev FinishM := StateT FinishState MetaM

partial def zeroProof (p : Poly) (verbose : Bool) (rev : List Letter := []) :
    FinishM Expr := Core.withIncRecDepth do
  Core.checkSystem "qmx"
  let i := p.i
  let k := p.j
  match p with
  | .zero m => return m.rflProof
  | .leaf _ c =>
    if verbose then logInfo m!"qmx: residual word {wordStr rev.reverse} coefficient {c}"
    let h ← if let some h := (← get).solved[c]? then pure h else do
      let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq c Sc.z)
      modify fun s => { solved := s.solved.insert c g, goals := s.goals.push g.mvarId! }
      pure g
    return app ``Cert.zeroLeaf #[i, c, h]
  | .node _ a x t =>
    return app ``Cert.zeroNode #[i, x.i, k, a.m, x, t,
      ← zeroProof x verbose (a::rev), ← zeroProof t verbose rev]

def solve (rs : Array Rule) (x y : Form) (verbose : Bool) : MetaM (Step × Array MVarId) := do
  if verbose then logInfo m!"qmx: leading words: {rs.map (wordStr ∘ Rule.lhs)}"
  let d ← diff rs x y
  let (pf, s) ← (zeroProof d.p verbose).run {}
  let hz := (d.step (diffMat x.m y.m)).trans ⟨d.p.m, .z x.m.i x.m.j, pf⟩
  return (⟨x.m, y.m, app ``Cert.ofDiff #[x.m.i, x.m.j, x.m, y.m, hz.pf]⟩, s.goals)

/-! ## Reading matrix expressions -/

/-- Input matrix expression and its translation. -/
structure Parsed where
  raw : Mat
  form : Form
  pf : Expr
  deriving Inhabited

namespace Parsed

def step (p : Parsed) : Step :=
  ⟨p.raw, p.form.m, p.pf⟩

def before (p : Parsed) (raw : Mat) (pf : Expr) : Parsed :=
  ⟨raw, p.form, (Step.trans ⟨raw, p.raw, pf⟩ p.step).pf⟩

def ofForm (x : Form) : Parsed := ⟨x.m, x, x.m.rflProof⟩

def plus (p q : Parsed) : Parsed :=
  let s := p.step.plus q.step
  ⟨s.src, .plus s.dst p.form q.form, s.pf⟩

def scale (c : Expr) (p : Parsed) : Parsed :=
  let s := p.step.scale c
  ⟨s.src, .scale s.dst c p.form, s.pf⟩

def mul (p q : Parsed) : Parsed :=
  let s := p.step.mul q.step
  ⟨s.src, .mul s.dst p.form q.form, s.pf⟩

def adj (p : Parsed) : Parsed :=
  let s := p.step.adj
  ⟨s.src, .adj s.dst p.form, s.pf⟩

def z (i j : Dim) : Parsed := ofForm (.zero (.z i j))

def erase? (x : Mat) : Option Parsed :=
  if let some e := x.i.empty? then
    some ⟨x, .zero (.z x.i x.j), app ``Cert.eraseL #[x.i, x.j, e, x]⟩
  else if let some e := x.j.empty? then
    some ⟨x, .zero (.z x.i x.j), app ``Cert.eraseR #[x.i, x.j, e, x]⟩
  else none

def one (i : Dim) : Parsed :=
  let x := Mat.unit i
  match erase? x with
  | some p => p
  | none => ofForm (.one x)

def relation (p q : Parsed) (pf : Expr) : Relation :=
  let s := p.step.symm.trans ⟨p.raw, q.raw, pf⟩
  ⟨p.form, q.form, (s.trans q.step).pf⟩

end Parsed

structure Block where
  sum : Dim
  i : Dim
  j : Dim
  left : Parsed
  right : Parsed
  deriving Inhabited

def Block.rows (b : Block) (x y : Parsed) : Parsed :=
  let k := x.raw.j
  let args := #[b.i.e, b.j, k, x.raw, y.raw]
  ((b.left.mul x).plus (b.right.mul y)).before
    ⟨b.sum, k, app ``Cert.rows args⟩ (app ``Cert.parseRows args)

def Block.cols (b : Block) (x y : Parsed) : Parsed :=
  let k := x.raw.i
  let args := #[k.e, b.i, b.j, x.raw, y.raw]
  ((x.mul b.left.adj).plus (y.mul b.right.adj)).before
    ⟨k, b.sum, app ``Cert.cols args⟩ (app ``Cert.parseCols args)

structure Config where
  /-- Critical-pair rounds. -/
  rounds : Nat := 0
  verbose : Bool := false
  /-- Compare ordinary matrix atoms at default rather than reducible transparency. -/
  strong : Bool := false
  /-- Try synthesizing `IsEmpty` for dimensions. -/
  empty : Bool := true
  /-- Parse block/index operations. -/
  blocks : Bool := true
  /-- Add also the adjoints of user relations. -/
  adjoints : Bool := true
  deriving Inhabited

namespace Parse

structure State where
  dims : Array Dim := #[]
  dimCache : Std.HashMap Expr Dim := {}
  sums : Std.HashMap Nat (Option (Dim × Dim)) := {}
  atoms : Array Atom := #[]
  ordinary : Array Atom := #[]
  pushes : Array (Expr × Atom) := #[]
  blocks : Std.HashMap Nat Block := {}
  relations : Array Relation := #[]
  parsed : Std.HashMap Expr Parsed := {}

abbrev M := ReaderT Config (StateRefT State MetaM)

-- Avoid assigning mvars during atom matching.
def same (x y : Expr) : MetaM Bool := withNewMCtxDepth <| isDefEq x y

def dim (ty : Expr) : M Dim := do
  if let some d := (← get).dimCache[ty]? then return d
  for d in (← get).dims do
    if ← same ty d.ty then
      modify fun s => { s with dimCache := s.dimCache.insert ty d }
      return d
  let u ← getDecLevel ty
  let finite ← synthInstance (← mkAppM ``Finite #[ty])
  let empty? ← if (← read).empty then
    synthInstance? (← mkAppM ``IsEmpty #[ty])
  else pure none
  let shape := mkApp2 (mkConst ``Cert.Shape.mk [u]) ty finite
  let d : Dim := ⟨(← get).dims.size, u, ty, shape, empty?⟩
  modify fun s => { s with dims := s.dims.push d, dimCache := s.dimCache.insert ty d }
  return d

def sum? (d : Dim) : M (Option (Dim × Dim)) := do
  if let some r := (← get).sums[d.id]? then return r
  let t ← whnf d.ty
  let r ← if t.isAppOfArity ``Sum 2 then
    pure <| some (← dim t.appFn!.appArg!, ← dim t.appArg!)
  else pure none
  modify fun s => { s with sums := s.sums.insert d.id r }
  return r

def fresh (x : Mat) : M Atom := do
  let a : Atom := ⟨(← get).atoms.size, x⟩
  modify fun s => { s with atoms := s.atoms.push a }
  return a

def ordinary (x : Mat) : M Parsed := do
  -- Caller handles emptiness
  let transparency := if (← read).strong then TransparencyMode.default else .reducible
  for a in (← get).ordinary do
    if a.m.i.id == x.i.id && a.m.j.id == x.j.id then
      if ← withTransparency transparency <| same x a.m then
        return { Parsed.ofForm (.atom a) with raw := x }
  let a ← fresh x
  modify fun s => { s with ordinary := s.ordinary.push a }
  return .ofForm (.atom a)

def relation (p q : Parsed) (pf : Expr) : M Unit :=
  modify fun s => { s with relations := s.relations.push (p.relation q pf) }

def injection (x : Mat) : M Parsed := do
  if let some p := Parsed.erase? x then return p
  return .ofForm (.atom (← fresh x))

def block (d : Dim) : M Block := do
  if let some b := (← get).blocks[d.id]? then return b
  let some (i, j) ← sum? d | throwError "qmx expected sum dimension, got {d.ty}"
  let l ← injection ⟨d, i, app ``Cert.inl #[i, j]⟩
  let r ← injection ⟨d, j, app ``Cert.inr #[i, j]⟩
  relation (l.adj.mul l) (.one i) (app ``Cert.LL #[i, j])
  relation (r.adj.mul r) (.one j) (app ``Cert.RR #[i, j])
  relation (l.adj.mul r) (.z i j) (app ``Cert.LR #[i, j])
  relation (r.adj.mul l) (.z j i) (app ``Cert.RL #[i, j])
  relation ((l.mul l.adj).plus (r.mul r.adj)) (.one d) (app ``Cert.sumRel #[i, j])
  let b : Block := ⟨d, i, j, l, r⟩
  modify fun s => { s with blocks := s.blocks.insert d.id b }
  return b

def rawPush (i j : Dim) (f : Expr) : Mat :=
  ⟨i, j, app ``Cert.push #[i, j, f]⟩

def pushAtom (i j : Dim) (f : Expr) : M Parsed := do
  let x := rawPush i j f
  for (g, a) in (← get).pushes do
    if a.m.i.id == i.id && a.m.j.id == j.id then
      if ← same f g then
        return { Parsed.ofForm (.atom a) with raw := x }
  let a ← fresh x
  modify fun s => { s with pushes := s.pushes.push (f, a) }
  return .ofForm (.atom a)

def sumInj (i j : Dim) (right : Bool) : Expr :=
  let n := if right then ``Sum.inr else ``Sum.inl
  mkApp2 (mkConst n [i.u, j.u]) i.ty j.ty

def comp (i j k : Dim) (f g : Expr) : Expr :=
  mkApp5 (mkConst ``Function.comp [k.u.succ, j.u.succ, i.u.succ]) k.ty j.ty i.ty f g

def intoBranch? (j : Dim) (f : Expr) : MetaM (Option (Bool × Expr)) :=
  withLocalDeclD `x j.ty fun x => do
    let v ← whnf (mkApp f x)
    let right := v.isAppOfArity ``Sum.inr 3
    unless right || v.isAppOfArity ``Sum.inl 3 do return none
    return some (right, ← mkLambdaFVars #[x] v.appArg!)

partial def push (i j : Dim) (f : Expr) : M Parsed := Core.withIncRecDepth do
  Core.checkSystem "qmx"
  let x := rawPush i j f
  if let some p := Parsed.erase? x then return p
  if i.id == j.id then
    if ← same f (mkApp (mkConst ``id [i.u.succ]) i.ty) then
      return (Parsed.one i).before x (app ``Cert.pushId #[i])
  if (← sum? i).isSome then
    if let some (right, g) ← intoBranch? j f then
      let b ← block i
      if right then
        let t ← push b.j j g
        return (b.right.mul t).before x (app ``Cert.pushR #[b.i, b.j, j, g])
      else
        let t ← push b.i j g
        return (b.left.mul t).before x (app ``Cert.pushL #[b.i, b.j, j, g])
  if (← sum? j).isSome then
    let b ← block j
    let l ← push i b.i (comp i j b.i f (sumInj b.i b.j false))
    let r ← push i b.j (comp i j b.j f (sumInj b.i b.j true))
    return (b.cols l r).before x (app ``Cert.pushSplit #[i, b.i, b.j, f])
  pushAtom i j f

def submatrix (x : Mat) (a : Parsed) (f g : Expr) : M Parsed := do
  let i := a.raw.i
  let j := a.raw.j
  let p ← push i x.i f
  let q ← push j x.j g
  return ((p.adj.mul a).mul q).before x
    (app ``Cert.parseSubmatrix #[i, j, x.i, x.j, a.raw, f, g])

def toBlock (x : Mat) (a : Parsed) (row col : Bool) : M Parsed := do
  let r ← block a.raw.i
  let c ← block a.raw.j
  submatrix x a (sumInj r.i r.j row) (sumInj c.i c.j col)

def blocks (x : Mat) (a b c d : Parsed) : M Parsed := do
  let r ← block x.i
  let s ← block x.j
  return (r.rows (s.cols a b) (s.cols c d)).before x
    (app ``Cert.parseBlocks #[r.i, r.j, s.i, s.j, a.raw, b.raw, c.raw, d.raw])

/-- Recover instance from an operation, to reconcile it with the one
used in internal arithmetic. -/
def recover (x : Mat) (type : Expr) (mk : Expr → Expr) : MetaM Expr := do
  let e ← mkFreshExprMVar type
  unless ← isDefEq (mk e) x do
    throwError "qmx couldn't match matrix operation: {x.e}"
  let v ← instantiateMVars e
  if v.hasExprMVar then
    throwError "qmx couldn't determine matrix instance in {x.e}"
  return v

def one (x : Mat) : M Parsed := do
  let i := x.i
  unless i.id == x.j.id do throwError "qmx non-square identity"
  let d ← recover x (← mkAppM ``DecidableEq #[i.ty]) (fun d => app ``Cert.oneWith #[i, d])
  return (Parsed.one i).before x (app ``Cert.parseOne #[i, d])

def mul (x : Mat) (a b : Parsed) : M Parsed := do
  let j := a.raw.j
  let args (f : Expr) := #[x.i.e, j, x.j, f, a.raw, b.raw]
  unless x.i.id == a.raw.i.id && j.id == b.raw.i.id && x.j.id == b.raw.j.id do
    throwError "qmx mismatched dimensions in matrix multiplication"
  let f ← recover x (← mkAppM ``Fintype #[j.ty]) (fun f => app ``Cert.mulWith (args f))
  return (a.mul b).before x (app ``Cert.parseMul (args f))

partial def headReduce (e : Expr) : CoreM Expr := withIncRecDepth do
  Core.checkSystem "qmx"
  let f := e.getAppFn
  match f with
  | .lam .. =>
    if e.isApp then headReduce e.headBeta else return e
  | .mdata _ x => headReduce (mkAppN x e.getAppArgs)
  | .letE _ _ v b _ => headReduce (mkAppN (b.instantiate1 v) e.getAppArgs)
  | _ => return e

open Qq in
def matrix (e : Expr) : M Mat := do
  let type ← inferType e
  let some t ← whnfUntil type ``Matrix | throwError "qmx expected matrix, got {e} : {type}"
  let #[i, j, α] := t.getAppArgs | throwError "qmx bad Matrix type"
  unless ← isDefEq α q(Quaternion ℝ) do throwError "qmx expected quaternion matrix"
  return ⟨← dim i, ← dim j, e⟩

/-- Expand the underlying matrix for these QHerm heads. -/
def expand (n : Name) (useBlocks : Bool) : Bool := Id.run do
  if [``QHerm.mk, ``HAdd.hAdd, ``OfNat.ofNat, ``Neg.neg, ``HSub.hSub, ``HSMul.hSMul,
      ``QHerm.cong, ``QHerm.rankOne].contains n then return true
  return useBlocks && [``QHerm.block, ``QHerm.aug, ``QHerm.submatrix].contains n

mutual
  partial def parse (e : Expr) : M Parsed := Core.withIncRecDepth do
    Core.checkSystem "qmx"
    if let some p := (← get).parsed[e]? then return p
    let x ← matrix e
    let p ← if let some p := Parsed.erase? x then pure p else
      parseCore { x with e := ← headReduce e }
    -- reset the source at each node (by definitional equality)
    let p := { p with raw := x }
    modify fun s => { s with parsed := s.parsed.insert e p }
    return p

  partial def project (x : Mat) (a : Expr) : M Parsed := do
    let a ← headReduce a
    if a.isAppOfArity ``QHerm.scalar 1 then
      let c := a.appArg!
      return ((Parsed.one x.i).scale c).before x (app ``Cert.parseScalar #[c])
    if expand (a.getAppFn.constName?.getD .anonymous) (← read).blocks then
      let b ← whnf a
      if b.isAppOfArity ``QHerm.mk 3 then
        return ← parse b.appFn!.appArg!
    let p ← ordinary x
    relation p.adj p (app ``Cert.projHerm #[x.i, a])
    return p

  partial def parseCore (x : Mat) : M Parsed := do
    let e := x.e
    if e.isAppOfArity ``QHerm.m 2 then return ← project x e.appArg!
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.numeral? with
      | some 0 => return .z x.i x.j
      | some 1 => return ← one x
      | _ => pure ()

    if e.isAppOfArity ``Matrix.conjTranspose 5 then
      return (← parse e.appArg!).adj
    if e.isAppOfArity ``Star.star 3 && x.i.id == x.j.id then
      let p := (← parse e.appArg!).adj
      unless ← isDefEq p.raw x do throwError "qmx expected matrix star"
      return p
    if e.isAppOfArity ``Neg.neg 3 then
      let p ← parse e.appArg!
      return (p.scale Sc.minusOne).before x (app ``Cert.parseNeg #[x.i, x.j, p.raw])
    if e.isAppOfArity ``HAdd.hAdd 6 then
      return (← parse e.appFn!.appArg!).plus (← parse e.appArg!)
    if e.isAppOfArity ``HMul.hMul 6 then
      return ← mul x (← parse e.appFn!.appArg!) (← parse e.appArg!)
    if e.isAppOfArity ``HSub.hSub 6 then
      let p ← parse e.appFn!.appArg!
      let q ← parse e.appArg!
      return (p.plus (q.scale Sc.minusOne)).before x
        (app ``Cert.parseSub #[x.i, x.j, p.raw, q.raw])
    if e.isAppOfArity ``HSMul.hSMul 6 then
      if ← same (e.getArg! 0) (mkConst ``Real) then
        return (← parse e.appArg!).scale e.appFn!.appArg!
    if (← read).blocks then parseBlock x else ordinary x

  partial def parseBlock (x : Mat) : M Parsed := do
    let e := x.e
    if e.isAppOfArity ``QHerm.off 6 then
      return ← parse (← unfoldDefinition e)
    if e.isAppOfArity ``OAI.NumberTheory.BSD.qpush 3 then return ← push x.i x.j e.appArg!
    if e.isAppOfArity ``Matrix.submatrix 8 then
      let a ← parse e.appFn!.appFn!.appArg!
      return ← submatrix x a e.appFn!.appArg! e.appArg!
    if e.isAppOfArity ``Matrix.fromRows 6 then
      return (← block x.i).rows (← parse e.appFn!.appArg!) (← parse e.appArg!)
    if e.isAppOfArity ``Matrix.fromCols 6 then
      return (← block x.j).cols (← parse e.appFn!.appArg!) (← parse e.appArg!)
    if e.isAppOfArity ``Matrix.fromBlocks 9 then
      let args := e.getAppArgs
      return ← blocks x (← parse args[5]!) (← parse args[6]!) (← parse args[7]!) (← parse args[8]!)
    if e.isAppOfArity ``Matrix.toBlocks₁₁ 6 then
      return ← toBlock x (← parse e.appArg!) false false
    if e.isAppOfArity ``Matrix.toBlocks₁₂ 6 then
      return ← toBlock x (← parse e.appArg!) false true
    if e.isAppOfArity ``Matrix.toBlocks₂₁ 6 then
      return ← toBlock x (← parse e.appArg!) true false
    if e.isAppOfArity ``Matrix.toBlocks₂₂ 6 then
      return ← toBlock x (← parse e.appArg!) true true
    ordinary x
end

structure Problem where
  left : Parsed
  right : Parsed
  herm? : Option (Expr × Expr)

def problem (target : Expr) : M Problem := do
  if target.hasExprMVar then throwError "qmx: metavariable in equation"
  let some (ty, a, b) ← matchEq? target | throwError "qmx expected equality"
  -- If syntactically Matrix, don't unfold it further.
  let h? ← if ty.isAppOf ``Matrix then pure none else whnfUntil ty ``QHerm
  if let some h := h? then
    let i := h.appArg!
    let d ← dim i
    let proj := mkApp (mkConst ``QHerm.m [d.u]) i
    return ⟨← parse (mkApp proj a), ← parse (mkApp proj b), some (a, b)⟩
  return ⟨← parse a, ← parse b, none⟩

def asRelation (h : Expr) : M Relation := do
  let p ← problem (← instantiateMVars (← inferType h))
  let h := if let some (a, b) := p.herm? then
    app ``Cert.projEq #[p.left.raw.i, a, b, h]
  else h
  return p.left.relation p.right h

def Problem.close (p : Problem) (s : Step) : Expr :=
  let h := ((p.left.step.trans s).trans p.right.step.symm).pf
  if let some (a, b) := p.herm? then app ``Cert.eqProj #[p.left.raw.i, a, b, h] else h

end Parse

def prove (cfg : Config) (target : Expr) (hints : Array Expr) :
    MetaM (Expr × Array MVarId) := do
  let parse : Parse.M _ := do
    let rels ← hints.mapM Parse.asRelation
    return (rels, ← Parse.problem target)
  let ((rels, p), state) ← (parse cfg).run {}
  if cfg.verbose then
    for a in state.atoms do
      logInfo m!"qmx: #{a.id} = {a.m.e}"
  let mut rs := #[]
  for r in state.relations do rs ← addRelation rs r cfg.verbose
  let base := rs.size
  for r in rels do
    rs ← addRelation rs r cfg.verbose
    if cfg.adjoints then rs ← addRelation rs r.adj cfg.verbose
  rs ← complete rs cfg.rounds base cfg.verbose
  let (s, gs) ← solve rs p.left.form p.right.form cfg.verbose
  return (p.close s, gs)

open Lean.Elab Tactic

declare_config_elab elabConfig Config

syntax (name := qmxTac) &"qmx" optConfig (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| qmx $cfg:optConfig $[[$hs:term,*]]?) =>
  withMainContext do
    let cfg ← elabConfig cfg
    let hints ← (hs.map (·.getElems) |>.getD #[]).mapM fun h => do
      let e ← elabTerm h none
      let e ← instantiateMVars e
      if e.hasExprMVar then throwErrorAt h "qmx: metavariable in hint"
      return e
    liftMetaTactic fun g => do
      let target ← instantiateMVars (← g.getType)
      let (pf, goals) ← prove cfg target hints
      unless ← g.checkedAssign pf do throwError "qmx: assignment failed"
      return goals.toList

end OAI.NumberTheory.BSD.QMx
