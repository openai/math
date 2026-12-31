module

public import OAI.Geometry.PlaneColoring.Book.AtlasProof.Data
public import OAI.Geometry.PlaneColoring.Book.Core
public import OAI.Geometry.PlaneColoring.PaletteMaskOperations
public import OAI.Geometry.PlaneColoring.Pipes.Ticket.Data

/-!
Finite checks for atlas coverage.

* Convert ticket squares, changing frames and axes, to rows of `source`.
* Queen rules out rows outside the stage-zero prefix.
* At each stage 0,1,2, projection to pairs suffices to prove
  `Allowed stage`. That is, the condition holds on all corner pairs for the
  stage's prefix, closed under swap and frame change. We accelerate this
  check using an orbit representative table.
* Rows dropped after a stage are impossible: some corner pair has no
  extension satisfying `Allowed` at that stage.
* The last prefix agrees with the desired atlas; now `Allowed` gives its
  `pairOk`.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
open Pipes SIMD

def finalSize : Nat := base.ns.toNat
def stageOne : Nat := 167428
def stageZero : Nat := 170873
def total : Nat := 170981

/-- Last stage retaining this square, on stage-zero rows. -/
def last (i : Nat) : Nat :=
  if i < finalSize then 2 else if i < stageOne then 1 else 0

/-! ### Ticket deduplication -/

/-- Flip diagonal. -/
def diagonal (i : Ix) : Ix := i ^^^ 3

def swapIx (i : Ix) (b : Bool) : Ix :=
  if b then i.extractLsb' 0 1 ++ i.extractLsb' 1 1 else i

/-- New origin is old corner `root`; new axis zero is old axis `swap`.
Convert corner indices from new to old. -/
def Reframe.prev (f : Reframe) (i : Ix) : Ix :=
  f.root ^^^ swapIx i f.swap

def Reframe.axis (f : Reframe) (j : Bool) : Bool := f.swap ^^ j

def AtCorner (f : Reframe) (old new : Square) (i : Ix) : Prop :=
  let x := old.corner (f.prev i)
  let y := new.corner i
  let g := y.g.inv.comp (f.g.comp x.g)
  y.reached = x.reached ∧
    (y.reached →
      y.g.valid ∧ y.g.rev = false ∧
      g.stab x.ty ∧
      g.q (x.pipe (f.axis false)) = y.pipe false ∧
      g.q (x.pipe (f.axis true)) = y.pipe true)

def allFour (P : Ix → Prop) : Prop :=
  P 0 ∧ P 1 ∧ P 2 ∧ P 3

def Change (f : Reframe) (old new : Square) : Prop :=
  let d := old.gap f.root
  new.d = f.g.gap (if f.swap then d.flip else d) ∧
    allFour (AtCorner f old new)

/-! ### Queen -/

/-- A live triple at the end of an active pipe (cardinality checked separately). -/
def Low (p : Q) (m : Mask) : Prop :=
  let t := p.back.ty
  let n := p.g.inv.color m
  p.on ∧
    ((t = 2 ∧ n = t.pal) ∨
     (t = 3 ∧ n &&& t.pal = n ∧ t.mark &&& n ≠ t.mark))

def Clash (sq : Square) (i : Ix) (m : Mask) : Prop :=
  let x := sq.corner i
  let y := sq.corner (diagonal i)
  x.reached ∧ sq.gap i ≠ 0 ∧ sq.gap i ≠ 6 ∧
    maskCount m = 3 ∧
    Low (x.pipe false) m ∧ Low (x.pipe true) (~~~m) ∧
    ¬ (x.ty.crown ∧ y.reached ∧ y.ty.crown ∧
      (y.pipe false).on ∧ (y.pipe true).on)

/-! ### Path separators -/

def bits (p : Q) : Bits := bitsTable.row p.toNat

def flags (p : Q) (d : GapI) : Flags := flagsTable.row (p ++ d).toNat

def lowBits : Bits := 16383

/-- Candidate satisfies a set of line requirements at this stage. -/
def Accept (stage : Nat) (f : Flags) (q : Q) : Prop :=
  let miss := (bits q &&& f.forbid) ||| ((~~~bits q) &&& f.need)
  miss &&& lowBits = 0 ∧ (1 ≤ stage → miss = 0)

/-- Two lines have conflicting requirements. -/
def Conflict (stage : Nat) (f g : Flags) : Prop :=
  let both := (f.need &&& g.forbid) ||| (g.need &&& f.forbid)
  both &&& lowBits ≠ 0 ∨ (1 ≤ stage ∧ both ≠ 0)

def Allowed (stage : Nat) (a : Pair) : Prop :=
  Accept stage (flags a.p a.d) a.q ∧ (2 ≤ stage → base.pairOk a)

def Blocked (stage : Nat) (a : Pair) (e f : GapI) : Prop :=
  e.valid ∧ f.valid ∧ e = a.d.plus f ∧
    Conflict stage (flags a.p e) (flags a.q f)

def Pivoted (sq : Square) (i : Ix) (g : GI) : Prop :=
  (sq.corner i).reached ∧ g.stab (sq.corner i).ty

/-! ### Corner projection via orbits -/

def Projects.atIx (f : Projects) (i : Ix) : Project :=
  if i == 0 then f.at0 else if i == 1 then f.at1 else if i == 2 then f.at2 else f.at3

def ProjectsTo (stage : Nat) (sq : Square) (i : Ix) (proj : Project) : Prop :=
  let a := (sq.pair i).turn proj.g
  let orb := orbits.row proj.key.toNat
  (sq.corner i).reached →
    proj.g.stab (sq.corner i).ty ∧
    proj.key.toNat < orbits.size ∧ stage ≤ orb.last.toNat ∧
    (if proj.swap then a.swap else a) = orb.pair

def orbitSplit : Nat := 1682

/-- Iterate orbit × sym index, full 0:128 for the initial orbit rows
(type T), compact 0:16 for the rest. -/
def spreadSize : Nat := orbitSplit * 128 + (orbits.size - orbitSplit) * 16

def spreadRow (j : Nat) : Nat :=
  if j < orbitSplit * 128 then j / 128 else orbitSplit + (j - orbitSplit * 128) / 16

def spreadIndex (j : Nat) : SymId :=
  BitVec.ofNat 7 (if j < orbitSplit * 128 then j % 128 else j % 16)

def Spreads (i : Nat) (k : SymId) : Prop :=
  let orb := orbits.row i
  let t := orb.pair.p.ty
  let a := orb.pair.turn (sym t k)
  (t = 2 → i < orbitSplit) ∧
    Allowed orb.last.toNat a ∧ Allowed orb.last.toNat a.swap

/-! ### Checks -/

structure CoverageChecks : Prop where
  tickets : ∀ i : Nat, i < Ticket.postN.toNat →
    let r := dedup.row i
    r.1.toNat < total ∧
      Change r.2 (Ticket.read (BitVec.ofNat 18 i)).square (source.row r.1.toNat)
  queen : ∀ k : Nat, k < total - stageZero →
    Clash (source.row (stageZero + k)) (dead.row k).i (dead.row k).mask
  corners : ∀ i : Nat, i < stageZero →
    allFour (fun c => ProjectsTo (last i) (source.row i) c ((projects.row i).atIx c))
  spread : ∀ j : Nat, j < spreadSize →
    Spreads (spreadRow j) (spreadIndex j)
  paths : ∀ k : Nat, k < stageZero - finalSize →
    let h := holes.row k
    let i := finalSize + k
    let sq := source.row i
    Pivoted sq h.i h.g ∧ Blocked (last i) ((sq.pair h.i).turn h.g) h.e h.f
  prefixEq : ∀ i : Nat, i < finalSize →
    source.row i = base.square (BitVec.ofNat 18 i)

theorem allFour_apply {P : Ix → Prop} (h : allFour P) (i : Ix) : P i := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases cases with rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

end OAI.Geometry.PlaneColoring.Book.AtlasProof
