module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Raiment
public import OAI.NumberTheory.Langlands.WindowTight

/-!
# Setup for the unary Raiment proof
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

/-- A donor scene. -/
structure Trio [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] where
  B : Base
  [valid : B.Valid]
  [neutral : B.R.NeutralTensor]
  T : Tower B
  [tower : T.Valid]
  [countable : SecondCountableTopology T.K]
  C : Ac.{0}
  [ab : Abel C]
  [tauDepth : TauDepth C]
  [measured : Measured C]
  [complete : LengthComplete C]
  [core : LocalCore C]
  [point : Subsingleton (Eval C)]
  [sem : SemTensor C]
  [tail : TailTensor C]
  [fg : TensorMeasured (FG C)]
  [star : StarTensor C]
  [window : WindowTensor C]
  A : Cloud
  [central : A.Central]
  G : TFun B.R.N A.N
  F : TFun A.N (FB C)
  d : Donor T.K
  s : Still T.D.sub.sys (G.seq F)
  f : Cantata d (G.seq F)
  L : Low.Dock A F
  v : f.Virtuoso L
  chorus : Chorus d s f
  staged : s.Staged d.eval
  atlas : T.Atlas
  [atlasValid : atlas.Valid]
  [atlasUnit : atlas.Unit]
  rhythm : Rhythm d f atlas
  q : Nat.Primes
  travel : q ≠ d.p

namespace Trio

attribute [scoped instance] valid neutral tower countable ab tauDepth measured complete core
  point sem tail fg star window central atlasValid atlasUnit

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

abbrev lvl : c.T.Level := .full
abbrev S := c.lvl.unary
abbrev J : c.S.Sub := c.T.atLevel c.d.joined
abbrev rung (n : ℕ) : c.S.Sub := c.T.atLevel (c.d.rung n)
abbrev Pt := Cyc.Pt c.d.p
abbrev D := chart c.d.p
abbrev tape : c.lvl.IsTape c.atlas.label := c.atlas.isTape
abbrev guitar : Pod.Gens c.A c.D := c.f.guitar c.v.toFingered
abbrev wire (w : NNReal) := c.tape.wire w

/-- Active audience. -/
abbrev ev (t : ℝ) := c.G.toAF.seq (c.A.W.eval t)
abbrev rankPP (t : ℝ) := (c.ev t).rankPP
abbrev EV (t : ℝ) := c.A.W.eval t

/-- Passive audience. -/
abbrev winEv (t : ℝ) := (c.G.seq c.F).toAF.seq (win t)

/-- Generic. -/
abbrev genEv := (c.G.seq c.F).seq (genT c.C)

open Classical in
/-- If covered, see a cut. -/
def lift (x : c.S.pred X) : c.J.sys.pred X := if h : c.J.mem x then ⟨x,h⟩ else ⊥

lemma incl {x : c.S.pred X} (h : c.J.mem x) :
    c.J.incl (c.lift x) = x := by erw [lift, dite_eq_left h]; rfl

@[simp] lemma lift_incl (x : c.J.sys.pred X) : c.lift (c.J.incl x) = x :=
  c.J.incl.injective (c.incl (c.J.incl_mem x))

/-- Passive window. -/
def view (z : c.Pt) (t) (x : c.S.pred X) : Sb (c.winEv t X) :=
  c.f.cut z.val t (c.lift x)

/-- Active window. -/
def sp (z : c.Pt) {t} (ht : 0 < t) (x : c.S.pred X) : Sb (c.ev t X) :=
  c.L.cut ht (c.view z t x)

/-- Generic view. -/
def generic (z : c.Pt) (x : c.S.pred X) : Sb (c.genEv X) :=
  c.f.genCut z.val (c.lift x)

theorem view_eq (z : c.Pt) (t) (x : c.S.pred X) :
    c.view z t x = genRed t (c.generic z x) := rfl


theorem cover {n} {x : c.S.pred X} (hx : (c.rung n).mem x) :
    c.J.mem x := c.T.atLevel_anti (c.d.joined_rung n) hx

theorem far : some c.q ≠ some c.d.p := fun h => c.travel (Option.some.inj h)

theorem uses (p) : p ∈ c.atlas.tape.uses := by rw [c.atlas.uses]; trivial

abbrev χ [HaveTight] := c.lvl.compactPt (some c.d.p) c.d.eval
abbrev read [HaveTight] := c.lvl.evalRead (some c.d.p) c.d.eval
abbrev residue [HaveTight] (x : c.S.pred X) := c.χ.residue x

abbrev tightLaws [HaveTight] := c.tape.tightLaws

end Trio
end OAI.NumberTheory.Langlands.ArithmeticShtukas
