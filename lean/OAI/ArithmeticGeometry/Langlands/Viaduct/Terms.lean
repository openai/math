module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedEval
public import OAI.NumberTheory.Langlands.TensorPP.PPPull
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Film

/-!
# Mixed ranks of the comparison experiment

The algebra of positive primitive calculations (`MixedTerm`). Its
semantics here include calculation on one draw (using ordinary reductions),
observable (normalized by duration — not normalized by ambient wire mass),
and evaluation in any joint wire system.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

/-- PP structure on neutral reductions. -/
def redPP (B : Base) (p : Nat.Primes) (d : ℝ) : PP B.R.N :=
  ((B.prime p).redPP (-d) 0).pull B.R.nIncl

def redTensor (B : Base) [B.R.NeutralTensor] (p : Nat.Primes) (d : ℝ) :
    TensorPP (redPP B p d).toRawPP :=
  ((B.prime p).redTensor (-d) 0).pull B.R.nInclT

def reduce (B : Base) [B.R.NeutralTensor] (p : Nat.Primes) (d : ℝ)
    {X} (x : B.R.wires.pred X) : (redPP B p d).pred X :=
  (B.prime p).canSpec.sp (-d) 0 (B.R.ofN X) x

variable {U : UFrame ℕ}

/-- Atoms, including **any** representative of a low cut (not necessarily cheap). -/
inductive MixedAtom (N : Negative B U) (X : B.R.N)
  | high (x : B.R.wires.pred X)
  | low (y : N.L.pred X) (a : ℕ → B.R.wires.pred X) (rep : N.Rep y a)

inductive MixedTerm (N : Negative B U) : B.R.N → Type
  | atom {X} (a : MixedAtom N X) : MixedTerm N X
  | top {X} : MixedTerm N X
  | bot {X} : MixedTerm N X
  | meet {X} (x y : MixedTerm N X) : MixedTerm N X
  | join {X} (x y : MixedTerm N X) : MixedTerm N X
  | map {X Y} (f : Mor X Y) (x : MixedTerm N X) : MixedTerm N Y
  | pre {X Y} (f : Mor X Y) (y : MixedTerm N Y) : MixedTerm N X
  | cyl {X} (Y : B.R.N) (x : MixedTerm N X) : MixedTerm N (X ⊗ₒ Y)

variable {N : Negative B U} {X : B.R.N}

def MixedAtom.termAt (n : ℕ) : MixedAtom N X → B.R.wires.pred X
  | .high x => x
  | .low _ a _ => a n

def MixedAtom.eval {J : WireSys B.R.N} (l : B.R.wires.Emb J) (r : N.L.Emb J) :
    MixedAtom N X → J.pred X
  | .high x => l x
  | .low y _ _ => r y

namespace MixedTerm

def run {P : RawPP B.R.N} (T : TensorPP P) (s : ∀ {Y}, MixedAtom N Y → P.pred Y) :
    {X : B.R.N} → MixedTerm N X → P.pred X
  | _, .atom a => s a
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .meet x y => run T s x ⊓ run T s y
  | _, .join x y => run T s x ⊔ run T s y
  | _, .map f x => P.map f (run T s x)
  | _, .pre f y => P.pre f (run T s y)
  | _, .cyl Y x => T.cyl Y (run T s x)

def eval {J : WireSys B.R.N} (l : B.R.wires.Emb J) (r : N.L.Emb J) (x : MixedTerm N X) :
    J.pred X :=
  run J.ten (fun a => a.eval l r) x

def red (n : ℕ) (p : Nat.Primes) (d : ℝ) (x : MixedTerm N X) : (redPP B p d).pred X :=
  run (redTensor B p d) (fun a => reduce B p d (a.termAt n)) x

def readout (x : MixedTerm N X) (i : FrameNo) (q : PPoint B.P) : ℝ :=
  let p := q.1
  let d := dur i.1 p
  let e : (B.prime p).Eval := q.2
  e.redLen (-d) 0 (X := B.R.nIncl X) (red i.2.2 p d x) / d

end MixedTerm

theorem redTensor_cyl (p : Nat.Primes) (d : ℝ) (Y : B.R.N) (x : (redPP B p d).pred X) :
    (redTensor B p d).cyl Y x =
      ((B.prime p).redTensor (-d) 0).cyl (B.R.nIncl Y) (X := B.R.nIncl X) x :=
  ((B.prime p).redPP (-d) 0).map_aid _

end OAI.ArithmeticGeometry.Langlands.Viaduct
