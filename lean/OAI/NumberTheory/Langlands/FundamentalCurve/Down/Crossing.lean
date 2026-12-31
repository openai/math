module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Needle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Echo
public import OAI.NumberTheory.Langlands.ED.Splitting

/-! Axis reconstruction contracts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open CategoryTheory.Langlands

open ED Code Torsion ArithmeticIntersections Arith
open scoped Ac

section

variable {T : Arith} {C : Ac.{0}} [Tensor C] {X Y : C}

abbrev fiber (g : TFun T.G C) : AF T.B C := T.gen.seq g.toAF

variable {g : TFun T.G C} {d e : Type} [Fintype d] [Fintype e]

/-- Pair of anchors. -/
def pairAnchor (g : TFun T.G C) {A B : T.B} (u : Mor (fiber g A) X)
    (v : Mor (fiber g B) Y) : Mor (fiber g (A ⊗ₒ B)) (X ⊗ₒ Y) :=
  (g.mul (T.gen A) (T.gen B)).inv ≫ₐ u ⊗ₐ v

def rightAmp (Y : C) (F : d → P → Mor X X) : d → P → Mor (X ⊗ₒ Y) (X ⊗ₒ Y) :=
  fun i t => F i t ▷ₐ Y

def duetAmp (F : d → P → Mor X X) (G : e → P → Mor Y Y) :
    d ⊕ e → P → Mor (X ⊗ₒ Y) (X ⊗ₒ Y) :=
  Sum.elim (rightAmp Y F) (fun i t => X ◁ₐ G i t)

end

/-- Crossings over arithmetic T. -/
structure Crossings [Division] [TorsionData] [Phases]
    {T : Arith} (s : Scalar T) {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]
    (g : TFun T.G C) : Prop where
  /-- Pull signature from rows of the matrix, along a natural anchor inclusion
into the substituted ambient diagram. -/
  pluck {d e : Type} [Fintype d] [Fintype e]
    {A : Diagram d T.B} (hA : s.Horizontal A)
    {B : Diagram e C} {M : Matrix d e P}
    (u) (hu : (A.post (fiber g)).Natural (B.subst M) Set.univ u)
    (mono : ∀ W, (u W).Monic)
    {X : C} (v : Mor (B 0) X) {F : d → P → Mor X X}
    (hF : ∀ i, Needle B v (M i) (F i)) :
    Beacon (A.post (fiber g)) (u 0 ≫ₐ (rowBase B M).hom ≫ₐ v) F
  /-- Signature with spectator. -/
  right {d : Type} [Fintype d] {A : Diagram d T.B}
    {X Y : C} {u : Mor (fiber g (A 0)) X} {F : d → P → Mor X X}
    (hA : Beacon (A.post (fiber g)) u F)
    {Q : T.B} (v : Mor (fiber g Q) Y) :
    Beacon ((A.post (tRight Q)).post (fiber g)) (pairAnchor g u v) (rightAmp Y F)
  /-- Reconstruct integral isomorphism. -/
  align {d : Type} [Fintype d] {A B : Diagram d T.B}
    (hA : s.Horizontal A) (hB : s.Horizontal B)
    {X : C} {F : d → P → Mor X X} {u v}
    (hu : Beacon (A.post (fiber g)) u F)
    (hv : Beacon (B.post (fiber g)) v F)
    (mono : v.Monic)
    (i : IsoA (A 0) (B 0)) (hi : (fiber g).map i.hom ≫ₐ v = u) :
    ∃ k : ∀ W, IsoA (A W) (B W),
      A.Natural B Set.univ (fun W => (k W).hom) ∧ k 0 = i
  /-- Tensor split. -/
  splay {d e : Type} [Fintype d] [Fintype e]
    {A : Diagram d T.B} {B : Diagram e T.B} {Z : Diagram (d ⊕ e) T.B}
    (hA : s.Horizontal A) (hB : s.Horizontal B) (hZ : s.Horizontal Z)
    {X Y : C} {F : d → P → Mor X X} {G : e → P → Mor Y Y} {u v w}
    (hu : Beacon (A.post (fiber g)) u F)
    (hv : Beacon (B.post (fiber g)) v G)
    (hw : Beacon (Z.post (fiber g)) w (duetAmp F G))
    (mono : (pairAnchor g u v).Monic)
    (i : IsoA (Z 0) (A 0 ⊗ₒ B 0)) (hi : (fiber g).map i.hom ≫ₐ pairAnchor g u v = w) :
    ∃ k : Splitting (tensorBi T.B) Set.univ Set.univ A B Z,
      k.isoAt (Set.mem_univ 0) (Set.mem_univ 0) (by simp) = i

class CrossingAPI [Division] [TorsionData] [Phases] : Prop where
  crossings {T : Arith} {s : Scalar T} (hs : s.Valid)
    {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]
    {g : TFun T.G C} (tight : g.toAF.Scales 1) : Crossings s g

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
