module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FinPin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter.Forward
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


namespace Station

variable (S : Station R B D)

/-- Liftable global integral coefficient matrix. -/
abbrev WorksCoeff (x y : α → Wrd I) (F : ∀ i, Matrix (y i).ι (x i).ι ℤ) : Prop :=
  S.Works .glob 0 (fun i => (WAtom.coeff (x i) (y i) (F i)).op)

/-- Coefficient maps and arch sector operations. -/
class Basic (S : Station R B D) : Prop where
  uniform {x y} (hx : S.Valid x) (hy : S.Valid y)
      (F : ∀ i, Matrix (y i).ι (x i).ι ℤ)
      (hu : ∀ i, WW.Uniform (x i) (y i) (F i))
      (hb : ∃ C : ℤ, ∀ i k l, |F i k l| ≤ C) :
    S.WorksCoeff x y F
  geo {L M : Type} (x : WW L) (y : WW M) (j : I)
      {c : α → ℝ} (hc : Lin b.u c) (g : Coeff.GeoMap x.coeff y.coeff)
      (hx : S.Valid (fun i => x.focus j (c i)))
      (hy : S.Valid (fun i => y.focus j (c i))) :
    S.WorksCoeff (fun i => x.focus j (c i)) (fun i => y.focus j (c i)) (fun _ => g.matrix)
  archWeight {x} (hx : S.Valid x) (j : I) (s : Cut (Ctrl b.u ℝ))
      (φ : ArchSector → ℤ) (hl : IsLocallyConstant φ) :
    S.Works (.arch j s) 0 (fun i => (WAtom.archWeight (x i) j (s.atIndex i) φ).op)

/-- Cutoff changes (including compensated reverse changes) and arch Betti. -/
class Ports (S : Station R B D) : Prop where
  cutoff (a : Letter) (j : I) (c d : α → ℝ)
      (hh : ∀ i, a.Before (c i) (d i))
      (hc : S.Valid (fun i => .ins a j (c i)))
      (hd : S.Valid (fun i => .ins a j (d i))) :
    S.Works .glob 0 (fun i => .cutoff a j (c i) (d i))
  reverse (a : Letter) (j : I) (c d : α → ℝ)
      (hh : ∀ i, a.Before (c i) (d i))
      (hc : S.Valid (fun i => Wrd.ins a j (c i) * a.ballast.focus j (c i)))
      (hd : S.Valid (fun i => Wrd.ins a j (d i) * a.ballast.focus j (d i))) :
    S.Works .glob 0 (fun i => .reverse a j (c i) (d i))
  bettiOut (a : Letter) (j : I) (c : α → ℝ) (s : Cut (Ctrl b.u ℝ))
      (hc : S.Valid (fun i => .ins a j (c i)))
      (hp : a.neg = true → Poly b.u (fun i => s.val i / Real.exp (c i))) :
    S.Works (.arch j s) 0 (fun i => (WAtom.bettiOut (.ins a j (c i)) j (s.atIndex i)).op)
  bettiIn (a : Letter) (j : I) (c : α → ℝ) (s : Cut (Ctrl b.u ℝ))
      (hc : S.Valid (fun i => .ins a j (c i)))
      (hp : a.neg = false → Poly b.u (fun i => s.val i / Real.exp (c i))) :
    S.Works (.arch j s) 0 (fun i => (WAtom.bettiIn (.ins a j (c i)) j (s.atIndex i)).op)

/-- Scaled inversion on finite pins. -/
class Returns (S : Station R B D) : Prop where
  repays_right (P : PinPrime b.u) (a : Letter) (j : I) {c d s}
      (hs : Affordable b c d s)
      (hh : ∀ i, a.Before (c i) (d i))
      (hc : S.Valid (fun i => .ins a j (c i)))
      (hd : S.Valid (fun i => .ins a j (d i))) {w} (hw : S.Valid w) :
    S.Repays [D.cut (P.cut j s)] (hs.toll P ^ a.height)
      (fun i => (WOp.cutoff a j (c i) (d i)).right (w i))

/-- Transport across an edge, paying a pin on one endpoint. -/
class Transport (S : Station R B D) : Prop where
  tranSign (a : Letter) (j k : I) (c d : α → ℝ) (e : Cut (Ctrl b.u Seam))
      (w : Bool) (P : Ctrl b.u Pole)
      (he : (Gate.edge (b := b) j k e).WF)
      (hf : ∀ i, a.Forward (e.val i) (c i) (d i))
      (hp : ∀ i, Pays a.prim (e.val i) w (P i))
      (hc : S.Valid (fun i => .ins a j (c i)))
      (hd : S.Valid (fun i => .ins a k (d i))) :
    S.Works (.edge j k e) (D.plain (Twist.unary (if w then j else k) P))
      (fun i => .tranSign a j k (c i) (d i) (e.atIndex i) w (P i))

end Station

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
