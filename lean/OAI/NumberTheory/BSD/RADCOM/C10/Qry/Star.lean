module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Term
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {ι I I' : Type} [Fintype I] [Fintype I'] {P : Pins I} {P' : Pins I'}

/-- Disjoint penalty portions inside a prefix. -/
structure Fits (lo w : ι → ℝ) (h : ℝ) : Prop where
  lo_nonneg (i) : 0 ≤ lo i
  nonneg (i) : 0 ≤ w i
  le (i) : lo i + w i ≤ h
  disjoint : Pairwise (fun i j => Disjoint (Set.Ico (lo i) (lo i + w i))
    (Set.Ico (lo j) (lo j + w j)))

/-- Query on extension by anchors. -/
structure PinEmb.Fresh (e : PinEmb P P') (q : I' → Signal) : Prop where
  surj : Function.Surjective e.pin
  zero (i) : q (e.anc i) = 0

namespace Kit

variable (s : Kit) {Y : s.N.Ob}

/-- One individual queried. -/
def query (P : Pins I) (v : Ind I) (k : ℕ) : Term s P (s.full v k) :=
  (Term.atom s P (v.atom k)).map _ (s.full v k).id

/-- Query cylindrical, exits on right. -/
def session (P : Pins I) (v : Ind I) (k : ℕ) (Y : s.N.Ob) :
    Term s P (Y * s.full v k) :=

  ((s.query P v k).amp Y).map _ ((s.full v k).swap Y)

/-- A single penalty target as a constraint on a session. -/
def constraint (v : Ind I) (k : ℕ) (l r : ℝ) (U : Term s P Y) :
    Term s P (Y * s.full v k) :=
  (U.amp (s.window v k l r)).comap _ (Y.id * s.project v k l r)

/-- Query with exit restrictions. -/
def star [Fintype ι] (v : Ind I) (k : ℕ) (p : Pens ι (Term s P Y)) (lo : ι → ℝ) :
    Term s P (Y * s.full v k) :=
  s.session P v k Y ⊓
    Finset.univ.inf fun i => s.constraint v k (lo i) (lo i + p.w i) (p.tgt i)

/-- The shift due to query variance. -/
def M (X : HMat I) (q : QCol I) : ℝ := s.a * X.quad q

/-- Pressure by fresh query test with link `z`, using portions for penalties. -/
def W [Fintype ι] (X : HMat I) (z : QCol I) (p : Pens ι (Term s P Y)) (t : ℝ) : ℝ :=
  Classical.epsilon fun w =>
   ∀ {I' : Type} [Fintype I'] {P' : Pins I'} (e : PinEmb P P') (v : Ind I') (X' : HMat I'),
    e.Fresh v.ask → P'.Legal X' → X'.select e.anc = X →
    QMat.select e.anc * (X'.mat * v.col) = z →
    v.b = s.M X' v.col + t →
    ∀ k lo, Fits lo p.w v.h →
    w = (s.star v k (p.map (·.lift e)) lo).rk X'

end Kit

def Term.F {s : Kit} {Y : s.N.Ob} (U : Term s P Y)
    (X : HMat I) (z : QCol I) (t r : ℝ) : ℝ :=
  t * U.rk X - s.W X z (.single (t + r) U) t

end OAI.NumberTheory.BSD.RADCOM.C10
