module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Couplet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Collar.Collar

/-!

# Mixed polarization: pool-level signatures

For primary X,Y,Z and a morphism X ⊗ Y ⟶ Z of coefficients, a matrix with rational
coefficients compatible at finite and real places with classical columns, on distinct
pools. Dually a morphism Z ⟶ X ⊗ Y gives a matrix compatible at finite places.

These are the tensor arrows used when pooling gauges, e.g. in twists of
an elliptic curve.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Collar

open scoped ComplexConjugate _root_.Matrix
variable {C : Context} (P Q : Pool C) (X Y Z : Primary)

structure IsCouple (f : X.obj.tensor Y.obj ⟶ Z.obj)
    (T : Matrix (Q.D Z).shape ((P.D X).shape * (Q.D Y).shape : Log.Shape) C.R.W.AQ) : Prop where
  support : ∀ i j, T i j ∈ C.R.paletteAQ.live (P.supp ∪ Q.supp)
  left : ((Q.D Z).rational).proj * T = T
  right : T * mkron ((P.D X).rational).proj ((Q.D Y).rational).proj = T
  finite (p : Nat.Primes) (x y z) (h : Polar.Combines X Y Z p f x y z) :
    (T.map (C.R.af p)) *
      mkron ((P.jetD X p).col x).matrix ((Q.jetD Y p).col y).matrix =
        pad ((Q.jetD Z p).col z).matrix
  arch (x : X.obj.ι → ℂ) (y : Y.obj.ι → ℂ) (z : Z.obj.ι → ℂ)
      (hx : X.obj.conj.castInt ℂ *ᵥ x = fun i => conj (x i))
      (eq : f.matrix.castInt ℂ *ᵥ (fun i => x i.1 * y i.2) = z) :
    (T.map C.R.W.archAQ) *
      mkron (P.cCol X x).matrix (Q.cCol Y y).matrix =
      pad (Q.cCol Z z).matrix

structure IsDecouple (r : Z.obj ⟶ X.obj.tensor Y.obj)
    (T : Matrix ((P.D X).shape * (Q.D Y).shape : Log.Shape) (Q.D Z).shape C.R.W.AQ) : Prop where
  support : ∀ i j, T i j ∈ C.R.paletteAQ.live (P.supp ∪ Q.supp)
  left : mkron ((P.D X).rational).proj ((Q.D Y).rational).proj * T = T
  right : T * ((Q.D Z).rational).proj = T
  finite (p : Nat.Primes) (z) {ι : Type} [Fintype ι] (x : ι → X.dR p) (y : ι → Y.dR p)
      (h : Polar.Disperses X Y Z p r z x y) :
    (T.map (C.R.af p)) * pad ((Q.jetD Z p).col z).matrix =
      ∑ i, mkron ((P.jetD X p).col (x i)).matrix ((Q.jetD Y p).col (y i)).matrix


variable (C)

/-- Joint coupling. Good includes a common denominator. -/
def Couples (f : X.obj.tensor Y.obj ⟶ Z.obj) : Prop :=
  ∃ T, (∀ z : TwoPack.Duo C, IsCouple z.P z.Q X Y Z f (T z)) ∧
    C.R.W.plotAQ.Good (.basic 0) T

def Decouples (r : Z.obj ⟶ X.obj.tensor Y.obj) : Prop :=
  ∃ T, (∀ z : TwoPack.Duo C, IsDecouple z.P z.Q X Y Z r (T z)) ∧
    C.R.W.plotAQ.Good (.basic 0) T

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
