module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilGroup.Hat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PhaseActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3

open MeasureTheory Filter P2 SharedCat Common.Hodge
open scoped NNReal

variable {p : Nat.Primes}

/-- Mod-p approximation by a global integer at level K. -/
def ViaLevel (a : TiltInt p) (K : Level) : Prop :=
  ∃ z : Qbar, z ∈ K.toIntermediateField ∧ IsIntegral ℤ z ∧
    dist (TiltInt.sharp a : Cp p)
      (algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong z)) ≤ (p.val : ℝ)⁻¹

namespace PhaseActions

variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [LengthInf D]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {X : Sh I (Twist I (RefinedPole p) Seam) C}
variable {Q : C ⥤ D} [Q.Additive] {c : ℝ}

abbrev pairExp (p : Nat.Primes) (x y : I) : List (Cut (Twist I (RefinedPole p) Seam)) :=
  [expPin p x 1, expPin p y 1]

/-- Powered affine-grid relation to measure. -/
def jumpDiff (A : PhaseActions p 1 X) (x y : I)
    (a : TiltInt p) (g : WeilGroup p) (j : ℤ) :
    TowerEnd X (pairExp p x y) :=
  TowerEnd.widen (by simp [pairExp]) (A.scalar y (AInf.teich ((TiltInt.phi ^ j) a))) -
  TowerEnd.widen (by simp [pairExp]) (A.scalar x (AInf.teich ((TiltInt.phi ^ j) (g.hatTilt a))))

/-- Quantitative adjugate rank estimate on measured contacts, relative to
event rank. Constants are uniform given a delay/thickness bound and the
chosen Weil degree. -/
def Adjugate (A : PhaseActions p 1 X) (S : Sounder X Q c) (h : x ≠ y) : Prop :=
  ∀ B : ℝ, ∀ i : ℤ, ∃ C : ℝ, 1 ≤ C ∧ ∃ K₀ : Level, ∀ K ≥ K₀,
    ∀ (E : Cut Seam), E.val.Compact →
      (∀ t, E.val t ≤ B) →
      (∀ t, 0 < E.val t → |t.t| ≤ B) →
    ∀ (gx gy : GQ) (g : WeilGroup p), g.deg = i →
      (∀ t, 0 < E.val t → K.res t.g =
        K.res (gx * (ratPlace p).loc (WeilGroup.gal g) * gy⁻¹)) →
    ∀ (U : Set (Phase p × Phase p)),
      (∀ᵐ q, q ∈ U →
        K.res q.1.rep.g = K.res gx ∧ K.res q.2.rep.g = K.res gy) →
    ∀ a, ViaLevel a K → ∀ j (s : ℝ≥0) d
      (l : QSlot.Live X (pairExp p x y) (contactCuts p x y E s)),
      let r := S.listen _ (S.regular_contact p h E s) d _ l
      let e := A.pair h U
      rk (r (A.jumpDiff x y a g j * e)).coeHom ≤
        C * Real.exp (-((p.val : ℝ)^j) / (C * (1 + s))) * rk (r e).coeHom

end PhaseActions
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
