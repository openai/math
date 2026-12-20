module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
namespace Term
open Sheet

variable {s : Kit}

/-- Bound reached (on legal covariance). -/
inductive BReached :
    {I : Type} → [Fintype I] → {P : Pins I} → {Y : s.N.Ob} →
    Term s P Y → HMat I → QCol I → ℝ → Prop
  | zero {I} [Fintype I] {P : Pins I} {Y} (U : Term s P Y) (X) :
      BReached U X 0 0
  | weaken {I} [Fintype I] {P : Pins I} {Y} {U : Term s P Y} {X z d d'}
      (h : BReached U X z d) (le : d' ≤ d) :
      BReached U X z d'
  | congr {I} [Fintype I] {P : Pins I} {Y} {U V : Term s P Y} {X z d}
      (h : BReached U X z d)
      (eq : (U ⊔ V).rk X = (U ⊓ V).rk X) :
      BReached V X z d
  | amp {I} [Fintype I] {P : Pins I} {Y} {U : Term s P Y} {X z d}
      (h : BReached U X z d) (Z : s.N.Ob) :
      BReached (U.amp Z) X z (d * Z.rk)
  | map {I} [Fintype I] {P : Pins I} {Y} {U : Term s P Y} {X z d}
      (h : BReached U X z d) {Z} {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) :
      BReached (U.map Z f) X z d
  | lift {I I'} [Fintype I] [Fintype I'] {P : Pins I} {P' : Pins I'}
      {Y} {U : Term s P Y} {e : PinEmb P P'} {X z d}
      {X' : HMat I'} {z' : QCol I'}
      (h : BReached U X z d) (free : e.Free)
      (cov : X'.select e.anc = X)
      (link : QMat.select e.anc * z' = z) :
      BReached (U.lift e) X' z' d
  | exit {I} [Fintype I] {P R Q : Pins I}
      (t : PinSplit P R Q) (α : R.J ↪ ℕ)
      {Y Z} {U : Term s Q Y} {X z d}
      (h : BReached U (R.after X) (R.afterLink X z) d)
      (pos : (R.res X).PosDef)
      {f : s.N.Arr} (hf : f :ₒ s.plate R (pinTint α) * Y ⟶ Z)
      (K : Term s Q Y) {V : Term s P Z}
      (kernel : K.demote t α = U.demote t α ⊓
        (⊥ : Term s P Z).comap _ f)
      (image : V = (U.demote t α).map _ f)
      {r : ℝ} (hr : 0 ≤ r) :
      BReached V X z
        ((R.res X).det ^ s.a *
            (d + K.F (R.after X) (R.afterLink X z) r r)
          - s.M (R.res X)⁻¹ (R.mat.adj * z) * V.rk X)

end Term
end OAI.NumberTheory.BSD.RADCOM.C10
