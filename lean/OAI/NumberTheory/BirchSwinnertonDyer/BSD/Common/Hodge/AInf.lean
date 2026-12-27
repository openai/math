module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Integers
public import Mathlib.RingTheory.WittVector.Domain
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Compare

/-!
# A_inf

Defined as Witt vectors (with opaque type across modules for cheaper type checking).
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

private abbrev wittAction (p : ℕ) [Fact p.Prime] (G R : Type*) [Monoid G] [CommRing R]
    [MulSemiringAction G R] : MulSemiringAction G (WittVector p R) where
  smul g x := WittVector.map (MulSemiringAction.toRingHom _ _ g) x
  one_smul _ := WittVector.ext fun _ => one_smul _ _
  mul_smul _ _ _ := WittVector.ext fun _ => mul_smul _ _ _
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  smul_one _ := map_one _
  smul_mul _ _ _ := map_mul _ _ _

private structure WittPackage (p : Nat.Primes) where
  A : Type
  [ring : CommRing A]
  [dom : IsDomain A]
  [act : MulSemiringAction (Gp p) A]
  [alg : Algebra ℤ_[p] A]
  e : A ≃+* WittVector p (TiltInt p)
  T : TiltInt p →*₀ A
  r : A →+* TiltInt p
  F : A ≃+* A
  eT (x : _) : e (T x) = WittVector.teichmuller p x
  er (x : _) : WittVector.constantCoeff (e x) = r x
  eF (x : _) : e (F x) = WittVector.frobeniusEquiv p _ (e x)
  es (g : Gp p) (x : _) : e (g • x) = WittVector.map (MulSemiringAction.toRingHom _ _ g) (e x)
  ea (x : ℤ_[p]) : e (algebraMap _ _ x) =
    WittVector.map (ZMod.castHom (dvd_refl (p : ℕ)) (TiltInt p)) (WittVector.fromPadicInt p x)

private opaque wp (p : Nat.Primes) : WittPackage p := {
  A := WittVector p (TiltInt p)
  act := wittAction p (Gp p) (TiltInt p)
  alg := ((WittVector.map (ZMod.castHom (dvd_refl (p : ℕ)) (TiltInt p))).comp
    (WittVector.fromPadicInt p)).toAlgebra
  e := RingEquiv.refl _
  T := { WittVector.teichmuller p (R := TiltInt p) with map_zero' := WittVector.teichmuller_zero p }
  r := WittVector.constantCoeff
  F := WittVector.frobeniusEquiv p _
  eT _ := rfl
  er _ := rfl
  eF _ := rfl
  es _ _ := rfl
  ea _ := rfl
}

/-- A_inf = W(O_{Cp^flat}). -/
def AInf (p : Nat.Primes) : Type := (wp p).A

namespace AInf

variable (p : Nat.Primes)

@[no_expose] instance : CommRing (AInf p) :=
  (wp p).ring

instance : IsDomain (AInf p) :=
  (wp p).dom

variable {p}

/-- Unwrap A_inf. -/
def toWitt : AInf p ≃+* WittVector p (TiltInt p) := (wp p).e
/-- Teichmüller lift. -/
def teich : TiltInt p →*₀ AInf p :=
  (wp p).T

/-- Constant coefficient (reduction modulo p). -/
def red : AInf p →+* TiltInt p := (wp p).r

/-- Frobenius. -/
def phi : AInf p ≃+* AInf p := (wp p).F

lemma toWitt_teich (x : TiltInt p) :
    toWitt (teich x) = WittVector.teichmuller p x := (wp p).eT x

lemma constantCoeff_toWitt (x : AInf p) :
    WittVector.constantCoeff (toWitt x) = red x := (wp p).er x

lemma toWitt_phi (x : AInf p) :
    toWitt (phi x) = WittVector.frobeniusEquiv p _ (toWitt x) := (wp p).eF x

@[simp] lemma red_teich (x : TiltInt p) : red (teich x) = x := by
  rw [← constantCoeff_toWitt, toWitt_teich]
  rfl

@[no_expose] instance : MulSemiringAction (Gp p) (AInf p) :=
  (wp p).act

lemma toWitt_smul (g : Gp p) (x : AInf p) :
    toWitt (g • x) = WittVector.map (MulSemiringAction.toRingHom _ _ g) (toWitt x) := (wp p).es g x

lemma red_smul (g : Gp p) (x : AInf p) : red (g • x) = g • red x := by
  rw [← constantCoeff_toWitt, toWitt_smul, ← constantCoeff_toWitt]
  rfl

lemma teich_smul (g : Gp p) (x : TiltInt p) : teich (g • x) = g • teich x :=
  toWitt.injective (by rw [toWitt_smul, toWitt_teich, toWitt_teich,
    WittVector.map_teichmuller]; rfl)

/-- Weak topology (Witt coefficient topology). -/
instance : TopologicalSpace (AInf p) :=
  TopologicalSpace.induced (fun x => (toWitt x).coeff) inferInstance

@[expose] def padicMap : ℤ_[p] →+* AInf p :=
  toWitt.symm.toRingHom.comp
    ((WittVector.map (ZMod.castHom (dvd_refl (p : ℕ)) (TiltInt p))).comp
      (WittVector.fromPadicInt p))

@[no_expose] instance : Algebra ℤ_[p] (AInf p) := (wp p).alg

theorem algebraMap_apply (x : ℤ_[p]) : algebraMap _ (AInf p) x = padicMap x := by
  exact toWitt.eq_symm_apply.mpr ((wp p).ea x)

end AInf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
