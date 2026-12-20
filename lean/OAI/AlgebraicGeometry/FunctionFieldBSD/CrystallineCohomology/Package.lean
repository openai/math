module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Point
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Coord
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.PC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dlog
/-!
# Crystal package on one lift model

Extends the pointwise definitions by providing comparison mod p
to the universal vector extension.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open DualNumber
open scoped Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
open AGp

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k]
  {π : R →+* k} {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}

namespace QCData

variable (c : QCData m) (b : Coord U)
    {T S : Type} [CommRing T] [CommRing S]

/-- Mod p comparison.
Here `r` is the special point underneath `s` and `r'` its Frobenius.
Columns of P are used in "V-adapted" coordinates:
the left block lifts Verschiebung, the right block represents
the quotient by Verschiebung (identified with the twisted vector
space). -/
structure ModLaw [Fact p.Prime] {s : R →+* T} {ρ : T →+* S}
    (h : (p : S) = 0) {r r' : k →+* S}
    (e : ρ.comp s = r.comp π) (f : (fro p h).comp r = r') (σ : T →+* T) : Prop where
  /-- Left columns induce the Verschiebung tangent map. -/
  fst_P (x : A.TanAt r') :
    ((c.P s σ).map ρ *ᵥ (Sum.elim (b.aBasis.coord r' x) 0)) ∘ Sum.inl =
      b.aBasis.coord r ((HomOver.versch A p h f).tanPt x)
  /-- Component of d modulo the Verschiebung columns. -/
  d_pc (q : c.Q s) (x : m.Idx → S)
    (hd : ρ ∘ c.d s σ q = (c.P s σ).map ρ *ᵥ x) :
    x ∘ Sum.inr = - U.pc p h r (c.red ρ r e q)
  /-- Connection on points reducing to vtil. -/
  θ_vtil (δ : Derivation ℤ T T) (δ' : Derivation ℤ S S)
    (rel : ∀ a, δ (σ a) = p * σ (δ a))
    (comm : ∀ a, ρ (δ a) = δ' (ρ a)) (fix : δ'.Fixed (Sp.pt r'))
    (q : c.Q s) (x : A.atPt r') (hx : c.red ρ r e q = U.vtil p h f x) :
    ρ ∘ c.θ s δ q =
      (c.P s σ).map ρ *ᵥ (Sum.elim (b.aBasis.coord r' (A.dlogD _ δ' fix x)) 0)

end QCData

lemma thick_square {T S : Type} [CommRing T] [CommRing S]
    {s : R →+* T} {ρ : T →+* S} {r : k →+* S} (e : ρ.comp s = r.comp π) :
    (mapCoeff ρ).comp (thickOver s) = (thickOver r).comp π :=
  (mapCoeff_thickOver ρ e).trans (RingHom.comp_assoc ..).symm

/-- The crystal output on one model, including its laws. -/
structure Package (m : Model p π U) extends QCData m, Coord U where
  law : toQCData.Law
  modLaw [Fact p.Prime] {T S : Type} [CommRing T] [CommRing S]
    (g : GoodTest p T) {s : R →+* T} {ρ : T →+* S} (hr : Reduction p ρ)
    {r r' : k →+* S} (e : ρ.comp s = r.comp π) (f : (fro p hr.kill).comp r = r')
    {σ : T →+* T} (hσ : FrobLift p σ) :
    toQCData.ModLaw toCoord hr.kill e f σ
  /-- On tangent vectors and with σε = 0, d recovers tangent coordinates. -/
  inf_d {T S : Type} [CommRing T] [CommRing S]
    (g : GoodTest p T) {s : R →+* T} {ρ : T →+* S} (hr : Reduction p ρ)
    {r : k →+* S} (e : ρ.comp s = r.comp π)
    {σ : T[ε] →+* T[ε]} (hσ : FrobLift p σ) (hε : σ ε = 0)
    (q : Q (thickOver s)) (hq : map _ (red_thickOver s) q = 0) (i : Fin U.n) :
    ρ (d _ σ q (.inl i)).snd =
      aBasis.coord r (A.tanLogAt r (toQCData.point _ _ (thick_square e) q)) i

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
