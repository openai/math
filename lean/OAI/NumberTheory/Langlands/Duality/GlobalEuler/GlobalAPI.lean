module

public import OAI.NumberTheory.Langlands.Duality.ProjectiveDevissage.EulerAPI
public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.AdeleLevel

/-! Arithmetic global Euler input interface -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open Langlands

/-- Multiplicity-weighted S-unit calculation. -/
class GlobalEuler : Prop where
  formula
    {p : ℕ} [Fact p.Prime]
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    (f : K →+* L) (gal : f.IsGalois)
    (e : L →+* AlgClosure K) (he : ∀ x, e (f x) = algebraMap _ _ x)
    (q : AbsGal K →* f.Gal) (hq : ∀ g x, e (q g x) = g (e x))
    (S : Finset (Place K)) (hS : ∀ v, Place.infinite v ∈ S)
    (T : Set (Place L)) (hT : ∀ w, w ∈ T ↔ w.restrict f ∈ S)
    {σ : f.Gal → Additive (sUnits T) → Additive (sUnits T)}
    (hσ : ∀ g x, ((σ g x).toMul.val : L) = g x.toMul.val)
    (s : ModSeq p σ)
    {P : FRep (ZMod p) f.Gal} (hP : P.Proj) :
    P.homDim s.red + P.h0 =
      P.homDim s.tor + ∑ v ∈ S, ((P.comp q).comp v.loc.galMap.toMonoidHom).h0
