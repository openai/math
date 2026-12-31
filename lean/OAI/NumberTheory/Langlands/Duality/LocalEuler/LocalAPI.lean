module

public import OAI.NumberTheory.Langlands.Duality.ProjectiveDevissage.EulerAPI
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import OAI.NumberTheory.Langlands.RingHom.Explicit

/-! Arithmetic local Euler input interface -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open Langlands

/-- Multiplicity-weighted local multiplicative group calculation. -/
class LocalEuler : Prop where
  formula
    {p : ℕ} [Fact p.Prime]
    {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
    [LocalFld K] [LocalFld L] [IsUltrametricDist K] [IsUltrametricDist L]
    (f : K →+* L) (iso : Isometry f) (gal : f.IsGalois)
    {σ : f.Gal → Additive Lˣ → Additive Lˣ}
    (hσ : ∀ g x, ((σ g x).toMul : L) = g x.toMul)
    (s : ModSeq p σ)
    {P : FRep (ZMod p) f.Gal} (hP : P.Proj) :
    P.homDim s.red =
      P.homDim s.tor + P.h0 + (if (resChar K).val = p then absDegree K else 0) * P.dim
