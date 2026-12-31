module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Curve
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Beam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Invertible

/-!
# Curve finiteness interface
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Sh

/-- Projective smooth curves and residue coefficients. -/
class CurveBeam : Prop where
  beam {C X : Spc} [IsScheme X] {f : C ⟶ X} (hf : Curve f) {ℓ : ℕ} [Fact ℓ.Prime]
      (inv : InvertibleOn X ℓ) :
    (residue etale C ℓ).Beam f 2
  top {C : Spc} {K : Type} [Field K] [IsAlgClosed K] {f : C ⟶ spec K}
      (hf : Curve f) (hc : ConnectedSpace C.Pt)
      {ℓ : ℕ} [Fact ℓ.Prime] (inv : InvertibleOn (spec K) ℓ) :
    Nat.card ((residue etale C ℓ).H 2) = ℓ

lemma Sh.residue_lisse (S : Site) (X : Spc) (n : ℕ) [NeZero n] : (residue S X n).FinLisse :=
  have h : (residue S X n).Framed (𝟙 X) :=
    ⟨ULift (ZMod n),inferInstance,fun i _ => i,const_mem S (M := Ab.residue n) (𝟙 X),fun _ => Function.bijective_id⟩
  h.lisse

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
