module

public import OAI.NumberTheory.Langlands.FRep.ScalarBasic
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Literal
public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Gallery

/-! # The matrix-reading certificate for good windows and all good levels -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module FRep Prolongation WeilDegree

variable {p : ℕ} [Fact p.Prime] [PeriodRings] [LocalWDData] {ι : QpBar p ≃+* ℂ}
  {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
  {D : Wall ι W}
  {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp}
  {L : Source v →ₜ* W}

variable (D v) in
def WindowSupply : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    (r : W →ₜ* G), Function.Surjective r → Good ι D.label r v →
      ∃ (X : FRep (QpBar p) (AbsGal ℚ)), Eligible X ∧ (X.wd v).Unramified ∧
      ∃ h : Original ι (X.map ι.toRingHom), ∀ g, D.act ⟨_,h⟩ g = 1 ↔ r g = 1

variable (D l L) in
/-- At this localization and for this simultaneous compact pair:
on every good window, literal reading of Φ; and there are good windows
realizing every good level. -/
structure PulseCertificate : Prop where
  pure (Y : FRep (QpBar p) (AbsGal ℚ)) : Y.Geometric → Y.Simple → ∃ w, Y.HasWeight ι w
  reading (φ : LocalWeil v.Comp) : deg φ = 1 →
    ∃ t : ∀ X : FRep (QpBar p) (AbsGal ℚ), End (QpBar p) X,
      (∀ X, Eligible X → ∃ h : Original ι (X.map ι.toRingHom),
        ∀ (Y : FRep (QpBar p) (AbsGal ℚ)) (w : ℤ), Y.HasWeight ι w → ∀ (f : Y.Hom X) (y : Y),
          X.toMap ι.toRingHom (t X (f y)) =
            ((qCpow (LocalWeil v.Comp) (-(1/2))).val ^ w) •
              (D.act ⟨_,h⟩ (L (φ,1))).val (X.toMap ι.toRingHom (f y))) ∧
      (∀ (U : FRep (QpBar p) (AbsGal ℚ)), Eligible U → (U.wd v).Unramified →
        ∀ {n : Type} [Fintype n] [DecidableEq n] (b : Basis n (QpBar p) U)
          {S : Type} [CommRing S] [Algebra (QpBar p) S]
          {C : LocalWD.Comparison (QpBar p) (AbsGal v.Comp) (LocalWeil v.Comp) S},
          GM.Valid C → Literal b l C φ t)
  supply : WindowSupply D v

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
