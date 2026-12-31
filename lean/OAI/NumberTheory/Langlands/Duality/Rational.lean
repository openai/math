module

public import OAI.NumberTheory.Langlands.PeriodOps
public import OAI.NumberTheory.Langlands.Duality.Absolute

/-!
# Interface for local Bloch–Kato dimensions with rational coefficients
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open ArithmeticGeometry.Langlands

open Module

variable [PeriodRings]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime]

section

variable {E : Type} [Field E] [Algebra ℚ_[p] E] (X : FRep E (AbsGal K))

def deRhamHere : Prop :=
  ∀ h : (resChar K).val = p, X.DRAdmissible (pGal K p h)

/-- Tangent-space dimension. -/
def tangent : ℕ :=
  if h : (resChar K).val = p then
    finrank E (X.DdR (pGal K p h)) - finrank E (X.DdRFil (pGal K p h) 0)
  else 0

def pole : ℕ :=
  if h : (resChar K).val = p then finrank E (X.DCrisFixed (pGal K p h))
  else X.h0

variable [TopologicalSpace E] [IsTopologicalRing E]

def hc (b : BK) : ℕ := finrank E (X.localCondition p b)

end

variable {p} {X Y : FRep ℚ_[p] (AbsGal K)}

structure LocalFacts (X : FRep ℚ_[p] (AbsGal K)) : Prop where
  f : hc p X .f = X.h0 + tangent p X
  e : hc p X .f = hc p X .e + pole p X
  matched : ∀ {Y : FRep ℚ_[p] (AbsGal K)} (_ : deRhamHere p Y)
    (P : Form (cycloQ K p) X Y)
    {I : Type} [Finite I] {L : Lat X I} {M : Lat Y I},
    P.Dual L M → ∀ b, P.Match (X.localCondition p b) (Y.localCondition p b.dual)

/-- Rational local duality input. -/
class LocalRational [PeriodRings] : Prop where
  facts
    {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep ℚ_[p] (AbsGal K)} :
    X.IsContinuous → deRhamHere p X → LocalFacts X

variable [LocalRational]

theorem matches_of_dual
    (dX : deRhamHere p X) (dY : deRhamHere p Y)
    {P : Form (cycloQ K p) X Y} {I : Type} [Finite I] {L : Lat X I} {M : Lat Y I}
    (H : P.Dual L M) (b : BK) :
    P.Match (X.localCondition p b) (Y.localCondition p b.dual) :=
  (LocalRational.facts L.cont dX).matched dY P H b

omit [PeriodRings] [LocalRational] [IsUltrametricDist K] in
theorem Form.dual_lattices
    (cX : X.IsContinuous) (cY : Y.IsContinuous)
    (P : Form (cycloQ K p) X Y) (h : Function.Bijective P.b.flip) :
    ∃ (L : Lat X (Fin X.dim)) (M : Lat Y (Fin X.dim)), P.Dual L M := by
  obtain ⟨L⟩ := Lat.exists_lat cX
  exact ⟨L,P.exists_dual h (fun g => (cyclo K p g).val.prop) L cY⟩

theorem dim_g_H1
    (cX : X.IsContinuous) (dX : deRhamHere p X)
    (dY : deRhamHere p (X.daggerOver p)) :
    hc p X .g = hc p X .f + pole p (X.daggerOver p) ∧
      finrank ℚ_[p] X.H1 = hc p X .f + hc p (X.daggerOver p) .f := by
  rw [dagger_eq] at dY ⊢
  let Y := X.dual.twist (cycloQ K p).toMonoidHom
  have cY : Y.IsContinuous := cX.dual.twist _ (map_continuous (cycloQ K p))
  obtain ⟨L,M,H⟩ := Form.dual_lattices cX cY _ (evaluation_bijective ..)
  have hf : hc p Y .f + hc p X .f = finrank ℚ_[p] X.H1 := (matches_of_dual dY dX H.flip .f).dim
  have hg : hc p Y .e + hc p X .g = finrank ℚ_[p] X.H1 := (matches_of_dual dY dX H.flip .e).dim
  have he := (LocalRational.facts cY dY).e
  change _ = _ + pole p Y ∧ _ = _ + hc p Y .f
  omega

theorem matched
    {F : Type} [Field F] [NumberField F]
    {V W : FRep ℚ_[p] (AbsGal F)}
    (cV : V.IsContinuous) (cW : W.IsContinuous)
    (dV : ∀ v : FinPlace F, deRhamHere p (V.loc v))
    (dW : ∀ v : FinPlace F, deRhamHere p (W.loc v))
    (b : FinPlace F → BK) :
    Matched b V W := by
  intro v P h
  have cX : (V.loc v).IsContinuous := cV.comp _ v.loc.galMap.continuous
  have cY : (W.loc v).IsContinuous := cW.comp _ v.loc.galMap.continuous
  obtain ⟨L,M,H⟩ := P.dual_lattices cX cY h
  exact matches_of_dual (dV v) (dW v) H (b v)

end OAI.NumberTheory.Langlands.Duality
