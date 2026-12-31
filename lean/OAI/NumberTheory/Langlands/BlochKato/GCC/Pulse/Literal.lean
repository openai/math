module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Reads
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Play
public import OAI.NumberTheory.Langlands.GM.Certificate

/-! # Literal reading on an arithmetic window -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module GM LAG LocalWD WeilDegree

variable {p : ℕ} [Fact p.Prime] [PeriodRings]
  {F : Type} [Field F] [NumberField F]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : Type} [Fintype n] [DecidableEq n]
  {U : FRep (QpBar p) (AbsGal F)} {b : Basis n (QpBar p) U} {l : ClosureHom F K}
  {S : Type} [CommRing S] [Algebra (QpBar p) S]
  {C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S}

variable (C b l) in
/-- Proposal t literally reads Φ in some normalized tensor coordinates on the window:
on every algebraic module X (using t on the global realization)
and **every frame**, in particular the one giving actual local WD via Valid.frame.
Geometricity is included so those frames are available.
Also certifies unramifiedness on all these modules. -/
def Literal (φ : LocalWeil K)
    (t : ∀ X : FRep (QpBar p) (AbsGal F), End (QpBar p) X) : Prop :=
  (∀ X : FRep (QpBar p) (image U b), X.Algebraic →
    Eligible (X.comp (gal U b)) ∧ ((X.comp (gal U b)).galRes l).LocalGeometric) ∧
  Reads C ((gal U b).comp l.galMap.toMonoidHom) φ
    (fun X _ => t (X.comp (gal U b)))

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
