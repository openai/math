module

public import OAI.NumberTheory.EllipticRank.Geo.Env
public import OAI.NumberTheory.EllipticRank.Geo.Clock
public import OAI.NumberTheory.EllipticRank.SAM.Port
public import OAI.NumberTheory.EllipticRank.Housing.Action
public import OAI.NumberTheory.EllipticRank.Housing.Ready

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX
open OAI.NumberTheory.EllipticRank.Housing

set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

/-- Activation property needed from Flux. -/
def Active (L : ℝˢ) {e : ★(Env)} {S : ★(Stock e.d)} {V : C.Obj}
    (a : Action e S V) : Prop :=
  ∀ (g : ★(S.Table)), ★(Ready e S L⁻¹ g) → (a.gate g).ker = ⊥

/-- Failure of short-seed permutation expansion under activation hypotheses
(plus constraints on summation scale, length, and injectivity of
multiplication by two). -/
def Veto (L : ℝˢ) (e : ★(Env)) (S : ★(Stock e.d)) : Prop :=
  ∀ {G : Scale} {kx : Sig G} {C : HX G kx} (h : EjS 2 ≤ G) (V : C.Obj),
    V.dim = 1 → (Hom.id V + Hom.id V).ker = ⊥ →
    ∀ a : Action e S V, Active L a → ¬ SAM.Port (clock h) V

/-- In explicit environment (so dependent transports can be handled
locally when plugging this into clients). -/
def Can (L : ℝˢ) (e : ★(Env)) : Prop :=
  ∃ S : ★(Stock e.d), ★(Fits e S) ∧ Veto L e S

/-- Geo target: a fitting stock with veto. See `relative` in Geo/Relative. -/
def Goal : Prop :=
  ∀ L : ℝˢ, Large L → Can L (env L)

end OAI.NumberTheory.EllipticRank.Geo
