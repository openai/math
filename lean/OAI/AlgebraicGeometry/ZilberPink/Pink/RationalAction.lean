module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalLie
public import OAI.NumberTheory.Transcendence.Groups.Representation.Basic

/-!
# Rational actions on a coordinate vector space as QGrp morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp} {n : Type} [Fintype n] [DecidableEq n]

def stdOp : Representation ℂ G G.V := tautRep G.sub

lemma stdOp_eq (g : G) (v) : stdOp g v = G.mat g *ᵥ v :=
  tautRep_apply _ g v

lemma stdOp_gal (σ) (g : G) (v) :
    stdOp (G.gal σ g) (twist σ v) = twist σ (stdOp g v) := by
  rw [stdOp_eq,stdOp_eq,twist_matrix_mulVec]; rfl

lemma stdOp_ext {g h : G} (e : ∀ v, stdOp g v = stdOp h v) : g = h :=
  tautRep_injective G.sub (LinearMap.ext e)

lemma stdOp_regular : CoeffRegular (stdOp (G := G)) := coeffRegular_taut _

lemma regular_stdOp {X : Type} [Preaffine X] {a : X → G} {u : X → G.V}
    (ha : Regular a) (hu : Regular u) :
    Regular (fun x => stdOp (a x) (u x)) := by
  simp only [stdOp_eq]
  exact ha.subtype_val.units_val.matrix_mulVec hu

variable (ρ : Representation ℂ G (n → ℂ)) (hr : CoeffRegular ρ)
  (hg : ∀ σ g v, ρ (G.gal σ g) (twist σ v) = twist σ (ρ g v))

lemma pi_repMatrix (g) (v) :
    (repMatrix ρ (Pi.basisFun ℂ n) g).val *ᵥ v = ρ g v := by
  simpa [toRep_apply] using toRep_repMatrix ρ (Pi.basisFun ℂ n) g v

def ofAction : G.Rep n :=
  ofRep _ (hr.regular_repMatrix (Pi.basisFun ℂ n)) (by
    intro σ _ g h h'
    apply Units.ext
    let x : G := ⟨g,h⟩
    change twist σ (repMatrix ρ _ x).val = (repMatrix ρ _ (G.gal σ x)).val
    refine ext_of_mulVec_single fun i => ?_
    rw [← twist_twist_symm σ (Pi.single i 1 : n → ℂ),← twist_matrix_mulVec,
      pi_repMatrix,pi_repMatrix,hg])

lemma stdOp_ofAction (g v) : stdOp (ofAction ρ hr hg g) v = ρ g v := by
  rw [stdOp_eq]
  exact pi_repMatrix ρ g v
