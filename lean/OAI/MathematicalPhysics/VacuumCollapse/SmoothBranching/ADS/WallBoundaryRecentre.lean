module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderPiece

/-!
# Changing slice and marking

The greatest development property is intrinsic; one can
use a different smooth disk spanning to conformal infinity, expecting
it will automatically be Cauchy and that the greatest property
holds for it. This is the property `Full`. It does not fix the cut of the
cylinder at the rim and it is invariant under change of marking and
time reversal.

Cf. ABV § "Uniqueness and gluing with a marked timelike boundary";
SB ADd3, ADf3, ADl–m.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

/-- Conformal transformation of the cylinder, inducing
a change of marking. We require time orientation preservation. -/
structure IsWarp (b : cyl → cyl) (z : cyl → ℝ) : Prop where
  cd : Cd cyl cyl ∞ b
  bij : Function.Bijective b
  pos : ∀ q, 0 < z q
  conformal : ∀ q, cyl.pullback cyl b cylMetric q = z q ^ 2 • cylMetric q
  time : ∀ q, 0 < jac cyl cyl b q 0 0

def cylRev (q : cyl) : cyl := (-q.1, q.2)
def cylShift (s : ℝ) (q : cyl) : cyl := (q.1 + s, q.2)

namespace Wall

variable {M : Mfd 4} (W : Wall M)

def remark (b : cyl → cyl) : Wall M :=
  ⟨W.h, W.Ω, b ∘ W.mark⟩

def reverse : Wall M :=
  ⟨W.h.reverse, W.Ω, cylRev ∘ W.mark⟩

/-- Image of the rim of a spanning disk in the marked cylinder. -/
def rim (σ : V 3 → M) (x : sph 2) : cyl := W.mark (σ x.1)

/-- Smooth spacelike disk spanning to the face. -/
structure Span (σ : V 3 → M) : Prop extends W.Section ∞ disk σ where
  toFace : W.ToFace σ

/-- Development as in `Dev`, allowing a variable cut marking
(and not explicitly requiring global injectivity of the marking,
which one gets automatically here). -/
structure Whole (U : Set M) (σ : V 3 → M) : Prop extends W.Local ∞ U where
  span : W.Span σ
  cauchy : W.h.Cauchy U (σ '' disk)

variable {W}

lemma Whole.maps {U : Set M} {σ : V 3 → M} (h : W.Whole U σ) :
    MapsTo σ disk U :=
  mapsTo_iff_image_subset.mpr h.cauchy.subset

variable (W)

/-- Greatest reflecting development with variable cut marking. -/
structure Full (U : Set M) : Prop extends W.Good ∞ U where
  exists_whole : ∃ σ, W.Whole U σ
  whole {σ} : W.Span σ → MapsTo σ disk U → W.Whole U σ
  terminal {N : Mfd 4} {X : Wall N} {U' : Set N} {σ : V 3 → M} {τ : V 3 → N} :
    W.Whole U σ → X.Whole U' τ →
    X.data τ = W.data σ → X.rim τ = W.rim σ →
    ∃ f, X.Emb W ∞ U' U f ∧ EqOn (f ∘ τ) σ disk

/-- The greatest reflecting development theorem,
recentering and change of marking. -/
class FullAPI : Prop where
  exists_full {M : Mfd 4} {W : Wall M} {σ : V 3 → M} :
    W.Span σ →
    ∃ (N : Mfd 4) (X : Wall N), ∃ U' τ, Reg N ∞ ∧ X.Full U' ∧ X.Whole U' τ ∧
      X.data τ = W.data σ ∧ X.rim τ = W.rim σ
  full {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} :
    W.MG U σ → W.Full U
  mg {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} :
    W.Full U → W.Slice U σ → W.MG U σ
  reverse {M : Mfd 4} {W : Wall M} {U : Set M} :
    W.Full U → W.reverse.Full U
  remark {M : Mfd 4} {W : Wall M} {U : Set M} {b : cyl → cyl} {z : cyl → ℝ} :
    W.Full U → IsWarp b z → (W.remark b).Full U
  iso {M N : Mfd 4} {W : Wall M} {X : Wall N} {U : Set M} {U' : Set N}
      {σ : V 3 → M} {τ : V 3 → N} :
    W.MG U σ → X.MG U' τ → W.data σ = X.data τ →
    ∃ f, W.Emb X ∞ U U' f ∧ EqOn (f ∘ σ) τ disk ∧ f '' U = U'

namespace Full
export FullAPI (mg reverse remark)
end Full

namespace Span
export FullAPI (exists_full)
end Span

namespace MG
export FullAPI (full iso)
end MG

end Wall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
