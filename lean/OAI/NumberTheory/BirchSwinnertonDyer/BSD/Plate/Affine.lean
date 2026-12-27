module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AffineSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spelling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI

/-!
# Affine calculation of derived sections

Apply binary affine splitting to the fiber of the resolution.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

open Sch Sch.All

variable {R : Type} [CommRing R]


namespace Sheaf
variable {X : Sch R} {A B : Sheaf X.All} {U : Set X.All}

lemma Flabby.affineSplit (h : A.Flabby) : A.AffineSplit := by
  intro U V c s
  obtain ⟨a,rfl⟩ := h.resOn c.affine.2.2.1.isOpen Set.inter_subset_left s
  exact ⟨a,0,by rw [map_zero, add_zero]⟩

lemma AffineSplit.fiber (h : A.AffineSplit) (k : B.AffineSplit)
    (u : A.Hom B) : u.Fiber.AffineSplit := by
  intro U V c s
  obtain ⟨⟨a,b⟩,rfl⟩ := (u.fiberOn_bijective _).surjective s
  obtain ⟨a,a',rfl⟩ := h c a
  obtain ⟨b,b',rfl⟩ := k c b
  exact ⟨u.fiberOn U ⟨a,b⟩, u.fiberOn V ⟨a',b'⟩, rfl⟩

variable [GoodBase R] [Smooth X.scheme.hom]

namespace AffineSplit

lemma on (h : A.AffineSplit) (k : B.AffineSplit) {u : A.Hom B}
    (q : u.QI) (hu : AffineRegion U) : (u.on U).QI :=
  (u.qi_on_iff_fiber U).mpr
    ((h.fiber k u).acyclic (u.qi_iff_fiber_acyclic.mp q) hu)

lemma η_on (h : A.AffineSplit) (hu : AffineRegion U) :
    (A.η.on U).QI :=
  h.on A.flabby_R.affineSplit A.qi_η hu

variable [IsAffine X.scheme.left]

lemma acyclic_Γ (h : A.AffineSplit) (ac : A.Acyclic) : A.Γ.Acyclic :=
  ((A.res _).qi_of_bijective A.res_univ_bijective).acyclic_iff.mpr
    (h.acyclic ac ⟨X.entire,X.region_entire⟩)

lemma η (h : A.AffineSplit) : A.η.Γ.QI :=
  A.η.qi_Γ_iff_fiber.mpr
    ((h.fiber A.flabby_R.affineSplit A.η).acyclic_Γ (A.η.qi_iff_fiber_acyclic.mp A.qi_η))

end AffineSplit
end Sheaf

variable [GoodBase R] {X : QP R}

/-- On affines one may calculate algebraic logarithmic de Rham via ordinary
sections. For single degrees or tails, use the same statement directly via
`((D.affineSplit.slice p).η)` etc. -/
lemma Boundary.qi_η (D : Boundary X) [IsAffine X.space.scheme.left] :
    (D.forms .alg).η.Γ.QI := D.affineSplit.η

lemma Boundary.qi_η_on (D : Boundary X) {U : Set X.space.All}
    (hu : AffineRegion U) : ((D.forms .alg).η.on U).QI :=
  D.affineSplit.η_on hu

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
