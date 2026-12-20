module
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.Rel.Closed
public import Mathlib.Topology.Irreducible

/-!
# Elliptic curve: sample detection wrappers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}

theorem irreducible_of_dense_infinite {ι : Type*} [Infinite ι]
    (f : ι → Point X) (h : ∀ s : Set ι, s.Infinite → Dense (f '' s)) :
    IrreducibleSpace (Point X) := by
  rw [irreducibleSpace_def]
  refine ⟨⟨f Classical.ofNonempty,trivial⟩,?_⟩
  change IsPreirreducible Set.univ
  intro U V hU hV
  rw [Set.univ_inter, Set.univ_inter, Set.univ_inter]
  intro hu hv
  have hf : (f ⁻¹' U).Infinite := by
    intro he
    obtain ⟨_,hx,_,hxf,rfl⟩ := (h _ he.infinite_compl).inter_open_nonempty U hU hu
    exact hxf hx
  obtain ⟨_,hx,_,hxf,rfl⟩ := (h _ hf).inter_open_nonempty V hV hv
  exact ⟨_,hxf,hx⟩

namespace Curve

open RankCircuits.EC (Geo)

theorem rational_totalPt (E : Geo) (K : Type) [Field K] :
    rational K (Curve.over E (Spec K)) = Set.range (totalPt (R := LR.of K)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_rational.mp hp
    change x = _ at hx
    subst x
    exact ⟨y,rfl⟩
  · rintro ⟨_,rfl⟩; rfl

variable [GeometryAPI]

theorem lft [ThetaAPI] [CoordAPI] (E : Geo) (A : Type) [CommRing A] [Smooth E A] :
    LFT A (Curve.over E (Spec A)) := by
  intro p
  obtain ⟨r,hr⟩ := cover_chart p
  exact ⟨_,hr, GeometryAPI.affine_chart (good_spec E A) r,
    GeometryAPI.finiteType_chart E A r⟩

variable (E : Geo) (K : Type) [Field K] [IsAlgClosed K] [Smooth E K]

theorem detect_rational : DetectZero (rational K (Curve.over E (Spec K))) := by
  rw [rational_totalPt]
  exact detectZero_k

theorem irreducibleSpace : IrreducibleSpace (Point (Curve.over E (Spec K))) := by
  have := GeometryAPI.infinite E K
  exact irreducible_of_dense_infinite (totalPt (R := LR.of K))
    (fun _ hs => (GeometryAPI.detectZero hs).dense)

end Curve
end OAI.NumberTheory.BSD.AG
