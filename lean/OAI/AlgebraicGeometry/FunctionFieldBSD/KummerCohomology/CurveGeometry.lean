module
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import all OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.Ample

public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.Marking

/-!
# Curve geometry
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


namespace CurveGeom

open OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve Order

variable {k : Type} [Field k] {X Y : Scheme.{0}}

variable [IrreducibleSpace X]

public lemma finite [AlgebraicGeometry.IsNoetherian X] (h : krullDim X ≤ 1)
    {s : Set X} (c : IsClosed s) (ne : s ≠ Set.univ) : s.Finite :=
  finite_dim_one (by rwa [Scheme.topologicalKrullDim_eq]) c ne

public lemma closed (h : krullDim X ≤ 1) (x : X) (hx : x ≠ genericPoint X) :
    IsClosed {x} := by
  have m := (krullDim_le_one_iff.mp h x).resolve_right (fun g =>
    hx (((genericPoint_specializes x).antisymm (g (genericPoint_specializes x))).eq.symm))
  apply isClosed_of_closure_subset
  intro y hy
  have p := specializes_iff_mem_closure.mpr hy
  exact (p.antisymm (m p)).eq.symm

public lemma smdim (f : X ⟶ Sp k) [Smooth f] (n : ℕ) :
    SmoothOfRelativeDimension n f ↔ krullDim X = n := by
  rw [Scheme.Hom.smoothOfRelativeDimension_iff_rdim,
    and_iff_right (inferInstance : Smooth f), ← Scheme.topologicalKrullDim_eq]
  simp_rw [← Nat.cast_inj (R := WithBot ℕ∞), f.rdim_eq_dim]
  exact forall_const _

public lemma dim_one (f : X ⟶ Sp k) [SmoothOfRelativeDimension 1 f] :
    krullDim X = 1 := by
  have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 f)).1
  simpa using (smdim f 1).mp inferInstance

public lemma affine [IsAlgClosed k]
    (f : X ⟶ Sp k) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (U : X.Opens) (ne : (U : Set X).Nonempty) (co : (U : Set X)ᶜ.Nonempty) :
    IsAffineOpen U := by
  have : ConnectedSpace (f.fiber (IsLocalRing.closedPoint k)) := by
    let e := f.fiberHomeo (IsLocalRing.closedPoint k)
    have : ConnectedSpace (f ⁻¹' {IsLocalRing.closedPoint k}) :=
      isConnected_iff_connectedSpace.mp (by
        have h : f ⁻¹' {IsLocalRing.closedPoint k} = Set.univ :=
          Set.eq_univ_of_forall fun x => Subsingleton.elim (f x) _
        exact h.symm ▸ isConnected_univ)
    exact e.symm.surjective.connectedSpace e.symm.continuous
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have := co.to_subtype
  have := (finite (dim_one f).le U.isOpen.isClosed_compl
    (fun h => (h.ge (Set.mem_univ _)) ne.some_mem)).to_subtype
  have g := (genericPoint_specializes _).mem_open U.isOpen ne.some_mem
  have c (x : ↥((U : Set X)ᶜ)) := closed (dim_one f).le x (fun e => x.property (e.symm ▸ g))
  refine affine_off_sections f _ (fun x => pointOfClosedPoint_comp _ _ (c x)) U
    (fun x => ⟨fun hx y => ?_, fun h => by_contra fun hn =>
      h ⟨x,hn⟩ ⟨default, pointOfClosedPoint_apply ..⟩⟩)
  rintro ⟨_,rfl⟩
  rw [pointOfClosedPoint_apply] at hx
  exact y.property hx


public lemma finite_morphism [Nontrivial Y] [AlgebraicGeometry.IsNoetherian X]
    (h : krullDim X ≤ 1) (f : X ⟶ Y) [IsProper f] [Surjective f] :
    IsFinite f := by
  refine finite_closed_fibers f (fun x hx => finite h
    ((Set.image_singleton .. ▸ f.isClosedMap _ hx : IsClosed {f x}).preimage f.continuous)
    (fun e => ?_))
  obtain ⟨y,ne⟩ := exists_ne (f x)
  obtain ⟨z,rfl⟩ := f.surjective y
  exact ne (e.ge (Set.mem_univ z))

end CurveGeom
end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
