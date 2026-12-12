module

public import OAI.AlgebraicGeometry.EtalePathTransport
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Étale paths under open immersions

An étale path between points in an open subscheme of a smooth irreducible
scheme lifts to the open subscheme. Irreducible components of finite
étale covers are open and closed, so finite transport tests can be made
on irreducible covers. Compactness then gives an exact lift.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.EtalePath

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Site EtSite OverPoint LisseRepresentation

variable {k : Type} [Field k] {X Y : Scheme.{0}}
  {x y : X.GeomPt}
  (U : X.EtChart) [IsFinite U.hom]

private lemma exists_transport_eq [IrreducibleSpace X] [IrreducibleSpace U.left]
    (u : x.Lift U.hom) (v : y.Lift U.hom) :
    ∃ p : EtPath x y, transport U p u = v := by
  obtain ⟨p⟩ := nonempty_path u.up v.up
  exact ⟨_, Lift.tr_pushPath (isLisse_finiteEtale U) (fun _ => id) (by
    rw [Geom.pull_chart]; exact OverSite.taut_global U) u v p⟩

variable (π : X ⟶ Sp k) [Smooth π]
include π

private lemma exists_irreducible_cover_lift (u : x.Lift U.hom) :
    ∃ (V : X.EtChart) (_ : IsFinite V.hom) (_ : IrreducibleSpace V.left)
      (v : x.Lift V.hom) (f : V ⟶ U), v.res f = u := by
  induction x, u using Lift.induction with | taut y =>
  have h := (U.hom ≫ π).isClopen_component_of_smooth
    (irreducibleComponent_mem_irreducibleComponents y.center)
  let D : U.left.Opens := ⟨_, h.isOpen⟩
  have : IsClosedImmersion D.ι :=
    .of_isPreimmersion _ (D.range_ι.symm ▸ (show IsClosed (D : Set U.left) from h.isClosed))
  obtain ⟨v⟩ := (y.nonempty_lift_iff D.ι).mpr (by rw [D.range_ι]; exact mem_irreducibleComponent)
  exact ⟨.of (D.ι ≫ U.hom), inferInstanceAs (IsFinite (D.ι ≫ U.hom)),
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent,
    ⟨v.hom, (Category.assoc ..).symm.trans (congrArg (· ≫ _) v.fac)⟩, ⟨D.ι, rfl⟩,
    Lift.ext v.fac⟩

variable [IrreducibleSpace X]

private lemma exists_irreducible_transport_subset (p : EtPath x y)
    (N : Set (EtPath x y)) (h : N ∈ nhds p) :
    ∃ (V : X.EtChart) (_ : IsFinite V.hom) (_ : IrreducibleSpace V.left)
      (v : x.Lift V.hom), ∀ q, transport V q v = transport V p v → q ∈ N := by
  obtain ⟨U, _, u, w⟩ := exists_finiteEtale_transport_subset p N h
  obtain ⟨V, _, _, v, f, rfl⟩ := exists_irreducible_cover_lift U π u
  exact ⟨V, inferInstance, inferInstance, v,
    fun q e => w q (by rw [transport_natural, transport_natural, e])⟩

/-- All étale paths between lifted points come from the open subscheme. -/
theorem surjective_map_of_openImmersion (i : Y ⟶ X) [IsOpenImmersion i] (a b : Y.GeomPt) :
    Function.Surjective ((map i).sendPath : EtPath a b → _) := by
  have : Nonempty Y := ⟨a.center⟩
  have := i.isOpenEmbedding.irreducibleSpace
  intro p
  by_contra h
  obtain ⟨V, _, _, v, w⟩ := exists_irreducible_transport_subset π p _
    ((isCompact_range (map i).continuous_sendPath).isClosed.isOpen_compl.mem_nhds h)
  obtain ⟨t, e⟩ := (Lift.equiv b (V.isPullback i)).surjective (transport V p v)
  obtain ⟨s, rfl⟩ := (Lift.equiv a (V.isPullback i)).surjective v
  have := isFinite_pull i V
  have : Nonempty (V.pull i).left := ⟨s.up.center⟩
  have : IsOpenImmersion (V.fst i) :=
    MorphismProperty.of_isPullback (V.isPullback i).flip inferInstance
  have := (V.fst i).isOpenEmbedding.irreducibleSpace
  obtain ⟨q, rfl⟩ := exists_transport_eq _ s t
  exact w _ ((transport_map (V.isPullback i).toCommSq q s).trans e) ⟨q, rfl⟩

end OAI.AlgebraicGeometry.EtalePath
