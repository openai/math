module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension

/-!
# An irreducible pointed finite-type scheme over a field is geometrically connected
-/

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type} [Field k] {X : Scheme.{0}}

private lemma connected_projection {Y : Scheme.{0}} [IrreducibleSpace X] (p : Y ⟶ X)
    [Flat p] [UniversallyClosed p] (x : X) (y : Y)
    (hy : ∀ z, p z = x → z = y) : ConnectedSpace Y := by
  have in_clopen (U : Set Y) (h : IsClopen U) (n : U.Nonempty) : y ∈ U := by
    have g := (Flat.generalizingMap p).stableUnderGeneralization_image h.isOpen.stableUnderGeneralization
    have gen : genericPoint X ∈ p '' U :=
      g (genericPoint_specializes _) (Set.mem_image_of_mem _ n.choose_spec)
    obtain ⟨z, hz, eq⟩ := (genericPoint_specializes x).mem_closed
      (p.isClosedMap _ h.isClosed) gen
    exact hy z eq ▸ hz
  have : PreconnectedSpace Y := preconnectedSpace_iff_clopen.mpr fun U h => by
    by_contra! bad
    exact in_clopen _ h.compl (Set.nonempty_compl.mpr bad.2)
      (in_clopen _ h bad.1)
  exact ⟨⟨y⟩⟩

public lemma Scheme.Hom.geom_conn_of_section (f : X ⟶ Sp k)
    [IrreducibleSpace X] [LocallyOfFiniteType f] [QuasiCompact f]
    (s : Sp k ⟶ X) (e : s ≫ f = 𝟙 _) :
    GeometricallyConnected f := by
  let K := AlgebraicClosure k
  let u := Sp.map (algebraMap k K)
  have : Surjective u := ⟨Function.surjective_to_subsingleton _⟩
  have : IsIntegralHom u :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral k K))
  have pb := IsPullback.of_hasPullback f u
  refine OAI.NumberTheory.Transcendence.AGp.descent_geomConnected pb
    ((geometricallyConnected_iff_of_algClosed _).mpr ?_)
  let t : Sp K ⟶ pullback f u := pullback.lift (u ≫ s) (𝟙 _) (by simp [e])
  have pt : IsPullback u t s (pullback.fst f u) :=
    IsPullback.of_bot (by rw [pullback.lift_snd, e]; exact .of_vert_isIso ⟨by simp⟩)
      (pullback.lift_fst ..).symm pb
  refine connected_projection (pullback.fst f u) (s (IsLocalRing.closedPoint k)) (t (IsLocalRing.closedPoint K))
    (fun z hz => ?_)
  obtain ⟨w, _, rfl⟩ := Scheme.exists_preimage_of_isPullback pt _ z hz.symm
  rw [Subsingleton.elim w (IsLocalRing.closedPoint K)]

/-- Fiberwise variant. -/
public lemma Scheme.Hom.geom_conn_of_fibers {S : Scheme.{0}} (f : X ⟶ S)
    [Smooth f] [QuasiCompact f] (s : S ⟶ X) (e : s ≫ f = 𝟙 _)
    (h : ∀ z, _root_.IsConnected (f ⁻¹' {z})) :
    GeometricallyConnected f := by
  rw [GeometricallyConnected.iff_geometricallyConnected_fiber]
  intro z
  have : ConnectedSpace (f.fiber z) := by
    exact (f.fiberHomeo z).connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp (h z))
  let g : f.fiber z ⟶ Sp (S.residueField z) := f.fiberToSpecResidueField z
  have : Smooth g := inferInstanceAs (Smooth (pullback.snd f (S.fromSpecResidueField z)))
  have : QuasiCompact g :=
    inferInstanceAs (QuasiCompact (pullback.snd f (S.fromSpecResidueField z)))
  have := g.isIntegral_of_smooth
  exact geom_conn_of_section g
    (pullback.lift (S.fromSpecResidueField z ≫ s) (𝟙 _) (by
      rw [Category.assoc,e,Category.comp_id]
      exact (Category.id_comp _).symm))
    (pullback.lift_snd ..)

end AlgebraicGeometry
