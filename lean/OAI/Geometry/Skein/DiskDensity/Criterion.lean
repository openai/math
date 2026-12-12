import OAI.Geometry.Skein.DiskDensity.KanExtension
import OAI.Geometry.Skein.SpatialAlgebra.Envelope

/-!
Disk density requires lifting marked inputs and detecting isomorphisms after extension from disk
contexts.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder SpatialAlgebra

variable {D I : Type}

attribute [local instance] DGCat.relativeDK

variable (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

abbrev evalDiagram (F : GlobalDiagram h) : DiskDensity.Envelope h Y ⥤ DGCat :=
  contextProjection h Y ⋙ F.activeCat

variable {h Y}

theorem contextProjection_step (x : DiskDensity.Envelope h Y) {p : Topology.Prismᵒᵖ}
    (f : x.underlying.base ⟶ p) :
    (contextProjection h Y).map (pullbackStep x f) =
      Envelope.step ((contextProjection h Y).obj x) f.unop :=
  ActiveCat.Hom.ext (Index.ext rfl fun _ => Composition.operation_var ..)

theorem stable_evalDiagram {F : GlobalDiagram h} (s : PrismLocal F) :
    Grothendieck.ActiveLocal (s := contextDiagram h Y) (evalDiagram h Y F) := by
  intro i j f a
  let x : DiskDensity.Envelope h Y := ⟨⟨i, a⟩⟩
  change WeakEq (F.activeCat.map ((contextProjection h Y).map (pullbackStep x f)))
  rw [contextProjection_step]
  exact s _ _

theorem here_evalDiagram {F : GlobalDiagram h} (s : PrismLocal F) :
    (envelopeResolution h Y).IsLocal (evalDiagram h Y F) :=
  (stable_evalDiagram s).isLocal

variable (h Y) (d : D → I)

/-- The `ReflectedLan` comparison is an iso at each vertex. Stated for comparing with any
`ReflectedLan` model via any iso on the input diagram. -/
def DetectsIsomorphisms (F : GlobalDiagram h) : Prop :=
  ∀ {X : DiskDensity.Envelope h (Y ∘ d) ⥤ DGCat}
    {G : DiskDensity.Envelope h Y ⥤ DGCat}
    (e : DerivedHom X (mapEnvelope h Y d ⋙ G))
    (t : DerivedHom G (evalDiagram h Y F)),
    (envelopeResolution h Y).ReflectedLan (mapEnvelope h Y d) e →
    IsIso (e ≫ res (mapEnvelope h Y d) t) →
      ∀ x : DiskDensity.Envelope h Y, x.underlying.base = .op Topology.Prism.unit →
        IsIso (hoEval x t)

structure Density : Prop where
  surjectiveOnMarks {D I : Type} (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (d : D → I) :
    CoversDisks (Y ∘ d) → SurjectiveOnMarks h Y d
  detectsIsomorphisms [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat] [Saturated DGCat]
      {D I : Type} {h : PhaseMode} (Y : I → Manifold.Collars.OrientedManifold 2) (d : D → I) :
    CoversDisks (Y ∘ d) → ∀ (F : GlobalDiagram h), PrismLocal F → RespectsDiskTests F →
      DetectsIsomorphisms h Y d F

end

end OAI.Geometry.Skein.DiskDensity
