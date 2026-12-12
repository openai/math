import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.Skein.SolidTorus.PolarCoordinates

/-!
Generation by links in the standard solid torus transports along an oriented embedding into a
chamber.
-/

/-! ## Link calculation in a chamber with a tube -/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open PhasedTangle hiding Fiber LocalPhases
open OAI.Algebra.BigradedComplex EnhancedSewing SolidTorus TorusSlopes
  ExoticSphere.Annulus.MixedDiagrams

variable {n : ℕ} {X : Manifold.Collars.OrientedManifold n}

/-- The chamber in which to calculate tube replacements. -/
abbrev AnnularDomain := ExoticSphere.AnnularWords.models.annulus.cylinder

abbrev AnnularUnit := TangleOperad.Color.empty .bare AnnularDomain

structure EmbeddedSolidTorus (Y : Manifold.Collars.OrientedManifold 3) where
  framedLink : Ribbon Y.toOpenManifold
  embedding : Manifold.Collars.OrientedEmbedding ExoticSphere.VertexCharge.diskBundle Y
  free : Disjoint framedLink.s (range embedding.f)

namespace EmbeddedSolidTorus

variable {Y : Manifold.Collars.OrientedManifold 3} (P : EmbeddedSolidTorus Y)

lemma disjoint_exterior (a : SolidTorus.FramedLink) :
    Disjoint P.framedLink.s (a.place P.embedding).s :=
  P.free.mono_right (by rintro _ ⟨x, _, rfl⟩; exact mem_range_self _)

def act (a : SolidTorus.FramedLink) :=
  P.framedLink.union (a.place P.embedding) (P.disjoint_exterior a)

lemma act_empty : P.act (Ribbon.empty _) = P.framedLink := by
  unfold act
  apply Ribbon.graph_inj
  rw [Ribbon.graph_union, Ribbon.place_empty P.embedding, Ribbon.graph_empty, union_empty]

end EmbeddedSolidTorus

variable {F : TangleOperad} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}

def GeneratedBy (g : MixedEvaluation F) (i : TangleOperad.Color h M) (u : Charge M.inside)
    (palette : Ribbon (Inner M) → ℤ → Prop) :=
  (F.category i).GeneratedInDegrees id (fun x d => ∃ a, palette a (totalDegree d) ∧ x ∈ g.val i u a)

/-- Transfer inner tube calculation to any `EmbeddedSolidTorus`. -/
structure TransportGeneration (g : MixedEvaluation F) : Prop where
  build {a : SolidTorus.FramedLink} {v : Charge AnnularDomain.inside}
    {allow : SolidTorus.FramedLink → ℤ → Prop} :
    (a.place cylinderEquiv).AdmitsFraming v →
    (∀ x ∈ g.val AnnularUnit v (a.place cylinderEquiv),
      GeneratedBy g AnnularUnit v (fun ink k => ∃ b, allow b k ∧ ink = b.place cylinderEquiv) x) →
    ∀ {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : TangleOperad.Color h M} {u} (P : EmbeddedSolidTorus M.inside),
      NoTwoTorsion M.inside.X →
      ∀ x ∈ g.val i u (P.act a),
        GeneratedBy g i u (fun ink k => ∃ b, allow b k ∧ ink = P.act b) x

  retract {a b : SolidTorus.FramedLink} {v : Charge AnnularDomain.inside} :
    (a.place cylinderEquiv).AdmitsFraming v →
    (∀ x ∈ g.val AnnularUnit v (a.place cylinderEquiv),
      ∃ y ∈ g.val AnnularUnit v (b.place cylinderEquiv), Nonempty ((F.category AnnularUnit).Retract x y)) →
    ∀ {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : TangleOperad.Color h M} {u} (P : EmbeddedSolidTorus M.inside),
      NoTwoTorsion M.inside.X →
      ∀ x ∈ g.val i u (P.act a),
        ∃ y ∈ g.val i u (P.act b), Nonempty ((F.category i).Retract x y)

end

end OAI.Geometry.Skein.SolidTorus

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open OAI.Algebra.BigradedComplex EnhancedSewing SolidTorus TorusSlopes
  ExoticSphere.Annulus.MixedDiagrams
open OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases

local instance : T2Space ExoticSphere.VertexCharge.diskBundle.X := ExoticSphere.VertexCharge.diskBundle.hausdorff

def LongitudesWithOptionalCable (a : SolidTorus.FramedLink) : Prop :=
  ∃ s : OrderedSlopes, a = layers s ∧
    ∃ n : ℕ, s.slopes = List.replicate n (1, 0) ∨
      s.slopes = List.replicate n (1, 0) ++ [(3, 1)]

def PositiveCabling (a b : SolidTorus.FramedLink) : Prop :=
  ∃ (f : Bool) (s : OrderedSlopes), b = coreWithLayers f s ∧
    (∀ p ∈ s.framedSlopes, p.slope = (2, 1)) ∧
    (f = false ↔ a.AdmitsFraming 0)

variable {F : TangleOperad}

structure CableGeneration (g : MixedEvaluation F) : Prop where
  growth {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : TangleOperad.Color h M} {u} (P : EmbeddedSolidTorus M.inside)
      (a : SolidTorus.FramedLink) :
    NoTwoTorsion M.inside.X →
    ∀ x ∈ g.val i u (P.act a),
      GeneratedBy g i u (fun ink d => ∃ b,
        PositiveCabling a b ∧ ink = P.act b ∧ (LongitudesWithOptionalCable a → 0 ≤ d)) x
  parity (s : OrderedSlopes) :
    (∀ p ∈ s.framedSlopes, Odd p.slope.1) →
    ((layers s).AdmitsFraming 0 ↔ Even s.framedSlopes.length)

end

end OAI.Geometry.Skein.SolidTorus
