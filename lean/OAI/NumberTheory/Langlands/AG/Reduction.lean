module

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.DescentAPI

import OAI.NumberTheory.Langlands.AG.EmbeddingProof
import OAI.NumberTheory.Langlands.AG.DescentProof
import OAI.NumberTheory.Langlands.AG.AffineChart
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Short

/-!
# Reduction of the elementary ampleness APIs

Remaining inputs: projective space proper, affine morphisms target-local.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC

local instance descentInputs (k : Type) [CommRing k] : DescentInputs k where
  short f c h := by
    have ha i : Affine (pb.fst f (Spec.map (c.f i))) :=
      ((IsAffine.spec _).affine (.spec _) _).pb_fst f
    exact (c.joint.base (fun i => (pb.isPullback f _).flip)).presentation
      (fun i => (ha i).representable) (fun i => (ha i).quasiCompact)

public theorem reduce_ample [∀ k : Type, ∀ [CommRing k], TargetLocal (k := k) Affine]
    (hp : ∀ {k : Type} [CommRing k] (X : Space k) (ι : Type) [Finite ι],
      Proper (ProjSpace.π X ι)) : AmpleAPI ∧ EmbeddingAPI ∧ AmpleDescent := by
  have (k : Type) [CommRing k] : ProperProj k := ⟨hp, fun X _ _ i => ProjSpace.affine_coord X i⟩
  have (k : Type) [CommRing k] : ProjFacts k := ProperProj.facts
  have : AmpleAPI := proveAmpleAPI
  exact ⟨this, proveEmbeddingAPI, proveAmpleDescent⟩

end OAI.NumberTheory.Langlands.AG
