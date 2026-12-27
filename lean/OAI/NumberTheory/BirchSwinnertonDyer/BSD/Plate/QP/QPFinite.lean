module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CompactFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FamilyBoundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ResolveAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

/-! Finite Betti type on smooth quasi-projective varieties. -/

open CategoryTheory _root_.Topology Topology
open scoped Common.Analytic

/-- Total integral cubical homology is finitely generated. -/
theorem finiteType_pt {R : Type} [CommRing R] (X : QP R) (b : R →+* ℂ) :
    Sing.FiniteType (X.pt b) := by
  -- Base-change and compactify.
  obtain ⟨Y,hY,D,j,hj,-⟩ := (X.bc b).exists_snc
    (Y := fun _ : Empty => X.bc b) (fun i => nomatch i) (fun i => nomatch i)
  let r := RingHom.id ℂ
  have := hj.isOpen
  have h : IsEmbedding (j.pt r) := j.hom.isEmbedding_app r
  have : CompactSpace (Y.pt r) := Y.space.compactSpace_pt_of_universallyClosed r
  have : T2Space (Y.pt r) := Y.space.t2Space_pt r
  change Sing.FiniteType ((X.bc b).pt r)
  -- On the compactification, have a basis of boxes where only coordinate
  -- hyperplanes are missing from the image.
  refine .of_boxBasis h.continuous fun y => ?_
  obtain ⟨K,_,k,e,he,-⟩ := D.exists_box y Filter.univ_mem
  refine .of_crossing h e he.mem (fun i => ContinuousLinearMap.proj (k i)) ?_
  intro z hz
  rw [hj.box he (e.map_target hz), e.right_inv hz]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
