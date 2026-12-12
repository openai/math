import OAI.Geometry.ExoticSphere.Holonomy.Stacking
import OAI.Geometry.ExoticSphere.SlotActions.GeometricActions
import OAI.Geometry.ExoticSphere.VertexCharge.ChargeBalance
import OAI.Geometry.ExoticSphere.VertexCharge.Connectedness
import OAI.Geometry.Skein.EnhancedSewing.SupportedOperations

/-!
The phase lifts on individual slots give the basis for the vertex comparison.
-/

/-! Phase bases by placements. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Decomposition Skein.EnhancedSewing
  SlotActions
open Incidence Manifold.Gluing Manifold.TorusGluing
open Function
open scoped CohomologyCharts

def markedPointPhaseClass : Hc TorusBand 1 := torusBandPhaseClass.symm 1

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : AnnularWords.Models} {i : Seam}

namespace SlotBasis

lemma forget_pair (b : CylinderOps) (Y : Manifold.Collars.OrientedManifold 2) :
    (AnnularWords.stackingOperation b Y .lifted).forget = AnnularWords.stackingOperation b
      Y .bare :=
  BinaryOp.forget_eq
    (Skein.PhasedTangle.binary_forget _ (Holonomy.pair_vacuum ..))
    (Skein.PhasedTangle.binary_forget _ (Holonomy.pair_vacuum ..))
    ((b.stack_maps ..).1.trans (b.stack_maps ..).1.symm)
    ((b.stack_maps ..).2.trans (b.stack_maps ..).2.symm)

variable (M) (b : CylinderOps)

lemma vent : NoCompactInteriorComponent M.torus.cylinder := by
  have : PreconnectedSpace M.torus.cylinder.inside.X :=
    inferInstanceAs (PreconnectedSpace TorusBand)
  exact vent_of_inside _ (.inl (1, 1))

open Skein.TangleCategory

private lemma band {p : Band → Band} (hp : OrientedBandEmbedding p 1)
    {f : TorusBand → TorusBand} {emb : Topology.IsOpenEmbedding f}
    (e : f = Prod.map id p) {n} (x : Hc TorusBand n) :
    push emb n x = x := by
  subst f
  rw [band_push hp, one_smul]

lemma left {n} (x : Hc TorusBand n) :
    push (AnnularWords.stackingOperation b M.torus .lifted).leftEmbedding.embedding n x = x := by
  refine band (orientedBandEmbedding_pos ?_ ?_) (b.stack_maps ..).1 x
  · unfold leftHalf; fun_prop
  intro a b h
  exact div_lt_div_of_pos_right (sub_lt_sub_right (show a.val < b.val from h) _) (by norm_num)

lemma right {n} (x : Hc TorusBand n) :
    push (AnnularWords.stackingOperation b M.torus .lifted).rightEmbedding.embedding n x = x := by
  refine band (orientedBandEmbedding_pos ?_ ?_) (b.stack_maps ..).2 x
  · unfold rightHalf; fun_prop
  intro a b h
  change (a.val+1)/2 < (b.val+1)/2
  linarith [show a.val < b.val from h]

lemma basis :
    Bijective (fun v : Unit → ℤ => ∑ i, v i • push (AnnularWords.stackingOperation b
          M.torus .lifted).rightEmbedding.embedding 1 markedPointPhaseClass) := by
  have e (v : Unit → ℤ) :
      ∑ i, v i • push (AnnularWords.stackingOperation b M.torus .lifted).rightEmbedding.embedding 1 markedPointPhaseClass =
        torusBandPhaseClass.symm (v ()) := by
    rw [Fintype.sum_unique, right, markedPointPhaseClass]
    change v () • torusBandPhaseClass.symm 1 = torusBandPhaseClass.symm (v ())
    rw [← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
  simp_rw [e]
  exact torusBandPhaseClass.symm.bijective.comp (Equiv.funUnique _ _).bijective

end SlotBasis

namespace SeamModel

variable (T : SeamModel P i)

private def deepBand (w : Band) : OpenUnit :=
  ⟨(7 - w.val)/8, by constructor <;> linarith [w.property.1, w.property.2]⟩

include T in
lemma supportedInCollar_phaseClass {j : IncidentSlots i} {f : Manifold.Collars.OrientedEmbedding
      (piece P i).inside (piece P i).inside}
    (h : SupportedInCollar j f) (x) : push f.embedding 1 x = x := by
  have m : StrictAnti deepBand := fun _ _ w =>
    div_lt_div_of_pos_right (sub_lt_sub_left (show (_ : Band).val < _ from w) _) (by norm_num)
  have c : Continuous deepBand := by unfold deepBand; fun_prop
  obtain ⟨v, rfl⟩ := T.peripheralGenerators.onto x
  simp only [linearCombination, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := T.leg_phaseClass k c m markedPointPhaseClass
  rw [markedPointPhaseClass, torusBandPhaseClass.apply_symm_apply, one_smul] at e
  rw [← e]
  congr 1
  symm
  apply push_comp_eq
  funext ⟨z, w⟩
  symm
  apply h
  intro z' a ha e
  have eq := congrArg (piece P i).interiorInclusion e
  rw [leg, Manifold.Collars.CollaredPiece.interiorInclusion_innerCollar,
      Manifold.Collars.CollaredPiece.interiorInclusion_innerCollar] at eq
  have g := ((piece P i).body.collar.emb.injective eq)
  have p : (deepBand w).val = a.val := congrArg (fun z => z.2.val) g
  rw [← p] at ha
  change (7 - w.val)/8 < _ at ha
  linarith [w.property.2]

variable (m : PlacementData M P) (R : PhasedCategories)

lemma forget_lay (d : IncidentSlots i) :
    (m.lay R .lifted d).forget = m.lay R .bare d :=
  BinaryOp.forget_eq (m.perfectHull ..) (m.perfectHull ..)
    (by rw [m.left, m.left]) (by rw [m.right, m.right])

include T in
lemma left_phaseClass (d : IncidentSlots i) (h : SupportedInCollar d (m.split d).l) (x) :
    push (m.lay R .lifted d).leftEmbedding.embedding 1 x = x := by
  rw [m.left]
  exact T.supportedInCollar_phaseClass h x

lemma weft_edge (d : IncidentSlots i) : (m.split d).r.f = leg P d shallow := by
  funext ⟨z, w⟩
  obtain ⟨t, e, h⟩ := m.edge d z w
  apply (piece P i).interiorInclusion_embedding.injective
  rw [leg, Manifold.Collars.CollaredPiece.interiorInclusion_innerCollar]
  exact h.trans (congrArg _ (Subtype.ext e))

lemma right_phaseClass (d : IncidentSlots i) :
    push (m.lay R .lifted d).rightEmbedding.embedding 1 markedPointPhaseClass =
      T.peripheralPhase (T.freeBoundaries d).val := by
  rw [m.right]
  rw [push_congr (hf' := T.leg_open d shallow_cts shallow_anti) (weft_edge m d)]
  have e := T.leg_phaseClass d shallow_cts shallow_anti markedPointPhaseClass
  rw [markedPointPhaseClass, torusBandPhaseClass.apply_symm_apply, one_smul] at e
  exact e

abbrev FreeBoundary := {d : IncidentSlots i // d ≠ T.distinguishedBoundary}

lemma basis :
    Bijective (fun v : T.FreeBoundary → ℤ =>
      ∑ d, v d • push (m.lay R .lifted d.val).rightEmbedding.embedding 1 markedPointPhaseClass) := by
  simp_rw [right_phaseClass T]
  exact T.peripheralGenerators.omitOne T.distinguishedBoundary

end SeamModel
end VertexCharge

end

end OAI.Geometry.ExoticSphere
