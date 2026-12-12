import Mathlib.Geometry.Manifold.VectorField.Pullback
import OAI.Geometry.ExoticSphere.Lattice.Surgery

/-!
Filling a cuff in each of regions 6 and 7 gives two cable spaces. The circle action on region 6
rotates the base twice as fast as the disk.
-/

/-! ## The order two cone holes -/

namespace OAI.Geometry.ExoticSphere.Lattice.CableFilling

open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (AmbientGluing SmoothGluing)
open scoped ContDiff
noncomputable section
abbrev product6 := body CuspB.cableProfile.pants

abbrev product7 := body CuspC.innerPants

abbrev source6 := product6.sum solid

abbrev source7 := product7.sum solid

abbrev freeCharts := Parametrization.copies (Fin 2)

def height6 : Fin 3 → ℤ := ![0, 1, 0]

def height7 : Fin 3 → ℤ := ![1, 0, 1]

def freeIndex6 (j : Fin 2) : Fin 3 := ![0, 2] j

def freeIndex7 (j : Fin 2) : Fin 3 := ![1, 2] j

abbrev slope7 : TorusMatrix := CuspC.freeMatrix * fillingShear

abbrev Port := Fin 3 ⊕ Unit

def coneRoute6 : ComponentMap Unit Port := ⟨fun _ => inl 1, fun _ => CuspB.coneMatrix⟩

def coneRoute7 : ComponentMap Unit Port := ⟨fun _ => inl 0, fun _ => slope7⟩

def freeRoute6 : ComponentMap (Fin 2) Port :=
  ⟨inl ∘ freeIndex6, fun i => TorusMatrix.shear (height6 (freeIndex6 i))⟩

def freeRoute7 : ComponentMap (Fin 2) Port :=
  ⟨inl ∘ freeIndex7, fun i => TorusMatrix.shear (height7 (freeIndex7 i))⟩

def matching6 : Matching CableFilling.Port Unit (Fin 2) where
  p := ComponentMap.reindex inr
  q := coneRoute6
  freeRoute := freeRoute6
  bijective := by
    constructor
    · unfold Injective; decide
    unfold Surjective; decide

def matching7 : Matching CableFilling.Port Unit (Fin 2) where
  p := coneRoute7
  q := ComponentMap.reindex inr
  freeRoute := freeRoute7
  bijective := by
    constructor
    · unfold Injective; decide
    unfold Surjective; decide

def seam6 :=
  matching6.gluing ((CircleProduct.parametrization 3).sum Parametrization.single)
    Parametrization.single freeCharts

def seam7 :=
  matching7.gluing ((CircleProduct.parametrization 3).sum Parametrization.single)
    Parametrization.single freeCharts

abbrev gluing6 := seam6.collars source6

abbrev gluing7 := seam7.collars source7

abbrev Cable6 := gluing6.embeddings.Glued

abbrev Cable7 := gluing7.embeddings.Glued

def body6 : CollaredManifold Cable6 (tori (Fin 2)) := seam6.quotientManifold _

def body7 : CollaredManifold Cable7 (tori (Fin 2)) := seam7.quotientManifold _

abbrev project6 := gluing6.embeddings.projection

abbrev project7 := gluing7.embeddings.projection

def quotient6 : SmoothGluing source6 seam6 body6 project6 := seam6.quotientGluing source6

def quotient7 : SmoothGluing source7 seam7 body7 project7 := seam7.quotientGluing source7

lemma realizes_seam6 :
    matching6.Realizes ((CircleProduct.parametrization 3).sum Parametrization.single)
      Parametrization.single freeCharts seam6 :=
  Matching.realizes_gluing ..

lemma realizes_seam7 :
    matching7.Realizes ((CircleProduct.parametrization 3).sum Parametrization.single)
      Parametrization.single freeCharts seam7 :=
  Matching.realizes_gluing ..

end

end OAI.Geometry.ExoticSphere.Lattice.CableFilling

/-! ## Tangent framing on the cable seam and double translation (166) -/

namespace OAI.Geometry.ExoticSphere

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold
namespace Lattice.CuspB.CableAction
open Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Pants
  CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates CircleProduct
open scoped ContDiff
noncomputable section
open RotatingPants CableFilling Manifold.Gluing.BoundaryPairing
open Sum (inl inr)

lemma seam_p (w : Manifold.TorusModel.Torus) : seam6.left w = inr w := by
 have k := realizes_seam6.src.map_chart () w
 change seam6.left w = _ at k
 exact k.trans (congrArg inr (TorusMatrix.one_act w))

lemma seam_q (w : Manifold.TorusModel.Torus) :
    seam6.right w = inl ((CircleProduct.parametrization 3).chart 1 (coneMatrix.act w)) :=
  realizes_seam6.dest.map_chart () w

lemma collar_p (w : Manifold.TorusModel.Torus) (d : Half) :
    source6.collar.map (seam6.left w, d) = inr (solidCollar w d) :=
  congrArg (fun (z : _) => source6.collar.map (z, d)) (seam_p w)

lemma collar_q (w : Manifold.TorusModel.Torus) (d : Half) :
    source6.collar.map (seam6.right w, d) = inl (coneCollar (coneMatrix.act w) d) :=
  congrArg (fun (z : _) => source6.collar.map (z, d)) (seam_q w)

def includePieces : Space cableProfile.pants ⊕ SolidTorus.Space → CirclePlane :=
  Sum.elim includeCable includeSolid

lemma includePieces_mem (x) : includePieces x ∈ region B := by
 cases x with
 | inl x => exact ((cable_range _).1 (mem_range_self x)).1
 | inr x => exact solid_mem _ (mem_range_self x)

lemma norm_le (x) : ‖(includePieces x).2‖ ≤ nodeRadius := by
 cases x with
 | inl x => exact ((cable_range _).1 (mem_range_self x)).2.2
 | inr x => exact ((solid_range _).1 (mem_range_self x)).trans (by norm_num [epsilon,nodeRadius])

lemma seam_eq (x) :
    includePieces (gluing6.embeddings.p x) = includePieces (gluing6.embeddings.q x) := by
 change includePieces (source6.collar.map (seam6.left x, 0)) = includePieces
   (source6.collar.map (seam6.right x, 0))
 rw (transparency := .default) [collar_p, collar_q]; change includeSolid _ = includeCable _
 rw (transparency := .default) [includeSolid_collar, includeCable_cone, Band.neg_zero,
     Band.pos_zero]

lemma eq_of_equivalent {x y} (e : gluing6.embeddings.Identified x y) :
    includePieces x = includePieces y := by
 cases e with
 | refl => rfl
 | forward x => exact seam_eq x
 | backward x => exact (seam_eq x).symm

lemma eq_on_interface {x : Space cableProfile.pants} {y : SolidTorus.Space}
    (h : includePieces (inr y) = includePieces (inl x)) :
    gluing6.embeddings.Paired (inr y) (inl x) := by
 change includeSolid y = includeCable x at h
 have p : ‖(includeSolid y).2‖ = epsilon :=
   le_antisymm ((solid_range _).1 (mem_range_self y))
     (h.symm ▸ ((cable_range _).1 (mem_range_self x)).2.1)
 obtain ⟨w, k⟩ := (SolidTorus.mem_boundary_iff _).2 p
 exact ⟨w, (collar_p w 0).trans (congrArg inr (SolidTorus.inclusion_closedEmbedding.injective ((includeSolid_collar w 0).trans (by rw [Band.neg_zero]; exact k)))),
   (collar_q w 0).trans (congrArg inl ((cableProfile.embed_closedEmbedding true).injective ((includeCable_cone w 0).trans (k.trans h))))⟩

lemma quotient_eq_of_eq {x y} (e : includePieces x = includePieces y) :
    project6 x = project6 y := by
 apply (quotient6.model.eq_iff ..).2; apply gluing6.embeddings.identified_iff .. |>.2
 rcases x with x|x <;> rcases y with y|y
 · exact Or.inl (congrArg inl ((cableProfile.embed_closedEmbedding true).injective e))
 · exact Or.inr (Or.inr (eq_on_interface e.symm))
 · exact Or.inr (Or.inl (eq_on_interface e))
 exact Or.inl (congrArg inr (SolidTorus.inclusion_closedEmbedding.injective e))

def embedding : Cable6 → CirclePlane :=
  Quotient.lift includePieces (fun _ _ h => eq_of_equivalent h)

lemma embedding_mk (x) : embedding (project6 x) = includePieces x := rfl

lemma embedding_mem (x) : embedding x ∈ region B ∧ ‖(embedding x).2‖ ≤ nodeRadius := by
 obtain ⟨w, rfl⟩ := quotient6.model.quotientMap.surjective x
 exact ⟨includePieces_mem w, norm_le w⟩

lemma mem_range_iff (x : CirclePlane) :
    x ∈ range embedding ↔ x ∈ region B ∧ ‖x.2‖ ≤ nodeRadius := by
 constructor
 · rintro ⟨u, rfl⟩; exact embedding_mem u
 rintro ⟨m, r⟩; by_cases h : epsilon ≤ ‖x.2‖
 · obtain ⟨u, e⟩ := (cable_range _).2 ⟨m, h, r⟩; exact ⟨project6 (inl u), e⟩
 obtain ⟨u, e⟩ := (solid_range _).2 (le_of_not_ge h); exact ⟨project6 (inr u), e⟩

lemma isClosedEmbedding : IsClosedEmbedding embedding := by
 have h : Continuous includePieces :=
   (cableProfile.embed_closedEmbedding true).continuous.sumElim
     SolidTorus.inclusion_closedEmbedding.continuous
 have c : Continuous embedding := quotient6.model.quotientMap.continuous_iff.mpr h
 apply c.isClosedEmbedding; rintro u v e
 obtain ⟨u, rfl⟩ := quotient6.model.quotientMap.surjective u; obtain ⟨v, rfl⟩ := quotient6.model.quotientMap.surjective v
 exact quotient_eq_of_eq e

theorem embedding_local :
    body6.inner.domain.atlas.LocalDiffeo HorizontalFace.circlePlaneAtlas (embedding ∘
        body6.inner.f) := by
 intro x; rcases quotient6.covered x with ⟨i,rfl⟩|⟨i,rfl⟩
 · apply SmoothStructure.LocalDiffeoAt.cancel_right (quotient6.innerMap_local i)
   rw [show (embedding ∘ body6.inner.f) ∘ quotient6.innerMap = includePieces ∘ source6.inner.f from
       funext fun y => congrArg embedding (quotient6.map_innerMap y)]
   exact SmoothStructure.localDiffeo_of_sum
     (CircleProduct.body cableProfile.pants).inner.domain.atlas SolidTorus.solid.inner.domain.atlas
     HorizontalFace.circlePlaneAtlas
       (Profile.embed_local true cableProfile) SolidTorus.inclusion_local i
 apply SmoothStructure.LocalDiffeoAt.cancel_right (quotient6.tube_local i)
 rw [show (embedding ∘ body6.inner.f) ∘ quotient6.tube = SolidTorus.bicollar by
     funext x; rw [comp_apply,comp_apply,quotient6.map_tube]; rcases bandPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
     · rw [DisjointCollars.neg]; rw [embedding_mk]; change includePieces (source6.collar.map (seam6.left _, _)) = _; rw (transparency := .default) [collar_p]; exact includeSolid_collar ..
     rw [DisjointCollars.pos _ quotient6.model, embedding_mk]; change includePieces (source6.collar.map (seam6.right _, _)) = _; rw (transparency := .default) [collar_q]; exact includeCable_cone ..]
 exact SolidTorus.bicollar_local i

def ambientAction (c : Circle) (x : CirclePlane) : CirclePlane := (circleSquare c*x.1, rotate c x.2)

lemma orbitCoord_invariant (c : Circle) (x : CirclePlane) :
    orbitCoord true (ambientAction c x) = orbitCoord true x := by
 unfold orbitCoord
 simp only [ambientAction, orientedEquiv_true, square_rotate, rotate_rotate]
 group

lemma range_invariant (c : Circle) (x : CirclePlane) :
    x ∈ range embedding → ambientAction c x ∈ range embedding := by
  intro h
  rcases le_or_gt epsilon ‖x.2‖ with a|a
  · have H : x ∈ range (cableProfile.embed true) :=
      (cable_range _).2 ⟨((CableAction.mem_range_iff _).1 h).1, a,
          ((CableAction.mem_range_iff _).1 h).2⟩
    rw [cableProfile.mem_range_embed] at H
    obtain ⟨u, e⟩ := (cableProfile.mem_range_embed true (ambientAction c x)).2 ((cableProfile.mem_region_iff true _).mpr (by rw [orbitCoord_invariant]; exact (cableProfile.mem_region_iff true _).mp H))
    exact ⟨project6 (inl u), e⟩
  obtain ⟨u, u'⟩ := (solid_range (ambientAction c x)).2 ((norm_rotate c x.2).le.trans a.le)
  exact ⟨project6 (inr u), u'⟩

lemma includeCable_equivariant (c : Circle) (v : Space cableProfile.pants) :
    includeCable (c*v.1, v.2) = ambientAction c (includeCable v) := by
 let x := includeCable v
 let z := (cableProfile.adjustedEquiv true).symm (cableProfile.puncturedInclusion v)
 have k :=
   (congrArg RotatingPants.inclusion (show cableProfile.puncturedInclusion v =
         cableProfile.adjustedEquiv true z from (Diffeomorph.apply_symm_apply ..).symm)).trans
     (cableProfile.adjustedEquiv_apply true z)

 have x0 : x.2 ≠ 0 := RotatingPants.planeCoord_ne_zero z
 let y := ambientAction c x
 have y0 : y.2 ≠ 0 := rotate_ne_zero _ _ x0
 apply cableProfile.embed_eq true y y0
 · have b := Prod.mk.inj k |>.2
   change cableProfile.pants.planeCoord v.2 = orbitCoord true x at b
   change ofComplex (orbitCoord true (ambientAction c x)) = _
   rw [orbitCoord_invariant, ← b]
   exact cableProfile.pants.ofComplex_planeCoord cableProfile.infinity_notMem v.2
 have b := Prod.mk.inj k |>.1
 simp only [orientedEquiv_true] at b ⊢
 rw [show ((v.2 : RiemannSphere)) = ofComplex (orbitCoord true x) from ((congrArg ofComplex
         ((show cableProfile.pants.planeCoord v.2 =
         orbitCoord true x from (Prod.mk.inj k).2).symm)).trans
       (cableProfile.pants.ofComplex_planeCoord cableProfile.infinity_notMem v.2)).symm]
 change (normalize (rotate c x.2) (rotate_ne_zero c _ x0) / cableProfile.phase
     (ofComplex (orbitCoord true (x)))) = c*v.1
 rw [show normalize (rotate c x.2) (rotate_ne_zero c _ x0) = c *
     normalize x.2 x0 from normalize_rotate c (show puncturedPlane from ⟨_, x0⟩), mul_div_assoc]
 exact congrArg (c*·) b.symm

lemma ambientAction_one (x : CirclePlane) : ambientAction 1 x = x := by
  simp [ambientAction, circleSquare]

lemma ambientAction_mul (a b : Circle) (x : CirclePlane) :
    ambientAction a (ambientAction b x) = ambientAction (a*b) x := by
 simp [ambientAction, circleSquare, rotate_rotate]; ac_rfl

lemma continuous_ambientAction :
    Continuous (fun p : Circle × CirclePlane => ambientAction p.1 p.2) := by
 dsimp [ambientAction, circleSquare, rotate]; fun_prop

def act (p : Circle × Cable6) : Cable6 := (range_invariant p.1 _ (mem_range_self p.2)).choose

lemma embedding_act (c : Circle) (x : Cable6) :
    embedding (act (c, x)) = ambientAction c (embedding x) :=
 (range_invariant c _ (mem_range_self x)).choose_spec

lemma continuous_act : Continuous act := isClosedEmbedding.isEmbedding.continuous_iff.mpr (by
 rw [show embedding ∘ act = (fun p : Circle × CirclePlane => ambientAction p.1 p.2) ∘ Prod.map id embedding from funext fun p => embedding_act p.1 p.2]; exact continuous_ambientAction.comp (continuous_id.prodMap isClosedEmbedding.continuous))

lemma act_mul (a b : Circle) (x : Cable6) : act (a*b, x) = act (a, act (b, x)) := by
 apply isClosedEmbedding.injective; rw [embedding_act, embedding_act, embedding_act, ambientAction_mul]

lemma act_one (x : Cable6) : act (1, x) = x :=
  isClosedEmbedding.injective ((embedding_act ..).trans (ambientAction_one _))

def actionHomeomorph (c : Circle) : Cable6 ≃ₜ Cable6 where
 toFun x := act (c, x)
 invFun x := act (c⁻¹, x)
 left_inv x := by dsimp only; rw [← act_mul,inv_mul_cancel,act_one]
 right_inv x := by dsimp only; rw [← act_mul,mul_inv_cancel,act_one]
 continuous_toFun := continuous_act.comp (continuous_const.prodMk continuous_id)
 continuous_invFun := continuous_act.comp (continuous_const.prodMk continuous_id)

lemma act_mk (c : Circle) (x : Space cableProfile.pants) :
    act (c, project6 (inl x)) = project6 (inl (c*x.1, x.2)) := by
 apply isClosedEmbedding.injective; exact (embedding_act ..).trans (includeCable_equivariant c x).symm

lemma collar_eq (i : Fin 2) (y : Manifold.TorusModel.Torus) (d : Half) :
    body6.collar.map ((i, y), d) = project6 (inl (collar cableProfile.pants
          (freeIndex6 i) y d)) := by
 have t : matching6.freeRoute.matrix i = 1 := by fin_cases i <;> rfl
 have h := realizes_seam6.free.map_chart i y
 rw [t, TorusMatrix.one_act] at h
 exact (quotient6.map_freeCollar ((i, y), d)).trans
   (congrArg (fun w => project6 (source6.collar.map (w, d))) h)

lemma act_collar (c : Circle) (i : Fin 2) (x : Manifold.TorusModel.Torus) (d : Half) :
    act (c, body6.collar.map ((i, x), d)) = body6.collar.map ((i, (c*x.1, x.2)), d) := by
 rw [collar_eq, collar_eq, act_mk]; rfl

lemma interior_invariant (c : Circle) (x : Cable6) :
    x ∈ range body6.inner.f ↔ act (c, x) ∈ range body6.inner.f := by
 rw [body6.mem_inner_iff _, body6.mem_inner_iff _]; apply not_congr; constructor
 · rintro ⟨⟨i, y⟩, rfl⟩
   exact ⟨(i, (c*y.1, y.2)), (act_collar c i y 0).symm⟩
 rintro ⟨⟨i, y⟩, h⟩
 have H := congrArg (fun t => act (c⁻¹, t)) h
 rw [← act_mul, inv_mul_cancel, act_one] at H
 exact ⟨(i, (c⁻¹*y.1, y.2)), (act_collar c⁻¹ i y 0).symm.trans H⟩

lemma embedding_coverPort (u : Manifold.TorusModel.Torus) (t : Half) :
  embedding (body6.collar.map ((0, coverMatrix.act u), t)) = portsB.collarChart ((0, u),
      Band.pos t) := by
 rw [collar_eq, embedding_mk]; exact (free_collar_val t u 0).symm

lemma embedding_nodePort (u : Manifold.TorusModel.Torus) (t : Half) :
  embedding (body6.collar.map ((1, nodeMatrix.act u), t)) = nodePants.nodeBicollar
    (u, Band.neg t) := by
 rw [collar_eq, embedding_mk]; exact includeCable_node u t

def portChart : Fin 2 → Manifold.TorusModel.Torus × Band → CirclePlane := ![
 (fun v : Manifold.TorusModel.Torus × Band => portsB.collarChart ((0, coverMatrix⁻¹.act v.1), v.2)),
 (fun v : Manifold.TorusModel.Torus × Band => nodePants.nodeBicollar ((nodeMatrix⁻¹).act v.1, Band.reflect v.2))]

lemma embedding_collar (i : Fin 2) (u : Manifold.TorusModel.Torus) (t : Half) :
 embedding (body6.collar.map ((i, u), t)) = CableAction.portChart i (u, Band.pos t) := by
 fin_cases i
 · obtain ⟨u, e⟩ := coverMatrix.diffeomorph.surjective u; change coverMatrix.act _ = _ at e; subst_vars
   change _ = portsB.collarChart ((0, coverMatrix⁻¹.act (coverMatrix.act u)), Band.pos t)
   rw (transparency := .default) [coverMatrix.inv_act]; exact embedding_coverPort u t
 obtain ⟨u, e⟩ := nodeMatrix.diffeomorph.surjective u; change nodeMatrix.act _ = _ at e; subst_vars
 change _ = nodePants.nodeBicollar ((nodeMatrix⁻¹).act (nodeMatrix.act u), Band.neg t)
 rw (transparency := .default) [nodeMatrix.inv_act]; exact embedding_nodePort u t

lemma portChart_local (i : Fin 2) :
    (torusAtlas.prod bandAtlas).LocalDiffeo HorizontalFace.circlePlaneAtlas
      (CableAction.portChart i) := by
 fin_cases i
 · have h :=
     portsB.pullbackCollar.tube_local (planeChart_local B) portsB.boundaryMap_local bicollar_local
   exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
       (SmoothStructure.LocalDiffeo.comp ((coverMatrix⁻¹).isLocalDiffeomorph)
         (DiscreteProduct.includeFiber_local torusAtlas 0)) bandAtlas.id_local) h
 exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
     ((nodeMatrix⁻¹).isLocalDiffeomorph) Manifold.Gluing.reflection.isLocalDiffeomorph)
   nodePants.nodeBicollar_local

def torusRotation (c : Circle) : torusAtlas.Diffeo torusAtlas :=
  SmoothStructure.prodCongr (P := circleStructure) (Q := circleStructure) (rotation c)
    (S := circleStructure) (T := circleStructure) (Diffeomorph.refl circleStructure.I Circle ∞)

lemma inv_coverMatrix (u : Manifold.TorusModel.Torus) : (coverMatrix⁻¹).act u = (u.1*u.2, u.1) := by
  simp [TorusMatrix.act, coverMatrix, TorusMatrix.det]

lemma inv_nodeMatrix (u : Manifold.TorusModel.Torus) :
    (nodeMatrix⁻¹).act u = (circleSquare u.1 *u.2, u.1) := by
  simp [TorusMatrix.act, circleSquare, nodeMatrix, TorusMatrix.det]; rw (transparency := .default) [pow_two]

lemma portChart_equivariant (c : Circle) (i : Fin 2) (w : Manifold.TorusModel.Torus) (t : Band) :
 CableAction.portChart i (torusRotation c w, t) = ambientAction c (CableAction.portChart i
     (w, t)) := by
 fin_cases i
 · change portsB.collarChart ((0, coverMatrix⁻¹.act (c*w.1, w.2)), t) = ambientAction c
     (portsB.collarChart ((0, _), t))
   rw [inv_coverMatrix, inv_coverMatrix, collarB_double, collarB_double]
   apply Prod.ext
   · change circleSquare (c*w.1) = circleSquare c*circleSquare w.1; unfold circleSquare; ac_rfl
   change centerB (c*w.1) + scaledCollar thickness epsilon (c*w.1*w.2) t =
     rotate c (centerB w.1 + scaledCollar thickness epsilon (w.1*w.2) t)
   rw [rotate_add, rotate_scaledCollar, mul_assoc, show rotate c (centerB w.1) =
       centerB (c*w.1) from rotate_smul ..]
 change nodePants.nodeBicollar (nodeMatrix⁻¹.act (c*w.1, w.2), Band.reflect t) =
   ambientAction c (nodePants.nodeBicollar ((nodeMatrix⁻¹).act w, Band.reflect t))
 rw [inv_nodeMatrix, inv_nodeMatrix, nodeChart_apply, nodeChart_apply]
 apply Prod.ext
 · change circleSquare (c*w.1)*w.2 = circleSquare c*(circleSquare w.1*w.2); unfold circleSquare; ac_rfl
 exact (rotate_scaledCollar ..).symm

lemma ambientAction_smooth :
    (circleStructure.prod HorizontalFace.circlePlaneAtlas).SmoothMap HorizontalFace.circlePlaneAtlas
    (fun p : Circle × CirclePlane => ambientAction p.1 p.2) := by
 let B := circleStructure.prod HorizontalFace.circlePlaneAtlas
 have l :
     ContMDiff B.I circleStructure.I ∞ (fun p : Circle × CirclePlane => circleSquare p.1 * p.2.1) :=
   ((IsLocalDiffeomorph.contMDiff localDiffeomorph_circleSquare).comp contMDiff_fst).mul (contMDiff_fst.comp contMDiff_snd)
 have a : ContMDiff B.I planeStructure.I ∞ (fun p : Circle × CirclePlane => rotate p.1 p.2.2) :=
   (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1*p.2) from by fun_prop).contMDiff.comp (
     (contMDiff_prod_module_iff (I := B.I) (fun x : Circle × CirclePlane => ((x.1 : ℂ), x.2.2))).2
       ⟨(show ContMDiff B.I planeStructure.I ∞ (fun x : Circle × CirclePlane => (x.1 : ℂ)) from smooth_circle_inclusion.comp contMDiff_fst),
       (show ContMDiff B.I planeStructure.I ∞ (fun x : Circle × CirclePlane => x.2.2) from contMDiff_snd.comp contMDiff_snd)⟩)
 exact l.prodMk a

lemma ambientAction_local (c : Circle) :
    HorizontalFace.circlePlaneAtlas.LocalDiffeo HorizontalFace.circlePlaneAtlas
      (ambientAction c) := by
 have h (c : Circle) :
     HorizontalFace.circlePlaneAtlas.SmoothMap HorizontalFace.circlePlaneAtlas (ambientAction c) :=
   ambientAction_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 exact (show HorizontalFace.circlePlaneAtlas.Diffeo HorizontalFace.circlePlaneAtlas from
   { toFun := ambientAction c
     invFun := ambientAction c⁻¹
     left_inv x := by rw [ambientAction_mul,inv_mul_cancel,ambientAction_one]
     right_inv x := by rw [ambientAction_mul,mul_inv_cancel,ambientAction_one]
     contMDiff_toFun := h c
     contMDiff_invFun := h c⁻¹ }).isLocalDiffeomorph

abbrev interiorModel := body6.inner.domain

def boundaryRotation (c : Circle) : (tori (Fin 2)).atlas.Diffeo (tori (Fin 2)).atlas where
 toEquiv := Equiv.prodCongr (Equiv.refl _) (torusRotation c).toEquiv
 contMDiff_toFun := (DiscreteProduct.local_of_fibers torusAtlas (tori (Fin 2)).atlas (f := Prod.map id (torusRotation c)) fun i => SmoothStructure.LocalDiffeo.comp (torusRotation c).isLocalDiffeomorph (DiscreteProduct.includeFiber_local torusAtlas i)).contMDiff
 contMDiff_invFun := (DiscreteProduct.local_of_fibers torusAtlas (tori (Fin 2)).atlas (f := Prod.map id (torusRotation c).symm) fun i => SmoothStructure.LocalDiffeo.comp (torusRotation c).symm.isLocalDiffeomorph (DiscreteProduct.includeFiber_local torusAtlas i)).contMDiff

end
end Lattice.CuspB.CableAction

end OAI.Geometry.ExoticSphere

/-! Smooth genuine tangent map version. -/

namespace OAI.Geometry.ExoticSphere

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Bundle
namespace Lattice.CuspB.CableAction
open Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Pants
  CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates CircleProduct
open scoped ContDiff
noncomputable section
open RotatingPants CableFilling Manifold.Gluing.BoundaryPairing

/- General frame package for a 3-seam/its interior. -/
namespace Framing

abbrev Model := ℝ × ℂ

variable {M : Type} [TopologicalSpace M]

structure Frame (S : SmoothStructure M 3) where
 basis : ∀ p : M, Model ≃L[ℝ] TangentSpace S.I p
 smooth (v : Model) : ContMDiff S.I S.I.tangent ∞ (fun p : M => (⟨p, basis p v⟩ : TangentBundle S.I M))

namespace Frame
variable {N : Type} [TopologicalSpace N] {S : SmoothStructure M 3} {T : SmoothStructure N 3}
    {f : M → N} (h : S.LocalDiffeo T f)
/-- Genuine pullback of tangent framing. -/
def pullback (F : Frame T) : Frame S where
 basis p := (F.basis (f p)).trans ((h p).mfderivToContinuousLinearEquiv (by simp)).symm
 smooth v := by
   let e (x : N) : TangentSpace T.I x := F.basis x v
   have I (x : M) : (mfderiv S.I T.I f x).IsInvertible :=
     ⟨(h x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
   have p := (F.smooth v).mpullback_vectorField h.contMDiff I (by simp)
   change ContMDiff S.I S.I.tangent ∞ (fun x :
       M => (⟨x, ((h x).mfderivToContinuousLinearEquiv (by simp)).symm (e (f x))⟩ :
         TangentBundle S.I M))
   refine p.congr fun x => ?_
   refine congr_arg (fun b => (⟨x, b⟩ : TangentBundle S.I M)) ?_
   change _ = (mfderiv S.I T.I f x).inverse (e (f x))
   exact congrArg (fun b : TangentSpace T.I (f x) →L[ℝ] TangentSpace S.I x => b (e (f x)))
     ((ContinuousLinearMap.inverse_equiv ((h x).mfderivToContinuousLinearEquiv (by simp))).symm)

end Frame
end Framing
open Framing

def circleFrame (a : Circle) : ℝ ≃L[ℝ] TangentSpace circleStructure.I a :=
  ((isLocalDiffeomorph_circle_exp 0).mfderivToContinuousLinearEquiv (by simp)).trans
    (((rotation a).isLocalDiffeomorph (Circle.exp 0)).mfderivToContinuousLinearEquiv (by simp))

lemma circleFrame_equivariant (x c : Circle) (v : ℝ) :
    mfderiv circleStructure.I circleStructure.I (rotation c) x (circleFrame x v) =
      circleFrame (c*x) v := by
 have P (a : Circle) : (rotation a) (Circle.exp 0) = a := by change a * Circle.exp _ = a; simp
 change ((mfderiv circleStructure.I circleStructure.I (rotation c) x).comp
     (mfderiv circleStructure.I circleStructure.I (rotation x) (Circle.exp 0))) (mfderiv realLine.I circleStructure.I Circle.exp 0 v) = _
 rw (transparency := .default) [show mfderiv circleStructure.I circleStructure.I (rotation c) x = mfderiv circleStructure.I circleStructure.I (rotation c) ((rotation x) (Circle.exp 0)) from by rw [P x], ← mfderiv_comp (Circle.exp 0) ((rotation c).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) ((rotation x).contMDiff.contMDiffAt.mdifferentiableAt (by simp)), show (⇑(rotation c) ∘ ⇑(rotation x)) = rotation (c*x) from funext fun t => (mul_assoc ..).symm]; rfl

local instance : ChartedSpace torusAtlas.H (Circle × Circle) := torusAtlas.charts

lemma smooth_circleFrame (v : ℝ) :
 ContMDiff circleStructure.I circleStructure.I.tangent ∞ (fun x : Circle => (⟨x, circleFrame x v⟩ :
       TangentBundle circleStructure.I Circle)) := by
 let e := Circle.exp 0
 let z : Circle → TangentBundle circleStructure.I Circle := _root_.Bundle.zeroSection _ _
 let f : Circle → TangentBundle circleStructure.I Circle :=
   fun _ => ⟨e, mfderiv realLine.I circleStructure.I Circle.exp 0 v⟩
 let g := (equivTangentBundleProd circleStructure.I Circle circleStructure.I Circle).symm
 let m : Circle × Circle → Circle := fun p => p.1*p.2
 have sm : torusAtlas.SmoothMap circleStructure m := contMDiff_fst.mul contMDiff_snd
 have u : ContMDiff circleStructure.I circleStructure.I.tangent ∞ z := contMDiff_zeroSection _ _
 have q : ContMDiff circleStructure.I circleStructure.I.tangent ∞ f := contMDiff_const
 have w :
     ContMDiff circleStructure.I (circleStructure.I.prod circleStructure.I).tangent ∞
       (g ∘ fun p => (z p, f p)) :=
   contMDiff_equivTangentBundleProd_symm.comp (u.prodMk q)
 have h := (sm.contMDiff_tangentMap (m:=∞) (by simp)).comp w
 apply h.congr; intro x
 simp only [g]
 change _  = (⟨x*e, mfderiv torusAtlas.I circleStructure.I m (x, e) ((0 : circleStructure.E),
         mfderiv realLine.I circleStructure.I Circle.exp 0 v)⟩ :
     TangentBundle circleStructure.I Circle)
 rw (transparency := .default) [mfderiv_prod_eq_add_apply (I := circleStructure.I)
     (I' := circleStructure.I) ?_]
 · apply TotalSpace.ext
   · simp only [e, Circle.exp_zero, mul_one]
   apply heq_of_eq; change _ = mfderiv circleStructure.I circleStructure.I (fun w => w*e) x 0 + mfderiv circleStructure.I circleStructure.I (fun w => x*w) e (mfderiv realLine.I circleStructure.I Circle.exp 0 v)
   rw (transparency := .default) [map_zero, zero_add]; rfl
 exact sm.mdifferentiableAt (by simp)

local instance : ChartedSpace planeStructure.H ℂ := planeStructure.charts
local instance : ChartedSpace (planeStructure.prod planeStructure).H (ℂ × ℂ) := (planeStructure.prod planeStructure).charts
local instance : ChartedSpace HorizontalFace.circlePlaneAtlas.H CirclePlane := HorizontalFace.circlePlaneAtlas.charts

lemma smooth_constantFrame (v : ℂ) :
 ContMDiff planeStructure.I planeStructure.I.tangent ∞ (fun x :
     ℂ => (⟨x, (show TangentSpace planeStructure.I x from v)⟩ :
       TangentBundle planeStructure.I ℂ)) := by
 let z : ℂ → TangentBundle planeStructure.I ℂ := _root_.Bundle.zeroSection _ _
 let f : ℂ → TangentBundle planeStructure.I ℂ := fun _ => ⟨0, v⟩
 let g := (equivTangentBundleProd planeStructure.I ℂ planeStructure.I ℂ).symm
 let m : ℂ × ℂ → ℂ := fun p => p.1 + p.2
 have sm :
     ContMDiff ((modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℂ))
       (modelWithCornersSelf ℝ ℂ) ∞ m :=
   contMDiff_fst.add contMDiff_snd
 have u : ContMDiff planeStructure.I planeStructure.I.tangent ∞ z := contMDiff_zeroSection _ _
 have q : ContMDiff planeStructure.I planeStructure.I.tangent ∞ f := contMDiff_const
 have w :
     ContMDiff planeStructure.I (planeStructure.I.prod planeStructure.I).tangent ∞
       (g ∘ fun p => (z p, f p)) :=
   contMDiff_equivTangentBundleProd_symm.comp (u.prodMk q)
 have h := (sm.contMDiff_tangentMap (m:=∞) (by simp)).comp w
 apply h.congr; intro x
 simp only [g]
 change _ = (⟨x+0, mfderiv (planeStructure.prod planeStructure).I planeStructure.I m (x, 0)
       ((0 : planeStructure.E), v)⟩ : TangentBundle planeStructure.I ℂ)
 rw (transparency := .default) [mfderiv_prod_eq_add_apply (I := planeStructure.I)
     (I' := planeStructure.I) ?_]
 · apply TotalSpace.ext
   · exact (add_zero _).symm
   apply heq_of_eq; change _ = mfderiv planeStructure.I planeStructure.I (fun w => w+0) x 0 + mfderiv planeStructure.I planeStructure.I (fun w => x+w) 0 v
   rw (transparency := .default) [map_zero, zero_add, show mfderiv planeStructure.I planeStructure.I
       (fun w => x+w) 0 = fderiv ℝ (fun w => x+w) 0 from mfderiv_eq_fderiv]
   erw [((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_add x).fderiv]; rfl
 exact sm.mdifferentiableAt (by simp)

-- An `Frame` frame on `CirclePlane`.

def productFrame (p : CirclePlane) : Model ≃L[ℝ] TangentSpace HorizontalFace.circlePlaneAtlas.I p :=
  (circleFrame p.1).prodCongr (ContinuousLinearEquiv.refl _ ℂ)

def standardFrame : Frame HorizontalFace.circlePlaneAtlas where
 basis := productFrame
 smooth v :=
   let a :=
     (smooth_circleFrame v.1).comp (f := Prod.fst (α := Circle) (β := ℂ))
       (I := HorizontalFace.circlePlaneAtlas.I) contMDiff_fst
   let b :=
     (smooth_constantFrame v.2).comp (f := Prod.snd (α := Circle) (β := ℂ))
       (I := HorizontalFace.circlePlaneAtlas.I) contMDiff_snd
   contMDiff_equivTangentBundleProd_symm.comp (a.prodMk b)
local instance : ChartedSpace interiorModel.atlas.H interiorModel.X := interiorModel.atlas.charts
local instance : ChartedSpace (torusAtlas.prod bandAtlas).H (Manifold.TorusModel.Torus × Band) := (torusAtlas.prod bandAtlas).charts

lemma derivative_rotate (c : Circle) (x y : ℂ) :
    mfderiv planeStructure.I planeStructure.I (rotate c) x y = rotate c y := by
 have K := (ContinuousLinearMap.mul ℝ ℂ (c : ℂ)).hasFDerivAt (x := x)
 change (mfderiv (modelWithCornersSelf ℝ ℂ) _ (rotate c) x y : ℂ) = _
 rw (transparency := .default) [show mfderiv (modelWithCornersSelf ℝ ℂ) _ _ _ = _ from mfderiv_eq_fderiv, K.fderiv]; rfl

def rotateVector (c : Circle) : Model ≃L[ℝ] Model :=
 (ContinuousLinearEquiv.refl _ _).prodCongr
   { toFun := rotate c
     invFun := rotate c⁻¹
     map_add' x y := rotate_add ..
     map_smul' r x := rotate_smul ..
     left_inv x := by rw [rotate_rotate, inv_mul_cancel, rotate_one]
     right_inv x := by rw [rotate_rotate,mul_inv_cancel,rotate_one]
     continuous_toFun := by unfold rotate; fun_prop
     continuous_invFun := by unfold rotate; fun_prop }

lemma productFrame_equivariant (c : Circle) (x : CirclePlane) (w : Model) :
    mfderiv HorizontalFace.circlePlaneAtlas.I HorizontalFace.circlePlaneAtlas.I (ambientAction c) x
      (standardFrame.basis x w) =
      standardFrame.basis (ambientAction c x) (rotateVector c w) := by
  have A : circleStructure.LocalDiffeo circleStructure (rotation (circleSquare c)) :=
    (rotation (circleSquare c)).isLocalDiffeomorph
  have L : MDifferentiableAt planeStructure.I planeStructure.I (rotate c) x.2 := by
    have h : ContMDiff planeStructure.I planeStructure.I ∞ (rotate c) :=
      (ContinuousLinearMap.mul ℝ ℂ c.val).contDiff.contMDiff
    exact h.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h := mfderiv_prodMap (p := x) ((A x.1).mdifferentiableAt (by simp)) L
  change mfderiv (circleStructure.I.prod planeStructure.I) _ (Prod.map (rotation (circleSquare c))
      (rotate c)) x ((circleFrame x.1) w.1, w.2) = _
  rw (transparency := .default) [h]
  exact Prod.ext (circleFrame_equivariant x.1 (circleSquare c) w.1) (derivative_rotate c x.2 w.2)

local instance : ChartedSpace (torusAtlas.prod unitIntervalAtlas).H (Manifold.TorusModel.Torus × OpenUnit) := (torusAtlas.prod unitIntervalAtlas).charts

end
end Lattice.CuspB.CableAction

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Bundle
namespace Lattice.CuspB.CableAction
open Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Pants
  CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates CircleProduct
open scoped ContDiff
noncomputable section
open RotatingPants CableFilling Manifold.Gluing.BoundaryPairing Framing
namespace DoubleRotation

def axis (t : ℝ) (c : Circle) : Model := (t, (1-t) • (c : ℂ))

def dot (a : Model) : Model →L[ℝ] ℝ := a.1 • ContinuousLinearMap.fst ℝ ℝ ℂ +
 a.2.re • (Complex.reCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℂ) +
 a.2.im • (Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℂ)

lemma dot_apply (a b : Model) : dot a b = a.1*b.1+a.2.re*b.2.re+a.2.im*b.2.im := rfl

lemma axis_normSq (t : ℝ) (c : Circle) : dot (axis t c) (axis t c) = t^2+(1-t)^2 := by
 have h : (c : ℂ).re^2+(c : ℂ).im^2 = 1 := by
   have k : Complex.normSq (c : ℂ) = 1 := c.normSq_coe
   simpa [Complex.normSq_apply, pow_two] using k
 rw [dot_apply]; change t*t+((1-t) • (c : ℂ)).re*_+((1-t) • (c : ℂ)).im*_ = _
 simp [axis]; nlinarith [h]

lemma axis_normSq_pos (t : ℝ) : 0 < t^2+(1-t)^2 := by nlinarith [sq_nonneg (t-1/2)]

def halfTurn (a : Model) (x : Model) : Model := (2 / dot a a * dot a x) • a - x

lemma halfTurn_involutive (a : Model) (A : 0 < dot a a) (x : Model) :
    halfTurn a (halfTurn a x) = x := by
 have P : dot a (halfTurn a x) = dot a x := by
   rw [halfTurn, map_sub, map_smul, smul_eq_mul]; field_simp; ring
 rw [halfTurn, P, halfTurn, sub_sub_cancel]

def halfTurnEquiv (a : Model) (A : 0 < dot a a) : Model ≃L[ℝ] Model where
 toFun := halfTurn a
 invFun := halfTurn a
 left_inv := halfTurn_involutive a A
 right_inv := halfTurn_involutive a A
 map_add' x y := by rw [halfTurn,map_add,mul_add,add_smul]; unfold halfTurn; abel
 map_smul' r x := by
   rw [halfTurn, map_smul]; change (_*(r * _)) • a-r • x = r • halfTurn a x
   rw [show (2/dot a a*(r*dot a x))=r*(2/dot a a*dot a x) from by ring,
     mul_smul, halfTurn, smul_sub]
 continuous_toFun := by unfold halfTurn; fun_prop
 continuous_invFun := by unfold halfTurn; fun_prop

def movingHalfTurn (t : ℝ) (c : Circle) : Model ≃L[ℝ] Model :=
  halfTurnEquiv (axis t c) ((axis_normSq t c) ▸ axis_normSq_pos t)

lemma movingHalfTurn_zero (c : Circle) (x : Model) :
    movingHalfTurn 0 c x = (-x.1, ((circleSquare c : Circle) : ℂ)*(star x.2)) := by
 change halfTurn (axis 0 c) _ = _
 have H : (c : ℂ).re^2+(c : ℂ).im^2 = 1 := by
   have k : Complex.normSq (c : ℂ) = 1 := c.normSq_coe
   simpa [Complex.normSq_apply, pow_two] using k
 simp only [halfTurn, axis_normSq, zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_pow, zero_add]
 ext <;> simp [axis, dot_apply, circleSquare]
 apply Complex.ext
 · simp [Complex.mul_re]
   linear_combination x.2.re*H
 · simp [Complex.mul_im]
   linear_combination x.2.im*H

def contraction (t : ℝ) (c : Circle) := (movingHalfTurn t 1).trans (movingHalfTurn t c)

lemma contraction_based (t : ℝ) (v : Model) : contraction t 1 v = v :=
  halfTurn_involutive _ ((axis_normSq t 1) ▸ axis_normSq_pos t) v

lemma contraction_end (c : Circle) (v : Model) : contraction 1 c v = v := by
 change halfTurn _ (halfTurn _ _) = _
 simp only [axis, sub_self, zero_smul]
 exact halfTurn_involutive (1, 0) (by norm_num [dot_apply]) v

lemma contraction_start (c : Circle) (x : Model) :
    contraction 0 c x = rotateVector (circleSquare c) x := by
 change movingHalfTurn _ _ (movingHalfTurn _ _ x) = _
 simp only [movingHalfTurn_zero]; ext <;> simp [rotateVector, circleSquare]; aesop

lemma movingHalfTurn_eq (t : ℝ) (c : Circle) :
 ((movingHalfTurn t c).toContinuousLinearMap : Model →L[ℝ] Model) =
  (2 / dot (axis t c) (axis t c)) • ContinuousLinearMap.smulRightL ℝ Model Model (dot (axis t c))
    (axis t c) - ContinuousLinearMap.id ℝ Model := by
 apply ContinuousLinearMap.ext
 intro v
 change (2 / dot (axis t c) (axis t c) *dot (axis t c) v) • axis t c - v =
   ((2 / dot (axis t c) (axis t c)) • (dot (axis t c) v • axis t c)) - v
 rw [mul_smul]

local notation "Iℝ" => modelWithCornersSelf ℝ ℝ

local notation "IV" => modelWithCornersSelf ℝ Model
local notation "IL" => modelWithCornersSelf ℝ (Model →L[ℝ] Model)

section
variable {M : Type} [TopologicalSpace M] (n : ℕ) (S : SmoothStructure M n)
variable {t : M → ℝ} {c : M → Circle} (C : S.SmoothMap circleStructure c)
  (T : S.SmoothMap realLine t)

def halfTurnMap (a : ℝ) (c : Circle) :=
  (2 / dot (axis a c) (axis a c)) • (ContinuousLinearMap.smulRightL ℝ Model Model (dot (axis a c))
      (axis a c)) - ContinuousLinearMap.id ℝ Model

lemma smooth_axis (u : ContMDiff S.I Iℝ ∞ t) (e : S.SmoothMap circleStructure c) :
    ContMDiff S.I IV ∞ (fun x => axis (t x) (c x)) :=
    (contMDiff_prod_module_iff (I := S.I) _).mpr ⟨u, ((contMDiff_const.sub u).smul
          (smooth_circle_inclusion.comp e))⟩

lemma smooth_dot {f : M → Model} (u : ContMDiff S.I IV ∞ f) :
    ContMDiff S.I (modelWithCornersSelf ℝ (Model →L[ℝ] ℝ)) ∞ (dot ∘ f) :=
   let h := contMDiff_prod_module_iff (I := S.I) _ |>.mp u
   let a : ContMDiff S.I Iℝ ∞ (fun x => (f x).2.re) := Complex.reCLM.contDiff.contMDiff.comp h.2
   let b : ContMDiff S.I Iℝ ∞ (fun x => (f x).2.im) := Complex.imCLM.contDiff.contMDiff.comp h.2

   ((h.1.smul contMDiff_const).add (a.smul contMDiff_const)).add (b.smul contMDiff_const)

lemma smooth_two_div {f : M → ℝ} (nn : ∀ x, f x ≠ 0) (k : ContMDiff S.I Iℝ ∞ f) :
    ContMDiff S.I Iℝ ∞ (fun x => 2 / f x) := by
  intro x; apply ContMDiffAt.comp (f := f) (g := fun y : ℝ => 2/y) x _ (k x)
  exact (show ContDiffAt ℝ ∞ _ _ from contDiffAt_const.div contDiffAt_id (nn x)).contMDiffAt

lemma smooth_smulRight {v : M → Model} {k : M → Model →L[ℝ] ℝ}
  (r : ContMDiff S.I (modelWithCornersSelf ℝ (Model →L[ℝ] ℝ)) ∞ k) (e : ContMDiff S.I IV ∞ v) :
  ContMDiff S.I IL ∞ (fun p => ContinuousLinearMap.smulRightL ℝ Model Model (k p) (v p)) :=
 (((ContinuousLinearMap.smulRightL ℝ Model Model).contDiff.contMDiff.comp r).clm_apply e)

lemma smooth_halfTurn {v : M → Model} (nn : ∀ x, dot (v x) (v x) ≠ 0) (k : ContMDiff S.I IV ∞ v) :
   ContMDiff S.I IL ∞ (fun x => (2 /dot (v x) (v x)) • ContinuousLinearMap.smulRightL ℝ Model Model
       (dot (v x)) (v x) - ContinuousLinearMap.id ℝ Model) :=
 ((smooth_two_div n S nn ((smooth_dot n S k).clm_apply k)).smul (smooth_smulRight n S
       (smooth_dot n S k) k)).sub contMDiff_const

lemma smooth_halfTurnMap (u : ContMDiff S.I Iℝ ∞ t) (e : S.SmoothMap circleStructure c) :
 ContMDiff S.I IL ∞ (fun x => halfTurnMap (t x) (c x)) := by
  exact smooth_halfTurn n S (v := fun x => axis (t x) (c x)) (fun x => Ne.symm
      (ne_of_lt ((axis_normSq (t x) (c x)) ▸ axis_normSq_pos (t x)))) (smooth_axis n S u e)

lemma smooth_contraction (u : ContMDiff S.I Iℝ ∞ t) (e : S.SmoothMap circleStructure c) :
 ContMDiff S.I IL ∞ (fun x => (contraction (t x) (c x)).toContinuousLinearMap) :=
by
  let a := smooth_halfTurnMap n S u e
  let b := smooth_halfTurnMap n S u (c := fun x => 1) contMDiff_const
  apply (a.clm_comp b).congr
  intro x
  rw [← (show (movingHalfTurn (t x) (c x)).toContinuousLinearMap = halfTurnMap (t x)
        (c x) from movingHalfTurn_eq (t x) (c x)),
      ← (show _ = halfTurnMap (t x) 1 from movingHalfTurn_eq (t x) 1)]
  rfl

end

theorem det_contraction_pos (t : ℝ) (c : Circle) :
    0 < ((contraction t c).toContinuousLinearMap).det := by
  have d : Continuous (fun t : ℝ => ((contraction t c).toContinuousLinearMap).det) :=
    ContinuousLinearMap.continuous_det.comp
      (smooth_contraction 1 realLine (t := id) (c := fun _ => c) contMDiff_id contMDiff_const).continuous
  let P := {t : ℝ | 0 < (contraction t c).toContinuousLinearMap.det}
  have i : IsOpen P := isOpen_lt continuous_const d
  have j : IsOpen Pᶜ := by
    have H : Pᶜ = {t | (contraction t c).toContinuousLinearMap.det < 0} := by
      ext u; change (¬0 < (contraction u c).toContinuousLinearMap.det) ↔ (contraction u c).toContinuousLinearMap.det < 0
      have a : (contraction u c).toContinuousLinearMap.det ≠ 0 :=
        (LinearEquiv.isUnit_det' (contraction u c).toLinearEquiv).ne_zero
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) a, fun h => (lt_asymm h)⟩
    rw [H]; exact isOpen_lt d continuous_const
  have n : (1 : ℝ) ∈ P := by
    change 0 < (contraction 1 c).toContinuousLinearMap.det; rw [show contraction 1 c = ContinuousLinearEquiv.refl ℝ Model from ContinuousLinearEquiv.ext (funext (contraction_end _))]
    change 0 < LinearMap.det (LinearMap.id : Module.End ℝ Model)
    simp
  replace j := IsClopen.eq_univ ⟨isOpen_compl_iff.mp j, i⟩ ⟨1, n⟩
  exact (show t ∈ P from j.symm ▸ trivial)
local instance : ChartedSpace interiorModel.atlas.H interiorModel.X := interiorModel.atlas.charts
local instance : ChartedSpace (torusAtlas.prod bandAtlas).H (Manifold.TorusModel.Torus × Band) := (torusAtlas.prod bandAtlas).charts

end DoubleRotation
end
end Lattice.CuspB.CableAction

end OAI.Geometry.ExoticSphere
