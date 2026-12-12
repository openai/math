import OAI.Geometry.ExoticSphere.HandleHolonomy

/-!
The cable and handle relations imply triviality of the vertex groups once the western peripheral
holonomies are realized.
-/

/-! ## Matching to the two cable seams -/

namespace OAI.Geometry.ExoticSphere.BarHolonomy.Cable

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Bars Bars.Pairing
  Bars.Transport CableGluing
open Sum (inl inr)
open TorusHolonomy hiding Slope torusLoop
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open MulAut (conj)
open SeamRelations
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

variable {A G : Type*} [Group A] [Group G]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev nodeTorus := TorusHolonomy.boundaryInclusion region6 freeCharts 1

abbrev freeTorus := TorusHolonomy.boundaryInclusion region7 freeCharts 0

abbrev boundaryHolonomy {X : Type} [TopologicalSpace X] (u : C(Manifold.TorusModel.Torus, X))
    (T : AlgebraicTopology.GroupoidVanKampen.Transport X A) :=
  holonomy (T.pull u)

abbrev cableMap := homeoMap cableEquiv.homeomorph

lemma cableMap_node (x : Manifold.TorusModel.Torus) :
    cableMap (nodeTorus x) = freeTorus ((negativeMatrix 1).act x) :=
  (cableEquiv.preservesCollar.map_collar _ (0 : Half)).trans (congrArg region7.collar.boundary
      (cableEquiv.realizes.map_chart 1 x))

lemma shear_second : transform (negativeMatrix 1) secondAxis = secondAxis-firstAxis := by decide

structure Generators6 (p b : A) (U : AlgebraicTopology.GroupoidVanKampen.Transport Cable6 A)
    (z : Manifold.TorusModel.Torus) (v : A) :
    Prop where
  section_eq : b = conj v (boundaryHolonomy nodeTorus U z secondAxis)
  exists_loop : ∃ r : PathClass (nodeTorus z) (nodeTorus z), p = conj v (U.eval r)

structure Generators7 (x7 q y : A) (V : AlgebraicTopology.GroupoidVanKampen.Transport Cable7 A)
    (z : Manifold.TorusModel.Torus) (v : A) :
    Prop where
  fiber_eq : x7 = conj v (boundaryHolonomy freeTorus V z firstAxis)
  section_eq : y = conj v (boundaryHolonomy freeTorus V z secondAxis)
  generated : ∀ p : PathClass (freeTorus z) (freeTorus z), conj v (V.eval p) ∈ Subgroup.closure {q, y}

variable {P : ExteriorSystem A} {U : AlgebraicTopology.GroupoidVanKampen.Transport Cable6 A}
  {V : AlgebraicTopology.GroupoidVanKampen.Transport Cable7 A}
variable {p b x7 q y : A} {z : Manifold.TorusModel.Torus} {v : A}

lemma Generators7.rebase (h : Generators7 x7 q y V z v) (z' : Manifold.TorusModel.Torus)
    (l : PathClass z z') :
    Generators7 x7 q y V z' (v*(V.pull freeTorus).eval l) := by
  have w (i : BarHolonomy.Slope) :
      conj v (boundaryHolonomy freeTorus V z i) = conj (v*(V.pull freeTorus).eval l)
        (boundaryHolonomy freeTorus V z' i) := by
    rw [GroupTheory.ParitySubgroup.conj_comp_apply]; unfold boundaryHolonomy; rw [holonomy_rebase _ z z' l]
  refine ⟨h.fiber_eq.trans (w _), h.section_eq.trans (w _), fun p => ?_⟩
  have v := h.generated ((l.map freeTorus) ◇> p ◇> (l.map freeTorus).symm)
  rw [eval_trans, eval_trans, eval_symm] at v; rw [GroupTheory.ParitySubgroup.conj_comp_apply, pull_eval]; exact v

lemma cableTransport (φ : A→*G) {z' : Manifold.TorusModel.Torus} {w : A}
    (L : GaugeEquivalent (U.mapGroup φ) ((V.pull cableMap).mapGroup φ))
    (F : Generators6 P.p P.b U z v) (D : Generators7 P.x₇ P.q P.y V z' w) : CableTransport (φ P.p)
      (φ P.q) (φ P.y) (φ P.b) := by
  let x := (negativeMatrix 1).act z
  let W := w*(V.pull freeTorus).eval (chosenPathClass z' x); let l := L.choose (nodeTorus z)
  have E : Generators7 P.x₇ P.q P.y V x W := D.rebase x (chosenPathClass ..)
  let g := φ W*(φ v*l)⁻¹
  have T (r : PathClass (nodeTorus z) (nodeTorus z)) : conj g (φ (conj v (U.eval r))) =
      φ (conj W ((V.pull cableMap).eval r)) := by
    have e : φ (U.eval r) = conj l (φ ((V.pull cableMap).eval r)) := by
      rw [←mapGroup_eval, ←mapGroup_eval]; exact L.choose_spec.eval r
    rw [GroupTheory.ParitySubgroup.map_conj, GroupTheory.ParitySubgroup.map_conj, e,
        ←GroupTheory.ParitySubgroup.conj_comp_apply, ←GroupTheory.ParitySubgroup.conj_comp_apply]
    rw [show g * φ v * l = φ W by dsimp only [g]; group]
  refine ⟨g, ?_, 1, (Subgroup.one_mem _), ?_⟩
  · obtain ⟨p, h⟩ := F.exists_loop
    have e := E.generated ((p.map cableMap).cast (cableMap_node z).symm (cableMap_node z).symm)
    rw [eval_cast] at e; rw [h, T, pull_eval]
    have k : φ '' ({P.q,P.y} : Set A)={φ P.q,φ P.y} := by rw [image_insert_eq,image_singleton]
    rw [← k, ← MonoidHom.map_closure]; exact Subgroup.mem_map_of_mem φ e
  rw [F.section_eq, show boundaryHolonomy nodeTorus U z secondAxis = U.eval _ from pull_eval .., T,
      map_one,
   MulAut.one_apply]
  have e :
      holonomy ((V.pull cableMap).pull nodeTorus) z secondAxis = boundaryHolonomy freeTorus V x
        (secondAxis-firstAxis) := by
    rw [←shear_second]; unfold boundaryHolonomy; rw [← holonomy_transform (u := negativeMatrix 1) (x := z)]
    rw [pull_comp, pull_comp]; apply holonomy_congr; exact V.pull_congr _ _ cableMap_node
  rw [← pull_eval (f := nodeTorus)]
  change φ (conj W (holonomy ((V.pull cableMap).pull nodeTorus) z secondAxis)) = _
  rw [e, boundaryHolonomy, holonomy_sub, map_mul (conj W), map_inv,
      ← (show _ = conj W (holonomy (V.pull freeTorus) x firstAxis) from E.fiber_eq),
    ← (show _ = conj W (holonomy (V.pull freeTorus) x secondAxis) from E.section_eq), map_mul, ExteriorSystem.x₇, inv_inv, map_pow]

abbrev conePort6 :=
  TorusHolonomy.boundaryInclusion product6 (AttachingRegions.shearCharts height6) 1

abbrev conePort7 :=
  TorusHolonomy.boundaryInclusion product7 (AttachingRegions.shearCharts height7) 0

abbrev includeProduct6 := cable6_pushout.i'

abbrev includeProduct7 := cable7_pushout.i'

def ConeRelations (P : ExteriorSystem A) (U : AlgebraicTopology.GroupoidVanKampen.Transport Cable6 A)
    (V : AlgebraicTopology.GroupoidVanKampen.Transport Cable7 A) :=
   Represents (U.pull includeProduct6) product6 (AttachingRegions.shearCharts height6) 1 secondAxis
     P.x₁₀ ∧
   Represents (V.pull includeProduct7) product7 (AttachingRegions.shearCharts height7) 0 secondAxis
     P.x₁₁ ∧
   Represents (V.pull includeProduct7) product7 (AttachingRegions.shearCharts height7) 0 firstAxis
     P.x₇

lemma conePort_eq (x : Manifold.TorusModel.Torus) :
    cableMap (includeProduct6 (conePort6 x)) = includeProduct7
      (conePort7 ((negativeMatrix 1).act x)) := by
  let y := (TorusMatrix.shear 1).act x
  have k :
      cableEquiv.homeomorph (project6 (inl (conePort6 x))) = project7
        (inl (productEquiv67.homeomorph (conePort6 x))) :=
    cableEquiv_mk (inl _)
  refine k.trans (congrArg (fun w => project7 (inl w)) ?_)
  have e :
      productEquiv67.homeomorph (conePort6 x) = (TorusHolonomy.boundaryInclusion product7
          (parametrization 3) 0) ((productEquiv67.componentMap.matrix 1).act y) :=
    (productEquiv67.preservesCollar.map_collar _ (0 : Half)).trans (congrArg product7.collar.boundary (productEquiv67.realizes.map_chart 1 y))
  rw [e]; dsimp only [y]; erw [← TorusMatrix.mul_act, slope_compatible, TorusMatrix.mul_act]; rfl

lemma map_eq_of_isConj (φ : A→*G) (h : IsMulCommutative φ.range) {x y : A} (k : IsConj x y) :
    φ x = φ y := by
  obtain ⟨u, e⟩ := TorusHolonomy.isConj_iff.mp k; rw [e, GroupTheory.ParitySubgroup.map_conj]; symm
  exact GroupTheory.ParitySubgroup.conj_of_commute (setLike_mul_comm (show φ u ∈
        φ.range from ⟨_, rfl⟩) ⟨_, rfl⟩)

lemma ConeRelations.cone_slope_conj (φ : A→* G) (h : IsMulCommutative φ.range)
    (k : ConeRelations P U V)
    (L : GaugeEquivalent (U.mapGroup φ) ((V.pull cableMap).mapGroup φ)) :
    IsConj (φ P.x₁₀) (φ P.x₁₁*(φ P.x₇)⁻¹) := by
  let R := V.pull (includeProduct7.comp conePort7); let y := (negativeMatrix 1).act (1 : Manifold.TorusModel.Torus)
  let K : C(Manifold.TorusModel.Torus, Cable7) :=
    (includeProduct7.comp conePort7).comp (inducedMap (negativeMatrix 1))
  let J : C(Manifold.TorusModel.Torus, Cable6) := includeProduct6.comp conePort6
  have m : cableMap.comp J = K := ContinuousMap.ext conePort_eq
  have e :
      GaugeEquivalent ((U.pull J).mapGroup φ) ((R.mapGroup φ).pull
          (inducedMap (negativeMatrix 1))) := by
    have u := L.pull J
    rw [← mapGroup_pull, pull_comp (T := V.mapGroup φ)] at u
    rw [m] at u; exact u

  rw [show φ P.x₁₁ = φ (holonomy R y secondAxis) from map_eq_of_isConj φ h (k.2.1.at_point y),
      show φ P.x₇ = φ (holonomy R y firstAxis) from map_eq_of_isConj φ h (k.2.2.at_point y)]
  rw [show φ P.x₁₀ = φ (holonomy (U.pull (includeProduct6.comp conePort6)) 1
        secondAxis) from map_eq_of_isConj φ h k.1,
    ← map_inv, ←map_mul, ←holonomy_sub, ←shear_second]
  rw [← holonomy_scalar, ← holonomy_scalar]
  apply IsConj.symm; apply TorusHolonomy.isConj_iff.2
  refine ⟨e.choose 1, ?_⟩; rw [holonomy_gauge e.choose_spec]
  rw [holonomy_transform]

-- Bar comparison from both contacts.
variable (T : AlgebraicTopology.GroupoidVanKampen.Transport CableBar G)

abbrev transport6 : AlgebraicTopology.GroupoidVanKampen.Transport Cable6 G :=
  ((T.pull bar67.red.boundaryMap).pull sumInl)

abbrev transport7 : AlgebraicTopology.GroupoidVanKampen.Transport Cable7 G :=
  ((T.pull bar67.red.boundaryMap).pull sumInr)

lemma end_gauge : GaugeEquivalent (endTransport T) (transport6 T) := by
  let f := bar67.red.boundaryMap.comp sumInl; have e : ContinuousMap.fst.comp f=.id _ := rfl
  have k := (BarHolonomy.pullback_gauge T).pull f; rwa [pull_comp, e, pull_id] at k

lemma pullback_eq_end : (transport7 T).pull cableMap = endTransport T := by
  unfold transport7 endTransport; repeat rw [pull_comp]
  apply T.pull_congr; exact fun x => Prod.ext (cableEquiv.homeomorph.symm_apply_apply x) rfl

lemma cable_gauge : GaugeEquivalent (transport6 T) ((transport7 T).pull cableMap) := by
  rw [pullback_eq_end]; exact (end_gauge T).symm

lemma trivial_of_ends (k : TrivialHolonomy (T.pull bar67.red.boundaryMap)) : TrivialHolonomy T :=
  (((k.pull sumInl).gaugeEquivalent (end_gauge T)).pull _).gaugeEquivalent
    (BarHolonomy.pullback_gauge T).symm

end

end OAI.Geometry.ExoticSphere.BarHolonomy.Cable

/-! ## W has vertex collapse from high seam inputs -/

namespace OAI.Geometry.ExoticSphere.BarHolonomy.MatchRelations

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Bars Bars.Pairing
  Bars.Attachment BoundaryFraming Manifold.Gluing.PairedCylinder CapGluing ExteriorFundamentalGroup
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open TorusHolonomy hiding Slope torusLoop
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient SeamRelations
open MulAut (conj)
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192
variable {A G : Type*} [Group A] [Group G]
variable {X : Type} [TopologicalSpace X]

open Cable

abbrev pairMap03 : C(Piece0 ⊕ Piece3, Unfilled.FilledSpace) := sumInl

abbrev pairMap12 : C(Piece1 ⊕ Piece1, Unfilled.FilledSpace) := sumInr.comp sumInl

abbrev pairMap45 : C(Piece4 ⊕ Piece5, Unfilled.FilledSpace) := sumInr.comp (sumInr.comp sumInl)

abbrev pairMap67 : C(Cable6 ⊕ Cable7, Unfilled.FilledSpace) := sumInr.comp (sumInr.comp sumInr)

abbrev seam0 : C(Piece0, Unfilled.FilledSpace) := pairMap03.comp sumInl

abbrev seam1 : C(Piece1, Unfilled.FilledSpace) := pairMap12.comp sumInl

abbrev seam2 : C(Piece1, Unfilled.FilledSpace) := pairMap12.comp sumInr

abbrev seam3 : C(Piece3, Unfilled.FilledSpace) := pairMap03.comp sumInr

abbrev seam4 : C(Piece4, Unfilled.FilledSpace) := pairMap45.comp sumInl

abbrev seam5 : C(Piece5, Unfilled.FilledSpace) := pairMap45.comp sumInr

abbrev seam6 : C(Cable6, Unfilled.FilledSpace) := pairMap67.comp sumInl

abbrev seam7 : C(Cable7, Unfilled.FilledSpace) := pairMap67.comp sumInr

abbrev barMap03 : C(Handle.Cylinder, Bars.Space) := sumInl

abbrev barMap12 : C(Handle.Cylinder, Bars.Space) := sumInr.comp sumInl

abbrev barMap45 : C(Handle.Cylinder, Bars.Space) := sumInr.comp (sumInr.comp sumInl)

abbrev barMap67 : C(CableBar, Bars.Space) := sumInr.comp (sumInr.comp sumInr)

variable (T : AlgebraicTopology.GroupoidVanKampen.Transport Bars.Space G)

abbrev attachment := Bars.corner.red.boundaryMap

abbrev boundaryTransport := T.pull attachment

lemma pair03 :
    (boundaryTransport T).pull pairMap03 = Handle.boundaryTransport assembly03
      (T.pull barMap03) := by
  change (T.pull Bars.corner.red.boundaryMap).pull pairMap03 =
    (T.pull barMap03).pull bar03.red.boundaryMap
  rw [T.pull_comp, T.pull_comp, show Bars.corner.red.boundaryMap.comp pairMap03 =
      barMap03.comp bar03.red.boundaryMap from
     ContinuousMap.ext fun x => Attachment.collar03 x 0]

lemma pair12 :
    (boundaryTransport T).pull pairMap12 = Handle.boundaryTransport assembly12
      (T.pull barMap12) := by
  change (T.pull Bars.corner.red.boundaryMap).pull pairMap12 =
    (T.pull barMap12).pull bar12.red.boundaryMap
  rw [T.pull_comp, T.pull_comp, show Bars.corner.red.boundaryMap.comp pairMap12 =
      barMap12.comp bar12.red.boundaryMap from
     ContinuousMap.ext fun x => Attachment.collar12 x 0]

lemma pair45 :
    (boundaryTransport T).pull pairMap45 = Handle.boundaryTransport assembly45
      (T.pull barMap45) := by
  change (T.pull Bars.corner.red.boundaryMap).pull pairMap45 =
    (T.pull barMap45).pull bar45.red.boundaryMap
  rw [T.pull_comp, T.pull_comp, show Bars.corner.red.boundaryMap.comp pairMap45 =
      barMap45.comp bar45.red.boundaryMap from
     ContinuousMap.ext fun x => Attachment.collar45 x 0]

lemma pair67 :
    (boundaryTransport T).pull pairMap67 = (T.pull barMap67).pull bar67.red.boundaryMap := by
  change (T.pull Bars.corner.red.boundaryMap).pull pairMap67 =
    (T.pull barMap67).pull bar67.red.boundaryMap
  rw [T.pull_comp, T.pull_comp, show Bars.corner.red.boundaryMap.comp pairMap67 =
      barMap67.comp bar67.red.boundaryMap from
     ContinuousMap.ext fun x => Attachment.collar67 x 0]

variable (S : ExteriorSystem A) {φ : A →* G} (U : AlgebraicTopology.GroupoidVanKampen.Transport
    Unfilled.FilledSpace A)

-- Convenient generation test in the opposite seam 1. Use the set of all conjugates.
abbrev normalClosure (L : Set A) := Subgroup.closure {x : A| ∃ a∈L, IsConj a x}

def peripheralSubgroup := normalClosure {S.y, S.x₈, S.b, S.x₇}

lemma abelian_of_commuting {p : AlgebraicTopology.GroupoidVanKampen.Transport X A} {L : Set A}
    (g : ∀ x, p.HolonomyLE x (normalClosure L)) (h : CommutesInImages φ L) :
    IsAbelian (p.mapGroup φ) := by
  intro x a b
  let S := (normalClosure L).map φ
  have k : IsMulCommutative S := by
    rw [show S = Subgroup.closure _ from MonoidHom.map_closure φ _]
    apply Subgroup.isMulCommutative_closure
    rintro x ⟨x, ⟨a, A, B⟩, rfl⟩ y ⟨y, ⟨b, C, D⟩, rfl⟩; obtain ⟨u, rfl⟩ := TorusHolonomy.isConj_iff.1 B; obtain ⟨v, rfl⟩ := TorusHolonomy.isConj_iff.1 D
    exact fun _ => h a A b C u v
  rw [mapGroup_eval, mapGroup_eval]; exact setLike_mul_comm (show φ (p.eval a) ∈ S from ⟨_, (g _).mem a, rfl⟩) ⟨_, (g _).mem b, rfl⟩

/-- Coordinates hypotheses on the O representative seams. -/
structure Realization : Prop where
  image1_mem : ∀ x, (U.pull seam1).HolonomyLE x (peripheralSubgroup S)
  fiber2 : Represents (U.pull seam2) FaceDecomposition.baseProduct (shearCharts height2) 2 firstAxis S.x₂
  section2_outer : Represents (U.pull seam2) FaceDecomposition.baseProduct (shearCharts height2) 2 secondAxis S.x₉
  section2_left : Represents (U.pull seam2) FaceDecomposition.baseProduct (shearCharts height2) 0 secondAxis S.b
  section2_right : Represents (U.pull seam2) FaceDecomposition.baseProduct (shearCharts height2) 1 secondAxis S.x₅
  fiber3 : Represents (U.pull seam3) region3 (shearCharts height3) 0 firstAxis S.x₃
  section3_outer : Represents (U.pull seam3) region3 (shearCharts height3) 0 secondAxis S.p
  section3_left : Represents (U.pull seam3) region3 (shearCharts height3) 1 secondAxis S.x₈
  section3_right : Represents (U.pull seam3) region3 (shearCharts height3) 2 secondAxis S.x₉
  fiber5 : Represents (U.pull seam5) region5 (shearCharts height5) 1 firstAxis S.x₅
  section5_outer : Represents (U.pull seam5) region5 (shearCharts height5) 1 secondAxis S.x₂
  section5_left : Represents (U.pull seam5) region5 (shearCharts height5) 0 secondAxis S.x₀
  section5_right : Represents (U.pull seam5) region5 (shearCharts height5) 2 secondAxis S.x₇
  generators6 : ∃ z v, Generators6 S.p S.b (U.pull MatchRelations.seam6) z v
  generators7 : ∃ z v, Generators7 S.x₇ S.q S.y (U.pull MatchRelations.seam7) z v
  cone : ConeRelations S (U.pull MatchRelations.seam6) (U.pull MatchRelations.seam7)

variable {U S}

lemma cable_gauge (L : GaugeEquivalent (U.mapGroup φ) (boundaryTransport T)) :
    GaugeEquivalent ((U.pull MatchRelations.seam6).mapGroup φ)
    ((((U.pull MatchRelations.seam7).mapGroup φ)).pull cableMap) := by
  have e := L.pull pairMap67; rw [MatchRelations.pair67] at e
  exact (e.pull sumInl).trans ((Cable.cable_gauge (T.pull barMap67)).trans
      ((e.symm.pull sumInr).pull cableMap))

lemma relations (P : Realization S U) (L : GaugeEquivalent (U.mapGroup φ) (boundaryTransport T)) :
    SeamRelations.MatchRelations φ S where
  cable := by
    obtain ⟨z, v, E⟩ := P.generators6; obtain ⟨z', v', F⟩ := P.generators7
    exact cableTransport _ (MatchRelations.cable_gauge T L) E F
  match₂ k := by
    have u := L.pull pairMap12; rw [MatchRelations.pair12] at u
    have g :
        GaugeEquivalent ((U.pull seam2).mapGroup φ) ((Handle.boundaryTransport assembly12
              (T.pull barMap12)).pull sumInr) := by
      rw [← Transport.mapGroup_pull]; exact u.pull sumInr
    have v :
        GaugeEquivalent ((U.pull seam1).mapGroup φ) ((Handle.boundaryTransport assembly12
              (T.pull barMap12)).pull sumInl) := by
      rw [← Transport.mapGroup_pull]; exact u.pull sumInl
    exact Handle.selfMatch assembly12 (T.pull barMap12) g Handle.relations12
      (IsAbelian.of_gauge (abelian_of_commuting P.image1_mem k) v.symm)
      P.fiber2 P.section2_outer P.section2_left P.section2_right
  match₃ k := by
    have u := L.pull pairMap03; rw [MatchRelations.pair03] at u
    have g :
        GaugeEquivalent ((U.pull seam3).mapGroup φ) ((Handle.boundaryTransport assembly03
              (T.pull barMap03)).pull sumInr) := by
      rw [← Transport.mapGroup_pull]; exact u.pull sumInr
    have v :
        GaugeEquivalent ((U.pull seam0).mapGroup φ) ((Handle.boundaryTransport assembly03
              (T.pull barMap03)).pull sumInl) := by
      rw [← Transport.mapGroup_pull]; exact u.pull sumInl
    exact Handle.selfMatch assembly03 (T.pull barMap03) g Handle.relations03
      (IsAbelian.of_gauge (IsAbelian.map (U.pull seam0) (f := φ)) v.symm)
      P.fiber3 P.section3_outer P.section3_left P.section3_right
  match₅ k := by
    have u := L.pull pairMap45; rw [MatchRelations.pair45] at u
    have g :
        GaugeEquivalent ((U.pull seam5).mapGroup φ) ((Handle.boundaryTransport assembly45
              (T.pull barMap45)).pull sumInr) := by
      rw [← Transport.mapGroup_pull]; exact u.pull sumInr
    have v :
        GaugeEquivalent ((U.pull seam4).mapGroup φ) ((Handle.boundaryTransport assembly45
              (T.pull barMap45)).pull sumInl) := by
      rw [← Transport.mapGroup_pull]; exact u.pull sumInl
    exact Handle.selfMatch assembly45 (T.pull barMap45) g Handle.relations45
      (IsAbelian.of_gauge (IsAbelian.map (U.pull seam4) (f := φ)) v.symm)
      P.fiber5 P.section5_outer P.section5_left P.section5_right
  coneLeg k := ConeRelations.cone_slope_conj _ k P.cone (MatchRelations.cable_gauge T L)

lemma trivial_of_boundary (k : TrivialHolonomy (boundaryTransport T)) : TrivialHolonomy T := by
  have h₀ : TrivialHolonomy (T.pull barMap03) :=
    Handle.trivial_of_boundary assembly03 (T.pull barMap03) (by
    change TrivialHolonomy (Handle.boundaryTransport assembly03 (T.pull barMap03))
    rw [← MatchRelations.pair03]; exact k.pull _)
  have h₁ : TrivialHolonomy (T.pull barMap12) :=
    Handle.trivial_of_boundary assembly12 (T.pull barMap12) (by
    change TrivialHolonomy (Handle.boundaryTransport assembly12 (T.pull barMap12))
    rw [← MatchRelations.pair12]; exact k.pull _)
  have h₂ : TrivialHolonomy (T.pull barMap45) :=
    Handle.trivial_of_boundary assembly45 (T.pull barMap45) (by
    change TrivialHolonomy (Handle.boundaryTransport assembly45 (T.pull barMap45))
    rw [← MatchRelations.pair45]; exact k.pull _)
  have h₃ : TrivialHolonomy (T.pull barMap67) := trivial_of_ends (T.pull barMap67) (by rw [← MatchRelations.pair67]; exact k.pull _)
  exact trivialHolonomy_sum h₀ (trivialHolonomy_sum h₁ (trivialHolonomy_sum h₂ h₃))

end

end OAI.Geometry.ExoticSphere.BarHolonomy.MatchRelations

namespace OAI.Geometry.ExoticSphere.BarHolonomy

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Bars Bars.Pairing
  Bars.Attachment BoundaryFraming Manifold.Gluing.PairedCylinder CapGluing ExteriorFundamentalGroup
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open TorusHolonomy hiding Slope torusLoop
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient SeamRelations CableGluing
open MulAut (conj)
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

variable {Y M Y' W K X : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : Manifold.Gluing.CollarGluing vertical.collar horizontal.collar Y}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] (P : Surgery.HandleAttachment D M Y')
 [TopologicalSpace W] [TopologicalSpace K] [TopologicalSpace X]
open MatchRelations

def boundaryProjection : C(Unfilled.FilledSpace, Y') :=
  ⟨AttachingRegions.BoundaryGluing.projection P,
      (AttachingRegions.BoundaryGluing.quotient P).model.quotientMap.continuous⟩

def westInclusion : C(Unfilled.FilledSpace, M) :=
  P.body.collar.boundaryMap.comp (boundaryProjection P)

def homotopy_attachment : (westInclusion P).Homotopy (WestCorner.corner P).red.boundaryMap := by
  let a := AttachingRegions.gluing.pairedCollar AttachingRegions.body
  exact {
    toFun x := westInclusion P (a.pushHomotopy x)
    continuous_toFun := (westInclusion P).continuous.comp a.continuous_pushHomotopy
    map_zero_left x := congrArg _ (a.pushHomotopy_zero x)
    map_one_left x := (congrArg (westInclusion P) (a.pushHomotopy_one x)).trans (WestCorner.attaching_boundary P x).symm }

variable {P} (F : BarAttachment P W K) [PathConnectedSpace M] (b : M)
  (Q : ExteriorSystem (LoopGroup M b))

theorem vertexGroups_trivial (R : Realization Q ((universalTransport (basedPaths b)).pull
        (westInclusion P))) :
    TrivialVertexGroups F b := by
  let := pathConnected F
  let T := universalTransport (basedPaths (F.i b)); let U := universalTransport (basedPaths b)
  let φ := loopsMap F.pushout.i' b
  have H : GaugeEquivalent (U.mapGroup φ) (T.pull F.pushout.i') := by
    have h : GaugeEquivalent (U.mapGroup ((T.pull F.pushout.i').rep b)) (T.pull F.pushout.i') :=
      ⟨_, Gauge.of_universalTransport b (basedPaths b) _⟩
    rw [rep_pull, show T.rep (F.pushout.i' b) = MonoidHom.id _ from Transport.rep_refl_eq_id _, MonoidHom.id_comp] at h; exact h
  let p := T.pull F.pushout.j'; let bF := (WestCorner.corner P).red.boundaryMap
  have E :
      GaugeEquivalent (((universalTransport (basedPaths b)).pull (westInclusion P)).mapGroup φ)
        (boundaryTransport p) := by
    apply GaugeEquivalent.trans ( (GaugeEquivalent.homotopic (U.mapGroup φ)
          ⟨homotopy_attachment P⟩))
    have k := H.pull bF
    have e : (T.pull F.pushout.i').pull bF = boundaryTransport p := pull_seam_eq F.pushout T
    rwa [e] at k
  have core := (relations p R E).map_eq_one
  change loopsMap F.pushout.i' b = 1 at core
  refine ⟨core, loopsMap_trivial_of_trivialHolonomy F.pushout.j' ?_⟩
  intro G _ W;
  have v : TrivialHolonomy (W.pull F.pushout.i') := by apply TrivialHolonomy.of_base (a:=b); rw [rep_pull,core]; simp
  apply trivial_of_boundary; rw [boundaryTransport, ← (pull_seam_eq F.pushout W)]; exact v.pull _

end

end OAI.Geometry.ExoticSphere.BarHolonomy
