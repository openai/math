import OAI.CategoryTheory.BigradedDG.Morita.BiproductTriangles
import OAI.Geometry.ExoticSphere.Annulus.MixedPlacement
import OAI.Geometry.Skein.SolidTorus.CableTriangles

/-!
The meridian twist acts on graded slope evaluations and yields the two resolution triangles.
-/

namespace OAI.Geometry.Skein.SolidTorus

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes ExoticSphere.VertexCharge

private local instance : T2Space ExoticSphere.VertexCharge.diskBundle.X := ExoticSphere.VertexCharge.diskBundle.hausdorff

open ExoticSphere.AnnularWords EnhancedSewing ExoticSphere.Annulus.MixedDiagrams
open OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases
open ExoticSphere.Charge.Collar
open OAI.Algebra.BigradedComplex

namespace ParallelReduction

abbrev annularTwist (n : ℤ) :=
  inverseCylinderEquiv.comp ((diskTwist n).comp cylinderEquiv)

private local instance : T2Space ExoticSphere.VertexCharge.orientedOpenDisk.X := ExoticSphere.VertexCharge.orientedOpenDisk.hausdorff
private local instance : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)

open OAI.Topology.HermitianLine.Hc in
lemma annularTwist_charge (n : ℤ) (v) :
    pushCharge (annularTwist n) v = v := by
  have p (x) : push (diskTwist n).embedding 2 x = x := by
    apply ExoticSphere.VertexCharge.diskBundleChargeClass.injective
    rw [ExoticSphere.VertexCharge.diskBundleChargeClass_slice 1,
        ExoticSphere.VertexCharge.diskBundleChargeClass_slice 1 x]
    congr 1
    refine (base_change (proper_slice (1 : Circle)) IsOpenEmbedding.id
      (diskTwist n).embedding (proper_slice (1 : Circle)) ?_ ?_ x).trans (push_id _)
    · funext z
      refine Prod.ext rfl ?_
      apply Subtype.ext
      change (↑((1 : Circle) ^ n) : ℂ) * z.val = z.val
      simp
    · simp
  unfold pushCharge
  rw [ExoticSphere.VertexCharge.push_comp_eq inverseCylinderEquiv.embedding
      ((diskTwist n).comp cylinderEquiv).embedding rfl,
    ExoticSphere.VertexCharge.push_comp_eq (diskTwist n).embedding cylinderEquiv.embedding rfl, p, push_cylinderEquiv_back]

lemma annularTwist_slopeLink (n ps) :
    Ribbon.Isotopic (((slopeLink ps).place cylinderEquiv).place (annularTwist n))
    ((slopeLink (ps.map (shear n))).place cylinderEquiv) := by
  have e : cylinderEquiv.comp (annularTwist n) = (diskTwist n).comp cylinderEquiv :=
    Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x =>
      congrArg ((diskTwist n).comp cylinderEquiv).f (leftInverse_cylinderEquiv x))
  rw [← Ribbon.place_then, e, Ribbon.place_then]
  exact (diskTwist_slopeLink ..).place _

abbrev twistOp (n) := emptyInsertions.one .bare AnnularDomain AnnularDomain (annularTwist n)

variable {F : TangleOperad} (P : F.OperadLaws) {g : MixedEvaluation F}

abbrev twistFunctor (n : ℤ) : annularCategory F ⥤ₕ annularCategory F :=
  P.one AnnularUnit AnnularUnit (phasedUnary (twistOp n))

lemma twistFunctor_ff (full : P.Full) (n) : (twistFunctor P n).underlying.FullyFaithful :=
  full.ff_one AnnularUnit AnnularUnit _ <|
    (RightInverse.surjective rightInverse_cylinderEquiv).comp
      ((diskTwist_surj _).comp (RightInverse.surjective leftInverse_cylinderEquiv))

lemma twistFunctor_vacuum (n) :
    (annularCategory F).Isomorphic ((twistFunctor P n).obj (F.objectOfBasedTangle emptyTangle))
      (F.objectOfBasedTangle emptyTangle) := by
  have x :=
    P.insertOne_objectOfBasedTangle (emptyInsertions.one .bare AnnularDomain AnnularDomain
        (annularTwist n)) emptyTangle
  rw [emptyInsertions.unary_empty] at x
  exact x

lemma twistFunctor_gradedSlopeValues (n) {x k ps} (h : x ∈ gradedSlopeValues g 0 ps k) :
    (twistFunctor P n).obj x ∈ gradedSlopeValues g 0 (ps.map (shear n)) k := by
  rw [gradedSlopeValues, chargeClass_zero] at *
  rw [← g.move _ _ (annularTwist_slopeLink ..)]
  exact g.normalizedValues_uno _ (emptyInsertions.unary_supported ..).2 h

lemma twistFunctor_slopeValues (n) {x k ps} (h : x ∈ slopeValues g k ps) :
    (twistFunctor P n).obj x ∈ slopeValues g k (ps.map (shear n)) := by
  rw [slopeValues, ← g.val_move _ _ (annularTwist_slopeLink ..), ← annularTwist_charge n
      (chargeClass k)]
  exact g.val_uno _ (emptyInsertions.unary_supported ..).2 h

open OAI.CategoryTheory.BigradedDG

variable {S : Morita.BundledCategory}

def carrySum {I : Type} [Fintype I] {f : I → S} {x y d} (p : S.Biproduct f x) {f' : I → S}
    (r : ∀ i, S.ShiftedIso (f i) (f' i) d) (e : S.ShiftedIso x y d) : S.Biproduct f' y where
  pieces i := (p.pieces i).shift (r i) e
  disj i j h := by
    change ((r i).val ⋄ (p.pieces i).out ⋄ e.inv) ⋄ (e.val ⋄ (p.pieces j).inl ⋄ (r j).inv) = 0
    rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc e.inv, e.cancel.2,
        Morita.id_cohomComp, ← Morita.cohomComp_assoc (p.pieces i).out,
      p.disj i j h, map_zero, LinearMap.zero_apply, map_zero]
  total := by
    change ∑ i, (e.val ⋄ (p.pieces i).inl ⋄ (r i).inv) ⋄
      ((r i).val ⋄ (p.pieces i).out ⋄ e.inv) = _
    calc
      _ = ∑ i, e.val ⋄ (((p.pieces i).inl ⋄ (p.pieces i).out) ⋄ e.inv) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc (r i).inv,
                (r i).cancel.2, Morita.id_cohomComp,
              ← Morita.cohomComp_assoc (p.pieces i).inl]
      _ = _ := by
            rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, p.total, Morita.id_cohomComp,
                e.cancel.1]

lemma bubbles (D : S.IsComplete) (s : S.Shift) (x) : ∃ y, CircleSplitting S y x := by
  obtain ⟨y, p⟩ := D.biproduct (fun b => s.obj (circleShift b) x)
  exact ⟨y, _, fun b => ⟨s.iso _ x⟩, p⟩

private def boolEquiv (b : Bool) : Fin 2 ≃ Bool where
  toFun i := if i = 0 then b else !b
  invFun t := if t = b then 0 else 1
  left_inv := by cases b <;> decide
  right_inv := by cases b <;> decide

private lemma shiftedSum {e x a m d j q} (base : S.ShiftedIso e x d) (h : CircleSplitting S a x)
    (v : S.ShiftedIso a m j) (s : S.Shift) (b)
    (c : -(circleShift b + d) = j)
    (r : (0, q) + -(circleShift (!b) + d) = j) :
    ShiftedSum S q e m := by
  obtain ⟨z, h, ⟨p⟩⟩ := h
  refine ⟨_, ⟨s.iso (0, q) e⟩, ⟨carrySum (p.reindex (boolEquiv b)) ?_ v⟩⟩
  intro i; apply Classical.choice; fin_cases i <;> constructor
  · exact c ▸ (base.trans (h b).some).symm
  exact r ▸ ((base.trans (h (!b)).some).symm.trans (s.iso _ e))

lemma vacuum_gradedSlopeValues (g : MixedEvaluation F) :
    F.objectOfBasedTangle emptyTangle ∈ gradedSlopeValues g 0 [] 0 := by
  have e := parallel_gradedSlopeValues g 0 Parallel.empty
  rw [chargeClass_zero, Ribbon.place_empty] at e
  change _ ∈ gradedSlopeValues g 0 (longitudes 0) 0
  rw [e]
  have h :=
    g.normalizedValues_actual AnnularUnit (decoratedTangle emptyTangle) rfl
      Ribbon.compatibleFrame_empty
  change F.objectOfBasedTangle emptyTangle ∈ g.normalizedValues _ (cohomologyClass _ 0) _
    (- g.writhe _ (ColoredLink.empty _)) at h
  rwa [cohomologyClass_zero, g.writhe_empty, neg_zero] at h

private abbrev negativeDiagonal : SlopePair := (1, -1)

private abbrev negativeDouble : SlopePair := (2, -1)

private lemma clasp :
    ParallelReduction.SkeinTriple firstSlope negativeDiagonal secondSlope negativeDouble := by
  decide

private abbrev untwistedValue (g : MixedEvaluation F) := gradedSlopeValues g 0 [negativeDouble] 0

private lemma leftLeaf {yy} (y : yy ∈ gradedSlopeValues g 0 [negativeDiagonal,
        negativeDiagonal] 0) :
    ∃ x ∈ untwistedValue g,
      ∀ x' ∈ untwistedValue g, ∃ t m, Nonempty ((annularCategory F).ShiftedIso yy t (1, -2)) ∧
        ShiftedSum (annularCategory F) (-2) (F.objectOfBasedTangle emptyTangle) m ∧
          (annularCategory F).FormsTriangle t x' m := by
  let s := F.shift AnnularUnit
  have c := s.iso (writheShift 1) (F.objectOfBasedTangle emptyTangle)
  obtain ⟨a, h⟩ := bubbles (F.closedUnderConesAndRetracts _) s
    (x := s.obj (writheShift 1) (F.objectOfBasedTangle emptyTangle))
  have p : a ∈ gradedSlopeValues g 0 [secondSlope] 2 :=
    (peel g 0 []).mpr ⟨_, gradedSlopeValues_shift (vacuum_gradedSlopeValues _) c, h⟩
  obtain ⟨b, x, k, l, u⟩ := (cross g 0 [] [] clasp 1).left p
  have t := s.iso (-Algebra.BigradedComplex.step) a
  have w := shiftedSum (q := -2) c h t s true (by decide) (by decide)
  have d := s.iso (0, -1) yy
  have z :=
    (curl g 0 [negativeDiagonal] (-1) 0 (k := -1) d).mp
      (by simpa [firstSlope, negativeDiagonal] using y)
  have e := s.iso (writheShift 1) (s.obj (0, -1) yy)
  have j := gradedSlopeValues_like k (gradedSlopeValues_shift z e)
  refine ⟨x, l, ?_⟩
  intro x' l'
  exact ⟨_, _, ⟨d.trans e⟩, w,
    (u.rotate t).isomorphic j (gradedSlopeValues_like (ps := [negativeDouble]) l l') (.refl _ _)⟩

private lemma rightLeaf {zz} (y : zz ∈ gradedSlopeValues g 0 [firstSlope, firstSlope] 0)
    (x') (l' : x' ∈ untwistedValue g) :
    ∃ t m, Nonempty ((annularCategory F).ShiftedIso zz t (-1, 2)) ∧
      ShiftedSum (annularCategory F) 2 (F.objectOfBasedTangle emptyTangle) m ∧
        (annularCategory F).FormsTriangle m x' t := by
  let s := F.shift AnnularUnit
  have c := s.iso (writheShift (-1)) (F.objectOfBasedTangle emptyTangle)
  obtain ⟨a, h⟩ := bubbles (F.closedUnderConesAndRetracts _) s
    (x := s.obj (writheShift (-1)) (F.objectOfBasedTangle emptyTangle))
  have p : a ∈ gradedSlopeValues g 0 [secondSlope] (-2) :=
    (peel g 0 []).mpr ⟨_, gradedSlopeValues_shift (vacuum_gradedSlopeValues _) c, h⟩
  have h' := cross g 0 [] [] (skeinTriple_swap clasp) (-1)
  rw [show (-1 : ℤ) - 1 = -2 by decide, show (-1 : ℤ) + 1 = 0 by decide] at h'
  obtain ⟨x, b, l, k, u⟩ := h'.right p
  have t := s.iso Algebra.BigradedComplex.step a
  have w := shiftedSum (q := 2) c h t s false (by decide) (by decide)
  have d := s.iso (0, 1) zz
  have z :=
    (curl g 0 [firstSlope] 0 (-1) (k := 1) d).mp (by simpa [firstSlope, negativeDiagonal] using y)
  have e := s.iso (writheShift (-1)) (s.obj (0, 1) zz)
  have j := gradedSlopeValues_like k (gradedSlopeValues_shift z e)
  exact ⟨_, _, ⟨d.trans e⟩, w,
    (u.unrotate t.symm).isomorphic (.refl _ _) (gradedSlopeValues_like (ps := [negativeDouble]) l l') j⟩

theorem twoStrandResolution (g : MixedEvaluation F) (full : P.Full) : TwoStrandResolution g := by
  intro a h zz z
  refine ⟨twistFunctor P (-1), twistFunctor_ff P full _, twistFunctor_vacuum P (-1), ?_⟩
  intro p e
  have r := parallel_gradedSlopeValues g 0 h
  rw [chargeClass_zero] at r
  have k : zz ∈ gradedSlopeValues g 0 (longitudes 2) 0 := by rw [r]; exact z
  have y := twistFunctor_gradedSlopeValues P (-1) k
  rw [show (longitudes 2).map (shear (-1)) = [negativeDiagonal, negativeDiagonal] by decide] at y
  obtain ⟨x, l, k'⟩ := leftLeaf y
  have pr : HasSlopes (OrderedSlopes.one p) [negativeDouble] :=
    hasSlopes_of_eq (show [p.slope] = [negativeDouble] by rw [e])
  have q : AnnularValues g (layers (OrderedSlopes.one p)) = untwistedValue g := by
    rw [untwistedValue, pr.gradedSlopeValues g, chargeClass_zero]
  rw [q]
  exact ⟨⟨x, l⟩, fun x' h => ⟨k' x' h, rightLeaf k x' h⟩⟩

end ParallelReduction

end

end OAI.Geometry.Skein.SolidTorus
