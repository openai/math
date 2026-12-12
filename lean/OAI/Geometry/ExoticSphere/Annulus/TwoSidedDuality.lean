import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison
import OAI.Geometry.ExoticSphere.Annulus.BandComposition

/-!
A bending kernel gives a universal class nondegenerate in both variables and hence the band duality
laws.
-/

/-!
## From bends to band duality

Use matrix duality kernels to extract a universal point witnessing nondegeneracy in both
variables.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.BandDuality
open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.PairingComparison

section Matrix

/-- Point that freely generates in either direction. -/
structure TwoSidedGenerator {I J : Type} {A : Morita.IndexedCategory I}
    {B : Morita.IndexedCategory J} (P : Morita.Bimodule A B) (i : I) (j : J)
    (x : P.cohomology i j) : Prop where
  gr : Morita.Homogeneous 0 x
  left (i') : Bijective fun f : A.cohomHom i i' => f ▷ x
  right (j') : Bijective fun f : B.cohomHom j' j => x ◁ f

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  {i : I} {j : J}

lemma TwoSidedGenerator.of_equivalence {P Q : Morita.Bimodule A B}
    (e : Morita.DerivedEquivalence P Q) {x : P.cohomology i j} (h : TwoSidedGenerator P i j x) :
    TwoSidedGenerator Q i j (e.cohomMap x) where
  gr := e.cohomMap.map_degree h.gr
  left i' := by
    simp_rw [← e.leftAction]
    exact (e.bijective ..).comp (h.left i')
  right j' := by
    simp_rw [← e.rightAction]
    exact (e.bijective ..).comp (h.right j')

private def zeroShift (X : Cochain) : Hom X (Morita.quantumShift 0 X) where
  map := LinearMap.id
  comm _ := rfl
  preservesDegree i x h := by
    change x ∈ X.G (i - 0)
    rwa [sub_zero]

def shiftZeroEquivalence (P : Morita.Bimodule A B) : Morita.DerivedEquivalence P (P.shiftQ 0) :=
  let f : Morita.BimoduleMap P (P.shiftQ 0) := ⟨{
    f := fun j i => zeroShift (P.c i j)
    left_natural := by intros; rfl
    right_natural := by intros; rfl
  }⟩
  f.toDerivedIso (fun i j => Morita.bijective_quasi (zeroShift (P.c i j)) bijective_id)

private lemma pre_bij {i' : I} (p : Morita.CohomologyIso A i i') (z) :
    Bijective (fun a : A.cohomHom i' z => a ⋄ p.val) :=
  bijective_iff_has_inverse.mpr
    ⟨fun a => a ⋄ p.inv, fun _ => by dsimp only; rw [Morita.cohomComp_assoc,p.inverse_laws.1,Morita.cohomComp_id],
      fun _ => by dsimp only; rw [Morita.cohomComp_assoc,p.inverse_laws.2,Morita.cohomComp_id]⟩

private lemma post_bij {i' : I} (p : Morita.CohomologyIso A i i') (z) :
    Bijective (fun a : A.cohomHom z i => p.val ⋄ a) :=
  bijective_iff_has_inverse.mpr
    ⟨fun a => p.inv ⋄ a, fun _ => by dsimp only; rw [← Morita.cohomComp_assoc,p.inverse_laws.2,Morita.id_cohomComp],
      fun _ => by dsimp only; rw [← Morita.cohomComp_assoc,p.inverse_laws.1,Morita.id_cohomComp]⟩

private lemma column_left {u : I → J} (F : Morita.QuasiFunctor A B u) {i' : I}
    (f : A.cohomHom i i') (a : B.cohomHom j (u i)) :
    F.column i' j (F.mapCohomology f ⋄ a) = f ▷ F.column i j a := by
  rw [column_eq, column_eq, ← Morita.rightAction_assoc, F.lift_mark, Morita.actions_commute]

lemma TwoSidedGenerator.column {u : I → J} (F : Morita.QuasiFunctor A B u) (ff : F.FullyFaithful)
    (p : Morita.CohomologyIso B j (u i)) :
    TwoSidedGenerator F.bimodule i j (F.column i j p.val) where
  gr := (F.column i j).map_degree p.degree
  left i' := by
    simp_rw [← column_left]
    exact (F.universal i' j).comp ((pre_bij p _).comp (ff i i'))
  right j' := by
    rw [column_eq]
    simp_rw [Morita.rightAction_assoc]
    exact (F.universal i j').comp (post_bij p _)

lemma CohomologyEquiv.column {u : I → J} (F : Morita.QuasiFunctor A B u) (i j) :
    CohomologyEquiv (B.homComplex j (u i)) (F.bimodule.c i j) :=
  ⟨F.column i j, F.universal ..⟩

lemma CohomologyEquiv.change {i' z z' : I} (l : A.bundled.Isomorphic i i')
    (r : A.bundled.Isomorphic z z') :
    CohomologyEquiv (A.homComplex i z) (A.homComplex i' z') :=
  let ⟨p⟩ := l
  let ⟨q⟩ := r
  ⟨_, p.transportHom_bijective q⟩

private lemma mirrorIso {i' : I} (like : A.bundled.Isomorphic i i') :
    Nonempty (Morita.CohomologyIso A.op i' i) := by
  have flip {i j : I} {f : A.cohomHom i j} {g : A.cohomHom j i} (hf : Morita.Homogeneous 0 f)
      (hg : Morita.Homogeneous 0 g) :
      Morita.opposite A g ⋄ Morita.opposite A f = Morita.opposite A (f ⋄ g) := by
    have s := Pairing.braided_H (A.compPair _ _ _) hf hg
    rw [zero_koszulSign, one_smul] at s
    exact s
  obtain ⟨p⟩ := like
  refine ⟨⟨Morita.opposite A p.val, p.degree, Morita.opposite A p.inv, p.inv_degree, ?_, ?_⟩⟩
  · rw [flip p.inv_degree p.degree, p.inverse_laws.2]; rfl
  · rw [flip p.degree p.inv_degree, p.inverse_laws.1]; rfl

variable {u : I → J} {v : I × J → K} {k : K}
  (F : Morita.QuasiFunctor A B.op u) (D : Morita.QuasiFunctor (A ⊠ B) C v)

private lemma split_right {j' : J} {x : (D.bimodule.split k).cohomology i j}
    (hx : Morita.Homogeneous 0 x)
    (f : B.cohomHom j j') :
    x ◁ Morita.opposite B f =
      D.bimodule.leftAction (i := (i, j)) (i' := (i, j')) (j := k) (Morita.crossProduct (A.one i) f)
        x := by
  induction f using (B.homComplex ..).coh.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ h => rw [Morita.Bimodule.split_rightAction _ _ h hx, koszulSign_zero, one_smul]

lemma kernel (e : Morita.DerivedEquivalence F.bimodule (D.bimodule.split k))
    (ff : F.FullyFaithful) (like : B.bundled.Isomorphic (u i) j) :
    ∃ x : C.cohomHom k (v (i, j)),
    Morita.Homogeneous 0 x ∧
    (∀ i', Bijective fun f : A.cohomHom i i' => D.mapCohomology₂ f (B.one j) ⋄ x) ∧
    (∀ j', Bijective fun f : B.cohomHom j j' => D.mapCohomology₂ (A.one i) f ⋄ x) := by
  have h : ∃ x : C.cohomHom k (v (i, j)),
      TwoSidedGenerator (D.bimodule.split k) i j (D.column (i, j) k x) := by
    obtain ⟨p⟩ := mirrorIso like
    have z : ∃ a, TwoSidedGenerator (D.bimodule.split k) i j a :=
      ⟨_, (TwoSidedGenerator.column F ff p).of_equivalence e⟩
    obtain ⟨a, s⟩ := z
    obtain ⟨x, hx⟩ := (D.universal (i, j) k).surjective a
    cases hx
    exact ⟨x, s⟩
  obtain ⟨x, s⟩ := h
  have b (i j) : Bijective (D.column (i, j) k) := D.universal ..
  refine ⟨x, (D.column (i, j) k).reflects_degree (b i j).injective s.gr, ?_, ?_⟩
  · intro i'
    rw [← (b i' j).of_comp_iff', comp_def]
    have t := s.left i'
    simp_rw [Morita.Bimodule.split_leftAction] at t
    simp_rw [Morita.QuasiFunctor.mapCohomology₂, column_left]
    exact t
  · intro j'
    rw [← (b i j').of_comp_iff', comp_def]
    simp_rw [Morita.QuasiFunctor.mapCohomology₂, column_left, ← split_right D s.gr]
    exact s.right j'

lemma CohomologyEquiv.bend (e : Morita.DerivedEquivalence F.bimodule (D.bimodule.split k)) (i j) :
    CohomologyEquiv (B.homComplex (u i) j) (C.homComplex k (v (i, j))) :=
  (column F i j).trans
    (CohomologyEquiv.trans (show CohomologyEquiv (F.bimodule.c i j) ((D.bimodule.split k).c i j)
      from ⟨_, e.bijective i j⟩) (column D (i, j) k).symm)

end Matrix

open Skein.EnhancedSewing AnnularWords
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

abbrev reflect (b : CylinderOps) (R : PhasedCategories) (h : PhaseMode)
    (Y : Manifold.Collars.OrientedManifold 2) :
    Morita.QuasiFunctor (R.emptyBoundaryCategory h Y.cylinder)
      (R.emptyBoundaryCategory h Y.cylinder).op (dualLabel b) :=
  b.mirror R (0 : SurfacePoints h Y) 0

lemma dualLabel_like {R : PhasedCategories} (b : CylinderOps) {x y : BandLabel h Y}
    (hxy : (SurfaceCategory R h Y).Isomorphic x y) :
    (SurfaceCategory R h Y).Isomorphic (dualLabel b y) (dualLabel b x) := by

  obtain ⟨p⟩ := hxy
  let q := p.map (reflect b R h Y)
  refine ⟨⟨unop _ q.val, q.degree, unop _ q.inv, q.inv_degree, ?_, ?_⟩⟩
  · have s := Pairing.braided_H ((R.emptyBoundaryCategory h Y.cylinder).compPair _ _ _)
      (show Morita.Homogeneous 0 (unop _ q.val) from q.degree)
      (show Morita.Homogeneous 0 (unop _ q.inv) from q.inv_degree)
    rw [zero_koszulSign, one_smul] at s
    exact s.symm.trans q.inverse_laws.2
  · have s := Pairing.braided_H ((R.emptyBoundaryCategory h Y.cylinder).compPair _ _ _)
      (show Morita.Homogeneous 0 (unop _ q.inv) from q.inv_degree)
      (show Morita.Homogeneous 0 (unop _ q.val) from q.degree)

    rw [zero_koszulSign, one_smul] at s
    exact s.symm.trans q.inverse_laws.1

lemma composeLabels_like {R : PhasedCategories} (b : CylinderOps) {x x' y y' : BandLabel h Y}
    (hx : (SurfaceCategory R h Y).Isomorphic x x') (hy : (SurfaceCategory R h Y).Isomorphic y y') :
    (SurfaceCategory R h Y).Isomorphic (composeLabels b x y) (composeLabels b x' y') :=
  let ⟨p⟩ := hx
  let ⟨q⟩ := hy
  ⟨(p.tensor q).map (R.binaryOp (stackingOperation b Y h))⟩

variable {K : Skein.BallOperations} {R : PhasedCategories} {s : FilmEvaluation K R}
  (B : CylinderAdjunctions s)

def emptyBend :
    Morita.DerivedEquivalence (reflect B.cylinderOps R h Y).bimodule
      ((R.binaryOp (stackingOperation B.cylinderOps Y h)).bimodule.split emptyTangle) := by
  apply (shiftZeroEquivalence _).trans
  have e := (B.bend (0 : SurfacePoints h Y) 0).adj
  rw [chargeDifference, sub_self, straight_void] at e
  exact e

lemma CohomologyEquiv.empty (x y : BandLabel h Y) :
    CohomologyEquiv ((SurfaceCategory R h Y).homComplex (dualLabel B.cylinderOps x) y)
      ((SurfaceCategory R h Y).homComplex emptyTangle (composeLabels B.cylinderOps x y)) :=
  bend (reflect B.cylinderOps R h Y) _ (emptyBend B) x y

lemma invertibleClass
    (ff : (reflect B.cylinderOps R h Y).FullyFaithful) (x y : BandLabel h Y)
    (like : (SurfaceCategory R h Y).Isomorphic (dualLabel B.cylinderOps x) y) :
    ∃ u, InvertibleClass R B.cylinderOps x y u :=
  let ⟨u, g, l, r⟩ := kernel (reflect B.cylinderOps R h Y) _ (emptyBend B) ff like
  ⟨u, g, l, r⟩

lemma CohomologyEquiv.coempty (x y : BandLabel h Y) :
    CohomologyEquiv ((SurfaceCategory R h Y).homComplex x y)
      ((SurfaceCategory R h Y).homComplex emptyTangle (composeLabels B.cylinderOps
            (dualLabel B.cylinderOps x) y)) := by
  have e := empty B (dualLabel B.cylinderOps x) y
  rwa [dualLabel_dualLabel] at e

lemma adj {H : Morita.PerfectHulls} {F : Skein.TangleOperad.PerfectAction H R}
    (p : F.action.OperadLaws)
    {x x' : BandLabel h Y} (e : (SurfaceCategory R h Y).Isomorphic (dualLabel B.cylinderOps x) x')
    (y z : BandLabel h Y) :
    CohomologyEquiv ((SurfaceCategory R h Y).homComplex (composeLabels B.cylinderOps x y) z)
      ((SurfaceCategory R h Y).homComplex y (composeLabels B.cylinderOps x' z)) := by
  refine (CohomologyEquiv.coempty B _ _).trans (CohomologyEquiv.trans ?_
      (CohomologyEquiv.coempty B _ _).symm)
  rw [dualLabel_composeLabels]
  exact CohomologyEquiv.change (.refl ..) ((composeLabels_assoc p B.cylinderOps _ _ _).trans
    (composeLabels_like B.cylinderOps (.refl ..) (composeLabels_like B.cylinderOps e (.refl ..))))

theorem dualityLaws {P : TangleCategories} (L : PhaseLift P)
    {H : Morita.PerfectHulls} {F : Skein.TangleOperad.PerfectAction H L.phased}
      (p : F.action.OperadLaws)
    {s : FilmEvaluation K L.phased} (B : CylinderAdjunctions s) :
      DualityLaws L.phased B.cylinderOps where
  unit_l := composeLabels_unit_l p B.cylinderOps
  unit_r := composeLabels_unit_r p B.cylinderOps
  assoc := composeLabels_assoc p B.cylinderOps
  invertibleClass := invertibleClass B (mirror_full B.cylinderOps L)
  adj := adj B p

end Annulus.BandDuality

end

end OAI.Geometry.ExoticSphere
