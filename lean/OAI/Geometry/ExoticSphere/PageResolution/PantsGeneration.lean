import OAI.Geometry.ExoticSphere.PageResolution.PantsGenerators
import OAI.Geometry.ExoticSphere.PageResolution.SurfaceActions
import OAI.Geometry.ExoticSphere.PageResolution.WeightZeroGeneration

/-!
Generation on the unphased pair of pants follows from the phased, weight-zero case by shifting
degrees.
-/

/-! ## Bare pair of pants -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve
  Annulus.BandDuality AnnularWords

namespace PantsGeneration

abbrev pantsCategory (R : PhasedCategories) := SurfaceCategory R .bare (page 2)

def RepresentedByDiagram (R : PhasedCategories) (x : pantsWire) : Prop :=
  ∃ y : pantsWire, (pantsCategory R).Isomorphic x y ∧ ∃ γ, EssentialMulticurve 2 γ ∧
    PositiveVertical 2 γ y.tangle.w

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R}
    (p : DiagramData F) (b : CylinderOps)
    {γ : Set ℂ} {x y : pantsWire}

lemma representedByDiagram (c : EssentialMulticurve 2 γ) (l : PositiveVertical 2 γ x.tangle.w) :
    RepresentedByDiagram R x :=
  ⟨_, .refl .., _, c, l⟩

lemma representedByDiagram_generatorWire (i : MulticurveLabel 2) :
    RepresentedByDiagram R (generatorWire i).forget :=
  representedByDiagram i.face_clean (generatorWire_positiveVertical i)

lemma representedByDiagram_vac : RepresentedByDiagram R emptyTangle := by
  have h := representedByDiagram_generatorWire (R := R) 0; rw [generatorWire_zero] at h; exact h

lemma RepresentedByDiagram.isomorphic (h : RepresentedByDiagram R x)
    (e : (pantsCategory R).Isomorphic x y) :
    RepresentedByDiagram R y :=
  let ⟨_, u, a⟩ := h; ⟨_, e.symm.trans u, a⟩

lemma RepresentedByDiagram.place (f : Manifold.Collars.OrientedEmbedding (page 2) (page 2))
    (hf : Surjective f.f)
    (h : RepresentedByDiagram R x) :
    RepresentedByDiagram R (pushAlongSurface R f x) :=
  let ⟨_, u, _, c, l⟩ := h
  ⟨_, pushAlongSurface_isomorphic f u, _, (pageMap f hf).essentialMulticurve c,
      l.pushAlongSurface R f c.sub⟩

include p

lemma opposite (l : PositiveVertical 2 γ x.tangle.w) :
    ∃ y : pantsWire, PositiveVertical 2 γ y.tangle.w ∧ (pantsCategory R).Isomorphic
      (dualLabel b x) y ∧
      weight y = -weight x := by
  obtain ⟨y, e, w, a⟩ := dip_wire p (dualLabel b x)
  exact ⟨_, a.symm ▸ l.neg_back b, e, w.trans (weight_back p b x)⟩

lemma RepresentedByDiagram.mirror (h : RepresentedByDiagram R x) :
    RepresentedByDiagram R (dualLabel b x) := by
  obtain ⟨_, u, _, c, l⟩ := h
  obtain ⟨_, k, v, -⟩ := opposite p b l
  exact ⟨_, (dualLabel_like b u.symm).trans v, _, c, k⟩

lemma RepresentedByDiagram.bite [BoundaryClassification] (h : RepresentedByDiagram R x)
    (g : RepresentedByDiagram R y) :
    RepresentedByDiagram R (composeLabels b x y) := by
  obtain ⟨_, u, _, c, l⟩ := h
  obtain ⟨_, v, _, d, k⟩ := g
  obtain ⟨_, e, -, _, clean, -, level⟩ := pageStack p b c d l k
  exact ⟨_, (composeLabels_like b u v).trans e, _, clean, level⟩

omit p in
lemma axis (i : Fin 2) :
    ∃ x : pantsWire, ∃ γ, EssentialMulticurve 2 γ ∧ PositiveVertical 2 γ x.tangle.w ∧
      picardIso 2 (weight x) = Pi.single i 1 := by
  have h := leg_essentialCurve oneToThree_two (some i) leg_one
  let s := signedFunctionOfCurve h.essentialMulticurve.toMulticurve
  let x : pantsWire :=
    Skein.PhasedTangle.basedTangle _ (Skein.PhasedTangle.unphasedDecoratedTangle _ s.tangle)
  refine ⟨x, _, h.essentialMulticurve, pattern_positiveVertical s.toDefiningFunction, ?_⟩
  rw [show weight x = s.cohomologyClass from pattern_charge s.toDefiningFunction,
      DefiningFunction.cohomologyClass,
    AddEquiv.apply_symm_apply]
  funext j
  simp only [DefiningFunction.marks, s.color _ (fun hj => h.essentialMulticurve.sub hj
        (cast_hole j)),
    insideParity_single h.smoothJordanCurve.connected, leg_innerRegion_hole oneToThree_two.2 _ leg_one]
  simp [Pi.single_apply, eq_comm]

variable [BoundaryClassification]

include b in
lemma occupied (w : Topology.HermitianLine.Hc (PageCylinder 2) 2) :
    ∃ x : pantsWire, ∃ γ, EssentialMulticurve 2 γ ∧ PositiveVertical 2 γ x.tangle.w ∧ weight x =
      w := by
  let S := {u | ∃ x : pantsWire, ∃ γ, EssentialMulticurve 2 γ ∧ PositiveVertical 2 γ x.tangle.w ∧
    picardIso 2 (weight x) = u}
  have basis (i) : Pi.single i 1 ∈ S := axis i
  have add {u v} : u ∈ S → v ∈ S → u + v ∈ S := by
    rintro ⟨_, _, c, l, rfl⟩ ⟨_, _, d, k, rfl⟩
    obtain ⟨_, -, e, _, clean, -, level⟩ := pageStack p b c d l k
    exact ⟨_, _, clean, level, by rw [e, map_add]⟩
  have neg {u} : u ∈ S → -u ∈ S := by
    rintro ⟨_, _, c, l, rfl⟩
    obtain ⟨_, k, -, e⟩ := opposite p b l
    exact ⟨_, _, c, k, by rw [e, map_neg]⟩
  let G : AddSubgroup (Fin 2 → ℤ) :=
    { carrier := S, add_mem' := add, neg_mem' := neg,
      zero_mem' := by simpa using add (basis 0) (neg (basis 0)) }
  have all (u : Fin 2 → ℤ) : u ∈ G := by
    have h := G.add_mem (G.zsmul_mem (basis 0) (u 0)) (G.zsmul_mem (basis 1) (u 1))
    convert h using 1
    ext i; fin_cases i <;> simp
  obtain ⟨_, _, c, l, e⟩ := all (picardIso 2 w)
  exact ⟨_, _, c, l, (picardIso 2).injective e⟩

variable (d : PhaseErasure R)

include d

lemma built_zero (e : weight x = 0) : (pantsCategory R).BuiltFrom (RepresentedByDiagram R) x := by
  have g : (SurfaceCategory R .lifted (page 2)).Generates generatorWire :=
    unbag (S := SurfaceCategory R .lifted (page 2)) (pageHull H R 2) generatorWire (p.generator oneToThree_two)
  obtain ⟨x, rfl⟩ := exists_lift_of_weight_zero p.bareEvaluation.toFramedDiagrams x e
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.map (d.erase (phasedPage 2))
    (g.builtFrom x) ?_
  rintro _ ⟨i, rfl⟩
  exact .of (representedByDiagram_generatorWire i)

lemma double (L : PageSummands H R 2) (c : EssentialMulticurve 2 γ)
    (l : PositiveVertical 2 γ x.tangle.w) (k : PositiveVertical 2 γ y.tangle.w)
    (e : weight x = - weight y) :
    Nonempty ((pantsCategory R).Retract emptyTangle (composeLabels b x y)) := by
  obtain ⟨z, u, w, _, clean, a, r⟩ := pageStack p b c c l k
  rw [e, neg_add_cancel] at w
  obtain ⟨z, rfl⟩ := exists_lift_of_weight_zero p.bareEvaluation.toFramedDiagrams z w
  obtain ⟨i, lab, v⟩ := PositiveVertical.multicurveLabel p oneToThree_two (x := z) r clean
  have rest : MulticurveLabel.Below 0 i := by
    constructor
    · rw [MulticurveLabel.zero_b]; exact fun _ => Nat.zero_le _
    intro j
    rw [MulticurveLabel.zero_b, Finsupp.zero_apply, lab, a, Finsupp.add_apply]
    unfold Nat.ModEq
    omega
  have retract : (SurfaceCategory R .lifted (page 2)).Retract (generatorWire 0) (generatorWire i) :=
    CategoryTheory.BigradedDG.Morita.BundledCategory.Retract.lift (F := (pageHull H R 2).inclusionFunctor) (pageHull H R 2).fullyFaithful (L.retract rest).some
  rw [generatorWire_zero] at retract
  exact ⟨((retract.trans v.symm.some.retract).map (d.erase (phasedPage 2))).trans
      u.symm.some.retract⟩

include b in
lemma generated (L : PageSummands H R 2) (y : pantsWire) :
    (pantsCategory R).BuiltFrom (RepresentedByDiagram R) y := by
  obtain ⟨x, _, c, l, w⟩ := occupied p b (-weight y)
  obtain ⟨z, k, -, e⟩ := opposite p b l
  refine composeLabels_transfer p.operations b (double p b d L c k l e)
    (fun _ h => .of ((representedByDiagram c k).bite p b h)) (built_zero p d ?_)
  rw [composeLabels_weight R p.bareEvaluation.toFramedDiagrams, w, neg_add_cancel]

end PantsGeneration
namespace PantsGeneration

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

def NonpositiveHomologicalDegree (X : Cochain) : Prop :=
  ∀ {d} (u : Morita.Cohomology X), Morita.Homogeneous d u → u ≠ 0 → d.1 ≤ 0

lemma pull {X Y : Cochain} (e : CohomologyEquiv X Y) (b : NonpositiveHomologicalDegree Y) :
    NonpositiveHomologicalDegree X := by
  obtain ⟨f, hf⟩ := e
  exact fun u g n => b _ (f.map_degree g) (fun h => n (hf.1 (h.trans (map_zero f).symm)))

def OrthogonalToUnlifted (R : PhasedCategories) : Prop :=
  ∀ x : pantsWire, (¬ ∃ y : PhasedTangle (phasedPage 2), y.forget = x) →
    Subsingleton ((pantsCategory R).cohomology emptyTangle x)

variable [BoundaryClassification] {H : Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R}
    (p : DiagramData F) {b : CylinderOps} (j : DualityLaws R b)
    (d : PhaseErasure R) (ff : (d.forgetPhase (phasedPage 2)).FullyFaithful)
    (apart : OrthogonalToUnlifted R) (cool : vacuumDegreeBound H R)
    {x y : pantsWire}

include p ff apart cool

lemma vac (h : RepresentedByDiagram R x) :
    NonpositiveHomologicalDegree ((pantsCategory R).homComplex emptyTangle x) := by
  obtain ⟨z, e, _, c, l⟩ := h
  apply pull (CohomologyEquiv.change (.refl ..) e)
  by_cases k : ∃ y : PhasedTangle (phasedPage 2), y.forget = z
  · obtain ⟨z, rfl⟩ := k
    obtain ⟨i, -, v⟩ := PositiveVertical.multicurveLabel p oneToThree_two (x := z) l c
    have m :
        CohomologyEquiv ((SurfaceCategory R .lifted (page 2)).homComplex emptyTangle z)
          ((pantsCategory R).homComplex emptyTangle z.forget) :=
      ⟨_, ff emptyTangle z⟩
    apply pull m.symm
    rw [← generatorWire_zero]
    apply pull (CohomologyEquiv.change (.refl ..) v)
    exact pull ⟨_, (pageHull H R 2).fullyFaithful ..⟩ (cool i)
  intro _ _ nz
  exact (nz ((apart z k).allEq ..)).elim

include j

lemma low (h : RepresentedByDiagram R x) (k : RepresentedByDiagram R y) :
    NonpositiveHomologicalDegree ((pantsCategory R).homComplex x y) := by
  apply pull (CohomologyEquiv.change (j.unit_r x).symm (.refl ..))
  apply pull (j.adj (.refl ..) ..)
  exact vac p d ff apart cool ((h.mirror p b).bite p b k)

def generatingFamily (L : PageSummands H R 2) : GeneratingFamily R b where
  member := RepresentedByDiagram R
  vac := representedByDiagram_vac
  generates := Morita.BundledCategory.generates_iff.mpr (fun y =>
    (generated p b d L y).mono (fun x h => ⟨⟨x, h⟩, rfl⟩))
  low h k := low p j d ff apart cool h k
  isomorphic e h := h.isomorphic e
  stack := RepresentedByDiagram.bite p b
  place f hf _ := RepresentedByDiagram.place f hf

end PantsGeneration

end PageResolution

end

end OAI.Geometry.ExoticSphere
