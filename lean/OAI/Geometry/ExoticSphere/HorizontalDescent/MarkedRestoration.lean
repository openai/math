import OAI.CategoryTheory.HorizontalBar.TensorMarkings

/-!
Markings on tensor factors identify the horizontal inclusion maps in the restoration diagram.
-/

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho
open OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.HorizontalBar.BimoduleClass

open OAI.Geometry.ExoticSphere.JetBounds OAI.Geometry.ExoticSphere.AxisComparison
  OAI.CategoryTheory.BigradedDG.HorizontalTruncation
  OAI.CategoryTheory.BigradedDG.HorizontalTruncation.Truncation

variable {X Y E : CategoryTheory.HorizontalBar.BarAlgebra}
  {B : CategoryTheory.BigradedDG.Morita.DGAlgebra} {r : SlotEstimate B}

section

variable (x : CategoryTheory.HorizontalBar.Marking (X.obj 1) r.classical)
  (y : CategoryTheory.HorizontalBar.Marking (Y.obj 1) r.classical)
  (e : CategoryTheory.HorizontalBar.Marking (E.obj 1) B)
  (f : DerivedHom X E) (g : DerivedHom Y E)
  (a b : CategoryTheory.BigradedDG.Morita.AlgebraFactorization r.holonomy r.slotMap)

lemma Geometry.ExoticSphere.HorizontalDescent.compose_marked_span
    {J : CategoryTheory.HorizontalBar.BarAlgebra} (l : DerivedHom J X)
      (m : CategoryTheory.HorizontalBar.Marking (J.obj 1) r.parameters)
    (j : Represents (CategoryTheory.HorizontalBar.rebase m x
          (CategoryTheory.HorizontalBar.evalOne l)) r.holonomy)
    (h : Represents (CategoryTheory.HorizontalBar.rebase x e
          (CategoryTheory.HorizontalBar.evalOne f)) a.factor) :
    Represents (CategoryTheory.HorizontalBar.rebase m e (CategoryTheory.HorizontalBar.evalOne
          (l ≫ f))) r.slotMap := by
  rw [CategoryTheory.HorizontalBar.evalOne_comp, ←CategoryTheory.HorizontalBar.rebase.seq _ x]
  exact ((j.comp h).iff_path _).mpr ⟨a.commutes.some.symm⟩

/-- Trim. The lower lift uses the inverse of `derivedMap g`. -/
lemma Geometry.ExoticSphere.HorizontalDescent.exists_lifted_span
    (h : Represents (CategoryTheory.HorizontalBar.rebase x e
          (CategoryTheory.HorizontalBar.evalOne f)) a.factor)
    (k : Represents (CategoryTheory.HorizontalBar.rebase y e
          (CategoryTheory.HorizontalBar.evalOne g)) b.factor)
    (sb : CategoryTheory.BigradedDG.Morita.LeftStrict b.factor) (sg : RepresentedUpToIso g) :
    ∃ (m : CategoryTheory.HorizontalBar.Marking ((horizontalPart X).obj 1) r.parameters)
      (q : DerivedHom (horizontalPart X) Y),
      derivedInclusion X ≫ f = q ≫ g ∧
      Represents (CategoryTheory.HorizontalBar.rebase m x (CategoryTheory.HorizontalBar.evalOne
            (derivedInclusion X))) r.holonomy ∧
      Represents (CategoryTheory.HorizontalBar.rebase m y (CategoryTheory.HorizontalBar.evalOne q))
        r.holonomy := by
  have price : GapOne (CategoryTheory.HorizontalBar.evalOne g) := by
    have := ((GapOne.iso y.hom).comp (GapOne.bare k sb
      (r.exteriorBasis.strict.vanishesBelow r.mild.vanishesBelow))).comp (GapOne.iso e.inv)
    rwa [CategoryTheory.HorizontalBar.rebase.enter, assoc, Iso.hom_inv_id, comp_id] at this
  have := derivedMap_representedUpToIso price sg
  let n := derivedMap f ≫ inv (derivedMap g)
  have eq : n ≫ derivedInclusion Y ≫ g = derivedInclusion X ≫ f := by
    rw [←derivedMap_derivedInclusion]
    unfold n
    rw [assoc, IsIso.inv_hom_id_assoc, derivedMap_derivedInclusion]
  obtain ⟨m, hj⟩ := exists_iso_realizing_inclusion r x.hom
  obtain ⟨t, kj⟩ := exists_iso_realizing_inclusion r y.hom
  change Represents (CategoryTheory.HorizontalBar.rebase t y (CategoryTheory.HorizontalBar.evalOne
        (derivedInclusion Y))) _ at kj
  refine ⟨m, n ≫ derivedInclusion Y, by rw [assoc, eq], hj, ?_⟩
  rw [CategoryTheory.HorizontalBar.evalOne_comp, ←CategoryTheory.HorizontalBar.rebase.seq _ t]

  suffices CategoryTheory.HorizontalBar.rebase m t (CategoryTheory.HorizontalBar.evalOne n) = 𝟙 _ by rwa [this,id_comp]
  have h₁ :=
    Geometry.ExoticSphere.HorizontalDescent.compose_marked_span x e f a (derivedInclusion X) m hj h
  have k₁ :=
    Geometry.ExoticSphere.HorizontalDescent.compose_marked_span y e g b (derivedInclusion Y) t kj k
  have k₂ := GapOne.bare k₁ (r.exteriorBasis.strict.comp r.strict) r.mild.vanishesBelow
  apply InclusionComparison.erase r.mild.upper r.mild.vanishesBelow _ k₂
  rw [CategoryTheory.HorizontalBar.rebase.seq, ←CategoryTheory.HorizontalBar.evalOne_comp, eq]
  exact (Height.cohomologyMap_bijective r.mild.upper r.depth).1 (h₁.symm.trans k₁)

end

variable [CategoryTheory.HorizontalBar.HasUniversalBars]
variable (x : CategoryTheory.HorizontalBar.Marking (X.obj 1) r.classical)
  (y : CategoryTheory.HorizontalBar.Marking (Y.obj 1) r.classical)
  (e : CategoryTheory.HorizontalBar.Marking (E.obj 1) B)
  (f : DerivedHom X E) (g : DerivedHom Y E)
  {a b : CategoryTheory.BigradedDG.Morita.AlgebraFactorization r.holonomy r.slotMap}

structure Geometry.ExoticSphere.HorizontalDescent.MarkedBridgeModel
    (p : BaseChangeDiagram a b) where
  sourceMark : CategoryTheory.HorizontalBar.Marking ((horizontalPart X).obj 1) r.parameters
  rightMap : DerivedHom (horizontalPart X) Y
  composite : CategoryTheory.HorizontalBar.BimoduleClass X.rev Y p.D
  comparison : DerivedHom p.D (E.obj 1)
  comparisonSquare : CategoryTheory.HorizontalBar.ComparisonSquare (derivedInclusion X) rightMap f g composite comparison
  leftMap_denotes : Represents (CategoryTheory.HorizontalBar.rebase sourceMark x (CategoryTheory.HorizontalBar.evalOne (derivedInclusion X))) r.holonomy
  rightMap_denotes : Represents (CategoryTheory.HorizontalBar.rebase sourceMark y (CategoryTheory.HorizontalBar.evalOne rightMap)) r.holonomy
  left_denotes : Represents (x.inv ≫ composite.left) p.left.factor
  right_denotes : Represents (y.inv ≫ composite.right) p.right.factor
  comparison_denotes : Represents (comparison ≫ e.hom) p.toTarget.factor

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.compose

lemma Geometry.ExoticSphere.HorizontalDescent.MarkedBridgeModel.exists_bridge
    [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]
    (h : Represents (CategoryTheory.HorizontalBar.rebase x e
          (CategoryTheory.HorizontalBar.evalOne f)) a.factor)
    (k : Represents (CategoryTheory.HorizontalBar.rebase y e
          (CategoryTheory.HorizontalBar.evalOne g)) b.factor)
    (sb : Morita.LeftStrict b.factor) (sg : RepresentedUpToIso g) :
    ∃ p : BaseChangeDiagram a b, Nonempty (Geometry.ExoticSphere.HorizontalDescent.MarkedBridgeModel
        x y e f g p) := by
  obtain ⟨m, q, c, l, j⟩ :=
    Geometry.ExoticSphere.HorizontalDescent.exists_lifted_span x y e f g a b h k sb sg
  obtain ⟨D, d, deck, u⟩ := CategoryTheory.HorizontalBar.ComparisonSquare.make c
  have L := Represents.representative (x.inv ≫ d.left)
  have R := Represents.representative (y.inv ≫ d.right)
  have K := Represents.representative (deck ≫ e.hom)
  have o := CategoryTheory.HorizontalBar.rebase.bc m x y (Iso.refl _) u.bc.flip
  rw [CategoryTheory.HorizontalBar.rebase.target, CategoryTheory.HorizontalBar.rebase.target] at o
  have fl := o.quasiFunctor_square l j L R
  have viaL := (L.comp K).path (by
    rw [assoc, ← assoc d.left, u.left]; exact h :
    OAI.CategoryTheory.DG.DerivedBimodule.Represents _ a.factor)
  have viaR := (R.comp K).path (by
    rw [assoc, ← assoc d.right, u.right]; exact k :
    OAI.CategoryTheory.DG.DerivedBimodule.Represents _ b.factor)
  have un := ((l.comp L).comp K).path (by
    rw [assoc, assoc, ← assoc d.left, u.left]
    exact ((l.comp h).iff_path _).mpr ⟨a.commutes.some.symm⟩ :
    OAI.CategoryTheory.DG.DerivedBimodule.Represents _ r.slotMap)

  exact ⟨⟨D, _, ⟨_, un⟩, ⟨_, ⟨.refl _⟩⟩, ⟨_, ⟨fl.commutes.some.symm⟩⟩, fl, viaL, viaR⟩,
    ⟨m, q, d, deck, u, l, j, L, R, K⟩⟩

end

end OAI

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho
open OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.HorizontalBar.BimoduleClass

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.Geometry.ExoticSphere.RestorationSquare
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (assoc)
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp Morita.tensorFamily
  Morita.tensorMapFamily Morita.includeFactor

open OAI.Geometry.ExoticSphere.Restoration.OmittedFactor OAI.Geometry.ExoticSphere.Charge.Collar
  OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.ExoticSphere.Sweep
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.Decomposition
  OAI.Geometry.ExoticSphere.AnnularWords OAI.Geometry.ExoticSphere.JetBounds
  OAI.Geometry.ExoticSphere.AxisComparison
variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M x.positiveBoundary}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {s : PantsLocalizations g d} {wh : TorusAction d.estimate}
variable {N : OmissionDiagram F O w}

variable [CategoryTheory.HorizontalBar.HasUniversalBars] {top : LocalizedCorners N r}
  {m : Geometry.ExoticSphere.HorizontalDescent.RestorationData
      (s.chart 3 (by decide)).coefficientRing (s.localizedVertex 3).target top.H2 top.A3}

structure Geometry.ExoticSphere.HorizontalDescent.MarkedRestoration (walk : AxisComparisons s)
    (br : wh.SlotBaseChange)
    (top : LocalizedCorners N r)
    (m : Geometry.ExoticSphere.HorizontalDescent.RestorationData
        (s.chart 3 (by decide)).coefficientRing (s.localizedVertex 3).target top.H2 top.A3) where
  restore_eq : quasiFunctorClass m.restore = top.place
  markedTensorPower : CategoryTheory.HorizontalBar.HasMarkings (CategoryTheory.HorizontalBar.evalOne m.lowerMap) (Morita.tensorPowerMap OmittedSlots d.estimate.comparison)
  markedLower : CategoryTheory.HorizontalBar.HasMarkings m.lowerComparison (handleMap walk)
  markedCentral : CategoryTheory.HorizontalBar.HasMarkings m.centralComparison (walk 3 (by decide)).comparison
  markedBridge : CategoryTheory.HorizontalBar.HasMarkings m.comparison (Geometry.ExoticSphere.Restoration.OmittedFactor.slotMap br)

  includeLowerSource (i : HandleSeams) : Morita.AlgebraMorphismClass (s.chart i (handleSeam_lt_six i)).coefficientRing m.lowerSource
  includeLowerTarget (i : HandleSeams) : Morita.AlgebraMorphismClass (s.localizedVertex i).target m.lowerTarget
  includeUpper (i : RemainingSeams) : Morita.AlgebraMorphismClass (s.localizedVertex i).target m.upperObj
  compatibleLower : CompatibleFamily includeLowerSource
  compatibleUpper : CompatibleFamily includeUpper

  viaA : quasiFunctorClass m.centralExtension ≫ₜ quasiFunctorClass m.centralComparison = (s.chart 3 (by decide)).comparison.algebraClass
  viaH (i : HandleSeams) :
    includeLowerSource i ≫ₜ quasiFunctorClass m.lowerExtension ≫ₜ quasiFunctorClass m.lowerComparison =
      (s.chart i (handleSeam_lt_six i)).comparison.algebraClass ≫ₜ includeLowerTarget i

  compatibleH (i : HandleSeams) :
    (N.omitted.v i (includedSeams_H i)).algebraClass ≫ₜ top.omitLift =
      (s.localizedVertex i).map.algebraClass ≫ₜ includeLowerTarget i ≫ₜ quasiFunctorClass m.includeLower
  compatibleB (i : RemainingSeams) :
    (N.omitted.v i (includedSeams_B i)).algebraClass ≫ₜ top.omitLift =
      (s.localizedVertex i).map.algebraClass ≫ₜ includeUpper i ≫ₜ quasiFunctorClass m.includeUpper
  compatibleA :
    (N.full.v 3 trivial).algebraClass ≫ₜ top.fullLift =
      (s.localizedVertex 3).map.algebraClass ≫ₜ quasiFunctorClass m.includeCentral

  bridgeMarking : CategoryTheory.HorizontalBar.Marking (m.source.obj 1) (Morita.tensorPower d.estimate.parameters OmittedSlots)
  centralLeg_eq : quasiFunctorClass (bridgeMarking.inv ≫ CategoryTheory.HorizontalBar.evalOne m.upperLeg ≫ m.centralClass.right) = distinguishedSeamMap s

  channels {U : Morita.DGAlgebra} (p : Morita.AlgebraMorphismClass m.lowerSource U) (q : Morita.AlgebraMorphismClass m.upperObj U) :
    quasiFunctorClass m.lowerClass.right ≫ₜ p =
      quasiFunctorClass (CategoryTheory.HorizontalBar.evalOne m.crossMap) ≫ₜ quasiFunctorClass m.upperClass.left ≫ₜ q →
    ∃ c : Slot → Morita.AlgebraMorphismClass d.estimate.parameters U,
      (∀ (i : HandleSeams) (a : IncidentSlots i),
          Geometry.ExoticSphere.RestorationSquare.slotMap s i (handleSeam_lt_six i) a ≫ₜ includeLowerSource i ≫ₜ p = c a.val) ∧
      (∀ (i : RemainingSeams) (a : IncidentSlots i),
          targetSlotMap s i a ≫ₜ includeUpper i ≫ₜ q = c a.val) ∧

      (∀ a : OmittedSlots, (Morita.includePowerFactor _ a).algebraClass ≫ₜ
          quasiFunctorClass (bridgeMarking.inv ≫ CategoryTheory.HorizontalBar.evalOne m.lowerLeg ≫ m.lowerClass.left) ≫ₜ p = c a.val)

namespace Geometry.ExoticSphere.HorizontalDescent.MarkedRestoration

variable [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]
  {walk : AxisComparisons s} {br : wh.SlotBaseChange}
variable (k : MarkedRestoration walk br top m) (o : m.FullComposition)

lemma balance :
    quasiFunctorClass m.lowerClass.right ≫ₜ quasiFunctorClass o.sourceLower =
      quasiFunctorClass (CategoryTheory.HorizontalBar.evalOne m.crossMap) ≫ₜ quasiFunctorClass
        m.upperClass.left ≫ₜ quasiFunctorClass o.sourceUpper := by
  rw [←quasiFunctorClass_comp, ←quasiFunctorClass_comp, ←quasiFunctorClass_comp,
      ←o.partialSource_isComposite.balance,
    left_restrictLeft, CategoryTheory.HorizontalBar.evalOne_reverseMap, _root_.CategoryTheory.Category.assoc]

lemma bridge_baseChange :
    BeckChevalley (distinguishedSeamMap s)
      (quasiFunctorClass (k.bridgeMarking.inv ≫ CategoryTheory.HorizontalBar.evalOne m.lowerLeg ≫
            m.lowerClass.left) ≫ₜ quasiFunctorClass o.sourceLower)
      (quasiFunctorClass o.sourceCentral) (quasiFunctorClass o.sourcePartial) := by
  have h := o.source_isComposite.bc.flip
  rw [right_restrictRight, left_restrictLeft, CategoryTheory.HorizontalBar.evalOne_reverseMap] at h
  have t :=
    CategoryTheory.HorizontalBar.rebase.bc k.bridgeMarking (Iso.refl _) (Iso.refl _) (Iso.refl _) h
  simp only [CategoryTheory.HorizontalBar.rebase.target, Iso.refl_inv,
      _root_.CategoryTheory.Category.id_comp] at t
  rw [←k.centralLeg_eq, ←quasiFunctorClass_comp, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc, o.partialSource_isComposite.left]
  exact CategoryTheory.HorizontalBar.algebraClass_baseChange t

def restorationDiagram : RestorationDiagram N walk br where
  toLocalizedCorners := top
  H0 := o.partialSource
  p i := k.includeLowerSource i ≫ₜ quasiFunctorClass o.sourceLower
  q i := k.includeUpper i ≫ₜ quasiFunctorClass o.sourceUpper
  handleCompatibility := k.compatibleLower.post o.partialSource_isComposite.preservesAdNilpotence_left
  remainingCompatibility := k.compatibleUpper.post o.partialSource_isComposite.preservesAdNilpotence_right
  images_commute _ _ := (o.partialSource_isComposite.adjacent.left _).right _
  edgeMap := quasiFunctorClass (k.bridgeMarking.inv ≫ CategoryTheory.HorizontalBar.evalOne m.lowerLeg ≫ m.lowerClass.left) ≫ₜ quasiFunctorClass o.sourceLower

  slotInclusion := (k.channels _ _ (balance o)).choose
  slotInclusion_p := (k.channels _ _ (balance o)).choose_spec.1
  slotInclusion_q := (k.channels _ _ (balance o)).choose_spec.2.1
  slotInclusion_edgeMap := (k.channels _ _ (balance o)).choose_spec.2.2
  H1 := o.partialMiddle
  A0 := o.source
  A1 := o.middle
  A2 := o.target
  h := quasiFunctorClass o.extendPartial
  k := quasiFunctorClass o.comparePartial
  build := quasiFunctorClass o.sourcePartial
  u := quasiFunctorClass o.extendBridge
  v := quasiFunctorClass o.compareCentral
  z := quasiFunctorClass o.compareLower
  paths_eq := by rw [←k.restore_eq]; simpa only [←quasiFunctorClass_comp] using congrArg quasiFunctorClass o.markedZigzag
  hasBC_h := k.markedTensorPower.compatible o.extendPartial_derivedBaseChange
  hasBC_k := k.markedLower.compatible o.bc
  hasBC_u := k.markedBridge.compatible o.bc_extendBridge
  hasBC_v := k.markedCentral.compatible o.bc_compareCentral
  hasBC_z := k.markedLower.compatible (o.bc.vertical o.bc_compareLower)
  preservesAdNilpotence_h := o.preservesAdNilpotence_h
  preservesAdNilpotence_build := o.source_isComposite.preservesAdNilpotence_right
  preservesAdNilpotence_u := by rw [←quasiFunctorClass_comp]; exact o.preservesAdNilpotence_extendBridge
  preservesAdNilpotence_v := by rw [←quasiFunctorClass_comp,←quasiFunctorClass_comp]; exact o.preservesAdNilpotence_compareCentral
  piece := quasiFunctorClass o.sourceCentral
  preservesAdNilpotence_piece := o.source_isComposite.preservesAdNilpotence_left
  distinguishedBC := o.source_isComposite.adjacent
  beckChevalley := k.bridge_baseChange o
  placementH i := k.includeLowerTarget i ≫ₜ quasiFunctorClass m.includeLower
  placementA := quasiFunctorClass m.includeCentral
  handle_factorization := k.compatibleH
  distinguished_factorization := k.compatibleA

  handle_compatibility i := by
    rw [assoc, ←quasiFunctorClass_comp, ←quasiFunctorClass_comp, o.advance,
      ←assoc (s.chart i (handleSeam_lt_six i)).comparison.algebraClass, ←k.viaH]
    simp only [quasiFunctorClass_comp, assoc]
  remaining_factorization i := by
    change _ = _ ≫ₜ (k.includeUpper i ≫ₜ quasiFunctorClass o.sourceUpper) ≫ₜ _
    rw [k.compatibleB, assoc (k.includeUpper i), ←quasiFunctorClass_comp, ←quasiFunctorClass_comp,
        o.advanceB]
  distinguished_compatibility := by
    rw [←quasiFunctorClass_comp, ←quasiFunctorClass_comp, ←quasiFunctorClass_comp, o.advanceA,
        ←k.viaA]
    simp only [quasiFunctorClass_comp, assoc]

end Geometry.ExoticSphere.HorizontalDescent.MarkedRestoration

end

end OAI
