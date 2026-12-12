import OAI.Geometry.ExoticSphere.HorizontalDescent.IncidenceMarkings
import OAI.Geometry.ExoticSphere.HorizontalDescent.VertexBimodules

/-!
The two bands at a handle vertex determine a marked factorization of its incidence square.
-/

/-! Use two bands partitioning the arms of a vertex to make a role on that vertex. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent.TileDiagram
open _root_.CategoryTheory Category MonoidalCategory
open Incidence SlotAction BigradedTrace
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.DG.Ho

variable {L R : Band} {i : Seam}

namespace VertexPartition

variable (d : VertexPartition i L R) (E : Evaluation)
    (k : i ∈ E.slotTurns.allows E.sign E.vertices)

/-- Single-vertex bimodule. -/
def vertexBimodule : CategoryTheory.HorizontalBar.Bimodule (E.algebra L) (E.algebra R) :=
  E.bimodule d.bimoduleLayout (d.admits E k)

/-- Vertex entry. -/
def vertexInclusion :
    E.diagram.obj ctx⟦.vertex i k.1⟧ ⟶ (d.vertexBimodule E k).vertex :=
  E.vertexInclusion (d.admits E k 0 0) rfl

lemma vertexInclusion_weakEq : WeakEq (d.vertexInclusion E k) :=
  @WeakEq.iso _ _ _ _ _ _ (E.vertexInclusion_iso _ _ rfl d.narrow)

def unmarkedClass :
    CategoryTheory.HorizontalBar.BimoduleClass (E.algebra L) (E.algebra R)
      (E.diagram.obj ctx⟦.vertex i k.1⟧) :=
  (ofBimodule (d.vertexBimodule E k)).rename (d.vertexInclusion_weakEq E k).isoHo.symm

def boundaryMap :
    E.panelValue d.boundaryTile (d.admissible E) ⟶ (d.vertexBimodule E k).obj 1 1 :=
  E.run d.boundaryPartition.includeRight (d.admits E k 1 1)

def boundarySplit :
    E.panelValue d.boundaryTile (d.admissible E) ⟶
      (E.algebra L).obj 1 ⊗ (E.algebra R).obj 1 :=
  E.splitMap d.pair (d.admissible E)

def incidenceMap : TileMap d.boundaryTile (d.tile 0 0) :=
  d.boundaryPartition.includeRight.seq (((d.bimoduleLayout.right 1).move (.contract 1)).seq
      ((d.bimoduleLayout.left 0).move (.contract 1)))

lemma boundaryMap_contract :
    d.boundaryMap E k ≫ CategoryTheory.HorizontalBar.regularExtension.contract
      (d.vertexBimodule E k) =
      E.run d.incidenceMap (d.admits E k 0 0) := by
  rw [incidenceMap, ←E.run_seq, ←E.run_seq]
  rfl

lemma split_vertexBimodule :
    CategoryTheory.HorizontalBar.regularExtension.split (d.vertexBimodule E k) =
      E.splitMap d.boundaryPartition (d.admits E k 1 1) ≫ _ ◁ d.boundarySplit E :=
  d.double_split E (d.admits E k)

private lemma inRight_actsOnBand {X Y Z W : CategoryTheory.BigradedDG.Morita.DGAlgebra} {f : X ⟶ Y}
    {g : Y ⟶ Z ⊗ X}
    (e : f ≫ g = CategoryTheory.HorizontalBar.inRight _ _) (p : X ⟶ W) :
    f ≫ g ≫ Z ◁ p = p ≫ CategoryTheory.HorizontalBar.inRight _ _ := by
  rw [←assoc, e, ←id_tensorHom, CategoryTheory.HorizontalBar.inRight_to]

lemma boundaryMap_split :
    d.boundaryMap E k ≫ CategoryTheory.HorizontalBar.regularExtension.split (d.vertexBimodule E k) =
      d.boundarySplit E ≫ CategoryTheory.HorizontalBar.inRight _ _ := by
  rw [split_vertexBimodule]
  exact inRight_actsOnBand (E.right_comp_split d.boundaryPartition (d.admits E k 1 1))
    (d.boundarySplit E)

end VertexPartition

variable {σ : Bool} {v : Set Seam}
    {A B : VertexColor σ v → CategoryTheory.BigradedDG.Morita.DGAlgebra} {x : LabeledDiagram A}
      {y : LabeledDiagram B} {χ : SlotTurns}

def evaluation (x : LabeledDiagram A) (χ : SlotTurns) : Evaluation :=
  Evaluation.of x.segal χ

def evaluationMap (q : DiagramMap x y) (χ : SlotTurns) :
    EvaluationMap (evaluation x χ) (evaluation y χ) :=
  mapEvaluation q.f x.segal y.segal χ

abbrev bandAlgebra (x : LabeledDiagram A) (χ : SlotTurns) (L : Band) :=
  (evaluation x χ).algebra L

abbrev bandAlgebraMap (q : DiagramMap x y) (χ : SlotTurns) (L : Band) :
    bandAlgebra x χ L ⟶ bandAlgebra y χ L :=
  (evaluationMap q χ).algebraMap L

namespace VertexPartition
variable (d : VertexPartition i L R)

def vertexClass (x : LabeledDiagram A) (k : i ∈ χ.allows σ v) :
    CategoryTheory.HorizontalBar.BimoduleClass (bandAlgebra x χ L) (bandAlgebra x χ R)
      (A (.vertex i k.1)) :=
  (d.unmarkedClass (evaluation x χ) k).rename (asIso (x.label _))

variable (q : DiagramMap x y) (k : i ∈ χ.allows σ v)

def bimoduleMap :
    (d.vertexBimodule (evaluation x χ) k).HomOver (d.vertexBimodule (evaluation y χ) k)
      (bandAlgebraMap q χ L) (bandAlgebraMap q χ R) :=
  (evaluationMap q χ).bimoduleOver d.bimoduleLayout (d.admits _ k)

lemma vertexInclusion_bimoduleMap :
    d.vertexInclusion (evaluation x χ) k ≫ (d.bimoduleMap q k).app 0 0 =
      q.f.app _ ≫ d.vertexInclusion (evaluation y χ) k :=
  mapEvaluation_vertexInclusion q.f x.segal y.segal χ (d.admits (evaluation x χ) k 0 0) rfl

lemma boundaryMap_bimoduleMap :
    d.boundaryMap (evaluation x χ) k ≫ (d.bimoduleMap q k).app 1 1 =
      (evaluationMap q χ).app (d.admissible _) ≫ d.boundaryMap (evaluation y χ) k :=
  (evaluationMap q χ).run d.boundaryPartition.includeRight (d.admits _ k 1 1)

lemma boundarySplit_bimoduleMap (χ : SlotTurns) :
    d.boundarySplit (evaluation x χ) ≫
      ((bandAlgebraMap q χ L).app 1 ⊗ₘ (bandAlgebraMap q χ R).app 1) =
      (evaluationMap q χ).app (d.admissible _) ≫ d.boundarySplit (evaluation y χ) :=
  ((evaluationMap q χ).splitMap d.pair (d.admissible _)).symm

end VertexPartition

namespace VertexPartition

variable (d : VertexPartition i L R) {A B : HandleColors →
    CategoryTheory.BigradedDG.Morita.DGAlgebra}

def incidentMap (x : LabeledDiagram A) (χ : SlotTurns) :
    x.diagram.obj (Joint.ctx i) ⟶ (evaluation x χ).panelValue d.boundaryTile (d.admissible _) :=
  d.incidentTile.incidentEmbedding.send x.diagram

lemma incidentMap_weakEq (x : LabeledDiagram A) (χ : SlotTurns) : WeakEq (d.incidentMap x χ) :=
  @WeakEq.iso _ _ _ _ _ _ (d.incidentTile.iso x.diagram)

lemma incidentMap_bimoduleMap {x : LabeledDiagram A} {y : LabeledDiagram B} (q : DiagramMap x y)
    (χ : SlotTurns) :
    d.incidentMap x χ ≫ (evaluationMap q χ).app (d.admissible _) =
      q.f.app _ ≫ d.incidentMap y χ :=
  q.f.natural_totalMap _ _ d.incidentTile.incidentEmbedding.total

lemma contract_incidence (x : LabeledDiagram A)
    (k : i ∈ χ.allows false IncidentTile.handleVertices) :
    (d.incidentMap x χ ≫ d.boundaryMap (evaluation x χ) k) ≫
      CategoryTheory.HorizontalBar.regularExtension.contract (d.vertexBimodule (evaluation x χ) k) =
      x.diagram.map (Joint.active i k.1) ≫ d.vertexInclusion (evaluation x χ) k := by
  rw [assoc, boundaryMap_contract]
  exact d.incidentTile.align x.segal d d.incidenceMap (d.admits (evaluation x χ) k 0 0)

lemma split_incidence (x : LabeledDiagram A) (k : i ∈ χ.allows false IncidentTile.handleVertices) :
    (d.incidentMap x χ ≫ d.boundaryMap (evaluation x χ) k) ≫
      CategoryTheory.HorizontalBar.regularExtension.split (d.vertexBimodule (evaluation x χ) k) =
      (d.incidentMap x χ ≫ d.boundarySplit (evaluation x χ)) ≫
        CategoryTheory.HorizontalBar.inRight _ _ := by
  rw [assoc, boundaryMap_split, assoc]

lemma incidentMap_boundarySplit_weakEq (x : LabeledDiagram A) (χ : SlotTurns) :
    WeakEq (d.incidentMap x χ ≫ d.boundarySplit (evaluation x χ)) :=
  (d.incidentMap_weakEq x χ).comp ((evaluation x χ).splitMap_weakEq d.pair (d.admissible _))

def handleFactorization [CategoryTheory.HorizontalBar.HasUniversalBars]
    [CategoryTheory.HorizontalBar.RealizationBaseChange] {x : LabeledDiagram A}
    {y : LabeledDiagram B}
    (q : DiagramMap x y) (k : i ∈ χ.allows false IncidentTile.handleVertices) :
    CategoryTheory.HorizontalBar.ModuleFactorization (ho (q.joint i k.1))
      (ho (bandAlgebraMap q χ L)) (ho (bandAlgebraMap q χ R))
      (d.unmarkedClass (evaluation x χ) k) (d.unmarkedClass (evaluation y χ) k) :=
  CategoryTheory.HorizontalBar.regularExtension.moduleFactorization (d.bimoduleMap q k)
    (q.joint i k.1)
    (d.incidentMap_boundarySplit_weakEq x χ) (d.incidentMap_boundarySplit_weakEq y χ)
      (CategoryTheory.HorizontalBar.paste_comm (d.incidentMap_bimoduleMap q χ)
        (d.boundarySplit_bimoduleMap q χ))
    (d.vertexInclusion_weakEq (evaluation x χ) k) (d.vertexInclusion_weakEq (evaluation y χ) k)
      (d.vertexInclusion_bimoduleMap q k)
    (CategoryTheory.HorizontalBar.paste_comm (d.incidentMap_bimoduleMap q χ)
        (d.boundaryMap_bimoduleMap q k))
    (d.contract_incidence x k) (d.contract_incidence y k) (d.split_incidence x k)
      (d.split_incidence y k)

end VertexPartition
end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar JetBounds AxisComparison
  BigradedTrace SlotAction
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open TileDiagram OAI.CategoryTheory.DG.DerivedBimodule
  OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.DG.Ho

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w}
variable (p : ActionComparison t) {i : Seam}

structure HandleFactorization (p : ActionComparison t) (i : Seam) (hi : i.val < 6) where
  factorization : EnhancedComparison (s.chart i hi)
  markedFactorization : CategoryTheory.HorizontalBar.MarkedFactorization (p.square i hi)
    (asIso (p.classic.label (.vertex i hi)))
    (asIso (p.actual.label (.vertex i hi)))
    factorization.enhance factorization.comparison
  extensionMap : DerivedHom (s.chart i hi).coefficientRing factorization.enhancedAlgebra
  comparisonMap : DerivedHom factorization.enhancedAlgebra (s.localizedVertex i).target
  denotes_extension : Represents extensionMap factorization.enhance
  denotes_comparison : Represents comparisonMap factorization.comparison

def DenotesClassicalComparison : Prop :=
  ∀ i,
    Represents
      (CategoryTheory.HorizontalBar.rebase (asIso (p.classic.unpack (Joint.incidentSlots i)))
        (asIso (p.actual.unpack (Joint.incidentSlots i)))
        (ho (p.map.f.app (Joint.ctx i))))
      (Morita.tensorPowerMap (Decomposition.IncidentSlots i) d.estimate.comparison)

def DenotesClassicalComparison.incidenceMarkings (h : DenotesClassicalComparison p)
    (hi : i.val < 6) :
    IncidenceMarkings (s.chart i hi) (p.square i hi) where
  topLeft := asIso (p.classic.unpack (Joint.incidentSlots i))
  topRight := asIso (p.actual.unpack (Joint.incidentSlots i))
  bottomLeft := asIso (p.classic.label (.vertex i hi))
  bottomRight := asIso (p.actual.label (.vertex i hi))
  top := h i
  bottom := p.represents_vertexMap i hi
  left := by
    rw [ActionComparison.square, hoEval_ho]
    exact p.join_classic i hi
  right := by
    rw [ActionComparison.square, hoEval_ho]
    exact p.join_actual i hi

variable [CategoryTheory.HorizontalBar.HasUniversalBars]
  [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]
variable (h : DenotesClassicalComparison p) {L R : Band} (dst : VertexPartition i L R)
    {χ : SlotTurns} (permit : i ∈ χ.allows false IncidentTile.handleVertices)

def handleFactorization (h : DenotesClassicalComparison p) (dst : VertexPartition i L R)
    (permit : i ∈ χ.allows false IncidentTile.handleVertices) :
    HandleFactorization p i permit.1 :=
  let a := dst.handleFactorization p.map permit
  let sign := h.incidenceMarkings p permit.1
  let sign' := sign.pre a.side
  { factorization := sign'.ascent
    markedFactorization := sign.markedFactorization a.side
    extensionMap := sign'.firstMap
    comparisonMap := sign'.secondMap
    denotes_extension := .representative _
    denotes_comparison := .representative _ }

lemma handleFactorization_factorsThroughExtension :
    CategoryTheory.HorizontalBar.FactorsThroughExtension (ho (bandAlgebraMap p.map χ L))
      (ho (bandAlgebraMap p.map χ R))
      (dst.vertexClass p.classic permit) (dst.vertexClass p.actual permit)
      (handleFactorization p h dst permit).extensionMap
        (handleFactorization p h dst permit).comparisonMap :=
  IncidenceMarkings.factorsThroughExtension (dst.handleFactorization p.map permit)
    (h.incidenceMarkings p permit.1)

end HorizontalDescent

end

end OAI.Geometry.ExoticSphere
