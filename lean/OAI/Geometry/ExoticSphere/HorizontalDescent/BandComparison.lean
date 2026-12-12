import OAI.Geometry.ExoticSphere.HorizontalDescent.RestorationBars

/-!
Comparison maps on band algebras respect tensor splitting and transport the vertex bimodule classes.
-/

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.Geometry.ExoticSphere.Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open OAI.Geometry.ExoticSphere.BigradedTrace OAI.Geometry.ExoticSphere.SlotAction
  OAI.Geometry.ExoticSphere.HorizontalDescent.TileDiagram
  OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

section

variable {S I J L R : Band} {E F G : Evaluation}

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.sectionAlgebraIso (E : Evaluation)
    (k : BandPartition S I J) :
    CategoryTheory.HorizontalBar.AlgebraIso (E.algebra S) (E.algebra I ⊗ E.algebra J) :=
  (E.splitAlgebra_weakEq k).isoHo

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.sectionZigzagIso (E : Evaluation)
    (k : BandPartition S I J) :
    CategoryTheory.HorizontalBar.ZigzagIso (sectionAlgebraIso E k) :=
  .weakEq (E.splitAlgebra_weakEq k)

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.emptyBandAlgebraIso (E : Evaluation)
    (k : S.slots = ∅) :
    CategoryTheory.HorizontalBar.AlgebraIso (𝟙_ CategoryTheory.HorizontalBar.BarAlgebra)
      (E.algebra S) :=
  (WeakEq.iso (f := (E.emptyBandAlgebra k).hom)).isoHo

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.emptyBandZigzagIso (E : Evaluation)
    (k : S.slots = ∅) :
    CategoryTheory.HorizontalBar.ZigzagIso (emptyBandAlgebraIso E k) :=
  .weakEq (WeakEq.iso (E.emptyBandAlgebra k).hom)

section

variable {A B C D A' B' C' : CategoryTheory.HorizontalBar.BarAlgebra}

def CategoryTheory.HorizontalBar.tensorAlgHom (f : DerivedHom A B) (g : DerivedHom A' B') :
    DerivedHom (A ⊗ A') (B ⊗ B') :=
  f ⊗ₘ g

lemma CategoryTheory.HorizontalBar.tensorAlgHom_comp (f : DerivedHom A B) (g : DerivedHom A' B')
    (u : DerivedHom B C) (v : DerivedHom B' C') :
    CategoryTheory.HorizontalBar.tensorAlgHom f g ≫ CategoryTheory.HorizontalBar.tensorAlgHom u v =
      CategoryTheory.HorizontalBar.tensorAlgHom (f ≫ u) (g ≫ v) :=
  tensorHom_comp_tensorHom ..

lemma CategoryTheory.HorizontalBar.tensorAlgHom_id (A B : CategoryTheory.HorizontalBar.BarAlgebra) :
    CategoryTheory.HorizontalBar.tensorAlgHom (𝟙 (Ho.of A)) (𝟙 (Ho.of B)) = 𝟙 _ :=
  id_tensorHom_id ..

lemma CategoryTheory.HorizontalBar.tensorAlgHom_ho (f : A ⟶ B) (g : C ⟶ D) :
    CategoryTheory.HorizontalBar.tensorAlgHom (ho f) (ho g) = ho (f ⊗ₘ g) :=
  (CategoryTheory.HorizontalBar.ho_tensor ..).symm

end

structure Geometry.ExoticSphere.HorizontalDescent.TileDiagram.BandMap (E F : Evaluation) where
  atBand (S : Band) : DerivedHom (E.algebra S) (F.algebra S)
  split {S I J : Band} (k : BandPartition S I J) :
    atBand S ≫ (sectionAlgebraIso F k).hom =
      (sectionAlgebraIso E k).hom ≫ CategoryTheory.HorizontalBar.tensorAlgHom (atBand I) (atBand J)

structure Geometry.ExoticSphere.HorizontalDescent.TileDiagram.DiagramEquiv (E F : Evaluation) where
  algebraIso (S : Band) : CategoryTheory.HorizontalBar.AlgebraIso (E.algebra S) (F.algebra S)
  split {S I J : Band} (k : BandPartition S I J) :
    (algebraIso S).hom ≫ (sectionAlgebraIso F k).hom =
      (sectionAlgebraIso E k).hom ≫ CategoryTheory.HorizontalBar.tensorAlgHom (algebraIso I).hom (algebraIso J).hom
  zigzagIso (S : Band) : CategoryTheory.HorizontalBar.ZigzagIso (algebraIso S)

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.DiagramEquiv.bandMap
    (c : DiagramEquiv E F) :
    BandMap E F where
  atBand S := (c.algebraIso S).hom
  split k := c.split k

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.BandMap.seq (c : BandMap E F)
    (d : BandMap F G) :
    BandMap E G where
  atBand S := c.atBand S ≫ d.atBand S
  split k := by
    rw [assoc, d.split, ←assoc, c.split, assoc, CategoryTheory.HorizontalBar.tensorAlgHom_comp]

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.DiagramEquiv.seq (c : DiagramEquiv E F)
    (d : DiagramEquiv F G) :
    DiagramEquiv E G where
  algebraIso S := (c.algebraIso S).trans (d.algebraIso S)
  split k := (c.bandMap.seq d.bandMap).split k
  zigzagIso S := (c.zigzagIso S).trans (d.zigzagIso S)

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.DiagramEquiv.symm (c : DiagramEquiv E F) :
    DiagramEquiv F E where
  algebraIso S := (c.algebraIso S).symm
  split {S I J} k := by
    change (c.algebraIso S).inv ≫ _ = _ ≫ CategoryTheory.HorizontalBar.tensorAlgHom
      (c.algebraIso I).inv (c.algebraIso J).inv
    rw [←cancel_epi (c.algebraIso S).hom, Iso.hom_inv_id_assoc, ←assoc, c.split, assoc,
      CategoryTheory.HorizontalBar.tensorAlgHom_comp, Iso.hom_inv_id, Iso.hom_inv_id, CategoryTheory.HorizontalBar.tensorAlgHom_id, comp_id]
  zigzagIso S := (c.zigzagIso S).symm

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.DiagramEquiv.refl (E : Evaluation) :
    DiagramEquiv E E where
  algebraIso _ := .refl _
  split {S I J} k := by
    change 𝟙 _ ≫ _ = _ ≫ CategoryTheory.HorizontalBar.tensorAlgHom (𝟙 _) (𝟙 _)
    rw [CategoryTheory.HorizontalBar.tensorAlgHom_id, id_comp, comp_id]
  zigzagIso _ := CategoryTheory.HorizontalBar.ZigzagIso.refl _

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.EvaluationMap.bandMap
    (f : EvaluationMap E F) :
    BandMap E F where
  atBand S := ho (f.algebraMap S)
  split k := by
    change ho _ ≫ ho _ = ho _ ≫ _
    rw [CategoryTheory.HorizontalBar.tensorAlgHom_ho, ←ho_comp, ←ho_comp, f.splitAlgebra]

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.EvaluationMap.diagramEquiv
    (f : EvaluationMap E F) (w : ∀ S, WeakEq (f.algebraMap S)) :
    DiagramEquiv E F where
  algebraIso S := (w S).isoHo
  split k := f.bandMap.split k
  zigzagIso S := .weakEq (w S)

variable {σ : Bool} {v : Set Seam}
    {A B : VertexColor σ v → CategoryTheory.BigradedDG.Morita.DGAlgebra} {x : LabeledDiagram A}
      {y : LabeledDiagram B}
    {i : Seam} {χ : SlotTurns}

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.VertexPartition.vertexMarking
    (d : VertexPartition i L R) (x : LabeledDiagram A) (k : i ∈ χ.allows σ v) :
    CategoryTheory.HorizontalBar.Marking (A (.vertex i k.1)) (d.vertexBimodule
        (evaluation x χ) k).vertex :=
  (asIso (x.label _)).symm.trans (d.vertexInclusion_weakEq (evaluation x χ) k).isoHo

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.VertexPartition.at_vertexClass
    (d : VertexPartition i L R) (x : LabeledDiagram A) (k : i ∈ χ.allows σ v) :
    d.vertexClass x k = (ofBimodule (d.vertexBimodule (evaluation x χ) k)).rename
      (d.vertexMarking x k).symm :=
  by rw [VertexPartition.vertexClass,VertexPartition.unmarkedClass,rename_rename]; rfl

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.evaluationMap_slotInclusion
    (q : DiagramMap x y) (χ : SlotTurns) (s) (k : s ∈ S.slots) :
    slotInclusion x χ s k ≫ CategoryTheory.HorizontalBar.evalOne
      ((evaluationMap q χ).bandMap.atBand S) =
      q.run .band ≫ slotInclusion y χ s k := by
  rw [slotInclusion, slotInclusion, DiagramMap.run, assoc, assoc, assoc, IsIso.hom_inv_id_assoc]
  change _ ≫ _ ≫ CategoryTheory.HorizontalBar.evalOne (ho _) = _
  erw [CategoryTheory.HorizontalBar.evalOne_ho, ←ho_comp, ←ho_comp]
  exact congrArg (fun f => inv (x.label _) ≫ ho f)
    (mapEvaluation_rowInclusion q.f x.segal y.segal χ (S.admissible (evaluation x χ) 1) s 0 (onBand k))

variable [CategoryTheory.HorizontalBar.HasUniversalBars]

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.change_vertexBimodule
    {A B C D : CategoryTheory.HorizontalBar.BarAlgebra}
      {Z : CategoryTheory.BigradedDG.Morita.DGAlgebra} {M : CategoryTheory.HorizontalBar.Bimodule A
        B} {N : CategoryTheory.HorizontalBar.Bimodule C D}
    {f : A ⟶ C} {g : B ⟶ D}
    (u : M.HomOver N f g) (w : WeakEq (u.app 0 0))
    {m : CategoryTheory.HorizontalBar.Marking Z M.vertex}
      {n : CategoryTheory.HorizontalBar.Marking Z N.vertex}
    (e : m.hom ≫ ho (u.app 0 0) = n.hom) :
    ((ofBimodule N).rename n.symm).pull (ho f) (ho g) = (ofBimodule M).rename m.symm := by
  have sq : m.trans w.isoHo = n := Iso.ext e
  subst n
  rw [pull_rename, pull_weakEq u w, show (m.trans w.isoHo).symm =
      w.isoHo.symm.trans m.symm from rfl,
    ←rename_rename, rename_cancel]

structure Geometry.ExoticSphere.HorizontalDescent.TileDiagram.MarkedComparison
    (x y : LabeledDiagram A) (χ : SlotTurns) where
  diagramEquiv : DiagramEquiv (evaluation x χ) (evaluation y χ)
  slot {S : Band} (s) (h : s ∈ S.slots) :
    slotInclusion x χ s h ≫ CategoryTheory.HorizontalBar.evalOne (diagramEquiv.algebraIso S).hom = slotInclusion y χ s h
  vertexClass {i : Seam} {L R : Band} (d : VertexPartition i L R) (k : i ∈ χ.allows σ v) :
    (d.vertexClass y k).pull (diagramEquiv.algebraIso L).hom (diagramEquiv.algebraIso R).hom = d.vertexClass x k

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.markedComparison {x y : LabeledDiagram A}
    (r : DerivedAgreement x y) (χ : SlotTurns) :
    Nonempty (MarkedComparison x y χ) := by
  induction r with
  | @step x y q w e =>
    refine ⟨(evaluationMap q χ).diagramEquiv (fun _ => w _), ?_, ?_⟩
    · intro S s h
      have b := evaluationMap_slotInclusion q χ s h
      rw [e, id_comp] at b
      exact b
    · intro i L R d k
      rw [d.at_vertexClass, d.at_vertexClass]
      refine change_vertexBimodule (d.bimoduleMap q k) (w _) ?_
      change (inv (x.label _) ≫ ho (d.vertexInclusion (evaluation x χ) k)) ≫ _ = _
      rw [assoc, ←ho_comp, d.vertexInclusion_bimoduleMap, ho_comp,
          ←id_comp (d.vertexMarking y k).hom]
      erw [←e (.vertex i k.1), DiagramMap.run, assoc, assoc]
      change _ = _ ≫ _ ≫ y.label _ ≫ inv (y.label _) ≫ _
      erw [IsIso.hom_inv_id_assoc]
      rfl
  | refl =>
    refine ⟨.refl _, ?_, fun _ _ => pull_id _⟩
    intros; change _ ≫ CategoryTheory.HorizontalBar.evalOne (𝟙 _) = _
    rw [CategoryTheory.HorizontalBar.evalOne_id, comp_id]
  | symm _ h =>
    obtain ⟨a⟩ := h
    refine ⟨a.diagramEquiv.symm, ?_, ?_⟩
    · intro S s h
      rw [←a.slot s h, assoc, ←CategoryTheory.HorizontalBar.evalOne_comp]
      change _ ≫ CategoryTheory.HorizontalBar.evalOne (_ ≫ (a.diagramEquiv.algebraIso S).inv) = _
      rw [Iso.hom_inv_id, CategoryTheory.HorizontalBar.evalOne_id, comp_id]
    · intros
      rw [←a.vertexClass]
      exact pull_cancel ..
  | trans _ _ h g =>
    obtain ⟨a⟩ := h
    obtain ⟨b⟩ := g
    refine ⟨a.diagramEquiv.seq b.diagramEquiv, ?_, ?_⟩
    · intro S s h
      change _ ≫ CategoryTheory.HorizontalBar.evalOne ((a.diagramEquiv.algebraIso S).hom ≫ _) = _
      rw [CategoryTheory.HorizontalBar.evalOne_comp, ←assoc, a.slot, b.slot]
    · intros
      rw [←a.vertexClass, ←b.vertexClass, pull_pull]
      rfl

variable {A : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra} (x : LabeledDiagram A)

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.handleInclusionEquiv (χ : SlotTurns) :
    DiagramEquiv (evaluation x.restrictHandles χ) (evaluation x χ) :=
  (inclusionMap false IncidentTile.handleVertices x.segal χ).diagramEquiv
    fun S => @WeakEq.iso CategoryTheory.BigradedDG.Morita.DGAlgebra _ _ _ _ _
      (inclusionMap_iso x.segal χ (S.admissible (evaluation x.restrictHandles χ) 1))

omit [CategoryTheory.HorizontalBar.HasUniversalBars] in
lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap_slot (χ : SlotTurns) (s)
    (h : s ∈ S.slots) :
    slotInclusion x.restrictHandles χ s h ≫ CategoryTheory.HorizontalBar.evalOne
      ((handleInclusionEquiv x χ).algebraIso S).hom =
      slotInclusion x χ s h := by
  rw [slotInclusion, slotInclusion, assoc]
  change _ ≫ _ ≫ CategoryTheory.HorizontalBar.evalOne (ho _) = _
  rw [CategoryTheory.HorizontalBar.evalOne_ho, ←ho_comp]
  exact congrArg (fun f => inv (x.label _) ≫ ho f)
    (inclusionMap_rowInclusion x.segal χ (S.admissible (evaluation x.restrictHandles χ) 1) s 0 (onBand h))

omit [CategoryTheory.HorizontalBar.HasUniversalBars] in
lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.slotTurns_admissible (χ : SlotTurns)
    (i : Seam) :
    i ∈ χ.allows true Set.univ :=
  ⟨trivial, by simp⟩

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.inclusionMap_vertexClass {χ}
    (d : VertexPartition i L R) (k : i ∈ χ.allows false IncidentTile.handleVertices) :
    (d.vertexClass x (slotTurns_admissible χ i)).pull ((handleInclusionEquiv x χ).algebraIso L).hom
      ((handleInclusionEquiv x χ).algebraIso R).hom = d.vertexClass x.restrictHandles k := by
  rw [d.at_vertexClass, d.at_vertexClass]
  refine change_vertexBimodule
    ((inclusionMap _ _ x.segal χ).bimoduleOver d.bimoduleLayout (d.admits (evaluation x.restrictHandles χ) k))
    (@WeakEq.iso _ _ _ _ _ _ (inclusionMap_iso x.segal χ (d.admits (evaluation x.restrictHandles χ) k 0 0))) ?_
  change (_ ≫ ho (d.vertexInclusion (evaluation x.restrictHandles χ) k)) ≫ _ = _
  erw [assoc, ←ho_comp]
  exact congrArg (fun f => inv (x.label _) ≫ ho f)
    (inclusionMap_vertexInclusion x.segal χ (d.admits (evaluation x.restrictHandles χ) k 0 0) (i := i) rfl)

def Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translateDiagramEquiv (χ ψ : SlotTurns) :
    DiagramEquiv (evaluation x χ) (evaluation x ψ) :=
  (translate x.segal χ ψ).diagramEquiv
    fun S => @WeakEq.iso CategoryTheory.BigradedDG.Morita.DGAlgebra _ _ _ _ _
      (translate_iso x.segal χ ψ (S.only 1))

omit [CategoryTheory.HorizontalBar.HasUniversalBars] in
lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate_slot (χ ψ : SlotTurns) (s)
    (h : s ∈ S.slots) :
    slotInclusion x χ s h ≫ CategoryTheory.HorizontalBar.evalOne
      ((translateDiagramEquiv x χ ψ).algebraIso S).hom =
      x.turn (ψ.turn s * χ.turn s) ≫ slotInclusion x ψ s h := by
  rw [slotInclusion, slotInclusion, LabeledDiagram.turn, LabeledDiagram.run]
  erw [assoc, assoc, assoc, IsIso.hom_inv_id_assoc]
  change _ ≫ _ ≫ CategoryTheory.HorizontalBar.evalOne (ho _) = _
  erw [CategoryTheory.HorizontalBar.evalOne_ho, ←ho_comp, ←ho_comp]
  exact congrArg (fun f => inv (x.label _) ≫ ho f)
    (translate_rowInclusion x.segal χ ψ s 0 (onBand h))

lemma Geometry.ExoticSphere.HorizontalDescent.TileDiagram.translate_vertexClass (χ ψ : SlotTurns)
    (d : VertexPartition i L R) :
    (d.vertexClass x (slotTurns_admissible ψ i)).pull ((translateDiagramEquiv x χ ψ).algebraIso
        L).hom
      ((translateDiagramEquiv x χ ψ).algebraIso R).hom = d.vertexClass x
        (slotTurns_admissible χ i) := by
  rw [d.at_vertexClass, d.at_vertexClass]
  refine change_vertexBimodule
    ((translate x.segal χ ψ).bimoduleOver d.bimoduleLayout (d.admits (evaluation x χ) (slotTurns_admissible χ i)))
    (@WeakEq.iso _ _ _ _ _ _ (translate_iso x.segal χ ψ _)) ?_
  change (_ ≫ ho (d.vertexInclusion (evaluation x χ) _)) ≫ _ = _
  erw [assoc, ←ho_comp]
  exact congrArg (fun f => inv (x.label _) ≫ ho f)
    (translate_vertexInclusion x.segal χ ψ (x := d.tile 0 0) (i := i) rfl)

end

namespace Geometry.ExoticSphere.HorizontalDescent.HandleAscent

open OAI.CategoryTheory.BigradedDG
open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar JetBounds AxisComparison
open OAI.CategoryTheory.DG.DerivedBimodule

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w}
variable (p : ActionComparison t)

variable [CategoryTheory.HorizontalBar.HasUniversalBars]

def labeledComparison (χ : SlotTurns) :
    MarkedComparison p.actual t.labeledDiagram.restrictHandles χ :=
  (markedComparison p.derivedAgreement χ).some

def evaluationEquiv (χ : SlotTurns) :
    DiagramEquiv (evaluation p.actual χ) (evaluation t.labeledDiagram .identity) :=
  (labeledComparison p χ).diagramEquiv.seq
    ((handleInclusionEquiv t.labeledDiagram χ).seq (translateDiagramEquiv t.labeledDiagram
          χ .identity))

def bandComparison (χ : SlotTurns) :
    BandMap (evaluation p.classic χ) (evaluation t.labeledDiagram .identity) :=
  (evaluationMap p.map χ).bandMap.seq (evaluationEquiv p χ).bandMap

/-- Full classical-to-actual comparison, on a band. -/
abbrev bandMap (χ : SlotTurns) (L : Band) :
    DerivedHom (bandAlgebra p.classic χ L) (bandAlgebra t.labeledDiagram .identity L) :=
  (bandComparison p χ).atBand L

variable {L R : Band} {i : Seam} {χ : SlotTurns}

lemma bandMap_slot (χ : SlotTurns) (s) (h : s ∈ L.slots) :
    slotInclusion p.classic χ s h ≫ CategoryTheory.HorizontalBar.evalOne (bandMap p χ L) =
      p.map.run .band ≫ t.labeledDiagram.turn (SlotTurns.identity.turn s * χ.turn s) ≫
        slotInclusion t.labeledDiagram .identity s h := by
  change _ ≫ CategoryTheory.HorizontalBar.evalOne ((evaluationMap p.map χ).bandMap.atBand L ≫
    ((labeledComparison p χ).diagramEquiv.algebraIso L).hom ≫ ((handleInclusionEquiv t.labeledDiagram χ).algebraIso L).hom ≫
    ((translateDiagramEquiv t.labeledDiagram χ .identity).algebraIso L).hom) = _
  rw [CategoryTheory.HorizontalBar.evalOne_comp, ←assoc, evaluationMap_slotInclusion, assoc,
      CategoryTheory.HorizontalBar.evalOne_comp, ←assoc (slotInclusion p.actual ..),
    (labeledComparison p χ).slot, CategoryTheory.HorizontalBar.evalOne_comp, ←assoc (slotInclusion t.labeledDiagram.restrictHandles ..),
    inclusionMap_slot, translate_slot]

lemma evaluationEquiv_vertexClass (dst : VertexPartition i L R)
    (k : i ∈ χ.allows false IncidentTile.handleVertices) :
    (dst.vertexClass t.labeledDiagram (slotTurns_admissible .identity i)).pull
      ((evaluationEquiv p χ).algebraIso L).hom
      ((evaluationEquiv p χ).algebraIso R).hom = dst.vertexClass p.actual k := by
  rw [←(labeledComparison p χ).vertexClass dst k, ←inclusionMap_vertexClass t.labeledDiagram dst k,
    ←translate_vertexClass t.labeledDiagram χ .identity dst, pull_pull, pull_pull, assoc, assoc]
  rfl

lemma bandMap_comp_inv (χ : SlotTurns) (L : Band) :
    (Iso.refl _).hom ≫ ho (bandAlgebraMap p.map χ L) =
      bandMap p χ L ≫ ((evaluationEquiv p χ).algebraIso L).inv := by
  change 𝟙 _ ≫ _ = (ho (bandAlgebraMap p.map χ L) ≫ ((evaluationEquiv p χ).algebraIso L).hom) ≫ _
  rw [id_comp, assoc, Iso.hom_inv_id, comp_id]

def FactorsAtVertex (dst : VertexPartition i L R)
    (k : i ∈ χ.allows false IncidentTile.handleVertices)
    (m : HandleFactorization p i k.1) : Prop :=
  CategoryTheory.HorizontalBar.FactorsThroughExtension (ho (bandAlgebraMap p.map χ L))
    (ho (bandAlgebraMap p.map χ R))
    (dst.vertexClass p.classic k) (dst.vertexClass p.actual k) m.extensionMap m.comparisonMap

lemma FactorsAtVertex.final [CategoryTheory.HorizontalBar.RealizationBaseChange]
    [HasCofModel Morita.DGAlgebra]
    {dst : VertexPartition i L R} {k : i ∈ χ.allows false IncidentTile.handleVertices}
    {m : HandleFactorization p i k.1} (h : FactorsAtVertex p dst k m) :
    CategoryTheory.HorizontalBar.FactorsThroughExtension (bandMap p χ L) (bandMap p χ R)
      (dst.vertexClass p.classic k) (dst.vertexClass t.labeledDiagram
          (slotTurns_admissible .identity i))
      m.extensionMap m.comparisonMap := by
  unfold FactorsAtVertex at h
  rw [←evaluationEquiv_vertexClass p dst k] at h
  have u :=
    h.pull (.refl _) (.refl _) ((evaluationEquiv p χ).zigzagIso L).symm
      ((evaluationEquiv p χ).zigzagIso R).symm
    (bandMap_comp_inv p χ L) (bandMap_comp_inv p χ R)
  erw [CategoryTheory.HorizontalBar.BimoduleClass.pull_id, pull_cancel] at u
  exact u

end Geometry.ExoticSphere.HorizontalDescent.HandleAscent

end

end OAI
