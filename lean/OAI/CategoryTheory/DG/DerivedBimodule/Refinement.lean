import OAI.CategoryTheory.FilteredDG.ColumnModule

/-!
A marked filtration can be refined by filtering its individual layers.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DG.DerivedBimodule
open BigradedDG.Morita.Pointed

variable {X Y Z : PointedCategory}

structure MarkedFiltration (x y : KernelClass X Y) (e : ℕ → KernelClass X Y) where
  target : BigradedDG.Morita.PointedBimodule X.A Y.A X.basepoint Y.basepoint
  filtration : BigradedDG.Morita.SequentialFiltration target.bimodule
  initialClass : (filtration.stage 0).cohomology X.basepoint Y.basepoint
  gr : BigradedDG.Morita.Homogeneous 0 initialClass
  initial_eq : BigradedDG.Morita.PointedBimodule.kernelClass ⟨_, initialClass, gr⟩ = x
  target_eq : target.kernelClass = y
  map_initialClass : (filtration.inclusion 0).cohomMap initialClass = target.point
  layers (n) : zeroMark (filtration.layerSucc n) = e n

structure LayerData (x : KernelClass X Y) (e : ℕ → KernelClass X Y) where
  bimodule : BigradedDG.Morita.Bimodule X.A Y.A
  filtration : BigradedDG.Morita.SequentialFiltration bimodule
  top : zeroMark bimodule = x
  layers (n) : zeroMark (filtration.layer n) = e n

structure Refinement (x y : KernelClass X Y) (e : ℕ → ℕ → KernelClass X Y) where
  layers : ℕ → KernelClass X Y
  outer : MarkedFiltration x y layers
  inner (n) : LayerData (layers n) (e n)

def LayerData.realize {M : BigradedDG.Morita.Bimodule X.A Y.A} {e : ℕ → KernelClass X Y}
    (w : LayerData (zeroMark M) e) :
    {v : BigradedDG.Morita.SequentialFiltration M // ∀ n, zeroMark (v.layer n) = e n} :=
  ⟨transportFiltration w.filtration (zeroMark_iff.mp w.top).some,
      fun n => by rw [transportFiltration_layer, w.layers]⟩

def Refinement.refinementData {p q : BigradedDG.Morita.PointedBimodule X.A Y.A X.basepoint
      Y.basepoint} {e : ℕ → ℕ → KernelClass X Y}
    (w : Refinement p.kernelClass q.kernelClass e) :
    {r : BigradedDG.Morita.PointedFiltration p q // ∀ n d, zeroMark (r.layer n d) = e n d} := by
  obtain ⟨a, ⟨q', v, t, h, x, y, m, l⟩, s⟩ := w
  let b := (KernelClass.eq_iff.mp x.symm).some
  let d := (KernelClass.eq_iff.mp y).some
  let z (n) : LayerData (zeroMark (v.layerSucc n)) (e n) := by rw [l]; exact s n
  refine ⟨⟨transportFiltration v d.map, b.map, ?_, fun n => (z n).realize.val⟩,
      fun n => (z n).realize.property⟩
  change ((v.inclusion 0).trans d.map.toDerivedMap).cohomMap (b.map.cohomMap p.point) = _
  have bt : b.map.cohomMap p.point = t := b.map_point
  rw [BigradedDG.Morita.Zigzag.trans_cohomMap, BigradedDG.Morita.Zigzag.toDerivedMap_cohomMap, bt,
      m, d.map_point]

def LayerData.prepend {x : KernelClass Y Z} {e} (w : LayerData x e) (p : KernelClass X Y) :
    LayerData (p ≫ᶜ x) (fun n => p ≫ᶜ e n) :=
  ⟨_, prependFiltration p.rep.bimodule w.filtration,
    by rw [zeroMark_prepend, p.rep_eq, w.top],
    fun n => by rw [prependFiltration_layer,zeroMark_prepend,p.rep_eq,w.layers]⟩

def MarkedFiltration.prepend {x y : KernelClass Y Z} {e} (w : MarkedFiltration x y e)
    (r : KernelClass X Y) :
    MarkedFiltration (r ≫ᶜ x) (r ≫ᶜ y) (fun n => r ≫ᶜ e n) := by
  obtain ⟨q, v, t, h, rfl, rfl, m, j⟩ := w
  rw [← r.rep_eq]
  let p := r.rep
  refine ⟨p.comp q, prependFiltration p.bimodule v, p.point ⋈ t, p.point_degree.barPairing_zero h,
      rfl, rfl, ?_,
    fun n => (zeroMark_prepend ..).trans (by rw [j])⟩
  change ((v.inclusion 0).prepend p.bimodule).cohomMap (p.point ⋈ t) = p.point ⋈ q.point
  rw [BigradedDG.Morita.Zigzag.prepend_barPairing, m]

def Refinement.prepend {x y : KernelClass Y Z} {e} (w : Refinement x y e) (p : KernelClass X Y) :
    Refinement (p ≫ᶜ x) (p ≫ᶜ y) (fun n d => p ≫ᶜ e n d) :=
  ⟨_, w.outer.prepend p, fun n => (w.inner n).prepend p⟩

end DG.DerivedBimodule

namespace FilteredDG

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG BigradedDG.Morita.Pointed
  IndexedFiltered

namespace ModuleExtraction

variable {I : Type} (s : ModuleExtraction I)

def layerData (X : IndexedDG I) {M : X.Kernel} (p : DerivedBimodule.Filtration M) :
    DerivedBimodule.LayerData (s.moduleClass X M)
      (fun n => s.moduleClass X (p.derivedFiltration.layer n)) :=
  ⟨_,(s.bimoduleFiltration X p).derivedFiltration,rfl,fun | 0 => rfl | _+1 => rfl⟩

def markedFiltration (X : IndexedDG I) {M : X.Kernel} (p : DerivedBimodule.Filtration M)
    {a : (p.stage 0).cohomology s.chosen s.chosen} (ha : Morita.Homogeneous 0 a)
    {b : M.cohomology s.chosen s.chosen} (hb : Morita.Homogeneous 0 b)
    (e : mapH ((p.inclusion 0).app _ _) a = b) :
    DerivedBimodule.MarkedFiltration (s.markedClass X (p.stage 0) ha) (s.markedClass X M hb)
      (fun n => s.moduleClass X (p.layerSucc n)) :=
  ⟨⟨s.toModule X M, b, hb⟩, (s.bimoduleFiltration X p).derivedFiltration, _, ha, rfl, rfl,
      (Morita.BimoduleMap.toZigzag_h _ _).trans e, fun _ => rfl⟩

section Flow
variable {c d : GradingBounds} (t : WeightProgression c d) (X : IndexedFiltered c I)

def layerData_weightProgression :
    DerivedBimodule.LayerData (s.mapClass (ho (inclStageZero.app X)) ≫ᶜ s.weightClass X t.source)
      (fun n => s.mapClass (ho (t.leadZero X)) ≫ᶜ s.weightClass (t.grade.obj X) (t.step n)) := by
  rw [← s.moduleClass_full]
  refine (congrArg (DerivedBimodule.LayerData _) ?_).mp (s.layerData _ (t.bimoduleFiltration X))
  exact funext fun
  | 0 => (s.moduleClass_stage t X).trans (s.moduleClass_layer ..)
  | n+1 => s.moduleClass_layer ..

end Flow

def markedFiltration_weightProgression (X : IndexedFiltered .filtered I) :
    DerivedBimodule.MarkedFiltration (s.identityClass (zeroPiece.obj X))
      (s.mapClass (ho (WeightProgression.zeroIncl X)) ≫ᶜ s.identityClass (total.obj X))
      (fun n => s.mapClass (ho (WeightProgression.first.leadZero X)) ≫ᶜ s.weightClass (firstGr.obj X) (n+1,0)) := by
  have cap := s.markedClass_over _ (WeightProgression.diagonalMap X)
    (fun i j => @WeakEq.iso _ _ _ _ _ _ (WeightProgression.iso_diagonalMap X i j))
    ((IndexedFiltered.weightZero.obj X).dg.one_degree s.chosen) ((total.obj X).dg.one_degree s.chosen) rfl
  change _ = _ ≫ᶜ s.identityClass _ at cap
  rw [← cap]
  have wages : (fun n => s.mapClass (ho (WeightProgression.first.leadZero X)) ≫ᶜ s.weightClass (firstGr.obj X) (n+1,0))
      = fun n => s.moduleClass (zeroPiece.obj X) (WeightProgression.first.layer X (n+1)) :=
    funext fun _ => (s.moduleClass_layer ..).symm
  rw [wages]
  exact s.markedFiltration _ (WeightProgression.first.bimoduleFiltration X) ((zeroPiece.obj X).dg.one_degree s.chosen)
    ((IndexedFiltered.weightZero.obj X).dg.one_degree s.chosen) rfl

variable [DerivedBimodule.HasCofModel (IndexedFiltered .graded I)] (R : ComparisonData I)

def refinement :
    DerivedBimodule.Refinement (s.identityClass (IndexedFiltered.weightZero.obj R.secondGraded))
      (s.mapClass R.compare ≫ᶜ s.identityClass (total.obj R.first))
      (fun n d => s.weightClass R.secondGraded (n+1, d)) := by
  rw [s.identityClass_zeroPieceIso R, ComparisonData.compare, s.mapClass_comp, KernelClass.assoc]
  refine ⟨_,(s.markedFiltration_weightProgression R.first).prepend _,fun n => ?_⟩
  erw [s.moduleClass_zeroPieceIso R]
  have h : DerivedBimodule.LayerData
      (s.mapClass (ho (inclStageZero.app R.second)) ≫ᶜ s.weightClass R.second (n+1, 0))
      (fun d => s.mapClass R.secondLead.hom ≫ᶜ s.weightClass R.secondGraded (n+1, d)) :=
    s.layerData_weightProgression (WeightProgression.second (n+1)) R.second
  simpa only [← KernelClass.assoc, ← s.mapClass_comp, R.secondLead.inv_hom_id, s.mapClass_id,
      KernelClass.unit_compose] using
    h.prepend (s.mapClass R.secondLead.inv)

end ModuleExtraction

variable {I : Type}

def ComparisonData.column_refinement [DerivedBimodule.HasCofModel (IndexedFiltered .graded I)]
    (R : ComparisonData I) (v : I) :
    DerivedBimodule.Refinement (pointedWeightZero R.secondGraded v).basepointEvaluation
      ((IndexedDG.pointedMap R.compare v).kernel ≫ᶜ ((total.obj R.first).pointedSubcat v).basepointEvaluation)
      (fun n d => R.secondGraded.columnClass v (n+1, d)) := by
  erw [← column_class, ← column_class]
  exact (columnExtraction v).refinement R

end FilteredDG

end

end OAI.CategoryTheory
