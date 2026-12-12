import OAI.CategoryTheory.BigradedDG.EndAlgebra
import OAI.Geometry.ExoticSphere.ApertureAlgebra.MarkedSlab
import OAI.Geometry.ExoticSphere.CylinderOperators

/-!
The cylinder class of an insertion is independent of height. The numerator and denominator of the
volume relation act equally on both vacuum classes.
-/

/-! Prior to exterior seam localization, use the ordinary **lifted** cylinder endomorphisms at
every height. -/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Topology _root_.Manifold Function Classical
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
open BoundaryFraming _root_.OAI.Geometry.ExoticSphere.Lattice Bars Manifold.TorusGluing
open Lattice.CollarWidth CapGluing Manifold.Surface
open Cap
open Skein Skein.SeparatingCut OAI.CategoryTheory.BigradedDG
open OAI.Algebra.BigradedComplex
open Skein.Retiming
open Width OAI.CategoryTheory.BigradedDG.EndAlgebra OAI.CategoryTheory.BigradedDG.TensorCategory
noncomputable section
namespace CylinderOperators.Action

open Incidence (slotCap matchCap)
open Skein.Isotopy Skein.Isotopy.ParallelTori
open Skein.ChartIsotopy
open SeamTori
open Skein.RelativeFilling.Presentation
open Lattice.West
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

local notation "stroke" => SeamTori.TorusFactor

variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)
local notation "S" => WesternCollar.cut o e
local notation "D" => PhasedLink.empty S
local notation "ρ" => Insertion.atHeight o e
local notation "ν₁" => Insertion.emptyCylinder o e

variable {Q : GradingRule (WesternCollar.cut o e)} {M : BarData} (g : ChainRealization Q M)

abbrev emptyObj := g.obj (D)
local notation "X" => emptyObj o e g
abbrev category : UnitalCategory := ⟨M.D, g.units⟩

abbrev endomorphismRing : EndAlgebra.DGAlgebra := endAlgebra (category o e g) X
local notation "I₀" => endomorphismRing o e g
abbrev algebra := (I₀).differentialAlgebra
local notation "A" => algebra o e g
abbrev restriction := identityModel (category o e g) X

abbrev rightModule : Algebra.BigradedComplex.RightModule A (M.R.C X).V :=
  (restriction o e g).restrictRightModule g.right_unital

abbrev leftModule : Algebra.BigradedComplex.LeftModule A (M.L.C X).V :=
  (restriction o e g).restrictLeftModule g.left_unital

abbrev endComplex := M.D.homComplex X X

set_option quotPrecheck false in
local notation "H₀" => (endComplex o e g).coh
abbrev cylinderClass {i u : Height} (F : Insertion.CylinderFilling o e i u) : H₀ :=
  g.band (a := D) (b := D) (i := i) (j := u) F.cls

local notation "α" => cylinderClass o e g
private abbrev composeClass (x y : H₀) := (M.D.comp X X X).H.e x y
local infixr:70 " ** " => composeClass o e g

private lemma cylinderClass_glue {l i u : Height} (G : Insertion.CylinderFilling o e i u)
    (F : Insertion.CylinderFilling o e l i) :
 cylinderClass o e g (G.glue F) = α G ** α F := by
 unfold cylinderClass; rw [← gluePhased_cls]; exact g.band_glue (a := D) (b := D) (e := D) G.cls F.cls

private lemma exists_lower (l q : Height) : ∃ r : Height, r < l ∧ r < q := by
  have h' := (min l q).prop.1; obtain ⟨t, v, w⟩ := exists_between h'; let j : Height := ⟨t, v, w.trans (min l q).prop.2⟩
  exact ⟨j, lt_of_lt_of_le w (min_le_left ..), lt_of_lt_of_le w (min_le_right ..)⟩

private lemma exists_upper (l q : Height) : ∃ r : Height, l < r ∧ q < r := by
  have h' := (max l q).prop.2; obtain ⟨t, v, w⟩ := exists_between h'; let j : Height := ⟨t, (max l q).prop.1.trans v, w⟩
  exact ⟨j, lt_of_le_of_lt (le_max_left ..) v, lt_of_le_of_lt (le_max_right ..) v⟩

open ReferenceLine hiding Level
variable {l i u r q p w k : Height}

lemma cylinderClass_empty (p : l < i) : α (ν₁ p) = g.idClass D :=
  g.across_identity (Insertion.band p)

lemma extend_lower (a : stroke) (f : l < r) (t : r < i) (h : p < l) :
    cylinderClass o e g (ρ a r f t) = α (ρ a r (h.trans f) t) := by
  obtain ⟨j, x, y⟩ := ReferenceLine.exists_common_unused_tube a a
  rw [← show α ((ρ a r f t).glue (ν₁ h)) = α (ρ a r (h.trans f) t) from congrArg
    (g.band (a := D) (b := D) (i := p) (j := i)) ((gluePhased_cls (ρ a r f t) (ν₁ h)).symm.trans (Insertion.extend_lower o e a j h x f t (h.trans f) t)), cylinderClass_glue, cylinderClass_empty]
  exact (g.comp_idClass (a := D) (b := D) _).symm

private lemma id_comp (x : H₀) : g.idClass D ** x = x := by
  obtain ⟨x, _, rfl⟩ := (M.D.homComplex X X).surj x; exact Cochain.cl_congr _ (g.units.after ..)

lemma extend_upper (a : stroke) (f : l < r) (t : r < i) (h : i < w) :
    cylinderClass o e g (ρ a r f t) = α (ρ a r f (t.trans h)) := by
  obtain ⟨j, x, y⟩ := ReferenceLine.exists_common_unused_tube a a
  rw [← show α ((ν₁ h).glue (ρ a r f t)) = α (ρ a r f (t.trans h)) from congrArg
    (g.band (a := D) (b := D) (i := l) (j := w)) ((gluePhased_cls (ν₁ h) (ρ a r f t)).symm.trans (Insertion.extend_upper o e a j h x f t f (t.trans h))), cylinderClass_glue, cylinderClass_empty, id_comp]

lemma independent_height (a : stroke) (h : l < r) (f : r < i) (t : p < q) (y : q < u) :
    cylinderClass o e g (ρ a r h f) = α (ρ a q t y) := by
  obtain ⟨k, x, x'⟩ := exists_lower l p; obtain ⟨j, w, w'⟩ := exists_upper i u
  rw [extend_lower o e g a h f x, extend_upper o e g a _ f w, extend_lower o e g a t y x', extend_upper o e g a _ y w']; exact congrArg (g.band (a := D) (b := D) (i := k) (j := j)) (Insertion.class_independent_height ..)

abbrev quarter : Height := ⟨1/4, by norm_num [levels]⟩

abbrev standardBand :=
  Insertion.band (l := Fixed.zero) (i := Fixed.late) (show Fixed.zero <
      Fixed.late from Fixed.zero_lt_late)

private lemma zero_lt_quarter : Fixed.zero < quarter := by change (0 : ℝ) < 1/4; norm_num

private lemma quarter_lt_end : quarter < Fixed.late := by change (1/4 : ℝ) < 1/2; norm_num

abbrev atQuarter (a : stroke) := ρ a quarter zero_lt_quarter quarter_lt_end

lemma insertion_degree_zero (a : stroke) (p : l < r) (t : r < i) :
    α (ρ a r p t) ∈ (endComplex o e g).coh.G 0 := by
  unfold cylinderClass; erw [g.band_cls (ρ a r p t)]
  let i := g.cylinderCycle (a := D) (b := D) (i := l) (j := i) (ρ a r p t)
  change i.classOf ∈ _; rw [Cycle.classOf_eq]; exact (Insertion.degree_atHeight o e a p t Q) ▸ (Cochain.cl_G _ i.closed i.homogeneous)

def insertionClass (a : stroke) : (A).DegreeZero :=
  (endComplex o e g).extract 0 (α (atQuarter o e a))

lemma insertionClass_apply (a : stroke) (f : l < r) (h : r < i) :
    includeDegreeZero (category o e g) X (insertionClass o e g a) = α (ρ a r f h) :=
      ((endComplex o e g).includeDegree_extract (insertion_degree_zero o e g a zero_lt_quarter
          quarter_lt_end)).trans (independent_height o e g a zero_lt_quarter quarter_lt_end f h)

def insertionSystem : Incidence.CohomologyLabels A where
  seam i := insertionClass o e g (TorusFactor.seam i)
  slot i := insertionClass o e g (TorusFactor.slot i)

lemma insertionClass_eq_eval (J : Band) (a : stroke) (h : Height) (k : h.val ∈ Ioo J.lo J.hi) :
    g.cylinderClass J (a.filling k o e) = (endComplex o e g).includeDegree 0
      (insertionClass o e g a) := by
   rcases J with ⟨l, i, t, j⟩
   let p : Height := ⟨l, j ⟨le_refl _, t.le⟩⟩; let b : Height := ⟨i, j ⟨t.le, le_refl _⟩⟩
   exact (insertionClass_apply o e g a (l := p) (i := b) (r := h) k.1 k.2).symm

variable (a b : stroke)

local notation "Φ₁" => rightModule o e g
local notation "χ₁" => M.R.C X
local notation "Φ₂" => leftModule o e g
local notation "χ₂" => M.L.C X

abbrev upperClass (f : Height) : (χ₁).coh := g.upper (Fixed.upperVacuumRep S f).cls

abbrev lowerClass (f : Height) : (χ₂).coh := g.lower (Fixed.lowerVacuumRep S f).cls

lemma upperClass_const (f k) : upperClass o e g f = upperClass o e g k := by
  unfold upperClass; rw [← Fixed.change_upperVacuumRep («S»:=_) f k]
  exact (g.upper_reparametrize _ k).symm

lemma lowerClass_const (f k) : lowerClass o e g f = lowerClass o e g k := by
  unfold lowerClass; rw [← Fixed.change_lowerVacuumRep («S»:=_) f k]; exact (g.lower_reparametrize _ k).symm

lemma upperClass_mem_zero (f) : upperClass o e g f ∈ (χ₁).coh.G 0 := by
  suffices x : (g.upperCycle (Fixed.upperVacuumRep S f)).classOf ∈ (χ₁).coh.G 0 from (by unfold upperClass; rw [g.upper_cls]; exact x)
  exact (show Q.deg (Fixed.upperVacuumRep S f).rep = 0 from vacuum_deg ..) ▸
    (Cochain.cl_G _ (g.upperCycle (Fixed.upperVacuumRep S f)).closed
      (g.upperCycle (Fixed.upperVacuumRep S f)).homogeneous)

lemma lowerClass_mem_zero (f) : lowerClass o e g f ∈ (χ₂).coh.G 0 := by
  unfold lowerClass; rw [g.lower_cls]; exact (show Q.deg (Fixed.lowerVacuumRep S f).rep = 0 from vacuum_deg ..) ▸ (Cochain.cl_G _ (g.lowerCycle (Fixed.lowerVacuumRep S f)).closed (g.lowerCycle (Fixed.lowerVacuumRep S f)).homogeneous)

/-- The prior right vacuum. -/
def rightVacuum : (Φ₁).Cohomology 0 := (χ₁).extract 0 (upperClass o e g quarter)

def leftVacuum : (Φ₂).Cohomology 0 := (χ₂).extract 0 (lowerClass o e g quarter)

lemma rightVacuum_eq (x) : (χ₁).includeDegree 0 (rightVacuum o e g) = upperClass o e g x :=
  ((χ₁).includeDegree_extract (upperClass_mem_zero o e g quarter)).trans
    (upperClass_const o e g quarter x)

lemma leftVacuum_eq (x) : (χ₂).includeDegree 0 (leftVacuum o e g) = lowerClass o e g x :=
  ((χ₂).includeDegree_extract (lowerClass_mem_zero o e g quarter)).trans
    (lowerClass_const o e g quarter x)

local notation "ν₂" => rightVacuum o e g
set_option quotPrecheck false in
local notation "π₁" => (χ₁).includeDegree 0 (rightVacuum o e g)
set_option quotPrecheck false in
local notation "π₂" => (χ₂).includeDegree 0 (leftVacuum o e g)
set_option quotPrecheck false in
local notation "drill" => (M.R.act X X).H.e
set_option quotPrecheck false in
local notation "drillₗ" => (M.L.act X X).H.e

lemma right_action (x : (Φ₁).TotalCohomology) (y : (A).CohomologyRing) :
    (Φ₁).cohomologyAction x y = drill (show (χ₁).coh from x) y := by
  obtain ⟨x, p, rfl⟩ := (Φ₁).exists_total_representative x; obtain ⟨y, h, rfl⟩ := DGAlgebra.exists_ringClass (A) y; rfl

lemma left_action (x : (Φ₂).TotalCohomology) (y : (A).CohomologyRing) :
    (Φ₂).cohomologyAction y x = drillₗ (show (endComplex o e g).coh from y) x := by
  obtain ⟨x, p, rfl⟩ := (Φ₂).exists_total_representative x; obtain ⟨y, h, rfl⟩ := DGAlgebra.exists_ringClass (A) y; rfl

local instance connectedSpace : ConnectedSpace (WesternCollar.cut o e).Y := Boundary.connectedSpace

local notation "θ" => insertionSystem o e g
local notation "Φ" => TorusFactor.canonicalPhases o e
lemma eval_column (J : Band) (a : List stroke) :
    g.cylinderClass J (TorusFactor.stack Φ J a) = (endComplex o e g).includeDegree 0
      (show (A).DegreeZero from OrderedProduct.word a (insertionClass o e g)) := by
  induction a generalizing J with
  | nil => exact g.across_identity J
  | cons x l h =>

    have t :=
      insertionClass_eq_eval o e g (BandMidpoint.upper J) x (BandMidpoint.level
          (BandMidpoint.upper J)) (BandMidpoint.level_mem _)
    rw [OrderedProduct.word_cons, show (endComplex o e g).includeDegree 0
        ((insertionClass o e g x)*(OrderedProduct.word l (insertionClass o e g))) =
        _ from includeDegreeZero_mul (V := category o e g) (v := X) _ _]
    change _ = (endComplex o e g).includeDegree 0 (insertionClass o e g x) **
      (endComplex o e g).includeDegree 0 _
    let T := (Φ).filling x (BandMidpoint.upper J)
    let L := TorusFactor.stack Φ (BandMidpoint.lower J) l

    exact (cylinderClass_glue o e g (l := Fixed.lowerHeight J) (i := Fixed.upperHeight
          (BandMidpoint.lower J)) (u := Fixed.upperHeight J) T L).trans
      (congrArg₂ (composeClass o e g) t (h (BandMidpoint.lower J)))

lemma eval_numerator (J : Band) :
    g.cylinderClass J (TorusFactor.stack Φ J TorusFactor.seamFactors) =
      (endComplex o e g).includeDegree 0 ((θ).seamProduct) := by
  rw [eval_column]; unfold TorusFactor.seamFactors; rw [OrderedProduct.word_reindex]; rfl

lemma eval_denominator (J : Band) :
    g.cylinderClass J (TorusFactor.stack Φ J TorusFactor.slotFactors) =
      (endComplex o e g).includeDegree 0 ((θ).slotProduct) := by
  rw [eval_column]; unfold TorusFactor.slotFactors; rw [OrderedProduct.word_reindex]; rfl

theorem vacuum_volume_eq :
    (Φ₁).cohomologyAction ((Φ₁).includeDegree _ (ν₂)) (DGAlgebra.DegreeZero.inclusion _
        (θ).seamProduct) = (Φ₁).cohomologyAction ((Φ₁).includeDegree _ (ν₂))
      (DGAlgebra.DegreeZero.inclusion _ (θ).slotProduct) ∧
    (Φ₂).cohomologyAction (DGAlgebra.DegreeZero.inclusion _ (θ).seamProduct)
      ((Φ₂).includeDegree _ (leftVacuum o e g)) = (Φ₂).cohomologyAction
      (DGAlgebra.DegreeZero.inclusion _ (θ).slotProduct) ((Φ₂).includeDegree _
        (leftVacuum o e g)) := by
  obtain ⟨m, f, v⟩ := TorusFactor.seamStack_isotopic_slotStack Φ standardBand
  let S' := WesternCollar.cut o e
  let A' := TorusFactor.stack Φ standardBand TorusFactor.seamFactors
  let B' := TorusFactor.stack Φ standardBand TorusFactor.slotFactors
  let Z := Fixed.upperVacuumRep S Fixed.late
  let K := Fixed.lowerVacuumRep S Fixed.zero
  have q := glue_eq_of_isotopy («S»:=S) (WesternCollar.uses_sphere o e) f v K Z
  rw [right_action, right_action, left_action, left_action]; change drill π₁ ((endComplex o e g).includeDegree 0 (θ).seamProduct) = drill π₁ ((endComplex o e g).includeDegree 0 (θ).slotProduct) ∧ drillₗ ((endComplex o e g).includeDegree 0 (θ).seamProduct) π₂ = drillₗ ((endComplex o e g).includeDegree 0 (θ).slotProduct) π₂
  rw [← eval_numerator o e g standardBand, ← eval_denominator o e g standardBand, rightVacuum_eq o e g Fixed.late, leftVacuum_eq o e g Fixed.zero]; change drill (upperClass o e g Fixed.late) (cylinderClass (i := Fixed.zero) (u := Fixed.late) o e g A') = _ ∧ _
  have r (a : Insertion.CylinderFilling o e Fixed.zero Fixed.late) : drill (upperClass o e g Fixed.late) (α a) = g.upper (a:=D) (i:=Fixed.zero) (Z.glue a).cls := by rw [← gluePhased_cls]; exact (g.upper_glue (a:=D) (b:=D) (i:=Fixed.zero) (j:=Fixed.late) _ _).symm
  have l (a : Insertion.CylinderFilling o e Fixed.zero Fixed.late) : drillₗ (α a) (lowerClass o e g Fixed.zero) = g.lower (a:=D) (i:=Fixed.late) (a.glue K).cls := by rw [←gluePhased_cls]; exact (g.lower_glue (a:=D) (b:=D) (i:=Fixed.zero) (j:=Fixed.late) _ _).symm
  change _ = drill (upperClass o e g Fixed.late) (cylinderClass (i := Fixed.zero)
      (u := Fixed.late) o e g B') ∧ drillₗ (cylinderClass (i := Fixed.zero)
      (u := Fixed.late) o e g A') (lowerClass o e g Fixed.zero) =
    drillₗ (cylinderClass (i := Fixed.zero) (u := Fixed.late) o e g B')
    (lowerClass o e g Fixed.zero)
  exact ⟨(r A').trans ((congrArg _ q.1).trans (r B').symm),
    (l A').trans ((congrArg _ q.2).trans (l B').symm)⟩

end CylinderOperators.Action

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function Cap Classical
open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold Skein Skein.SeparatingCut
open BoundaryFraming CapGluing
open Cap
open Skein.ChartIsotopy Width

set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
namespace CylinderOperators.SlotComparison
open WesternCollar
open Skein.AnnularTrace
open ApertureAlgebra
open Skein.Isotopy Skein.Isotopy.ParallelTori
open SeamTori Skein.ChartIsotopy.TorusPair
open OAI.Geometry.ExoticSphere.Incidence (Slot)
open ReferenceLine hiding Level
open Skein.Retiming (PhasedLink Height)
variable {H : BallOperations} (e : Reparametrization.PreservesIdentity H)
local notation "St" => cut SlotSlope.orientation e
open SlotChart

variable (i j : SlotFraming.Incidence.Corridor)

local notation "Y" => corridorChart
local notation "X" => chart

lemma coord_eq (x : Euclidean 2) : (timeLane x).1 = x 0 ∧ (timeLane x).2 = x 1 := SlotChart.toPlane_apply _

lemma rect_subset_grid {x : Euclidean 2} (p : x ∈ chartDomain) : x ∈ grid := ⟨(coord_eq x).1 ▸ p.1,
  (coord_eq x).2 ▸ Ioo_subset_Ioo (by norm_num : (-2:ℝ)≤ -1) (by norm_num : (1:ℝ)≤2) (mem_chartDomain _ |>.1 p).2⟩

lemma chart_swap (z : Torus) (x : Euclidean 2) (h : x ∈ chartDomain) :
    chart i (z.swap, x) = corridorChart i (z, x) := by
  let v := toOpenInterval (x 1); have u : (timeLane x).2 = v.val := (coord_eq _).2.trans (coe_toOpenInterval (mem_chartDomain _|>.1 h).2).symm
  change collar ((timeLane x).1, width i z.swap.swap (timeLane x).2) =
    collar (x 0, corridor i (z, Manifold.Gluing.ClosedBand.into v))
  rw [Prod.swap_swap, (coord_eq _).1, u]; exact congrArg (fun y => collar (x 0, y)) (width_on_pipe i z (Manifold.Gluing.ClosedBand.into v))

variable {i j} {Ω : ParallelTori.TubeChart CappedManifold}

def extendPoint (p : FramedSlice (Y i)) : FramedSlice (X i) :=
  ⟨p.center, p.frame, fun z => ⟨trivial, rect_subset_grid (p.mem_source z).2⟩⟩

lemma extendPoint_apply (p : FramedSlice (Y i)) (z : Torus) :
    p.param z = (extendPoint p).param z.swap :=
  (chart_swap i z p.center (p.mem_source z).2).symm

lemma sheet_extendPoint (p : FramedSlice (Y i)) : (extendPoint p).sheet = p.sheet := by
  symm; apply Framing.sameSheet (x := p) (d := extendPoint p) Prod.swap (Equiv.prodComm ..).surjective id rfl contDiff_id.contDiffAt _ (extendPoint_apply p)
  · rw [fderiv_id]; rfl
  intro z; filter_upwards [(Y i).open_source.eventually_mem (p.mem_source z)] with q t
  change (X i).symm ((Y i) (q.1, q.2)) = _; rw [← chart_swap i q.1 q.2 (show _ from t.2)]; exact (X i).symm_apply_apply ⟨mem_univ _, rect_subset_grid t.2⟩

abbrev corePair (T : FramedTube CappedManifold) : FramedPair T.chart :=
  ⟨Framing.track T, Ne.symm parallelPoint_sep⟩

lemma corePair_eq_sheet {A : IndexedFilling (St)} {T : FramedTube CappedManifold}
    (b : SeparatingCut.ParallelTori A T) :
    (corePair T).sheet = (record A).sheet := by
  apply FramedSubmanifold.ext
  · rw [FramedPair.support_eq_iUnion, b.range]; apply iUnion_congr; intro i; exact ((corePair T).slice i).support_eq_range
  intro x h; rw [FramedPair.support_eq_iUnion] at h; obtain ⟨i, g⟩ := mem_iUnion.mp h; obtain ⟨z, rfl⟩ := ((corePair T).slice i).support_eq_range ▸ g
  apply ContinuousLinearMap.ext; intro v
  obtain ⟨w, rfl⟩ := (T.chart.tangentIso (T.mem_source (parallelPoint i) z)).surjective v
  exact ((corePair T).frame_apply i z w).trans ((b.frame i z w).symm)

def extendPair (p : FramedPair (Y i)) : FramedPair (X i) :=
  ⟨fun j => extendPoint (p.slice j), p.centers_ne⟩

lemma sheet_extendPair (p : FramedPair (Y i)) : (extendPair p).sheet = p.sheet :=
  SlotPair.combined_congr _ _ fun t => sheet_extendPoint (p.slice t)

lemma isOpen_slab (l u : ℝ) : IsOpen (grid ∩ {v: Euclidean 2| v 0∈ Ioo l u}) := grid_open.inter ((show Continuous (fun x:Euclidean 2=>x 0) by fun_prop).isOpen_preimage _ isOpen_Ioo)

lemma convex_slab (l u : ℝ) : Convex ℝ (grid ∩ {v: Euclidean 2| v 0∈ Ioo l u}) := (((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_preimage timeLane.toLinearMap).inter ((convex_Ioo l u).linear_preimage ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp Manifold.SupportedIsotopy.axes.toContinuousLinearMap).toLinearMap)

lemma referenceLine_mem_target {r : ℝ} (p : r ∈ levels) : line j r ∈ (X j).target := by
 let v := Collar.centerAt r; have z : v ∈ chartDomain := pair_mem_chartDomain.2 ⟨levels_subset_collarInterval p, (by norm_num)⟩
 let k : Torus := (1, 1)
 have e := (chart_swap j k v z).trans (corridorChart_pair j 0 r k);
 change collarPoint j k r (Manifold.Gluing.ClosedBand.into 0) ∈ (X j).target; exact e ▸ ((X j).mem_target (x := (k.swap, v)) ⟨trivial, rect_subset_grid z⟩)

lemma slab_avoids_referenceLine (l u : Height) (c : i≠j) : X i '' (univ ×ˢ (grid ∩ {v : Euclidean 2 | v 0 ∈ Ioo l.val u.val})) ⊆ complement SlotSlope.orientation e j l u := by
  rintro x ⟨p, ⟨_, k, y⟩, rfl⟩; have d : p ∈ (X i).source := ⟨trivial, k⟩
  refine ⟨(show height _ ∈ Ioo l.val u.val from ?_), ?_⟩
  · rw [height_chart _ _ d, (coord_eq _).1]; exact y
  rintro ⟨r, t, m⟩; exact Set.disjoint_left.mp (disjoint_targets i j c) ((X i).mem_target d) (m ▸ referenceLine_mem_target (j := j) (show r ∈ levels from ⟨lt_of_lt_of_le l.prop.1 t.1, lt_of_le_of_lt t.2 u.prop.2⟩))

set_option maxHeartbeats 1000000 in
lemma exists_pairMove (l u : Height) (c : i ≠ j) (p q : FramedPair (X i))
    (h : OppositeSigns (S := St) p) (g : OppositeSigns (S := St) q)
    (a : ∀i, (p.slice i).center 0 ∈ Ioo l.val u.val) (b : ∀i, (q.slice i).center 0 ∈
      Ioo l.val u.val) :
    IsotopicIn (complement SlotSlope.orientation e j l u) p.sheet q.sheet :=
   TorusPair.isotopicIn_of_oppositeSigns (S:=St) (c:=X i) (convex_slab l u) (isOpen_slab l u) (show (univ:Set Torus) ×ˢ (grid ∩ {v:Euclidean 2| v 0∈ Ioo l.val u.val}) ⊆ (X i).source from _root_.Set.prod_mono Subset.rfl inter_subset_left) (slab_avoids_referenceLine e l u c) (ReferenceLine.isOpen_complement SlotSlope.orientation e j l.prop u.prop) p q (fun i=>⟨((p.slice i).mem_source (1,1)).2,a i⟩) (fun i=>⟨((q.slice i).mem_source (1,1)).2,b i⟩) h g

local notation "B" => InsetTube.band
local notation "early" => Skein.Retiming.Fixed.lowerHeight B
local notation "late" => Skein.Retiming.Fixed.upperHeight B
local notation "ink" => Insertion.atHeight SlotSlope.orientation e

variable {s : Incidence.Slot}

theorem class_eq_insertion {l u r : Height} (F : Insertion.CylinderFilling SlotSlope.orientation e l
      u) (k : l < r) (v : r < u) (p : slotEquivCorridor s = i)
    (x : Normalized SlotSlope.orientation e j F) (d : i ≠ j)
    (t : FramedPair (X i)) (a : F.rep.sheet = t.sheet) (y : OppositeSigns (S := St) t)
      (n : F.rep.slots=[]) (f : ∀ j, (t.slice j).center 0 ∈ Ioo l.val u.val) : F.cls =
      (ink (TorusFactor.slot s) r k v).cls := by
  subst i; apply class_eq_of_pairMove SlotSlope.orientation e j x (Insertion.normalized_atHeight SlotSlope.orientation e (TorusFactor.slot s) j k v d) l.prop u.prop n rfl
  rw [a, show (ink (TorusFactor.slot s) r k v).rep.sheet = (SlotPair.pair s r).sheet from SlotPair.sheet_eq_pair .., ← sheet_extendPair]; exact exists_pairMove e l u d t (extendPair _) y (SlotPair.opposite_signs SlotSlope.orientation e s r) f (fun j => by change (SlotPair.pair s r|>.slice j).center 0 ∈ _; rw [SlotPair.height_eq]; exact ⟨k, v⟩)

open WesternCollar.Orientation (induced)
open Skein.Sector.Meridian

theorem action_eq_insertion (r : Height) (h : r.val ∈ Ioo (B).lo (B).hi)
    (p : slotEquivCorridor s = i)
    {F : FramedTube CappedManifold} {a : IndexedFilling (St)} (g : SeparatingCut.ParallelTori a F)
      (b : ParallelTori.BetweenCuts (S := St) F B) (z : ParallelTori.closedTube (S := St) F ⊆
        (X i).target)
    (t : FramedPair (X i)) (u : (corePair F).sheet = t.sheet) (v : OppositeSigns (S := St) t)
      (f : ∀ j, (t.slice j).center 0 ∈ Ioo (B).lo (B).hi) : (g.action b).cls =
      ((TorusFactor.slot s).filling h SlotSlope.orientation e).cls := by
  obtain ⟨j, x, _⟩ := exists_common_unused_tube (TorusFactor.slot s) (TorusFactor.slot s); have w : i ≠ j := p ▸ x
  refine class_eq_insertion e (i := i) (j := j) (r := r) (l := early) (u := late)
    (g.action b) h.1 h.2 p (fun r y => ?_ ) w t (((corePair_eq_sheet e g).symm).trans u) v rfl f
  apply ParallelTori.tubePhase_off (S := St); exact fun y₁ => Set.disjoint_left.mp (SlotChart.disjoint_targets i j w) (z y₁) (referenceLine_mem_target ((B).levels y))

variable (r : Height) (h : r.val ∈ Ioo (B).lo (B).hi)

def markedPair : FramedPair (X 8) where
 slice := markedFrame
 centers_ne t := parallelPoint_sep (InsetTube.toSlotCoordinates.injOn_source (InsetTube.domain _ (Metric.ball_subset_closedBall (parallelPoint true).prop)) (InsetTube.domain _ (Metric.ball_subset_closedBall (parallelPoint false).prop)) t.symm)

lemma markedPair_mem_interior (s) : (markedPair.slice s).center ∈ SlotChart.openRect :=
  markedFrame_mem_openRect s

lemma core_subset_tube (T : FramedTube (St).X) :
    ParallelTori.closedTube (S := St) T ⊆ Tube.region (W := St) T :=
  Set.image_mono (s := closedProduct OppositeFramings.outRadius) (t := closedProduct Tube.radius)
    (fun _ x => openProduct_subset _ (mem_openProduct Tube.outerRadius_lt_radius x))

include h
set_option maxHeartbeats 600000 in
lemma markedCylinder_eq_insertion :
    (SlotFraming.MarkedTube.markedCylinder e).cls =
      ((TorusFactor.slot 10).filling h SlotSlope.orientation e).cls := by
  apply action_eq_insertion e r h slotEquivCorridor_marked (Tube.Filling.closedPair_framed
      (S := St) InsetTube.markedTube) _ _ markedPair
    (SlotPair.combined_congr _ _ fun i => (sheet_markedFrame i).symm)
  · change (markedFrame false).frame.toContinuousLinearMap.det *
      (markedFrame true).frame.toContinuousLinearMap.det < 0
    rw [det_markedFrame, det_markedFrame]; exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (InsetTube.detWide _ (InsetTube.domain _ (Metric.ball_subset_closedBall (parallelPoint false).prop))) (Framing.detTrack_neg InsetTube.markedTube)) (by
      rw [Framing.detTrack_pos, mul_one]; exact InsetTube.detWide _ (InsetTube.domain _ (Metric.ball_subset_closedBall (parallelPoint true).prop)))
  · intro i; rw [← (coord_eq _).1]; exact (markedPair_mem_interior i).1
  exact (core_subset_tube e InsetTube.markedTube).trans ((knotRegion SlotSlope.orientation e).trans
      (Set.image_subset_iff.mpr fun _ a => (X 8).mem_target (closedRect_subset_source _
          (show _ from ⟨trivial, openRect_subset a.2⟩))))

end CylinderOperators.SlotComparison

end

end OAI.Geometry.ExoticSphere
