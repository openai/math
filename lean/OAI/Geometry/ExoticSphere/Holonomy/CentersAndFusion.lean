import OAI.Geometry.ExoticSphere.Disk.ActivePaths
import OAI.Geometry.ExoticSphere.Holonomy.DiskReflection
import OAI.Geometry.ExoticSphere.Holonomy.SignedDisks
import OAI.Geometry.ExoticSphere.JetRealization.DiskDiagram

/-!
Transport of the word centers is computed under reflection, stacking, and the splitting of a disk
pair.
-/

/-! ## Ports for disk contexts -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

abbrev diskInclusion := includeContexts diskAtlas_decomposable false

abbrev diskOperations : JetRealization.DiskOperations SurfaceContexts :=
  diskMarking.move (atlasInclusion diskAtlas_decomposable) diskMarking.slot

abbrev diskContext := diskOperations.one

abbrev pairContext := diskOperations.two

abbrev singleSlot : Slot diskContext := (0 : Fin 1)

open Disk.MatrixEntries.Interval

abbrev intervalContext := diskInclusion.obj Disk.MatrixEntries.Interval.intervalContext

abbrev lookAt (t : Topology.Prism.interval) : DiskComparison.intervalContext ⟶ diskContext :=
  diskInclusion.map (evaluation t)

lemma active_evaluation (t : Topology.Prism.interval) : Active (lookAt t) :=
  (atlasInclusion diskAtlas_decomposable).active (activeEval t)

lemma through_noReflections (t : Topology.Prism.interval) : NoReflections (lookAt t) :=
  noReflectionsUp _ _

abbrev reflectDisk : diskContext ⟶ diskContext :=
  SurfaceContexts.placement disk_decomposable disk_decomposable diskReflection.reflection

lemma active_flip : Active reflectDisk :=
  SurfaceContexts.active_placement _ _ _

lemma stack_noReflections : NoReflections diskOperations.m :=
  noReflectionsUp diskAtlas_decomposable diskMarking.m

lemma mapsTo_uniqueSlot (a : PlacedLabels h diskContext) (i : a.s.Pos) :
    slotMap a.f i = some singleSlot :=
  (ping a i).trans (congrArg some (Subsingleton.elim (α := Fin 1) ..))

abbrev diskEmbedding (a : PlacedLabels h diskContext) (i : a.s.Pos) :
    FiberEmbedding disk.surface disk.surface :=
  (SurfaceContexts.embeddingFamily a.f (mapsTo_uniqueSlot a i)).embedding Topology.Prism.unit.point

lemma diskEmbedding_flip (a : PlacedLabels h diskContext) (i : a.s.Pos) :
    (diskEmbedding a i).flip = signs a i :=
  ((SurfaceContexts.embeddingFamily _ (mapsTo_uniqueSlot a i)).bit _).trans
    (signs_eq a (mapsTo_uniqueSlot a i)).symm

end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

open SurfaceContexts

abbrev WordSites (h : PhaseMode) := ∀ u : Word h, Fin u.n → disk.surface.X

def locus (v : WordSites h) (a : PlacedLabels h diskContext)
    {n : ℕ} (r : OrderedBlocks a.s.shape n) : Fin n → disk.surface.X :=
  r.fill fun i j => (diskEmbedding a i).base (v (a.s.w i) j)

abbrev points (v : WordSites h) (a : PlacedLabels h diskContext) :=
  locus v a a.s.orderedBlocks

lemma locus_pin (v : WordSites h) (a : PlacedLabels h diskContext)
    {n : ℕ} (r : OrderedBlocks a.s.shape n) (i j) :
    locus v a r (r.index i j) = (diskEmbedding a i).base (v (a.s.w i) j) :=
  OrderedBlocks.fill_pin ..

lemma look_wire (t : Topology.Prism.interval) :
    slotMap (lookAt t) (0 : Fin 1) = some singleSlot :=
  (TermContext.slotMap_some_iff (lookAt t).fiber _ _).mpr rfl

lemma intervalContext_zero (a : PlacedLabels h intervalContext) (i : a.s.Pos) :
    slotMap a.f i = some (0 : Fin 1) :=
  (ping a i).trans (congrArg some (Subsingleton.elim (α := Fin 1) ..))

lemma look_modelLaws (a : PlacedLabels h intervalContext) (t : Topology.Prism.interval)
    (i : a.s.Pos) (z) :
    (diskEmbedding (a.push (active_evaluation t)) i).base z =
      (embeddingFamily a.f (intervalContext_zero a i)).base t z :=
  congrArg (fun b : EmbeddingFamily Topology.Prism.unit disk disk => b.base
      Topology.Prism.unit.point z) (embeddingFamily_comp_of_slotMap (intervalContext_zero a i) (look_wire t))

lemma continuous_points (v : WordSites h) (a : PlacedLabels h intervalContext) :
    Continuous (fun t (i : Fin a.s.width) => points v (a.push (active_evaluation t)) i) := by
  apply continuous_pi
  intro z
  obtain ⟨i, j, rfl⟩ := a.s.orderedBlocks.covers z
  suffices (fun t => points v (a.push (active_evaluation t)) (a.s.orderedBlocks.index i j)) =
      fun t => (embeddingFamily a.f (intervalContext_zero a i)).base t (v (a.s.w i) j) by
    rw [this]
    exact (embeddingFamily a.f (intervalContext_zero a i)).base_ct.comp
      (continuous_id.prodMk continuous_const)
  funext t; exact (locus_pin ..).trans (look_modelLaws ..)

lemma reflectDisk_singleSlot :
    slotMap reflectDisk singleSlot = some singleSlot :=
  (TermContext.slotMap_some_iff reflectDisk.fiber _ _).mpr rfl

lemma flipped_diskEmbedding (a : PlacedLabels h diskContext) (i : a.s.Pos) :
    diskEmbedding (a.push active_flip) i = (diskEmbedding a i).comp diskReflection.reflection :=
  congrArg (fun b : EmbeddingFamily Topology.Prism.unit disk disk => b.embedding
      Topology.Prism.unit.point)
    (embeddingFamily_comp_of_slotMap (mapsTo_uniqueSlot a i) reflectDisk_singleSlot)

lemma flipped_signs (a : PlacedLabels h diskContext) :
    signs (a.push active_flip) = fun i => !(signs a i) := by
  funext i
  rw [← diskEmbedding_flip, flipped_diskEmbedding]
  change ((_ : Bool) ^^ diskReflection.reflection.flip) = _
  rw [diskReflection.flip, diskEmbedding_flip, Bool.xor_true]

lemma flipped_points (v : WordSites h) (a : PlacedLabels h diskContext) :
    points v (a.push active_flip) = diskReflection.reflection.base ∘ points v a := by
  funext z
  obtain ⟨i, j, rfl⟩ := a.s.orderedBlocks.covers z
  refine (locus_pin ..).trans ?_
  rw [flipped_diskEmbedding, Function.comp_apply, points, locus_pin]
  rfl

abbrev pairProjection (k : Fin 2) : pairContext ⟶ diskContext :=
  diskInclusion.map (AtlasContexts.pairProjection (A := diskAtlas) (fun _ => ()) k)

abbrev line : Fin 2 → DirectEmbedding disk disk :=
  AtlasContexts.spanLine (A := diskAtlas) (fun _ => ()) () diskPair

lemma pairProjection_wire (k : Fin 2) :
    slotMap (pairProjection k) k = some singleSlot :=
  (TermContext.slotMap_some_iff (pairProjection k).fiber _ _).mpr rfl

lemma stack_wire (k : Fin 2) :
    slotMap diskOperations.m k = some singleSlot :=
  (TermContext.slotMap_some_iff diskOperations.m.fiber _ _).mpr trivial

lemma line_embeddingFamily (k : Fin 2) :
    embeddingFamily diskOperations.m (stack_wire k) =
      EmbeddingFamily.fix Topology.Prism.unit (line k) := rfl

lemma pairProjection_embeddingFamily (k : Fin 2) :
    embeddingFamily (pairProjection k) (pairProjection_wire k) =
      EmbeddingFamily.refl Topology.Prism.unit disk := rfl

abbrev stack (a : PlacedLabels h pairContext) :=
  a.push diskOperations.stack

namespace Subconfiguration
variable {a : PlacedLabels h pairContext} {b : PlacedLabels h diskContext}

  {k : Fin 2} (p : Subconfiguration (pairProjection k) a b)

lemma wire_at_source (i : b.s.Pos) : slotMap a.f (p.indices.index i) = some k :=
  (ping a _).trans (congrArg some (hits (p.wire_at_location i)))

lemma pairProjection_diskEmbedding (i : b.s.Pos) :
    embeddingFamily a.f (p.wire_at_source i) = embeddingFamily b.f (mapsTo_uniqueSlot b i) := by
  refine Eq.trans ?_ ((embeddingFamily_congr p.comm (wire_comp (p.wire_at_source i) (pairProjection_wire k))
    (wire_comp (p.drop i) (mapsTo_uniqueSlot b i))).trans ?_)
  · rw [embeddingFamily_comp_of_slotMap (p.wire_at_source i) (pairProjection_wire k), pairProjection_embeddingFamily]
    exact (EmbeddingFamily.compose_refl (embeddingFamily a.f (p.wire_at_source i))).symm
  · rw [embeddingFamily_comp_of_slotMap (p.drop i) (mapsTo_uniqueSlot b i)]
    exact EmbeddingFamily.refl_compose (embeddingFamily _ (mapsTo_uniqueSlot b i))

lemma line_diskEmbedding (i : b.s.Pos) :
    diskEmbedding (stack a) (p.indices.index i) = (diskEmbedding b i).comp
      (line k).toFiberEmbedding := by
  refine (congrArg (fun b : EmbeddingFamily Topology.Prism.unit disk disk => b.embedding
        Topology.Prism.unit.point)
    (embeddingFamily_comp_of_slotMap (p.wire_at_source i) (stack_wire k))).trans ?_
  rw [p.pairProjection_diskEmbedding, line_embeddingFamily]
  rfl

lemma locus_stack (v : WordSites h) {m n : ℕ}
    (r : OrderedBlocks a.s.shape m) (s : OrderedBlocks b.s.shape n) (z : Fin n) :
    locus v (stack a) r (p.indices.column r s z) =
      (line k).base (locus v b s z) := by
  obtain ⟨i, j, rfl⟩ := s.covers z
  rw [DiskWords.Subsequence.column_pin, locus_pin, locus_pin, p.line_diskEmbedding]
  have e : v (a.s.w (p.indices.index i)) (p.indices.slotEquiv i j) = v (b.s.w i) j := by
    refine (show ∀ u w : Word h, ∀ e : u = w, ∀ j,
      v u (Fin.cast (congrArg (fun w : Word h => w.n) e.symm) j) = v w j from ?_)
      _ _ (p.indices.word i) j
    rintro _ _ rfl; exact fun _ => rfl
  change (line k).base ((diskEmbedding b i).base (v (a.s.w _) _)) = _
  rw [e]

end Subconfiguration

lemma locus_stack {a : PlacedLabels h pairContext} {l r : PlacedLabels h diskContext}
    (p : Subconfiguration diskOperations.p a l) (q : Subconfiguration diskOperations.q a r)
    {m n k : ℕ} (s : OrderedBlocks l.s.shape m) (t : OrderedBlocks r.s.shape n)
    (u : OrderedBlocks a.s.shape k)
    (v : WordSites h) :
    locus v (stack a) u ∘ ((p.fork q diskOperations.cut).index s t u) =
      Fin.append (diskPair.l.base ∘ locus v l s) (diskPair.r.base ∘ locus v r t) := by
  funext z
  induction z using Fin.addCases

  · rw [Fin.append_left, Function.comp_apply, DiskWords.Partition.index_left]
    exact Subconfiguration.locus_stack (k := 0) p v u s _
  · rw [Fin.append_right, Function.comp_apply, DiskWords.Partition.index_right]
    exact Subconfiguration.locus_stack (k := 1) q v u t _

end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

def Direct (a : PlacedLabels h x) : Prop := signs a = a.s.direct

lemma Direct.label_eq {a : PlacedLabels h x} (m : Direct a) {b : LabelledWord h (Slot x)}
    (f : a.s.PlacedWordPattern a.s.direct (loc a) b) :
    label a = b := by
  rw [DiskComparison.label, m, nom_direct]
  exact (a.s.placedWordPattern _ _).agree f

lemma root_direct (s : DiskWords h) : Direct (.root s) :=
  root_signs s

lemma nil_direct : Direct ((PlacedLabels.root (DiskWords.nil h)).push diskOperations.active_unit) :=
  funext fun i => Fin.elim0 i

lemma Direct.stack {a : PlacedLabels h pairContext} (m : Direct a) :
    Direct (DiskComparison.stack a) :=
  (push_noReflections a diskOperations.stack stack_noReflections).trans m

def wordPlacement (u : Word h) : PlacedLabels h diskContext :=
  if e : u.n = 0 then (PlacedLabels.root (DiskWords.nil h)).push diskOperations.active_unit
  else PlacedLabels.root (DiskWords.one ⟨u, e⟩)

lemma wordPlacement_diskLabel :
    wordPlacement Word.nil = (PlacedLabels.root (DiskWords.nil h)).push
      diskOperations.active_unit :=
  dite_eq_left rfl

lemma wordPlacement_word (u : Word h) (h : u.n ≠ 0) :
    wordPlacement u = PlacedLabels.root (DiskWords.one ⟨u, h⟩) :=
  dite_eq_right h

lemma wordPlacement_direct (u : Word h) : Direct (wordPlacement u) := by
  unfold wordPlacement; split
  · exact nil_direct
  · exact root_direct _

def wordPattern (u : Word h) {V : Type} (v : V) :
    (wordPlacement u).s.PlacedWordPattern (wordPlacement u).s.direct (fun _ => v)
      (.point u v) := by
  by_cases e : u.n = 0
  · rw [diskLabel_n e, wordPlacement_diskLabel, LabelledWord.point_empty]
    exact DiskWords.emptyPattern _ _
  rw [wordPlacement_word u e]
  exact DiskWords.singletonPattern (h := h) ⟨u, e⟩ (fun _ => v)

lemma label_wordPlacement (u : Word h) (j : Slot diskContext) :
    label (wordPlacement u) = LabelledWord.point u j := by
  refine (wordPlacement_direct u).label_eq ?_
  rw [show loc (wordPlacement u) = fun _ => j from funext fun _ =>
    Subsingleton.elim (α := Fin 1) ..]
  exact wordPattern _ _

def coversWord (u : Word h) : (wordPlacement u).s.Full u :=
  (wordPattern u singleSlot).toWordPattern

lemma locus_wordPlacement (v : WordSites h) (u : Word h)
    (r : OrderedBlocks (wordPlacement u).s.shape u.n) :
    locus v (wordPlacement u) r = v u := by
  revert r
  by_cases e : u.n = 0
  · rw [diskLabel_n e]
    intro r; exact funext fun i => Fin.elim0 i
  rw [wordPlacement_word u e]
  let b : nonemptyWord h := ⟨u, e⟩
  let q := (DiskWords.singletonPattern b (fun _ => singleSlot)).toOrderedBlocks
  rintro r
  rw [Subsingleton.elim r q]
  funext z
  exact locus_pin v (PlacedLabels.root (DiskWords.one b)) q (0 : Fin 1) z

private lemma exists_active_concatenation (a b : PlacedLabels h diskContext) :
    ∃ t : diskTuple h (a.s.append b.s) ⟶ pairContext, Active t ∧
      t ≫ diskOperations.p = (a.s.inclLeft b.s).underlyingMap ≫ a.f ∧

      t ≫ diskOperations.q = (a.s.inclRight b.s).underlyingMap ≫ b.f :=
  graft rfl diskOperations.cut ((a.s.partition b.s).drop.complementary.post a.active b.active)

namespace PairedLabels
variable (u v : Word h)

def side : PlacedLabels h pairContext :=
  ⟨_, (exists_active_concatenation (wordPlacement u) (wordPlacement v)).choose,
      (exists_active_concatenation _ _).choose_spec.1⟩

def west : Subconfiguration diskOperations.p (side u v) (wordPlacement u) :=
  ⟨DiskWords.inclLeft _ _, (exists_active_concatenation _ _).choose_spec.2.1⟩

def east : Subconfiguration diskOperations.q (side u v) (wordPlacement v) :=
  ⟨DiskWords.inclRight _ _, (exists_active_concatenation _ _).choose_spec.2.2⟩

private abbrev pairedLabels := (wordPlacement u).s.append (wordPlacement v).s

lemma direct : Direct (side u v) := by
  change signs (side u v) = fun _ => false
  apply funext
  exact Fin.addCases
    (fun i => ((west u v).noReflections (noReflectionsProj diskOperations.cut.fst) i).trans
      (congrFun (wordPlacement_direct u) i))
    (fun i => ((east u v).noReflections (noReflectionsProj diskOperations.cut.snd) i).trans
      (congrFun (wordPlacement_direct v) i))

lemma west_loc :
    loc (side u v) ∘ ((wordPlacement u).s.inclLeft (wordPlacement v).s).index =
      fun _ => (0 : Fin 2) :=
  funext fun i => Option.some.inj
    ((ping (side u v) _).symm.trans (Subconfiguration.wire_at_source (k := 0) (west u v) i))

lemma east_loc :
    loc (side u v) ∘ ((wordPlacement u).s.inclRight (wordPlacement v).s).index =
      fun _ => (1 : Fin 2) :=
  funext fun i => Option.some.inj
    ((ping (side u v) _).symm.trans (Subconfiguration.wire_at_source (k := 1) (east u v) i))

def reflectionPalette : LabelledWord h (Slot pairContext) :=
  LabelledWord.append (.point u (0 : Fin 2)) (.point v (1 : Fin 2))

def fabric :
    (pairedLabels u v).PlacedWordPattern (pairedLabels u v).direct (loc (side u v))
      (reflectionPalette u v) := by
  refine DiskWords.appendPattern ?_ ?_
  · rw [west_loc]
    exact wordPattern _ _
  · rw [east_loc]
    exact wordPattern _ _

lemma label_side : label (side u v) = reflectionPalette u v :=
  (direct u v).label_eq (fabric u v)

def stackFull : (stack (side u v)).s.Full (u.append v) :=
  (fabric u v).toWordPattern

lemma locus_stack (w : WordSites h)
    (r : OrderedBlocks (stack (side u v)).s.shape (u.append v).n) :
    locus w (stack (side u v)) r =
      Fin.append (diskPair.l.base ∘ w u) (diskPair.r.base ∘ w v) := by
  have e := DiskComparison.locus_stack (west u v) (east u v)
    (coversWord u).toOrderedBlocks (coversWord v).toOrderedBlocks r w
  rw [locus_wordPlacement, locus_wordPlacement] at e
  funext z
  refine Eq.trans ?_ (congrFun e z)
  apply congrArg (locus w (stack (side u v)) r)
  exact (DiskWords.index_append (coversWord u).toOrderedBlocks (coversWord v).toOrderedBlocks r
      z).symm

end PairedLabels

lemma reflectionPalette_drum (u v : JetRealization.PhasedWord) :
    PairedLabels.reflectionPalette u v = reflectedDisk.double u v := by
  have e : slotMap reflectedDisk.p (0 : Fin 2) = some reflectedDisk.slot.default :=
    (AtlasContexts.wire_eq_some_iff_hits diskMarking.p _ _).mpr rfl
  have f : slotMap reflectedDisk.q (1 : Fin 2) = some reflectedDisk.slot.default :=
    (AtlasContexts.wire_eq_some_iff_hits diskMarking.q _ _).mpr rfl
  let L := SlotSystem.slots (ReflectionContexts diskReflections)
  have i := (L.loc_projects reflectedDisk.cut.fst _ _).mp e
  have j := (L.loc_projects reflectedDisk.cut.snd _ _).mp f
  exact congrArg₂ (fun a b : Slot reflectedDisk.two =>
    LabelledWord.append (.point u a) (.point v b)) i j

end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {X : SplitDiagram SurfaceContexts DGCat}

abbrev DiskRealization (R : PhasedCategories) (h : PhaseMode)
    (X : SplitDiagram SurfaceContexts DGCat) :=
  (X.obj diskContext).marked ⟶ (disk.SurfaceCategory R h).underlying.indexed

open unitInterval

abbrev realizationAtTime (K : DiskRealization R h X) (t : I) :=
  MarkedDG.strict (X.map (active_evaluation t)) ≫ K

abbrev objectAtTime (K : DiskRealization R h X) (a : (X.obj intervalContext).Obj)
    (t : I) : PhasedTangle (nil h disk.cylinder) :=
  (realizationAtTime K t).obj a

structure DiskCompatibility (L : WireTransport R h) (K : DiskRealization R h X) : Prop where
  ff : MarkedDG.QuasiFullyFaithful K
  pair : MarkedDG.strict (X.split diskOperations.cut) ≫
      (K ⊗ₘ K) ≫ (R.binaryOp (diskPair.two R h)).markedMap =
    MarkedDG.strict (X.map diskOperations.stack) ≫ K
  smoothMotion (a) : SmoothMotion (objectAtTime K a)
  via : MarkedDG.Comparison (realizationAtTime K 0) (realizationAtTime K 1)
    (fun a => ArrowUnit.ofIso (L _ (smoothMotion a)))
  flip : MarkedDG.strict (X.map active_flip) ≫ K =
    K ≫ (R.one (reflectOnDisk R h)).markedMap

def CommutesWithErasure (d : PhaseErasure R) {A B : SplitDiagram SurfaceContexts DGCat} (f : A ⟶ B)
    (K : DiskRealization R .lifted A) (K' : DiskRealization R .bare B) : Prop :=
  MarkedDG.strict (f.app diskContext) ≫ K' =
    K ≫ (d.forgetPhase (nil .lifted disk.cylinder)).markedMap

end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere
