import OAI.Geometry.Skein.CouponArray.DiagramCompression
import OAI.Geometry.Skein.CouponArray.HeightFlattening
import OAI.Geometry.Skein.CouponArray.PlanarProjection
import OAI.Geometry.Skein.CouponArray.RefiningDisks
import OAI.Geometry.Skein.TransverseSlice.Perturbation
import OAI.Topology.PrismDescent.Refinement

/-!
Small transverse perturbations and slot compression produce a resolution of the geometric coupon
diagram.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

namespace TransversePerturbation

open OAI.Geometry.Skein.TransverseSlice (AmbientShearIsotopy Shear FrameFamily)

def chamber : Set BoxCoordinates :=
  Metric.ball 0 1 ×ˢ Ioo (-1 : ℝ) 1

lemma chamber_open : IsOpen chamber :=
  Metric.isOpen_ball.prod isOpen_Ioo

lemma chamber_compact : IsCompact (closure chamber) := by
  apply (compact_court.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
    isClosed_closure
  exact closure_minimal (fun x m =>
    ⟨show ‖x.1‖ ≤ 1 from le_of_lt (by simpa using m.1), Ioo_subset_Icc_self m.2⟩)
    (compact_court.isClosed.prod isClosed_Icc)

variable {P : Topology.Prism} {v : P → DiagramData} {p : P} {x : BoxCoordinates}

lemma outside (h : DiagramFamily v) (e : x ∉ chamber) : TransverseAt (v p).wire x := by
  by_cases m : x.2 ∈ Ioo (-1 : ℝ) 1
  · have l : 1 ≤ ‖x.1‖ := le_of_not_gt fun k => e ⟨by simpa using k, m⟩
    exact TransverseSlice.Regular.off (fun n => n ((h.diagram p).side l))
  · exact VerticalSlice.regularHeight h (h.verticalSlice_end p m) (avoidsSlots_end _ m) x.1

variable {F : ℝ → Shear smoothPlane} {δ : ℝ}
variable (b : TransverseSlice.AmbientShearIsotopy smoothPlane chamber δ F)

def deformation : HeightHomotopy where
  mapAt t := ⟨(F t).rev, fun x => ((F t).smoothAt_rev x).smoothAt, (F t).base_rev⟩
  start := by
    have e : F 0 = TransverseSlice.Shear.identity smoothPlane := b.start 0
    change (F 0).rev = id
    rw [e, Shear.rev_identity]
  smoothAt x :=
    (b.smooth_rev ((0, x.1), x.2)).comp
      (((smoothAt_const (B := TangleCategory.Euclidean 0) 0).pair smoothAt_fst).pair smoothAt_snd)

lemma displacementBound : (deformation b).DisplacementBound δ := by
  have u (t) (x : BoxCoordinates) : |((F t).rev x).2 - x.2| < δ := by
    have k := b.displacementBound (0, t) ((F t).rev x)
    rw [comp_apply, Shear.right] at k
    rwa [abs_sub_comm]
  exact fun _ _ => u _ _

lemma admissibleDeformation (h : DiagramFamily v) (r : DeformationBound v δ) :
    (deformation b).AdmissibleDeformation v δ where
  diagramFamily := h
  displacementBound := displacementBound b
  deformationBound := r
  transverse q x c w :=
    (((h.diagram _).regular c).surjective w).comp (((F (time q).val).smoothAt_rev x).bij.2)

def slicewisePerturbation (v : P → DiagramData) (a : Topology.AffinePlot.Piece P.s) :
    TransverseSlice.FrameFamily smoothPlane where
  k := Module.finrank ℝ P.E
  P := (DiskDensity.tileCoords a).P
  ct := inferInstanceAs (SecondCountableTopology P.E)
  s := (DiskDensity.tileCoords a).s
  v := DiagramData.wire ∘ v ∘ (DiskDensity.tileCoords a).r

lemma finite_tests (h : DiagramFamily v) :
    ∃ S : Set (TransverseSlice.FrameFamily smoothPlane), S.Finite ∧
      ∀ δ F (b : TransverseSlice.AmbientShearIsotopy smoothPlane chamber δ F),
      (∀ s ∈ S, s.LocallyFiniteAfterShear chamber F) → DeformationBound v δ →
        (deformation b).FiniteSlicePerturbation v δ := by
  obtain ⟨_, s, n, cover⟩ := DiskDensity.plotFilter_cover h.regular
  refine ⟨_, s.image (slicewisePerturbation v), ?_⟩
  intro δ F b ready r
  have g := admissibleDeformation b h r
  have fresh {p x t} (e : t ≠ 0) (c : OutsideSlots (v p) x) :
      FiniteSlicesAt ((F t).push (v p).wire) ((F t).run x) := by
    obtain ⟨a, ha, m⟩ := cover p
    rw [← DiskDensity.tileCoords_eq m] at c ⊢
    exact ready _ (mem_image_of_mem _ ha) (p := p.val) m e
      (n a ha p.val m x c) (fun l => outside h l)
  refine ⟨g, fun q t => g.finiteSlices ?_⟩
  intro x c
  have k := fresh t (x := (F _).rev x) c
  rw [Shear.right] at k
  exact Or.inl k

lemma hasFiniteSlicePerturbations : HasFiniteSlicePerturbations := by
  intro I _ Q v hv
  choose S s k using fun i => finite_tests (hv i)
  filter_upwards [small_pos, eventually_all.mpr fun i => (hv i).deformationBound] with δ pos r
  let T := ⋃ i, S i
  have t : T.Finite := finite_iUnion s
  have : Finite T := t
  obtain ⟨N, m⟩ := (t.image FrameFamily.k).bddAbove
  have : T2Space smoothPlane.X := inferInstanceAs (T2Space Diagram.Plane)
  have : SecondCountableTopology smoothPlane.X :=
    inferInstanceAs (SecondCountableTopology Diagram.Plane)
  obtain ⟨F, b, g⟩ := TransverseSlice.ambient smoothPlane chamber_open chamber_compact pos
    (fun z : T => z.val) N (fun z => m (mem_image_of_mem _ z.property))
  exact ⟨_, fun i => k i δ F b (fun a ma => g ⟨a, mem_iUnion.mpr ⟨i, ma⟩⟩) (r i)⟩

end TransversePerturbation

lemma resolves_markedCriterion [Topology.PrismDescent.Descent] {K : Type} {ν : K → BoundaryPair}
    {atomic : Prop}
    (empty : atomic → IsEmpty K) (h : (MarkedCriterion atomic).Resolves ν) :
    Resolves atomic ν :=
  TransversePerturbation.hasFiniteSlicePerturbations.resolves empty h

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

/-! Compressed precomposition at each slot. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

open OAI.Topology.Prism

variable {P Q : Topology.Prism} {K : Type}

lemma compressionPath_body {x : BoxCoordinates} (h : x ∈ (CompressionPath.path 1).body) :
    x ∈ boxInterior := by
  rw [CompressionPath.path_one] at h
  have a := ((CompressionPath.half Diagram.Plane).mem_closedBall _).mp h.1
  have b := ((CompressionPath.half ℝ).mem_closedBall _).mp h.2
  change ‖x.1 - 0‖ ≤ 1/2 at a
  change ‖x.2 - 0‖ ≤ 1/2 at b
  rw [sub_zero] at a b
  exact ⟨a.trans_lt (by norm_num), b.trans_lt (by norm_num)⟩

lemma mul_body (r s : Diagram.BoxPlacement) (x : BoxCoordinates) :
    x ∈ (r*s).body ↔ r.productScale⁻¹.f x ∈ s.body :=
  ProductScale.body_mul r.productScale s.productScale x

lemma compressionPath_in {r : Diagram.BoxPlacement} {x : BoxCoordinates}
    (h : x ∈ (r * CompressionPath.path 1).body) :
    x ∈ r.core :=
  (r.mem_core x).mpr (compressionPath_body (x := r.productScale⁻¹.f x)
      ((mul_body r (CompressionPath.path 1) x).mp h))

lemma compressionPath_safe : (CompressionPath.path 1).Safe := by
  rw [CompressionPath.path_one, BoxPlacement.Safe, Homothety.lo_eq, Homothety.hi_eq]
  change -1 < (0 : ℝ) - 1/2 ∧ (0 : ℝ) + 1/2 < 1
  norm_num

lemma safe_mul {a : Diagram.BoxPlacement} (h : a.Safe) (b : Diagram.BoxPlacement) : (a*b).Safe :=
  ⟨h.1.trans_le (a.strip.nest_lo b.strip), (a.strip.nest_hi b.strip).trans_lt h.2⟩

lemma compressionPath_radius (t : P ⟶ Topology.Prism.interval) :
    Continuous (fun p => CompressionPath.radius (t p)) := by
  have d : Continuous (fun p => CompressionPath.path (t p)) :=
    Continuity.rect (CompressionPath.isPlot.reindex (piecewiseLinear t))
  unfold CompressionPath.radius
  exact Continuity.r.comp (Continuity.asScale.comp (Continuity.strip.comp d))

lemma eventually_le_add {S : Type} [TopologicalSpace S] {f g : S → ℝ} {s : S}
    (hf : Continuous f) (hg : Continuous g) (h : f s ≤ g s) :
    ∀ᶠ y in 𝓝 s, f y ≤ g y + 1/8 :=
  (hf.continuousAt.eventually_lt ((hg.add continuous_const).continuousAt)
    (h.trans_lt (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/8)))).mono fun _ => le_of_lt

lemma back_continuous {S : Type} [TopologicalSpace S] {r : S → Diagram.BoxPlacement}
    {x : S → BoxCoordinates}
    (h : Continuous r) (k : Continuous x) :
    Continuous (fun y => (r y).productScale⁻¹.f (x y)) :=
  Continuity.wf (a := fun y => (r y).productScale⁻¹) (Continuity.winv.comp (Continuity.warp.comp h))
    k

lemma back_height {r : P → Diagram.BoxPlacement} (h : Continuous r) :
    Continuous (fun y : P × BoxCoordinates => |((r y.1).productScale⁻¹.f y.2).2|) :=
  (back_continuous (r := fun y : P × BoxCoordinates => r y.1) (h.comp continuous_fst)
      continuous_snd).snd.abs

lemma eventually_le_add_prod {f : P → BoxCoordinates → ℝ} (hf : Continuous (uncurry f))
    {d : P → ℝ} (hd : Continuous d) {p : P} {x : BoxCoordinates} (h : f p x ≤ d p) :
    ∀ᶠ y in 𝓝 (p, x), f y.1 y.2 ≤ d y.1 + 1/8 :=
  eventually_le_add (s := (p, x)) hf (hd.comp continuous_fst) h

lemma eventually_le_height_bound {r : P → Diagram.BoxPlacement} (hr : Continuous r)
    {d : P → ℝ} (hd : Continuous d)
    {p : P} {x : BoxCoordinates} (h : |((r p).productScale⁻¹.f x).2| ≤ d p) :
    ∀ᶠ y in 𝓝 (p,x), |((r y.1).productScale⁻¹.f y.2).2| ≤ d y.1 + 1/8 :=
  eventually_le_add_prod (f := fun y z => |((r y).productScale⁻¹.f z).2|) (back_height hr) hd h

lemma compressionPath_near {r : P → Diagram.BoxPlacement} (hr : Continuous r)
    (t : P ⟶ Topology.Prism.interval) {p : P} {x : BoxCoordinates} (hx : x ∈
        (r p * CompressionPath.path (t p)).body) :
    ∀ᶠ y in 𝓝 (p,x), |((r y.1).productScale⁻¹.f y.2).2| ≤ CompressionPath.radius (t y.1) + 1/8 := by
  have g :=
    CompressionPath.height (t p) ((r p).productScale⁻¹.f x)
      ((mul_body (r p) (CompressionPath.path (t p)) x).mp hx)
  exact eventually_le_height_bound hr (compressionPath_radius t) g

structure SlotCompression (t : P ⟶ Topology.Prism.interval) (b : K → Diagram.BoundaryFamily P) where
  compression (i : K) : Compression t b i

namespace SlotCompression

variable {t : P ⟶ Topology.Prism.interval} {b : K → Diagram.BoundaryFamily P}
  (d : SlotCompression t b)

def pull (r : Q ⟶ P) : SlotCompression (r ≫ t) (fun i => (b i).pull r) :=
  ⟨fun i => (d.compression i).pull r⟩

abbrev substitutions (i) := (d.compression i).substitution

lemma same {i j} (k : j ∈ (d.substitutions i).used) : j = i :=
  (d.compression i).used.subset k

lemma apart : DisjointUses d.substitutions :=
  @fun _ _ _ h k => (d.same h).symm.trans (d.same k)

variable [Finite K] {c : Diagram.BoundaryFamily P} (z : Substitution b c)

abbrev compress := z.join d.substitutions d.apart

lemma used : (d.compress z).used = z.used := by
  ext i
  exact ⟨fun ⟨⟨_, h⟩, k⟩ => (d.same k).symm ▸ h, fun h => ⟨⟨i, h⟩, (d.compression i).mem⟩⟩

lemma zone (p : P) {i} (k : i ∈ (d.compress z).used) :
    (d.compress z).zone p k = z.zone p ((d.used z).subset k) * CompressionPath.path (t p) :=
  (z.zone_join d.substitutions d.apart p ((d.used z).subset k) (d.compression i).mem).trans
    (congrArg (_ * ·) ((d.compression i).zone ..))

lemma zero (e : ∀ p, t p = 0) : d.compress z = z := by
  have n : d.substitutions = Operation.var _ := funext fun i => (d.compression i).zero e
  exact ((congrArg (fun w : {w // DisjointUses w} => z.join w.val w.prop)
    (show (⟨d.substitutions, d.apart⟩ : {w // DisjointUses w}) =
      ⟨Operation.var _, disjointUses_var _⟩ from Subtype.ext n))).trans (z.sub_var)

lemma collared (s : GridResolution.Collared z ∨ ∀ p, t p = 1) :
    GridResolution.Collared (d.compress z) where
  safe p i h := by
    rw [d.zone]
    rcases s with s | e
    · exact safe_mul (s.safe ..) _
    · rw [e]
      exact BoxPlacement.safe_mul _ _ compressionPath_safe
  sep p i j h k x a b' := by
    rw [d.zone] at a b'
    rcases s with s | e
    · exact s.sep _ _ _ _ (BoxPlacement.nest _ _ a) (BoxPlacement.nest _ _ b')
    · rw [e] at a b'
      exact by_contra fun ne =>
        disjoint_left.mp (z.apart _ _ _ ne) (compressionPath_in a) (compressionPath_in b')
  near p i k x hx := by
    rw [d.zone] at hx
    have h := (d.used z).subset k
    have hr := Continuity.rect (z.zone_isPlot h)
    have a : ∀ᶠ y in 𝓝 (p, x), ∀ u,
        (z.applyTangles y.1 u).wire y.2 = (z.zone y.1 h).productScale.push (u i).wire y.2 := by
      rcases s with s | e
      · exact s.near _ _ _ (BoxPlacement.nest _ _ hx)
      · rw [e] at hx
        filter_upwards [(Continuity.isOpen_mem_boxCore (hr.comp continuous_fst) continuous_snd).mem_nhds
          (show x ∈ (z.zone p h).core from compressionPath_in hx)]
        exact fun y hy u => z.read y.1 u h y.2 hy
    filter_upwards [a, compressionPath_near hr t hx] with y r j u
    rw [d.zone, BoxPlacement.productScale_mul, ProductScale.push_mul]
    change ((z.join d.substitutions d.apart).applyTangles y.1 u).wire _ = _
    rw [Substitution.applyTangles_join, r, ProductScale.cancel]
    exact (d.compression i).inset y.1 u _ j

lemma compress_pull (r : Q ⟶ P) :
    (d.compress z).pull r = (d.pull r).compress (z.pull r) :=
  z.pull_sub d.substitutions d.apart r

end SlotCompression

variable {a : ArrayIdx} [Finite K] {c : SlotColors K}

namespace SlotColors

def compressionPath (c : SlotColors K) :
    SlotCompression (𝟙 Topology.Prism.interval) (c.constantColors Topology.Prism.interval) :=
  ⟨fun i => (hasConfigTransport.compress hasTangleFamilies _ _ i).some⟩

def compressionAt (c : SlotColors K) (t : P ⟶ Topology.Prism.interval) :
    SlotCompression t (c.constantColors P) :=
  c.compressionPath.pull t

def tighten (t : P ⟶ Topology.Prism.interval) (x : TermArray c.colors P a) :
    TermArray c.colors P a where
  layout := x.layout
  operation i := (c.compressionAt t).compress (substitution x i)
  disjointUses := OperationOps.disjointUses_sub x.disjointUses (c.compressionAt t).apart

lemma tighten_pull (t : P ⟶ Topology.Prism.interval) (x : TermArray c.colors P a) (r : Q ⟶ P) :
    (tighten t x).pull r = tighten (r ≫ t) (x.pull r) :=
  TermArray.ext _ _ rfl (funext fun i => (c.compressionAt t).compress_pull (substitution x i) r)

def path (x : TermArray c.colors P a) : TermArray c.colors (P.prod Topology.Prism.interval) a :=
  tighten (snd ..) (x.pull (fst ..))

lemma path_natural (x : TermArray c.colors P a) (r : Q ⟶ P) :
    (path x).pull (OAI.Topology.Prism.prodMap r (𝟙 Topology.Prism.interval)) = path (x.pull r) :=
  tighten_pull ..

lemma path_at (x : TermArray c.colors P a) (s : Topology.Prism.interval) :
    (path x).pull (onLeft P s) = tighten (const P s) x :=
  tighten_pull ..

lemma start (x : TermArray c.colors P a) :
    (path x).pull (onLeft P 0) = x := by
  rw [path_at]
  exact TermArray.ext _ _ rfl (funext fun i =>
    (c.compressionAt (const P 0)).zero (substitution x i) (fun _ => rfl))

lemma endpoint_mem_range (x : TermArray c.colors P a) :
    (path x).pull (onLeft P 1) ∈ range (fun w => (toSubstitutions c).on w) := by
  rw [path_at, toSubstitutions_range]
  exact fun i => (c.compressionAt (const P 1)).collared (substitution x i) (.inr fun _ => rfl)

lemma keep (x : TermArray c.colors P a) (h : x ∈ range (fun w => (toSubstitutions c).on w)) :
    path x ∈ range (fun w => (toSubstitutions c).on w) := by
  obtain ⟨w, rfl⟩ := h
  exact (toSubstitutions_range _).mpr fun i =>
    (c.compressionAt (snd ..)).collared _ (.inl (((toSubstitutions_realizesGrid w).pull (fst ..)).collared i))

open OAI.CategoryTheory.DG OAI.Topology.PrismDescent

lemma shrinks (c : SlotColors K) (a : ArrayIdx) :
    ShrinksIntoImage ((ArraySystem.select a).map (toSubstitutions c)) :=
  fun _ _ _ y => ⟨{
    T := Topology.Prism.interval
    s := 0
    t := 1
    deform i := path (y i)
    natural _ j r h := (path_natural (y j) r).trans (congrArg path h)
    start i := start (y i)
    finish i := endpoint_mem_range (y i)
    keep i := keep (y i)
  }⟩

theorem realizes [Descent] (c : SlotColors K) (a : ArrayIdx) :
    WeakEq ((ArraySystem.nat (toSubstitutions c)).app a) :=
  (homotopyFinal_prism.test ((ArraySystem.select a).map (toSubstitutions c))).mp
    (Descent.shrinking _ (fun _ => toSubstitutions_inj) (c.shrinks a))

end SlotColors

private theorem label_unique (i j : Cell (1, 1)) : i = j :=
  Subsingleton.elim (α := Fin 1 × Fin 1) i j

namespace Generator

omit [Finite K] in
def edge (k : K) (z : Substitution (c.constantColors P) (c.constantColors P k)) :
    TermArray c.colors P (1, 1) where
  layout := singleCellLayout (c.constantColors P k)
  operation i := label_unique (0, 0) i ▸
    (z : Substitution (c.constantColors P) (boundaries (singleCellLayout (c.constantColors P k)) (0, 0)))
  disjointUses := @fun _ _ _ _ _ => label_unique _ _

def lifted {x : Diagram.Boundary} (b : Diagram.Tangle x) (d : LittleDisk ℝ) : Diagram.Tangle x where
  toDiagramData := b.toDiagramData.rescaleHeight d
  regularData := b.regularData.rescaleHeight (fun _ _ => Homothety.smoothFamilyAt_const _)
  bot_eq := b.bot_eq
  top_eq := b.top_eq
  empty := by simp [DiagramData.rescaleHeight,b.empty]

variable (c) (k : K) (d : Height P)

def seed : SubstitutionData (c.constantColors P) (c.constantColors P k) where
  used := {k}
  boxPlacement p {_} _ := heightPlacement (d.get p)
  isPlot _ := BoxPlacement.valid.mpr ⟨.const _ P.cell _, d.pp⟩
  apart _ {_ _} h k ne := (ne ((mem_singleton_iff.mp h).trans
    (mem_singleton_iff.mp k).symm)).elim
  inputs := c.referenceFamily P
  output := {
    get p := lifted (c.sample k) (d.get p)
    isPlot := by
      apply DiagramFamily.valid.mpr
      filter_upwards [Continuity.isPlot_disk_iff.mp d.pp]
      exact fun _ m => (c.sample k).isRegularFamily.rescaleHeight m
  }
  read _ {_} h := by
    obtain rfl := mem_singleton_iff.mp h
    exact fun _ _ => rfl

def send : TermArray c.colors P (1, 1) := edge k (seed c k d).substitution

lemma sample_hit (p : P) :
    (seed c k d).substitution.applyTangles p c.sample =
      lifted (c.sample k) (d.get p) :=
  (seed c k d).hit p

lemma zone (p : P) :
    (seed c k d).substitution.zone p (i := k) rfl = heightPlacement (d.get p) :=
  (seed c k d).zone p rfl

lemma isVariable (r : Q ⟶ P) (e : ∀ q, d.get (r q) = 1) :
    ((send c k d).pull r).Variable k := by
  refine ⟨rfl, ?_⟩
  change ((seed c k d).substitution.pull r : Substitution (c.constantColors Q)
      (c.constantColors Q k)) =
    Substitution.select (c.constantColors Q) k rfl
  refine Substitution.ext rfl ?_ (fun q => ⟨c.sample, ?_⟩)
  · intro q i h u
    obtain rfl : i = k := h
    refine Eq.trans ?_ (Substitution.zone_select (c.constantColors Q) i rfl q u).symm
    rw [Substitution.zone_pull, zone, e, heightPlacement.one]
  · apply Tangle.ext
    refine Eq.trans ?_ (Substitution.applyTangles_select (c.constantColors Q) k rfl q c.sample).symm
    rw [Substitution.applyTangles_pull, sample_hit, e]
    exact congrArg Tangle.toWiredDiagram (Tangle.same (congrArg (· ∘ openCylinderVal)
      (show (lifted (c.sample k) 1).wire = (c.sample k).wire from ProductScale.push_one _)))

lemma realizes (p : P) (t : InteriorInterval) (e : d.get p = t.val) :
    Realizes (Generator.labeledDiagram c.boundaryPairs k t) (seed c k d).substitution p where
  labels {i g} h := by
    simp only [Generator.labeledDiagram] at h
    split at h
    · rename_i h'
      subst i
      obtain rfl := mem_singleton_iff.mp h
      exact ⟨rfl, by rw [zone, e]; rfl⟩
    · exact h.elim

  all {i} h := by
    obtain rfl : i = k := h
    simp [Generator.labeledDiagram]
  off a x h := by
    have hx := h k rfl
    rw [zone, e] at hx
    rw [(seed c k d).substitution.vanishesOutside p a c.sample h, sample_hit, e]
    exact collarWires_print (t.slot (c.boundaryPairs k)) (c.sample k) rfl x hx

lemma endpoint (r : Q ⟶ P) (d' : CouponArray.Inner Q)
    (e : ∀ q, d.get (r q) = d'.val.get q) :
    (send c k d).pull r =
      (toSubstitutions c).on ((generators c.boundaryPairs).elementaryDistinct k (n := 1) 0 d') := by
  symm
  refine (toSubstitutions_realizesGrid _).right ⟨?_, ?_⟩
  · intro q
    funext i j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [Subsingleton.elim (α := Fin 1) j 0]
      rfl
  · intro q i
    rw [label_unique i (0, 0)]
    change Realizes ((Generator.labeledGrid c.boundaryPairs k 0
          (InteriorInterval.get d' q)).labeledDiagram (0, 0))
      ((seed c k d).substitution.pull r : Substitution (c.constantColors Q) (c.constantColors Q k)) q
    rw [Generator.labeledGrid_labeledDiagram]
    exact (realizes c k d (r q) (InteriorInterval.get d' q) (e q)).pull (r := r)

theorem path :
    ∃ x : TermArray c.colors Topology.Prism.interval (1, 1),
      (x.pull (const unit 0)).Variable k ∧
      x.pull (const unit 1) = (toSubstitutions c).on ((generators c.boundaryPairs).center k) :=
  let d : Height Topology.Prism.interval := ⟨_, CompressionPath.valid ℝ⟩
  ⟨send c k d,
    isVariable c k d _ (fun _ => CompressionPath.interpolatedDisk_zero ℝ),
    endpoint c k d _ (Inner.middle _) (fun _ => CompressionPath.interpolatedDisk_one ℝ)⟩

end Generator

def couponResolution [Topology.PrismDescent.Descent] (c : SlotColors K)
    (g : CouponGrid (generators c.boundaryPairs)) :
    CouponResolution gridOperations c.colors where
  X := gridDiagram c.boundaryPairs
  elementaryCoupons := generators c.boundaryPairs
  gridResolution := g
  termArray := toSubstitutions c
  charge w := (toSubstitutions_realizesGrid w).charge
  realizes := c.realizes
  path := Generator.path c

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

attribute [local instance] Topology.PrismDescent.descent
open _root_.OAI.Geometry.Skein.CouponArray.Diagram

variable {K : Type}

theorem resolution {ν : K → BoundaryPair} {atomic : Prop}
    (e : atomic → IsEmpty K) : Resolves atomic ν :=
  resolves_markedCriterion e (markedCriterion_works e)

def generatorGrid (ν : K → BoundaryPair) :
    CouponGrid (generators ν) :=
  (resolution (fun e : False => e.elim)).generatorGrid

def atomicGrid :
    AtomicGrid gridOperations separatedEnds :=
  (resolution (ν := emptyColors) (atomic := True) (fun _ => inferInstance)).atomicGrid

lemma has_couponResolution [Finite K] (c : K → EdgeColor Topology.Prism.unit) :
    Nonempty (CouponResolution gridOperations c) := by
  choose d h using fun i => (BoundaryFamily.equiv _).surjective (c i)
  have t : SlotColors.colors d = c := funext h
  rw [← t]
  exact ⟨couponResolution d (generatorGrid _)⟩

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
