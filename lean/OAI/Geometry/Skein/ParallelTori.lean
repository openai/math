import OAI.Geometry.Skein.CompactIsotopy
import OAI.Geometry.Skein.JetExtension
import OAI.Geometry.Skein.Khovanov.TwoCircles

/-!
Smooth motion of disjoint framed tori in a product neighborhood preserves their skein class.
-/

namespace OAI.Geometry.Skein.Isotopy

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein
noncomputable section

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace AmbientSpace M]
  {o : Manifold.ChartOrientation AmbientSpace M}

theorem inside_eq_interior (B : EmbeddedBall o) : B.inside = interior B.body := by
  refine le_antisymm (interior_maximal B.inside_sub B.inside_open) ?_
  intro x h
  obtain ⟨a, ha, rfl⟩ := interior_subset h
  have hi : Metric.closedBall 0 1 ∈ 𝓝 a := by
    filter_upwards [(continuousOn B.chart _ (B.disk_subset_source ha)).continuousAt
      (B.chart.open_source.mem_nhds (B.disk_subset_source ha)) (mem_interior_iff_mem_nhds.mp h),
      B.chart.open_source.mem_nhds (B.disk_subset_source ha)] with b hb hs
    obtain ⟨c, hc, h⟩ := hb
    rwa [← B.chart.injOn_source (B.disk_subset_source hc) hs h]
  have hz := mem_interior_iff_mem_nhds.mpr hi
  rw [interior_closedBall 0 one_ne_zero] at hz
  exact mem_image_of_mem _ hz

end

end OAI.Geometry.Skein.Isotopy

/-! ## Isotopy of labeled skeins -/

namespace OAI.Geometry.Skein.Isotopy

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein SeparatingCut
noncomputable section

open CompactFraming
namespace LabeledSkein
open Filling

variable {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X] [T2Space X]
variable (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations)

variable {o H} {n : ℕ} {l k : Fin n→FramedLink} {j : Fin n→Bidegree}

open scoped Classical in
def exteriorFraming (s : Skein.Diagram o l) : Framing X where
  frame := s.outside.indicator s.surface.frame
  locus := s.totalSupport
  support_subset := by
    rw [support_indicator]
    exact fun x i => .inl ⟨s.surface.frame_ne.mp i.2, i.1⟩
  isCompact_locus := s.totalSupport_compact

structure Diagram (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations) {n : ℕ}
    (j : Fin n→Bidegree) where
  link : Fin n→FramedLink
  skein : Skein.Diagram o link
  labels : H.Labels link j

abbrev framing (a : LabeledSkein.Diagram o H j) := exteriorFraming a.skein

def TransportsLabels (a b : LabeledSkein.Diagram o H j) (g : X→X) : Prop :=
  ∃f : (i : Fin _)→ LinkEquiv (a.link i) (b.link i),
    (∀i, g '' (a.skein.ball i).body = (b.skein.ball i).body) ∧
    (∀i, ∀x : ThreeSphere, g ((a.skein.ball i).chart x) = (b.skein.ball i).chart ((f i).map x)) ∧
    ∀i, b.labels i = H.reparam (f i) (j i) (a.labels i)

def IsotopyFamily (q : ℝ→LabeledSkein.Diagram o H j) : Prop :=
  ∀d : ℝ, ∃G, LocalMotion (framing ∘ q) d G ∧ ∀ᶠt in 𝓝 d,
    TransportsLabels (q d) (q t) (fun y => G (t, y))

open JetExtension
variable {s : Skein.Diagram o l} {t : Skein.Diagram o k}

omit [T2Space X] in
lemma pullsBack_pushDiff (s : Skein.Diagram o l) (e : SelfDiffeomorph X)
    (p : o.PreservesOrientation o e.toPartialDiffeomorph) :
    PullsBack (exteriorFraming s) (exteriorFraming (s.pushDiff e p)) e := by
  classical
  have h : (s.pushDiff e p).ballInteriors = e '' s.ballInteriors :=
    PuncturedSurface.push_ballInteriors _ _ p (subset_univ _)
  intro x
  have d : e x ∈ (s.pushDiff e p).outside ↔ x ∈ s.outside :=
    not_congr (by simp only [h, (show Injective (e : X→X) from e.injective).mem_set_image])
  unfold exteriorFraming
  dsimp only
  by_cases i : x ∈ s.outside
  · rw [indicator_of_mem (d.mpr i), indicator_of_mem i]
    exact ContinuousLinearMap.ext (s.surface.pushforward_frame_apply e.toPartialDiffeomorph trivial)
  rw [indicator_of_notMem (mt d.mp i), indicator_of_notMem i, ContinuousLinearMap.zero_comp]

omit [T2Space X] in
lemma exists_reparametrization {a b : LabeledSkein.Diagram o H j} {g : X→X}
    (r : TransportsLabels a b g) (e : SelfDiffeomorph X)
      (p : o.PreservesOrientation o e.toPartialDiffeomorph)
    (w : PullsBack (framing a) (framing b) e)
    (v : EqOn e g a.skein.totalSupport) :
    ∃f, Diagram.Reparametrizes f (a.skein.pushDiff e p) b.skein ∧
      ∀i, b.labels i = H.reparam (f i) (j i) (a.labels i) := by
  obtain ⟨f, h, q, d⟩ := r
  let s := a.skein.pushDiff e p
  let t := b.skein
  have m (i) : EqOn e g (a.skein.ball i).body :=
    v.mono (a.skein.ball_subset i)
  have u (i) : (s.ball i).body = (t.ball i).body :=
    (EmbeddedBall.place_body _ _ p (subset_univ _)).trans ((m i).image_eq.trans (h i))
  have l (i) : (s.ball i).inside = (t.ball i).inside := by
    rw [inside_eq_interior, u, ← inside_eq_interior]
  have z : s.outside = t.outside :=
    congrArg (fun x : Set X => xᶜ) (congrArg iUnion (funext l))
  refine ⟨f, ⟨fun i => ⟨u i, l i, fun x => ((m i) (x := (a.skein.ball i).chart x)
    ⟨_, Metric.sphere_subset_closedBall x.2, rfl⟩).trans (q i x)⟩, ?_⟩, d⟩

  intro y j
  obtain ⟨x, rfl⟩ := e.surjective y
  change e x ∈ s.outside at j
  have n : e x ∈ t.outside := z ▸ j
  have a : ((exteriorFraming s).frame _).comp _ = ((exteriorFraming t).frame _).comp _ :=
    (pullsBack_pushDiff a.skein e p x).trans (w x).symm
  simp only [exteriorFraming, indicator_of_mem j, indicator_of_mem n] at a
  exact ContinuousLinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := e.toPartialDiffeomorph.tangentIso (x := x) trivial |>.surjective v
    exact DFunLike.congr_fun a w

variable [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X]

lemma class_eq_of_isotopy {q : ℝ→LabeledSkein.Diagram o H j} (h : IsotopyFamily q) (d t : ℝ) :
    LasagnaModule.classOf (q d).skein (q d).labels =
    LasagnaModule.classOf (q t).skein (q t).labels := by
  suffices u : IsLocallyConstant (fun d => LasagnaModule.classOf (q d).skein (q d).labels)
    from u.apply_eq_of_preconnectedSpace ..
  apply IsLocallyConstant.iff_eventually_eq _ |>.mpr
  intro z
  obtain ⟨G, a, i⟩ := h z
  filter_upwards [exists_motion_near a o, i] with y k r
  obtain ⟨e, ⟨b⟩, p, n, v⟩ := k
  obtain ⟨f, m, d⟩ := exists_reparametrization r e p n v
  exact ((LasagnaModule.classOf_isotopy (q z).skein (q z).labels b p).trans
    ((LasagnaModule.classOf_reparametrize _ _ (q z).labels f m).trans
    (congrArg (LasagnaModule.classOf (q y).skein) (funext d).symm))).symm

end LabeledSkein

end

end OAI.Geometry.Skein.Isotopy

/-! ## Framed tori in a product neighborhood -/

namespace OAI.Geometry.Skein.Isotopy

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein SeparatingCut
noncomputable section

namespace ParallelTori

variable {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X]

abbrev NormalPlane := Euclidean 2

abbrev Frame := NormalPlane ≃L[ℝ] NormalPlane

abbrev TubeChart (X : Type) [TopologicalSpace X] [ChartedSpace AmbientSpace X] :=
  Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube X

structure FramedSlice (c : TubeChart X) where
  center : NormalPlane
  frame : Frame
  mem_source : ∀z : Torus, (z, center) ∈ c.source

namespace FramedSlice
variable {c : TubeChart X} (p : FramedSlice c)

abbrev param (z : Torus) := c (z, p.center)

def sheet := ((torusSlice p.center).pushforward c).changeFrame p.frame.symm

lemma support_eq_range :
 p.sheet.support = range p.param := by
 ext x
 constructor
 · rintro ⟨⟨z, t⟩, ⟨_, (rfl : t = p.center)⟩, rfl⟩
   exact ⟨z, rfl⟩
 · rintro ⟨z, rfl⟩
   exact ⟨(z, p.center), ⟨p.mem_source z, rfl⟩, rfl⟩

lemma isCompact_support : IsCompact p.sheet.support := by
 rw [p.support_eq_range]
 exact isCompact_range (continuous_iff_continuousAt.mpr fun z =>
   (c.continuousAt (p.mem_source z)).comp_of_eq (f := fun u => (u, p.center)) (continuousAt_id.prodMk continuousAt_const) rfl)

lemma frame_apply (z : Torus) (v : TubeModel) :
 p.sheet.frame (p.param z) (c.tangent (z, p.center) v) = p.frame.symm v.2 := by
 change p.frame.symm (((torusSlice p.center).pushforward c).frame (c (z, p.center)) _) = _
 rw [(torusSlice p.center).pushforward_frame_apply c (p.mem_source z)]
 simp [torusSlice]

lemma disjoint_support (t : FramedSlice c) (r : p.center ≠ t.center) :
    Disjoint p.sheet.support t.sheet.support := by
 rw [p.support_eq_range, t.support_eq_range, Set.disjoint_left]
 rintro _ ⟨x, rfl⟩ ⟨y, h⟩
 exact r (congrArg Prod.snd (c.injOn_source (p.mem_source x) (t.mem_source y) h.symm))

end FramedSlice

@[ext]
structure FramedPair (c : TubeChart X) where
  slice : Bool→ FramedSlice c
  centers_ne : (slice false).center ≠ (slice true).center

variable [T2Space X]
namespace FramedPair
variable {c : TubeChart X} (p : FramedPair c)

omit [T2Space X] in
lemma pairwise_disjoint :
    Pairwise (fun i j => Disjoint (p.slice i).sheet.support (p.slice j).sheet.support) := by
  rintro (_|_) (_|_) h <;> try contradiction
  · exact FramedSlice.disjoint_support _ _ p.centers_ne
  · exact (FramedSlice.disjoint_support _ _ p.centers_ne).symm

def sheet : FramedSubmanifold AmbientSpace X 2 := .union (fun i => (p.slice i).sheet)
  (fun i => (p.slice i).isCompact_support.isClosed) p.pairwise_disjoint

lemma support_eq_iUnion : p.sheet.support=⋃i, (p.slice i).sheet.support :=
 FramedSubmanifold.union_support ..

lemma frame_apply (i z v) :
    p.sheet.frame ((p.slice i).param z) (c.tangent (z, (p.slice i).center) v) =
    (p.slice i).frame.symm v.2 := by
 unfold sheet
 have r : (p.slice i).param z ∈ (p.slice i).sheet.support :=
   (p.slice i).support_eq_range.symm ▸ (show (p.slice i).param z ∈
       range (p.slice i).param from Set.mem_range_self z)
 exact (DFunLike.congr_fun (FramedSubmanifold.union_frame (fun j => (p.slice j).sheet) _ _ r)
     _).trans ((p.slice i).frame_apply z _)

lemma isCompact_support : IsCompact p.sheet.support := by
  rw [p.support_eq_iUnion]; exact isCompact_iUnion (fun _ => FramedSlice.isCompact_support _)

def diagram (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations) :
    LabeledSkein.Diagram o H (n := 0) 0 :=
 ⟨Diagram.vacuumLinks, Diagram.closedSheet o _ p.isCompact_support _, Diagram.vacuumVal H⟩

open LabeledSkein CompactFraming

def skeinClass (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations) :=
  LasagnaModule.classOf (p.diagram o H).skein (p.diagram o H).labels

lemma framing_diagram (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations) :
    (framing (p.diagram o H)).frame = p.sheet.frame ∧ (framing (p.diagram o H)).locus =
      p.sheet.support := by
  simp [framing, diagram, exteriorFraming, Diagram.closedSheet, PuncturedSurface.outside,
      PuncturedSurface.ballInteriors, Diagram.totalSupport, PuncturedSurface.exteriorSurface,
      PuncturedSurface.ballUnion]

lemma support_diagram (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations) :
    frameSupport (framing (p.diagram o H)) = p.sheet.support := by
 ext; rw [frameSupport, (framing_diagram p o H).1, mem_support]; exact p.sheet.frame_ne

end FramedPair

variable [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X]
variable {c : TubeChart X}

def normalTransport (q : ℝ→FramedPair c) (d : ℝ) (i : Bool) (t : ℝ) (u : NormalPlane) :
    NormalPlane :=
  ((q t).slice i).center+((q t).slice i).frame (((q d).slice i).frame.symm
      (u-((q d).slice i).center))

def transportSlice (q : ℝ→FramedPair c) (d : ℝ) (i : Bool) (p : ℝ×X) : X :=
  c ((c.symm p.2).1, normalTransport q d i p.1 (c.symm p.2).2)

open scoped Classical in
def transport (q : ℝ→FramedPair c) (d : ℝ) (p : ℝ×X) : X :=
  if p.2 ∈ ((q d).slice false).sheet.support then transportSlice q d false p else transportSlice q d
    true p

omit [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
omit [T2Space X] in
lemma transport_of_mem {q : ℝ→FramedPair c} (d t x i) (w : x ∈ ((q d).slice i).sheet.support) :
    transport q d (t, x) = transportSlice q d i (t, x) := by
 classical
 cases i
 · exact ite_eq_left w
 exact ite_eq_right (fun r => Set.disjoint_left.mp ((q d).pairwise_disjoint Bool.false_ne_true) r w)

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma transportSlice_param {q : ℝ→FramedPair c} (d t i z) :
    transportSlice q d i (t, ((q d).slice i).param z) = ((q t).slice i).param z := by
 simp only [transportSlice, FramedSlice.param, c.symm_apply_apply (((q d).slice i).mem_source z)]
 simp [normalTransport]

open LabeledSkein CompactFraming JetExtension

local notation "It" => 𝓘(ℝ,TorusModel)
local notation "Iu" => 𝓘(ℝ,TubeModel)
local notation "Ie" => 𝓘(ℝ,NormalPlane)

lemma normal_component {g : TorusTube→TorusTube} {f : NormalPlane→NormalPlane} {p}
   (h : MDifferentiableAt Iu Iu g p)
   (u : ContDiffAt ℝ ∞ f p.2)
   (v : (Prod.snd ∘ g) =ᶠ[𝓝 p] f ∘ Prod.snd)
   (z : TubeModel) :
    (mfderiv Iu Iu g p z).2 = fderiv ℝ f p.2 z.2 := by

 have i : MDifferentiable Iu Ie (Prod.snd : TorusTube → NormalPlane) := by
   change MDifferentiable 𝓘(ℝ, TorusModel×NormalPlane) _ _
   rw [modelWithCornersSelf_prod]; exact contMDiff_snd.mdifferentiable (n:=∞) (by simp)
 have j (x : TorusTube) : mfderiv Iu Ie (Prod.snd : TorusTube→NormalPlane) x =
     ContinuousLinearMap.snd ℝ TorusModel NormalPlane := by
   have w := mfderiv_snd (I := It) (I' := Ie) (x := x)
   rw [← modelWithCornersSelf_prod] at w; exact w
 have r := v.mfderiv_eq (I := Iu) (I' := Ie)
 rw [mfderiv_comp _ (i _) h, mfderiv_comp _ (u.contMDiffAt.mdifferentiableAt (by simp)) (i _),
   j, j, mfderiv_eq_fderiv] at r
 exact DFunLike.congr_fun r z

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma hasFDerivAt_normalTransport (q : ℝ→FramedPair c) (d t i x) :
 HasFDerivAt (normalTransport q d i t)
    (((q d).slice i).frame.symm.trans ((q t).slice i).frame :
        NormalPlane≃L[ℝ]NormalPlane).toContinuousLinearMap x := by
 unfold normalTransport
 let b := ((q d).slice i).frame.symm.trans ((q t).slice i).frame
 refine b.hasFDerivAt (x := x) |>.const_add (((q t).slice i).center-b
     (((q d).slice i).center)) |>.congr_of_eventuallyEq ?_
 apply EventuallyEq.of_eq
 funext z
 change _+b (z-_) = _
 rw [map_sub]
 abel

omit [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma transportSlice_frame (q : ℝ→FramedPair c) (d i t z) :
 let x := ((q d).slice i).param z
 ((q t).sheet.frame (transportSlice q d i (t, x))).comp
  (jacobian (fun y => transportSlice q d i (t, y)) x) = (q d).sheet.frame x := by
 let u := (q d).slice i; let w := (q t).slice i
 let p : TorusTube := (z, u.center)
 let n : TorusTube := (z, w.center)
 let g := fun y : TorusTube => ((y.1, normalTransport q d i t y.2) : TorusTube)
 have gh : g p = n := Prod.ext rfl (by simp [g, p, n, u, w, normalTransport])
 have h : ContDiff ℝ ∞ (normalTransport q d i t) :=
  contDiff_const.add ((w.frame).contDiff.comp ((u.frame).symm.contDiff.comp (contDiff_id.sub contDiff_const)))
 have a : MDifferentiableAt Iu Iu g p := by
  have y : ContMDiff ((It).prod Ie) ((It).prod Ie) ∞ g :=
    contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd)
  rw [← modelWithCornersSelf_prod] at y
  exact (y p).mdifferentiableAt (by simp)
 let S := c ∘ (g ∘ c.symm)
 have k : p ∈ c.source := u.mem_source z
 have m : c p ∈ c.target := c.mem_target k
 have r : g p ∈ c.source := gh.symm ▸ w.mem_source z
 have j : MDifferentiableAt (𝓡 4) (𝓡 4) S (c p) :=
   ((c.mdifferentiableAt (by simp) r).comp _ a).comp_of_eq _ (c.symm.mdifferentiableAt (by simp) m) (c.symm_apply_apply k)
 have e : S ∘ c=ᶠ[𝓝 p] c ∘ g :=
   Filter.eventuallyEq_of_mem (c.open_source.mem_nhds k)
    (fun y k => show c (g (c.symm (c y))) = c (g y) by rw[c.symm_apply_apply k])
 have hJ := e.mfderiv_eq (I := Iu) (I' := 𝓡 4)
 rw [mfderiv_comp _ j (c.mdifferentiableAt (by simp) k), mfderiv_comp _ (c.mdifferentiableAt (by simp) r) a] at hJ
 apply ContinuousLinearMap.ext
 intro v
 obtain ⟨v, rfl⟩ := (c.tangentIso k).surjective v
 change (q t).sheet.frame (S (c p))
  (((mfderiv (𝓡 4) (𝓡 4) S (c p)).comp (mfderiv Iu (𝓡 4) c p)) v) = (q d).sheet.frame (c p) (c.tangent p v)
 rw [hJ, show S (c p) = c n by simp only [S, comp_apply, c.symm_apply_apply k, gh]]
 change (q t).sheet.frame _ (c.tangent (g p) ((mfderiv Iu Iu g p) v)) = _
 rw[gh]
 have r : (q d).sheet.frame (c p) (c.tangent p v) = u.frame.symm v.2 := (q d).frame_apply ..
 have k : (q t).sheet.frame (c n) (c.tangent n (mfderiv Iu Iu g p v)) =
   w.frame.symm (mfderiv Iu Iu g p v).2 := (q t).frame_apply ..
 refine k.trans (.trans ?_ r.symm)
 rw [normal_component (f := normalTransport q d i t) a h.contDiffAt (EventuallyEq.rfl) v,
     (hasFDerivAt_normalTransport q d t i _).fderiv]
 exact w.frame.symm_apply_apply _

structure SmoothFamily (q : ℝ→FramedPair c) : Prop where
 smooth_center : ∀i, ContDiff ℝ ∞ (fun t => ((q t).slice i).center)
 smooth_frame : ∀i, ContDiff ℝ ∞ (fun t => (((q t).slice i).frame : NormalPlane →L[ℝ] NormalPlane))

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma eventually_smooth_transportSlice {q : ℝ→FramedPair c} (h : ParallelTori.SmoothFamily q)
    (d i z) :
    ∀ᶠx in 𝓝 (d, ((q d).slice i).param z), SmoothAt (transportSlice q d i) x := by
 let f := fun p : ℝ×TorusTube => ((p.2.1, normalTransport q d i p.1 p.2.2) : TorusTube)
 have a : ContDiff ℝ ∞ (fun p : ℝ×NormalPlane => normalTransport q d i p.1 p.2) :=
   ((h.smooth_center i).comp contDiff_fst).add (((h.smooth_frame i).comp contDiff_fst).clm_apply
     (((q d).slice i).frame.symm.contDiff.comp (contDiff_snd.sub contDiff_const)))
 have r : ContMDiff (TimeProductModel TubeModel) Iu ∞ f := by
   have b :
       ContMDiff (𝓘(ℝ, ℝ).prod Ie) Ie ∞ (fun p : ℝ×NormalPlane => normalTransport q d i p.1 p.2) :=

        ((h.smooth_center i).contMDiff.comp contMDiff_fst).add (((h.smooth_frame i).contMDiff.comp contMDiff_fst).clm_apply
        (((q d).slice i).frame.symm.contDiff.contMDiff.comp (contMDiff_snd.sub contMDiff_const)))
   have v : ContMDiff (𝓘(ℝ, ℝ).prod ((It).prod Ie)) ((It).prod Ie) ∞ f :=
      contMDiff_snd.fst.prodMk (b.comp (contMDiff_fst.prodMk contMDiff_snd.snd))
   rw [← modelWithCornersSelf_prod (F := NormalPlane)] at v
   exact v
 let p := (z, ((q d).slice i).center)
 have k : p ∈ c.source := ((q d).slice i).mem_source _
 let y := fun u : ℝ×X => (u.1, c.symm u.2)
 have m : ContMDiffAt (TimeProductModel AmbientSpace) (TimeProductModel TubeModel) ∞ y (d, c p) :=
   contMDiffAt_fst.prodMk ((c.symm.contMDiffAt (c.mem_target k)).comp (d, c p) (f := Prod.snd) contMDiffAt_snd)
 have j:f (y (d,c p))∈ c.source:=by rw[show f (y (d,c p))=p by simp only [y,f,c.symm_apply_apply k,normalTransport,ContinuousLinearEquiv.apply_symm_apply];abel_nf];exact k
 have a : ∀ᶠx in 𝓝 (d, c p), x.2 ∈ c.target :=
   (continuous_snd.tendsto _).eventually (c.open_target.eventually_mem (c.mem_target k))
 have b : ∀ᶠx in 𝓝 (d, c p), f (y x) ∈ c.source :=
   ((r.continuous.tendsto _).comp m.continuousAt).eventually (c.open_source.eventually_mem j)
 filter_upwards [a, b] with x u v
 have e : ContMDiffAt (TimeProductModel AmbientSpace) (TimeProductModel TubeModel) ∞ y x :=
   contMDiffAt_fst.prodMk ((c.symm.contMDiffAt u).comp x (f := Prod.snd) contMDiffAt_snd)
 exact (c.contMDiffAt v).comp (f := f ∘ y) x (r.contMDiffAt.comp x (f := y) e)

variable (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations)

omit [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
theorem isotopyFamily {q : ℝ→FramedPair c} (h : ParallelTori.SmoothFamily q) :
   IsotopyFamily (fun d => (q d).diagram o H) := by
 intro d
 refine ⟨transport q d, ⟨.of_forall ?_, ?_⟩, .of_forall
    (fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)⟩
 · intro t
   simp only [Function.comp_apply, FramedPair.support_diagram, FramedPair.support_eq_iUnion,
       image_iUnion]
   refine iUnion_congr (fun i => ?_)
   have e := (Set.EqOn.image_eq (fun x k => transport_of_mem d t x i k) :
    (fun y => transport q d (t, y)) '' _ = (fun y => transportSlice q d i (t, y)) '' ((q d).slice i).sheet.support)
   rw [e, FramedSlice.support_eq_range, FramedSlice.support_eq_range, ← Set.range_comp]
   exact congrArg range (funext (transportSlice_param d t i))
 intro x l
 rw [Function.comp_apply, (FramedPair.framing_diagram ..).2, FramedPair.support_eq_iUnion] at l
 obtain ⟨i, l⟩ := mem_iUnion.mp l
 rw [((q d).slice i).support_eq_range] at l
 obtain ⟨z, rfl⟩ := l
 let p := (q d).slice i
 let w := p.param z
 refine ⟨transportSlice q d i, ?_, ?_, ?_⟩
 · filter_upwards [c.open_target.mem_nhds (c.mem_target (p.mem_source z))] with y r
   simpa [transportSlice, normalTransport] using c.apply_symm_apply r
 · exact eventually_smooth_transportSlice h d i z
 have a := (Set.disjoint_left.mp ((q d).pairwise_disjoint (i := i) (j := not i) (by simp)) :
    ∀⦃x⦄, _→ _→False)
 have k:w∈p.sheet.support := by rw[p.support_eq_range]; exact ⟨z,rfl⟩
 let r : Set X := (((q d).slice (!i)).sheet.support)ᶜ
 have e : r∈𝓝 w := (FramedSlice.isCompact_support _).isClosed.isOpen_compl.mem_nhds (a k)
 filter_upwards [continuous_snd.continuousAt (x := (d, w)) e]
 rintro ⟨t, x⟩ n l
 change x ∈ r at n
 have m : x ∈ p.sheet.support := by
   change x ∈ (framing ((q d).diagram o H)).locus at l
   rw [(FramedPair.framing_diagram ..).2, FramedPair.support_eq_iUnion] at l
   obtain ⟨j, l⟩ := mem_iUnion.mp l
   rcases Bool.eq_or_eq_not j i with h|h
   · subst j; exact l
   exact (n (by subst j; exact l)).elim
 have b := transport_of_mem d t x i m
 refine ⟨b.symm, fun _ => ?_⟩
 change ((framing ((q t).diagram o H)).frame (transport q d (t, x))).comp _ =
   (framing ((q d).diagram o H)).frame x
 rw [b, (FramedPair.framing_diagram ..).1, (FramedPair.framing_diagram ..).1]
 obtain ⟨z', rfl⟩ := p.support_eq_range ▸ m
 exact transportSlice_frame q d i t z'

theorem skeinClass_eq_of_smoothFamily {q : ℝ→FramedPair c} (h : ParallelTori.SmoothFamily q)
    (d t : ℝ) :
    (q d).skeinClass o H = (q t).skeinClass o H :=
   class_eq_of_isotopy (isotopyFamily o H h) d t

end ParallelTori

end

end OAI.Geometry.Skein.Isotopy

namespace OAI.Geometry.Skein.Isotopy.ParallelTori

open scoped ContDiff _root_.Manifold _root_.Topology Function RealInnerProductSpace Matrix
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein SeparatingCut
noncomputable section

def frameOfDetNeZero (B : NormalPlane→L[ℝ]NormalPlane) (h : B.det ≠ 0) : Frame :=
  (LinearMap.equivOfIsUnitDet (f := B.toLinearMap)
      (isUnit_iff_ne_zero.mpr h)).toContinuousLinearEquiv

lemma coe_frameOfDetNeZero (B : NormalPlane→L[ℝ]NormalPlane) (h) :
    (frameOfDetNeZero B h : NormalPlane→L[ℝ]NormalPlane) = B :=
  ContinuousLinearMap.ext fun _x => LinearMap.equivOfIsUnitDet_apply ..

abbrev mix {V : Type} [AddCommGroup V] [Module ℝ V] (t : ℝ) (x y : V) := (1-t)•x+t•y

@[simp] lemma mix_zero {V : Type} [AddCommGroup V] [Module ℝ V] (x y : V) : mix 0 x y = x := by
  simp [mix]

@[simp] lemma mix_one {V : Type} [AddCommGroup V] [Module ℝ V] (x y : V) : mix 1 x y = y := by
  simp [mix]

abbrev FrameMatrix := Matrix (Fin 2) (Fin 2) ℝ

def mixedDet (A B : FrameMatrix) := (A+B).det-A.det-B.det

lemma det_mix (t : ℝ) (A B : FrameMatrix) :
    (mix t A B).det = (1-t)^2*A.det+t^2*B.det+((1-t)*t)*mixedDet A B := by
 simp [mixedDet, mix, Matrix.det_fin_two];ring

def rotateColumns (A : FrameMatrix) := !![A 0 1, -A 0 0; A 1 1, -A 1 0]

lemma exists_orthogonal_matrix_for_mixedDet (A B : FrameMatrix) :
   ∃C : FrameMatrix, C.det = A.det ∧ mixedDet A C = 0 ∧ 0 ≤ B.det*mixedDet B C := by
 have j :
     mixedDet A (rotateColumns A) = 0 ∧ mixedDet A (- rotateColumns A) = 0 ∧ (rotateColumns A).det =
       A.det ∧
   (- rotateColumns A).det = A.det ∧ mixedDet B (- rotateColumns A) = -mixedDet B (rotateColumns A) := by
    simp [mixedDet, rotateColumns, Matrix.det_fin_two]
    repeat' apply And.intro
    all_goals ring
 by_cases h : 0 ≤ B.det*mixedDet B (rotateColumns A)
 · exact ⟨_, j.2.2.1, j.1, h⟩
 · refine ⟨_, j.2.2.2.1, j.2.1, ?_⟩;rw[j.2.2.2.2, mul_neg];linarith

lemma det_mix_ne_zero {t : ℝ} (l : 0 ≤ t) (r : t ≤ 1) (A B : FrameMatrix)
    (h : 0 < A.det*B.det) (q : 0 ≤ A.det*mixedDet A B) :
    (mix t A B).det ≠ 0 := by
 have j : 0 < A.det^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul h.ne')
 have m : 0 < (1-t)^2*A.det^2+t^2*(A.det*B.det) := by
   by_cases d : t = 1
   · subst t;simpa
   exact add_pos_of_pos_of_nonneg
     (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm d))) j)
     (mul_nonneg (sq_nonneg _) h.le)
 apply right_ne_zero_of_mul (a := A.det)
 apply ne_of_gt
 rw [det_mix]
 linarith only [m, mul_nonneg (mul_nonneg (sub_nonneg.mpr r) l) q]

def matrixEquiv : (NormalPlane→L[ℝ]NormalPlane)≃ₗ[ℝ]FrameMatrix :=
  let v : Module.Basis (Fin 2) ℝ NormalPlane := (EuclideanSpace.basisFun ..).toBasis
  LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix v v)

lemma det_matrixEquiv (A : NormalPlane→L[ℝ]NormalPlane) : (matrixEquiv A).det = A.det :=
   LinearMap.det_toMatrix ((EuclideanSpace.basisFun ..).toBasis) A.toLinearMap

def SegmentInvertible (A C : Frame) :=
  ∀t : ℝ, t ∈ Icc (0 : ℝ) 1 → (mix t A.toContinuousLinearMap C.toContinuousLinearMap).det ≠ 0

lemma exists_common_frame (A B : Frame)
    (h : 0 < A.toContinuousLinearMap.det*B.toContinuousLinearMap.det) :
    ∃C : Frame, SegmentInvertible A C ∧ SegmentInvertible B C := by
 let a := A.toContinuousLinearMap
 let b := B.toContinuousLinearMap
 obtain ⟨W, j, k, l⟩ := exists_orthogonal_matrix_for_mixedDet (matrixEquiv a) (matrixEquiv b)
 have p : (matrixEquiv.symm W).det=a.det := by rw [← det_matrixEquiv (matrixEquiv.symm W),matrixEquiv.apply_symm_apply,j,det_matrixEquiv]
 have v : a.det ≠ 0 := left_ne_zero_of_mul h.ne'
 refine ⟨frameOfDetNeZero (matrixEquiv.symm W) (p.trans_ne v), fun t w => ?_, fun t w => ?_⟩
 · rw [coe_frameOfDetNeZero, ←det_matrixEquiv]; simp only [mix, map_add, map_smul, matrixEquiv.apply_symm_apply]
   exact det_mix_ne_zero w.1 w.2 _ _ (by rw[j, det_matrixEquiv, mul_self_pos];exact v)
     (by change 0 ≤ _*mixedDet (matrixEquiv a) W; rw[k, mul_zero])
 · rw [coe_frameOfDetNeZero, ←det_matrixEquiv]; simp only [mix, map_add, map_smul, matrixEquiv.apply_symm_apply]
   exact det_mix_ne_zero w.1 w.2 _ _ (by rw[j, det_matrixEquiv, det_matrixEquiv, mul_comm];exact h) l

lemma exists_small_common_direction {x y : NormalPlane} {r : ℝ} (a : 0 < r) :
    ∃z : NormalPlane, z ≠ 0 ∧ ‖z‖ ≤ r ∧ 0≤⟪x, z⟫ ∧ 0≤⟪y, z⟫ := by
  let f : NormalPlane→ₗ[ℝ]ℝ := (innerSL ℝ x).toLinearMap
  have h : ¬ Injective f := by
    intro q
    have b : 2 ≤ 1 := by simpa [NormalPlane,Euclidean] using LinearMap.finrank_le_finrank_of_injective q
    linarith
  obtain ⟨w, l, m⟩ : ∃w, f w = 0 ∧ w ≠ 0 := by
   contrapose! h; exact (LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (fun x k => h x k)))
  let z := (r/‖w‖)•w
  have e : 0 < ‖w‖ := norm_pos_iff.mpr m
  have v:‖z‖=r:=by rw [norm_smul,Real.norm_of_nonneg (div_nonneg a.le e.le),div_mul_cancel₀ _ e.ne']
  have j := norm_ne_zero_iff.mp (v.trans_ne a.ne')
  have g:⟪x,z⟫=0:= by change ⟪x,w⟫=0 at l; simp [z,real_inner_smul_right,l]
  by_cases p : 0≤⟪y, z⟫
  · exact ⟨z, j, v.le, g.ge, p⟩
  exact ⟨-z, by simp [*, (lt_of_not_ge p).le]⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X] {c : TubeChart X}

def separation (p : FramedPair c) := (p.slice false).center-(p.slice true).center

lemma mix_centers_ne {p w : FramedPair c} {t}
    (l : t ∈ Icc (0 : ℝ) 1)
    (j : 0≤⟪separation p, separation w⟫) :
    mix t (p.slice false).center (w.slice false).center ≠ mix t (p.slice true).center
      (w.slice true).center := by
 rcases l.2.eq_or_lt with r|r
 · subst t; simpa using w.centers_ne
 intro h
 unfold mix at h
 have m : (1-t)•separation p + t•separation w = 0 := by
  rw [separation, separation, smul_sub, smul_sub, sub_add_sub_comm, h, sub_self]
 have v : (1-t)*⟪separation p, separation p⟫+t*⟪separation p, separation w⟫=0 := by
   rw [←real_inner_smul_right, ←real_inner_smul_right, ← inner_add_right, m, inner_zero_right]
 exact (add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr r) (real_inner_self_pos.mpr (sub_ne_zero.mpr p.centers_ne)))
    (mul_nonneg l.1 j)).ne' v

variable [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X]
variable (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations)

def CentersIn (v : Set NormalPlane) (p : FramedPair c) := ∀i, (p.slice i).center ∈ v

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma pair_ext {p t : FramedPair c} (ha : ∀i, (p.slice i).center = (t.slice i).center)
    (hb : ∀i, (p.slice i).frame.toContinuousLinearMap = (t.slice i).frame.toContinuousLinearMap) :
    p = t := by
 apply FramedPair.ext;funext i
 cases w : p.slice i; cases z : t.slice i
 next a b _ a' b' _ =>
   have j := ha i;have k := hb i;rw[w, z] at j k; dsimp only at j k
   have : b = b' :=
     ContinuousLinearEquiv.ext (congrArg (fun f : NormalPlane→L[ℝ]NormalPlane => (f :
             NormalPlane→NormalPlane)) k)
   cases j;cases this;rfl

lemma skeinClass_eq_of_segmentInvertible {v : Set NormalPlane} (d : Convex ℝ v)
    (land : univ×ˢv ⊆ c.source)
    (p t : FramedPair c) (ps : CentersIn v p) (ts : CentersIn v t)
    (r : 0≤⟪separation p, separation t⟫)
    (h : ∀i, SegmentInvertible (p.slice i).frame (t.slice i).frame) : p.skeinClass o H =
      t.skeinClass o H := by
 let w := Real.smoothTransition
 have m(a) : w a ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg a, Real.smoothTransition.le_one a⟩
 let A(a)(i) := mix (w a) (p.slice i).center (t.slice i).center
 let B(a)(i) :=
   mix (w a) (p.slice i).frame.toContinuousLinearMap (t.slice i).frame.toContinuousLinearMap
 have f(a)(i) : A a i ∈ v :=
    d (ps i) (ts i) (sub_nonneg.mpr (m a).2) (m a).1 (by ring)
 let q : ℝ→FramedPair c := fun a => ⟨fun i => ⟨A a i, frameOfDetNeZero (B a i) (h i _ (m a)),
     fun _ => land ⟨mem_univ _, f a i⟩⟩, mix_centers_ne (m a) r⟩
 have a (t i) : ((q t).slice i).center = A t i := rfl
 have b (t i) : ((q t).slice i).frame.toContinuousLinearMap = B t i :=
   coe_frameOfDetNeZero _ (h i _ (m t))
 have j : ParallelTori.SmoothFamily q := by
   have g : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff
   constructor <;> intro i <;>
    simp only [a, b, A, B, mix] <;>
    exact ((contDiff_const.sub g).smul contDiff_const).add (g.smul contDiff_const)
 have g := skeinClass_eq_of_smoothFamily o H j 0 1
 rwa[pair_ext (p := q 0) (t := p) (by simp[a, A, w]) (by simp[b, B, w]),
     pair_ext (p:=q 1) (t:=t) (by simp[a,A,w]) (by simp[b,B,w])] at g

lemma skeinClass_eq_of_same_orientation {v : Set NormalPlane} (d : Convex ℝ v)
    (s : v∈𝓝 (0 : NormalPlane)) (land : univ×ˢv ⊆ c.source)
    (p t : FramedPair c) (ps : CentersIn v p) (ts : CentersIn v t)
    (h : ∀i, 0 < (p.slice i).frame.toContinuousLinearMap.det*(t.slice
          i).frame.toContinuousLinearMap.det) : p.skeinClass o H = t.skeinClass o H := by
 choose B j l using (fun i => exists_common_frame _ _ (h i))
 obtain ⟨r, pos, a⟩ := Metric.nhds_basis_closedBall.mem_iff.mp s
 obtain ⟨z, e, u, m, n⟩ := exists_small_common_direction (x := separation p) (y := separation t) pos
 let A : Bool→NormalPlane := fun i => if i then 0 else z
 have k (i) : A i ∈ v := a (by cases i <;> simp[A, u, pos.le, Metric.mem_closedBall])
 let w : FramedPair c := ⟨fun i => ⟨A i, B i, fun _ => land ⟨mem_univ _, k i⟩⟩, e⟩
 have D : separation w = z := sub_zero _
 rw [skeinClass_eq_of_segmentInvertible o H d land p w ps k (by rwa[D]) j,
     skeinClass_eq_of_segmentInvertible o H d land t w ts k (by rwa[D]) l]

end

end OAI.Geometry.Skein.Isotopy.ParallelTori
