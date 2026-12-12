import OAI.Geometry.ExoticSphere.Diagram.CorrectionLinks
import OAI.Geometry.ExoticSphere.Disk.BarrelCharts
import OAI.Geometry.ExoticSphere.Disk.StrandExchange
import OAI.Geometry.ExoticSphere.Disk.WindingNumber
import OAI.Geometry.Skein.FramedCurve.AmbientIsotopy

/-!
Trivializations near compact sets describe the transfer of a local phase and its weight into a disk
slot.
-/

/-! Weighted phase line and support-local trivialization. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting

open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Writhe.CompactTrivialization (L : Line Z) (u : Z → Circle) :=
  L.IsSection u ∧ u =ᶠ[cocompact Z] 1

lemma Writhe.CompactTrivialization.mul {L R : Line Z} {u v}
    (p : Writhe.CompactTrivialization L u) (q : Writhe.CompactTrivialization R v) :
      Writhe.CompactTrivialization (L*R) (u*v) :=
  ⟨p.1.mul q.1, by simpa using p.2.mul q.2⟩

variable [T2Space Z]

lemma Writhe.compactTrivialization_fill {f : Y → Z} (emb : IsOpenEmbedding f) {L : Line Z} {u}
    (p : Writhe.CompactTrivialization (L.pull f) u) (off : ∀ z ∉ range f, L.val z = 1) :
    ∃ v, Writhe.CompactTrivialization L v ∧ v ∘ f = u ∧ v =ᶠ[𝓝ˢ (range f)ᶜ] 1 := by
  classical
  let v := Function.extend f u 1
  have vu : v ∘ f = u := funext (emb.injective.extend_apply u 1)
  obtain ⟨K, k, h⟩ := mem_cocompact.mp p.2
  have ov : EqOn v 1 (f '' K)ᶜ := by
    intro z m
    by_cases mz : z ∈ range f
    · obtain ⟨y, rfl⟩ := mz
      exact (congrFun vu y).trans (h (fun my => m ⟨_, my, rfl⟩))
    exact extend_apply' u (1 : Z → Circle) z mz
  have c := k.image emb.continuous
  have w : v =ᶠ[𝓝ˢ (range f)ᶜ] 1 :=
    mem_of_superset (c.isClosed.isOpen_compl.mem_nhdsSet.mpr
      (compl_subset_compl.mpr (image_subset_range ..))) ov
  refine ⟨v, ⟨fun z => ?_, mem_of_superset c.compl_mem_cocompact ov⟩, vu, w⟩
  by_cases m : z ∈ range f
  · have q : L.SectionOn v (range f) := (Line.pull_has_iff emb.isEmbedding ..).mp (vu.symm ▸ p.1)
    exact (q z m).at_of_mem (emb.isOpen_range.mem_nhds m)
  have one : L.SectionAt 1 z := by
    rw [Line.SectionAt, Line.SectionWithinAt, Line.view_univ, off z m, map_one]
  have e := w.filter_mono (nhds_le_nhdsSet (show z ∈ (range f)ᶜ from m))
  exact one.congr (nhdsWithin_le_nhds e) e.eq_of_nhds

lemma Writhe.compactTrivialization_patch [T2Space Y] {f : Y → Z} (emb : IsOpenEmbedding f)
    (van : Subsingleton (Hc Y 2)) {L : Line Z} (bun : L.LocallyTrivial) (sm : L.CompactlySupported)
    (off : ∀ᶠ z in 𝓝ˢ (range f)ᶜ, L.val z = 1) :
    ∃ u, Writhe.CompactTrivialization L u ∧ u =ᶠ[𝓝ˢ (range f)ᶜ] 1 := by
  have pull : (L.pull f).CompactlySupported := by
    obtain ⟨K, k, h⟩ := mem_cocompact.mp sm
    let S := interior {z | L.val z = 1}
    have sub : K \ S ⊆ range f := fun z m => not_not.mp fun c =>
      m.2 (mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet c off))
    have c : IsCompact (f ⁻¹' (K \ S)) :=
      emb.isEmbedding.isInducing.isCompact_preimage' (k.diff isOpen_interior) sub
    refine mem_of_superset c.compl_mem_cocompact fun y m => ?_
    apply Line.pull_val_zero emb.continuous
    by_cases n : f y ∈ S
    · exact show f y ∈ {z | L.val z = 1} from interior_subset n
    exact h (fun hy => m ⟨hy, n⟩)
  obtain ⟨v, p⟩ := lineClass_eq_zero.mp (van.allEq
    (lineClass _ (bun.pull emb.continuous) pull) _)
  obtain ⟨u, q, _, e⟩ := Writhe.compactTrivialization_fill emb p (fun z m =>
    (off.filter_mono (nhds_le_nhdsSet (show z ∈ (range f)ᶜ from m))).self_of_nhds)
  exact ⟨u, q, e⟩

variable {M : OpenManifold 3}

def Writhe.phaseBundle (m : ColoredLink M) : Line M.X :=
  phaseLine M m.blue * (phaseLine M m.red * phaseLine M m.red)

abbrev Writhe.Phase (m : ColoredLink M) := Writhe.CompactTrivialization (Writhe.phaseBundle m)

lemma Writhe.phaseBundle_pic [T2Space M.X] (m : ColoredLink M) :
    IsLineClass (Writhe.phaseBundle m) m.charge :=
  m.compactFramingBlue.pic.mul (m.compactFramingRed.pic.mul m.compactFramingRed.pic)

lemma Writhe.phase_iff [T2Space M.X] (m : ColoredLink M) : m.charge = 0 ↔ ∃ u, Writhe.Phase m u :=
  (Writhe.phaseBundle_pic m).eq_zero

lemma Writhe.phaseBundle_union (m n : ColoredLink M) (d) :
    Writhe.phaseBundle (m.union n d) = Writhe.phaseBundle m * Writhe.phaseBundle n := by
  simp only [Writhe.phaseBundle, ColoredLink.union,
    m.compactFramingBlue.normalMap_add n.compactFramingBlue (ColoredLink.sep_blue d),
    m.compactFramingRed.normalMap_add n.compactFramingRed (ColoredLink.sep_red d)]
  ac_rfl

variable {m n : ColoredLink M} {x : M.X} {u : M.X → Circle}

lemma Writhe.phaseBundle_eq (b : m.blue =ᶠ[𝓝 x] n.blue) (r : m.red =ᶠ[𝓝 x] n.red) :
    Line.view univ x (Writhe.phaseBundle m) = Line.view univ x (Writhe.phaseBundle n) := by
  simp only [Writhe.phaseBundle, map_mul, (m.compactFramingBlue.frameRegularity x).view_congr b,
    (m.compactFramingRed.frameRegularity x).view_congr r]

lemma Writhe.phaseBundle_off (off : x ∉ m.s) : Line.view univ x (Writhe.phaseBundle m) = 1 := by
  have b : x ∉ TangleCategory.support m.blue := mt Or.inl off
  have r : x ∉ TangleCategory.support m.red := mt Or.inr off
  simp only [Writhe.phaseBundle, map_mul, view_phaseLine_off b, view_phaseLine_off r, mul_one]

lemma Writhe.phaseBundle_blue (mx : x ∈ TangleCategory.support m.blue) :
    Line.view univ x (Writhe.phaseBundle m) = Line.view univ x (phaseLine M m.blue) := by
  simp only [Writhe.phaseBundle, map_mul, view_phaseLine_off
      (Set.disjoint_left.mp m.disjointSupports mx), mul_one]

lemma Writhe.phaseBundle_red (mx : x ∈ TangleCategory.support m.red) :
    Line.view univ x (Writhe.phaseBundle m) =
      Line.view univ x (phaseLine M m.red) * Line.view univ x (phaseLine M m.red) := by
  simp only [Writhe.phaseBundle, map_mul, view_phaseLine_off
      (Set.disjoint_left.mp m.disjointSupports.symm mx), one_mul]

open Barrel Skein.SeparatingCut.Phases

lemma Writhe.flag_tidy (m : ColoredLink M) : CompactFraming M (combinedFrame m) :=
  m.compactFramingBlue.add m.compactFramingRed m.disjointSupports

lemma Writhe.flag_s (m : ColoredLink M) : TangleCategory.support (combinedFrame m) = m.s :=
  supp_join m.disjointSupports

lemma Writhe.weight_red (mx : x ∈ TangleCategory.support m.red) : weight m x = 2 :=
  ite_eq_left mx

lemma Writhe.weight_blue (mx : x ∈ TangleCategory.support m.blue) : weight m x = 1 :=
  ite_eq_right (Set.disjoint_left.mp m.disjointSupports mx)

lemma Writhe.weight_local (mx : x ∈ m.s) :
    ∀ᶠ y in 𝓝[m.s] x, weight m y = weight m x := by
  rcases mx with b | r
  · have o :=
      (m.compactFramingRed.frameRegularity x).off (Set.disjoint_left.mp m.disjointSupports b)
    filter_upwards [nhdsWithin_le_nhds o] with y hy
    exact (ite_eq_right hy).trans (Writhe.weight_blue b).symm
  · have o :=
      (m.compactFramingBlue.frameRegularity x).off (Set.disjoint_left.mp m.disjointSupports.symm r)
    filter_upwards [nhdsWithin_le_nhds o, self_mem_nhdsWithin] with y hy s
    exact (Writhe.weight_red (s.resolve_left hy)).trans (Writhe.weight_red r).symm

lemma Writhe.phaseBundle_normal (mx : x ∈ m.s) {f} (h : EnhancedSewing.NormalEquation
      (combinedFrame m) x f) :
    (Writhe.phaseBundle m).SectionAt ((unitDirection ∘ f) ^ weight m x) x := by
  have p := ((Writhe.flag_tidy m).frameRegularity x).phase ((Writhe.flag_s m).symm ▸ mx) h
  unfold Line.SectionAt Line.SectionWithinAt at *

  rw [combinedFrame, m.compactFramingBlue.normalMap_add m.compactFramingRed m.disjointSupports,
      map_mul] at p
  rcases mx with b | r
  · rw [view_phaseLine_off (Set.disjoint_left.mp m.disjointSupports b), mul_one] at p
    rw [Writhe.weight_blue b, zpow_one, Writhe.phaseBundle_blue b, p]
  · rw [view_phaseLine_off (Set.disjoint_left.mp m.disjointSupports.symm r), one_mul] at p
    rw [Writhe.weight_red r, Writhe.phaseBundle_red r, map_zpow, p]
    norm_num [zpow_ofNat, sq]

lemma Writhe.Phase.off (p : Writhe.Phase m u) (h : x ∉ m.s) : ContinuousAt u x := by
  have q := p.1 x
  apply Line.at_one.mp
  unfold Line.SectionAt Line.SectionWithinAt at *
  rwa [map_one, ←Writhe.phaseBundle_off h]

lemma Writhe.Phase.normal (p : Writhe.Phase m u) (mx : x ∈ m.s)
    {f} (h : EnhancedSewing.NormalEquation (combinedFrame m) x f) :
    ContinuousAt (u / ((unitDirection ∘ f) ^ weight m x)) x := by
  simpa only [continuousWithinAt_univ] using ((p.1 x).continuous (Writhe.phaseBundle_normal mx h))

lemma Writhe.Phase.continuousOn (p : Writhe.Phase m u) : ContinuousOn u m.s := by
  intro x mx
  obtain ⟨f, h⟩ := ((Writhe.flag_tidy m).frameRegularity x).normal ((Writhe.flag_s m).symm ▸ mx)
  have e : u =ᶠ[𝓝[m.s] x] (u / ((unitDirection ∘ f) ^ weight m x)) := by
    filter_upwards [nhdsWithin_le_nhds h.2.1, self_mem_nhdsWithin] with y q s
    simp [q (show y ∈ TangleCategory.support (combinedFrame m) from (Writhe.flag_s m).symm ▸ s), unitDirection]
  exact (p.normal mx h).continuousWithinAt.congr_of_eventuallyEq e
    (e.self_of_nhdsWithin mx)

variable {X Y : Manifold.Collars.OrientedManifold 3} {m : ColoredLink X.toOpenManifold}
  {u : X.X → Circle}

lemma Writhe.phaseLine_pushforward (p : Manifold.Collars.OrientedEmbedding X Y) {w}
    (n : CompactFraming X.toOpenManifold w) :
    (phaseLine Y.toOpenManifold (pushFrame p w)).pull p.f = phaseLine X.toOpenManifold w := by
  have h := PushesFrame.canonical p w
  refine Line.eqOn_univ.mp fun x _ =>
    ((n.pushesFrame p).frameRegularity _).phaseLine_pull (placeHere p x).smoothAt
      (fun m => h.back'.symm ▸ (n.frameRegularity x).surjective (h.iff_mem.mpr m))
      (Eventually.of_forall (congrFun h.back'))

lemma Writhe.Phase.place (p : Writhe.Phase m u) (f : Manifold.Collars.OrientedEmbedding X Y) :
    ∃ v, Writhe.Phase (m.place f) v ∧ v ∘ f.f = u ∧ v =ᶠ[𝓝ˢ (range f.f)ᶜ] 1 := by
  apply Writhe.compactTrivialization_fill f.embedding
  · have c := f.embedding.continuous
    simpa only [Writhe.Phase, Writhe.phaseBundle, ColoredLink.place, Line.pull_mul c,
      Writhe.phaseLine_pushforward f m.compactFramingBlue, Writhe.phaseLine_pushforward f m.compactFramingRed] using p
  · intro y ny
    rw [← Line.view_univ]
    apply Writhe.phaseBundle_off
    rw [ColoredLink.place_s]
    exact fun h => ny (image_subset_range _ _ h)

lemma Writhe.box_hc : Subsingleton (Hc Manifold.Collars.planeCylinder.inside.X 2) := by
  let e : Band ≃ₜ ℝ := by
    have h : Band = Metric.ball (0:ℝ) 1 := by simp [Band, Real.ball_eq_Ioo]
    rw [h]
    exact (Hc.ball (0 : ℝ) 1 zero_lt_one).symm
  let d : Manifold.Collars.DiskPoint ≃ₜ Skein.Euclidean 2 :=
    (Hc.ball (0 : Skein.Euclidean 2) 1 zero_lt_one).symm
  exact vanish_homeo (d.prodCongr e) (vanish_vector (by
    simp [Module.finrank_prod, Skein.Euclidean]))

lemma Writhe.slot_transfer {m n : ColoredLink X.toOpenManifold} (c : Chart X.orientation)
    (out : Outside c.slot m n) :
    m.charge = n.charge ∧ ∀ {u}, Writhe.Phase m u → ∃ v, Writhe.Phase n v ∧ u =ᶠ[𝓝ˢ c.slotᶜ] v := by
  have pic := (Writhe.phaseBundle_pic n).div (Writhe.phaseBundle_pic m)
  obtain ⟨g, b, e⟩ :=
    Writhe.compactTrivialization_patch c.place.embedding Writhe.box_hc pic.locallyTrivial pic.tail
      (by
    rw [c.range_place]
    apply mem_nhdsSet_iff_forall.mpr
    intro x h
    filter_upwards [(out.1.filter_mono (nhds_le_nhdsSet h)).eventuallyEq_nhds,
      (out.2.filter_mono (nhds_le_nhdsSet h)).eventuallyEq_nhds] with y f r
    show Line.val _ _ = _
    rw [← Line.view_univ, map_div, Writhe.phaseBundle_eq f r, div_self'])

  rw [c.range_place] at e
  refine ⟨(sub_eq_zero.mp (pic.eq_zero.mpr ⟨_, b⟩)).symm, fun {u} p =>
    ⟨g*u,by simpa [Writhe.Phase] using b.mul p, ?_⟩⟩
  filter_upwards [e] with y h
  simp [h]

lemma Barrel.slot_wt {m n : ColoredLink X.toOpenManifold} (c : Chart X.orientation)
    (out : Outside c.slot m n) : m.charge = n.charge :=
  (Writhe.slot_transfer c out).1

end Disk

end

end OAI.Geometry.ExoticSphere

/-! ## Weighted framed writhe -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel

variable {X Y : Manifold.Collars.OrientedManifold 3}

def weightedWinding (X : Manifold.Collars.OrientedManifold 3) (m : ColoredLink X.toOpenManifold)
    (u : X.X → Circle) :=
  Writhe.winding X.orientation m.blue u + 2 * Writhe.winding X.orientation m.red u

def writhe (X : Manifold.Collars.OrientedManifold 3) (m : ColoredLink X.toOpenManifold) :=
  open Classical in if h : ∃ u, Phase m u then weightedWinding X m h.choose else 0

variable {m n : ColoredLink X.toOpenManifold} {u v : X.X → Circle}

lemma winding_localSwitch (cu : Continuous u) {p : CubeEmbedding X.orientation}
    (r : LocalSwitch p m n) :
    Writhe.winding X.orientation m.red u = Writhe.winding X.orientation n.red u := by
  have here (x) (h : x ∈ cube.center) : LocalDiffeoAt ambientSpace X.toOpenManifold p.f x :=
    (p.positive x (cube.sub h)).regular
  have conv : Convex ℝ cube.center :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).prod (convex_Ioo _ _)
  have c : ContinuousOn (u ∘ p.f) cube.center :=
    cu.comp_continuousOn fun x h => (here x h).continuous.continuousWithinAt
  obtain ⟨L, t, e⟩ := lift_convex conv c
  have : Nonempty ambientSpace.X := ⟨(0 : Solid)⟩
  let g := invFunOn p.f cube.center
  have gi : LeftInvOn g p.f cube.center :=
    (p.inj.mono cube.sub).leftInvOn_invFunOn
  apply winding_edit X.orientation m.compactFramingRed n.compactFramingRed cu
    (LocalDiffeoAt.isOpen_image _ cube.core_open here) r.outside (h := L ∘ g)
  · rintro _ ⟨x, m, rfl⟩
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, ← (here x m).map, tendsto_map'_iff, Function.comp_apply, gi m]
    exact (cube.core_open.continuousOn_iff.mp t m).tendsto.congr'
      (mem_of_superset (cube.core_open.mem_nhds m) fun _ h =>
        congrArg L (gi h).symm)
  · rintro _ ⟨x, m, rfl⟩
    simpa only [comp_apply, gi m] using e m

lemma winding_red (cu : Continuous u) (h : RedConnected X.orientation m n) :
    Writhe.winding X.orientation m.red u = Writhe.winding X.orientation n.red u := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
  | rel m n s =>
    cases s with
    | planar r | switch r =>
      obtain ⟨_, r, _⟩ := r
      exact winding_localSwitch cu r
    | reframe _ e =>
      exact winding_like X.orientation m.compactFramingRed n.compactFramingRed e cu.continuousOn
    | run h =>
      have mv : ColoredLink.Isotopic m n := by
        obtain ⟨t, a, b, c, _⟩ := h
        exact ⟨t, a, b, c⟩
      obtain ⟨p, hp, rfl⟩ := mv.ambientIsotopy
      change _ = Writhe.winding X.orientation (pushFrame (p 1) m.red) _
      rw [← winding_place (p 1) m.compactFramingRed cu.continuousOn (u := (u ∘ (p 1).f))
        (fun _ _ => rfl)]
      exact winding_homotopy X.orientation m.compactFramingRed
        ((cu.comp (hp.ct.comp continuous_swap)).continuousOn)
        (fun _ _ => by simp only [comp_apply, Prod.swap_prod_mk, hp.start]; rfl)
        (fun _ _ => rfl)

lemma winding_indep (S : RedCorrectionInvariant) (cu : Continuous u)
    {w v} (t : CompactFraming X.toOpenManifold w) (k : CompactFraming X.toOpenManifold v)
    (e : cohomologyClass X.toOpenManifold w = cohomologyClass X.toOpenManifold v) :
    Writhe.winding X.orientation w u = Writhe.winding X.orientation v u :=
  winding_red cu (S.red X.orientation (m := ColoredLink.redLink w t) (n := ColoredLink.redLink v k)
      rfl e)

lemma weightedWinding_gauge (S : RedCorrectionInvariant) (cu : Continuous u) (z : m.charge = 0) :
    weightedWinding X m u = 0 := by
  obtain ⟨v, t, e, h⟩ := S.exists_disjoint_representative (cohomologyClass X.toOpenManifold m.red)
    (finite_singleton (TangleCategory.support (combinedFrame m))) (by
      rintro _ rfl
      exact (flag_tidy m).closedCurve.curveSet)
  have d := (h _ rfl).symm
  have k :
      cohomologyClass X.toOpenManifold (combinedFrame m + v) =
        cohomologyClass X.toOpenManifold 0 := by
    rw [(flag_tidy m).cohomologyClass_add t d, combinedFrame,
        m.compactFramingBlue.cohomologyClass_add m.compactFramingRed m.disjointSupports, e,
      cohomologyClass_zero, add_assoc]
    exact z
  have eq := winding_indep S cu ((flag_tidy m).add t d) (.zero _) k
  rw [winding_zero, winding_add _ (flag_tidy m) t d cu.continuousOn,
    winding_indep S cu t m.compactFramingRed e, combinedFrame,
    winding_add _ m.compactFramingBlue m.compactFramingRed m.disjointSupports cu.continuousOn] at eq
  simpa [weightedWinding, two_mul, add_assoc] using eq

lemma weightedWinding_mul (cu : ContinuousOn u m.s) (cv : ContinuousOn v m.s) :
    weightedWinding X m (u*v) = weightedWinding X m u + weightedWinding X m v := by
  unfold weightedWinding
  rw [winding_mul _ m.compactFramingBlue (cu.mono subset_union_left)
      (cv.mono subset_union_left),
    winding_mul _ m.compactFramingRed (cu.mono subset_union_right) (cv.mono subset_union_right)]
  ring

lemma weightedWinding_congr (cu : ContinuousOn u m.s) (e : EqOn u v m.s) :
    weightedWinding X m u = weightedWinding X m v := by
  rw [weightedWinding, weightedWinding, winding_congr _ m.compactFramingBlue
      (cu.mono subset_union_left)
      (e.mono subset_union_left),
    winding_congr _ m.compactFramingRed (cu.mono subset_union_right) (e.mono subset_union_right)]

lemma weightedWinding_union {d} (ct : ContinuousOn u (m.union n d).s) :
    weightedWinding X (m.union n d) u = weightedWinding X m u + weightedWinding X n u := by
  unfold weightedWinding ColoredLink.union
  dsimp only
  rw [winding_add _ m.compactFramingBlue n.compactFramingBlue (ColoredLink.sep_blue d)
      (ct.mono (show TangleCategory.support (m.union n d).blue ⊆ _ from subset_union_left)),
    winding_add _ m.compactFramingRed n.compactFramingRed (ColoredLink.sep_red d)
      (ct.mono (show TangleCategory.support (m.union n d).red ⊆ _ from subset_union_right))]
  ring

lemma weightedWinding_place (f : Manifold.Collars.OrientedEmbedding X Y) {v : Y.X → Circle}
    (ct : ContinuousOn v (m.place f).s) (e : EqOn (v ∘ f.f) u m.s) :
    weightedWinding X m u = weightedWinding Y (m.place f) v := by
  rw [weightedWinding, weightedWinding,
    winding_place f m.compactFramingBlue (ct.mono (show TangleCategory.support (m.place f).blue ⊆ _ from subset_union_left))
      (e.mono subset_union_left),
    winding_place f m.compactFramingRed (ct.mono (show TangleCategory.support (m.place f).red ⊆ _ from subset_union_right))
      (e.mono subset_union_right)]
  rfl

lemma weightedWinding_empty (u : X.X → Circle) : weightedWinding X (ColoredLink.empty _) u = 0 := by
  simp [weightedWinding, ColoredLink.empty, ColoredLink.blueLink, winding_zero]

lemma writhe_eq (S : RedCorrectionInvariant) (p : Phase m u) :
    writhe X m = weightedWinding X m u := by
  have h : ∃ u, Phase m u := ⟨_, p⟩
  rw [writhe, dite_eq_left h]
  have c : Continuous (h.choose / u) := h.choose_spec.1.continuous p.1
  have e := weightedWinding_mul (m := m) c.continuousOn p.continuousOn
  rwa [weightedWinding_gauge S c ((phase_iff m).mpr h), div_mul_cancel, zero_add] at e

lemma writhe_nonzero (n : m.charge ≠ 0) : writhe X m = 0 :=
  dite_eq_right (mt (phase_iff m).mpr n)

lemma writhe_empty (S : RedCorrectionInvariant) (X : Manifold.Collars.OrientedManifold 3) :
    writhe X (ColoredLink.empty _) = 0 :=
  let ⟨_, p⟩ := (phase_iff (ColoredLink.empty X.toOpenManifold)).mp ColoredLink.charge_empty
  (writhe_eq S p).trans (weightedWinding_empty _)

lemma writhe_place (S : RedCorrectionInvariant) (f : Manifold.Collars.OrientedEmbedding X Y)
    (z : m.charge = 0) :
    writhe Y (m.place f) = writhe X m := by
  obtain ⟨u, p⟩ := (phase_iff m).mp z
  obtain ⟨v, q, e, _⟩ := p.place f
  rw [writhe_eq S p, writhe_eq S q]
  exact (weightedWinding_place f q.continuousOn (fun _ _ => congrFun e _)).symm

lemma writhe_move (S : RedCorrectionInvariant) (mov : ColoredLink.Isotopic m n) :
    writhe X m = writhe X n := by
  by_cases z : m.charge = 0
  · obtain ⟨p, _, rfl⟩ := mov.ambientIsotopy
    exact (writhe_place S (p 1) z).symm
  obtain ⟨t, rfl, rfl, r⟩ := mov
  have w : (t 0).charge = (t 1).charge := by
    have := locallyCompact X.toOpenManifold
    let a := cohomologyClass_path r.1 continuous_subtype_val (fun t => t.property) 0 1
    let b := cohomologyClass_path r.2 continuous_subtype_val (fun t => t.property) 0 1
    exact congrArg₂ (· + ·) a (congrArg₂ (· + ·) b b)
  rw [writhe_nonzero z, writhe_nonzero (w ▸ z)]

/-- Compact phase supported with the link. -/
def SupportedPhase (m : ColoredLink X.toOpenManifold) (A : Set X.X) :=
  m.s ⊆ A ∧ ∃ u, Phase m u ∧ EqOn u 1 Aᶜ

lemma localPhase_empty (X : Manifold.Collars.OrientedManifold 3) :
    SupportedPhase (ColoredLink.empty X.toOpenManifold) ∅ := by
  refine ⟨by simp [ColoredLink.empty,ColoredLink.blueLink_s, TangleCategory.support],
    1, ⟨?_, .rfl⟩, fun _ _ => rfl⟩
  simpa [phaseBundle, ColoredLink.empty, ColoredLink.blueLink, phaseLine_zero] using
    (Line.has_of (1 : X.X → Circle))

lemma localPhase_union (S : RedCorrectionInvariant) {A B} (p : SupportedPhase m A)
    (q : SupportedPhase n B) (sep : Disjoint A B) (d) :
    SupportedPhase (m.union n d) (A ∪ B) ∧
      writhe X (m.union n d) = writhe X m + writhe X n := by
  obtain ⟨ms, u, p, ep⟩ := p
  obtain ⟨ns, v, q, eq⟩ := q
  have h : Phase (m.union n d) (u * v) := by
    rw [Phase, phaseBundle_union]
    exact p.mul q
  constructor
  · refine ⟨?_, _, h, fun x hx => ?_⟩
    · rw [ColoredLink.union_s]
      exact union_subset_union ms ns
    · simp [ep (mt Or.inl hx), eq (mt Or.inr hx)]
  rw [writhe_eq S h, writhe_eq S p, writhe_eq S q, weightedWinding_union h.continuousOn]
  congr 1
  · symm
    exact weightedWinding_congr p.continuousOn (fun x hx => by
      simp [eq (Set.disjoint_left.mp sep (ms hx))])
  · symm
    exact weightedWinding_congr q.continuousOn (fun x hx => by
      simp [ep (Set.disjoint_left.mp sep.symm (ns hx))])

lemma writhe_pack (S : RedCorrectionInvariant) {J : Type} [Fintype J]
    {X : J → Manifold.Collars.OrientedManifold 3}
    (f : ∀ j, Manifold.Collars.OrientedEmbedding (X j) Y) (d)
    (m : ∀ j, ColoredLink (X j).toOpenManifold) (z : ∀ j, (m j).charge = 0) :
    writhe Y (ColoredLink.pack f d m) = ∑ j, writhe (X j) (m j) := by
  classical
  let n j := (m j).place (f j)
  have part (t : Finset J) :
      ∃ k : ColoredLink Y.toOpenManifold,
        k.blue = ∑ j ∈ t, (n j).blue ∧ k.red = ∑ j ∈ t, (n j).red ∧
        SupportedPhase k (⋃ j ∈ t, range (f j).f) ∧
        writhe Y k = ∑ j ∈ t, writhe (X j) (m j) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨ColoredLink.empty _,by
        simp only [Finset.sum_empty, Finset.notMem_empty, iUnion_of_empty,
          iUnion_empty, localPhase_empty, writhe_empty S]
        simp [ColoredLink.empty, ColoredLink.blueLink]⟩
    | @insert i t ni ih =>
      obtain ⟨k, b, r, p, e⟩ := ih
      obtain ⟨u, h⟩ := (phase_iff (m i)).mp (z i)
      obtain ⟨v, hv, _, off⟩ := h.place (f i)
      have q : SupportedPhase (n i) (range (f i).f) :=
        ⟨by unfold n; rw [ColoredLink.place_s]; exact image_subset_range ..,
          _, hv, subset_of_mem_nhdsSet off⟩

      have sep : Disjoint (range (f i).f) (⋃ j ∈ t, range (f j).f) := by
        simp only [disjoint_iUnion_right]
        intro j mj
        exact d (ne_of_mem_of_not_mem mj ni).symm
      have dis := sep.mono q.1 p.1
      obtain ⟨s, w⟩ := localPhase_union S q p sep dis
      rw [Finset.set_biUnion_insert, Finset.sum_insert ni, Finset.sum_insert ni,
        Finset.sum_insert ni]
      refine ⟨_, congrArg (_ + ·) b, congrArg (_ + ·) r, s, ?_⟩
      exact w.trans (congrArg₂ (· + ·) (writhe_place S (f i) (z i)) e)
  obtain ⟨k, b, r, _, e⟩ := part Finset.univ
  have eq : ColoredLink.pack f d m = k :=
    ColoredLink.ext ((ColoredLink.many_blue _).trans b.symm)
      ((ColoredLink.many_red _).trans r.symm)
  exact eq.symm ▸ e

/-- Power phase for computing jumps across local patches. -/
def weightedPhase (m : ColoredLink X.toOpenManifold) (u : X.X → Circle) (x : X.X) :=
  u x ^ weight m x

lemma weightedPhase_continuousOn (ct : ContinuousOn u m.s) :
    ContinuousOn (weightedPhase m u) m.s := by
  intro x mx
  refine ((ct.zpow (weight m x)) x mx).congr_of_eventuallyEq ?_ rfl
  exact (weight_local mx).mono fun _ e => congrArg (_ ^ ·) e

lemma weightedWinding_weightedPhase (ct : ContinuousOn u m.s) :
    weightedWinding X m u = Writhe.winding X.orientation (combinedFrame m) (weightedPhase m u) := by
  have a := weightedPhase_continuousOn ct
  have b : ContinuousOn (weightedPhase m u) (TangleCategory.support (combinedFrame m)) :=
    (flag_s m).symm ▸ a
  have r := ct.mono subset_union_right
  rw [combinedFrame, winding_add _ m.compactFramingBlue m.compactFramingRed m.disjointSupports b,
    weightedWinding, two_mul, ←winding_mul _ m.compactFramingRed r r]
  refine congrArg₂ (· + ·)
    (winding_congr _ m.compactFramingBlue (ct.mono subset_union_left) (fun x mx => ?_))
    (winding_congr _ m.compactFramingRed (r.mul r) (fun x mx => ?_))
  · simp [weightedPhase, weight_blue mx]
  · simp [weightedPhase, weight_red mx, zpow_ofNat, sq]

end Disk.Writhe

end

end OAI.Geometry.ExoticSphere
