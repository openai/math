import OAI.Geometry.ExoticSphere.SectorClosure
import OAI.Geometry.Manifold.LoopEnclosure

/-!
Localizing a pair of diagrams around the core loop reduces evaluation of their closure to a single
ball when the loop admits a chart enclosure.
-/

namespace OAI.Geometry.Skein.CoreLoop

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open BallSplitting SeparatingCut DiskReading SeparatingCut.Straightening BallSplitting.Substitution
  Sector Sector.Region Sector.Region.Filling
open Sector.Meridian.Transport Sector.Meridian Sector.Meridian.Arc
open scoped Sector.Meridian Sector.Meridian.Arc SeparatingCut.Straightening
variable {S : Ambient} {A : Region S} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {U : Arc} {x y : ℝ}
namespace Localization
section
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Y]
  [ChartedSpace P Y]
variable (d : Reparametrization.TimeChange x y) (f : Y→ℝ)

def reparametrize (G : ℝ × ℝ → ℝ) (f : Y→ℝ) :
    ℝ×Straightening.TimeSpace Y → Straightening.TimeSpace Y :=
  fun p => (G (p.1*f p.2.2, p.2.1), p.2.2)

abbrev forward : ℝ×Straightening.TimeSpace Y → Straightening.TimeSpace Y :=
  reparametrize (fun p => d.step p.1 p.2) f

abbrev inverse : ℝ×Straightening.TimeSpace Y → Straightening.TimeSpace Y :=
  reparametrize (fun p => (d.step p.1).inv p.2) f

omit [TopologicalSpace Y] in
lemma forward_zero : ∀ x : Straightening.TimeSpace Y, forward d f (0, x) = x :=
  fun x => by unfold forward reparametrize; simp [Reparametrization.TimeChange.step_zero]

omit [TopologicalSpace Y] in
lemma supported_forward {K : Set Y} (o : support f ⊆ K) :
    FixedOff (forward d f) (Icc x y ×ˢ K) := by
  intro z p s
  refine Prod.ext ?_ rfl
  by_cases h : z.2 ∈ K; exact (d.step _).fixed _ (fun i => p ⟨Ioo_subset_Icc_self i, h⟩)
  unfold forward reparametrize; simp only
  rw [show f z.2 = 0 from of_not_not (show z.2 ∉ support f from mt (fun p => o p) h), mul_zero,
      d.step_zero, Reparametrization.TimeChange.refl_apply]

variable (v : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞ f)
include v
lemma smooth_reparametrize (G : ℝ ×ℝ→ℝ) (p : ContDiff ℝ ∞ G) :
    ContMDiff (TimeProductModel (ℝ×P)) 𝓘(ℝ, ℝ×P) ∞ (reparametrize G f) := by
  have a :
      ContMDiff (TimeProductModel (ℝ×P)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ ×
          Straightening.TimeSpace Y => p.2.1) :=
    Straightening.TimeSpace.sm_fst.comp contMDiff_snd
  have b :
      ContMDiff (TimeProductModel (ℝ×P)) 𝓘(ℝ, P) ∞ (fun p : ℝ ×
          Straightening.TimeSpace Y => p.2.2) :=
    Straightening.TimeSpace.sm_snd.comp contMDiff_snd
  intro z; exact Straightening.TimeSpace.pair_sm (p.contMDiff.contMDiffAt.comp _ (((contMDiff_fst.mul (v.comp b)).contMDiffAt).prodMk_space (a z))) (b z)

lemma inverse_family (s) : FamilyInverse (ℝ×P) (forward d f) (inverse d f) s := {
  fg := fun _ => Prod.ext ((d.step _).diff.apply_symm_apply _) rfl
  gf := fun _ => Prod.ext ((d.step _).diff.symm_apply_apply _) rfl
  smooth := fun _ => smooth_reparametrize f v _ d.interpolate_joint _
  inverse_smooth := fun _ => smooth_reparametrize f v _ d.step_toOrdinary _ }

lemma pull_product (s z) (b : FrameField P Y) :
    FrameField.pull (ℝ×P) (forward d f ∘ Prod.mk s) (Straightening.TimeSpace.prod b) z =
      Straightening.TimeSpace.prod b z :=
  FrameField.pull_comp_pt b (Straightening.TimeSpace.sm_snd.contMDiffAt)
    ((inverse_family d f v s).diffeo.contMDiff.contMDiffAt (x := z))

end

-- Supplied compact support+ margin.
variable (D : PhasedBoundaryLink R) (T h) (U)
variable (M V : Set OpenSolidTorus) (f : OpenSolidTorus→ℝ)
variable (a : support f ⊆ V) (v : IsCompact V) (o : V ⊆ openTube R)
    (f' : ContMDiff 𝓘(ℝ, SolidTorusModel) 𝓘(ℝ, ℝ) ∞ f) (w : Icc x y ⊆ U.interiorInterval)
    (d : Reparametrization.TimeChange x y)

include w o in
lemma subset_open_cylinder : Icc x y ×ˢ V ⊆ U.interiorInterval ×ˢ openTube R := Set.prod_mono w o

include h in
lemma subset_chart_source : U.interiorInterval ×ˢ openTube R ⊆ (U.path T).source :=
  Set.prod_mono Ioo_subset_Icc_self (openTube_subset_closedTube R)|>.trans (U.path_source T h)

def ambientFamily :=
  onChart.toFamily (U.path T) (supported_forward d f a) (isCompact_Icc.prod v)
    ((subset_open_cylinder U V o w).trans (Localization.subset_chart_source T h U))
    (inverse_family d f f') (forward_zero d f)

lemma supported_in_window :
    ((ambientFamily T h U V f a v o f' w d).step 1).IsotopicIn (U.openSector T R) := by
  let k := ((subset_open_cylinder U V o w).trans (Localization.subset_chart_source T h U))
  have b :=
    SmoothFamily.isotopicIn (onChart.still (U.path T) (supported_forward d f a)
        (isCompact_Icc.prod v) k (inverse_family d f f') (forward_zero d f))
    (onChart.family_supported (U.path T) (supported_forward d f a) (isCompact_Icc.prod v) k (inverse_family d f f') (forward_zero d f))
  rw [AxisChart.floor_charts]
  exact b.mono (image_mono (subset_open_cylinder U V o w))

variable (s : ℝ) (m : PositiveDiffeomorph S)

def Realizes : Prop :=
  ∀ z ∈ (U.path T).source, m.f (U.path T z) = U.path T (forward d f (s, z)) ∧ forward d f (s, z) ∈
    (U.path T).source

lemma realizes_ambientFamily (s : ℝ) :
    Realizes T U f d s ((ambientFamily T h U V f a v o f' w d).step s) := by
  intro z i; exact ⟨onChart.family_apply _ _ _ _ _ _ i _, (supported_forward d f a).mapsTo (inverse_family d f f') s ((subset_open_cylinder U V o w).trans (Localization.subset_chart_source T h U)) i⟩

include f' in
lemma pull_profile (D : PhasedBoundaryLink R) (q : Realizes T U f d s m) {z}
    (b : z ∈ (U.path T).source) :
    FrameField.pull AmbientSpace m.f (D.torusSheet T).frame (U.path T z) = (D.torusSheet T).frame
      (U.path T z) := by

  let t := (inverse_family d f f' s).diffeo; let p := U.path T
  have e : (p.trans m.chart).tangent z = (t.toPartialDiffeomorph.trans p).tangent z :=
    tangent_congr _ _ (by
    filter_upwards [p.open_source.mem_nhds b] with y a; exact (q y a).1)
  erw [tangent_trans p m.chart ⟨b, trivial⟩, tangent_trans t.toPartialDiffeomorph p
      (show z ∈ _ from ⟨trivial, (q z b).2⟩)] at e
  have k := pull_product d f f' s z D.link.frame
  rw [FrameField.pull, Straightening.TimeSpace.prod_formula,
      Straightening.TimeSpace.prod_formula] at k
  ext i : 1; obtain ⟨i, rfl⟩ := (p.tangentIso b).surjective i
  calc
    _ = (D.torusSheet T).frame (U.path T (forward d f (s,z))) ((m.chart.tangent (U.path T z)).comp (p.tangent z) i) := by rw [← (q _ b).1]; rfl
    _ = D.link.frame z.2 i.2 := (congrArg _ (DFunLike.congr_fun e i)).trans ((D.read_angle T U (q z b).2 _).trans (DFunLike.congr_fun k i))
    _ = _ := (D.read_angle T U b _).symm

include f' in
lemma push_agrees_with_profile (F : Region.Filling (U.phasedSector T h D D))
    (h : m.SupportedIn (U.openSector T R)) (q : Realizes T U f d s m) {z}
    (b : z ∈ U.closedSector T R) (e : F.frame z = (D.torusSheet T).frame z) :
    (F.push m h).frame (m.f z) = (D.torusSheet T).frame (m.f z) := by
  rw [U.closedSector_eq_image T] at b; obtain ⟨y, b, rfl⟩ := b
  have u := U.path_source T ‹R < 1› b; have k := pull_profile T U f f' d s m D q u
  apply ContinuousLinearMap.ext; intro v; obtain ⟨i, rfl⟩ := (m.chart.tangentIso (x := U.path T y) (by trivial)).surjective v
  refine (F.sheet.pushforward_frame_apply m.chart (by trivial) i).trans ?_
  exact (DFunLike.congr_fun (e.trans k.symm) i)

end Localization

end

end OAI.Geometry.Skein.CoreLoop

/-! ## Compress witnesses for all weight and labels -/

namespace OAI.Geometry.Skein.CoreLoop

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open BallSplitting SeparatingCut DiskReading BallSplitting.Substitution Sector Sector.Region
  Sector.Region.Filling
open Sector.Meridian.Transport Sector.Meridian Sector.Meridian.Arc
open scoped Sector.Meridian Sector.Meridian.Arc SeparatingCut.Straightening
namespace Localization
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {U : Arc} {x y : ℝ}
variable {D : PhasedBoundaryLink R}

private lemma exists_compact_interval {K : Set ℝ} (s : U.lo < U.hi) (u : IsCompact K)
    (v : K ⊆ U.interiorInterval) :
    ∃ x y : ℝ, x < y ∧ Icc x y ⊆ U.interiorInterval ∧ K ⊆ Ioo x y := by
  rcases K.eq_empty_or_nonempty with E|E; subst K
  · obtain ⟨x, i, t⟩ := exists_between s; obtain ⟨y, m, n⟩ := exists_between t; exact ⟨x, y, m, Icc_subset_Ioo i n, empty_subset _⟩
  obtain ⟨p, q, g⟩ := u.exists_isMinOn E continuousOn_id; obtain ⟨a, b, c⟩ := u.exists_isMaxOn E continuousOn_id
  obtain ⟨x, i, j⟩ := exists_between (v q).1; obtain ⟨y, k, m⟩ := exists_between (v b).2
  exact ⟨x, y, (j.trans_le (g b)).trans k, Icc_subset_Ioo i m, fun z w => ⟨j.trans_le (g w),
        (c w).trans_lt k⟩⟩

include h in
lemma exists_move_into_interval {K : Set S.X} (u : IsCompact K) (v : K ⊆ U.openSector T R)
    (e : x < y) (a : Icc x y ⊆ U.interiorInterval) :
    ∃ (m : PositiveDiffeomorph S) (s t : ℝ) (d : Reparametrization.TimeChange s t)
      (f : OpenSolidTorus→ℝ) (_ : ContMDiff 𝓘(ℝ, SolidTorusModel) 𝓘(ℝ, ℝ) ∞ f),
    m.IsotopicIn (U.openSector T R) ∧ Realizes T U f d 1 m ∧ m.f '' K ⊆
      (U.path T) '' (Icc x y ×ˢ openTube R) := by
  rw [AxisChart.floor_charts] at v
  let c := U.path T; let Q := c.symm '' K
  have g {x} (i : x ∈ K) : x ∈ c.target ∧ c.symm x ∈ U.interiorInterval ×ˢ openTube R := by
    obtain ⟨y, t, rfl⟩ := v i; exact ⟨c.mem_target (Localization.subset_chart_source T h U t), (c.symm_apply_apply (Localization.subset_chart_source T h U t)).symm ▸ t⟩
  have j : IsCompact Q := u.image_of_continuousOn (c.symm.continuousOn.mono fun x i => (g i).1)
  let P := Prod.fst '' Q; let E := Prod.snd '' Q
  have b : Q⊆ U.interiorInterval ×ˢ openTube R := by rintro _ ⟨x,i,rfl⟩; exact (g i).2
  have n : E⊆openTube R := by rintro _ ⟨x,i,rfl⟩; exact (b i).2
  have w : IsCompact E := j.image continuous_snd
  obtain ⟨B, o, s, r, v⟩ := exists_open_between_and_isCompact_closure w (isOpen_openTube _) n
  obtain ⟨f, m, k, l, e₁⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n:=⊤) 𝓘(ℝ, SolidTorusModel) o w.isClosed s

  obtain ⟨w1, w2, t, ν, i⟩ := exists_compact_interval U.pos (j.image continuous_fst) (show P ⊆ U.interiorInterval by rintro _ ⟨x, h, rfl⟩; exact (b h).1)
  obtain ⟨y1, y2, _, o₁, o₂⟩ :=
    exists_compact_interval U.pos (isCompact_Icc.union isCompact_Icc)
      (union_subset (show Icc x y ⊆ _ from a) ν)
  have E₁ : Icc x y ⊆ Ioo y1 y2 := subset_union_left.trans o₂; have E₂ : Icc w1 w2 ⊆ Ioo y1 y2 := subset_union_right.trans o₂
  obtain ⟨d, i', -⟩ :=
    Reparametrization.TimeChange.move_list (show Reparametrization.TimeChange.OrderedWithin y1 y2
        [w1, w2] [x, y] from
    .cons (E₂ (left_mem_Icc.mpr t.le)) (E₁ (left_mem_Icc.mpr e.le)) (.cons (E₂ (right_mem_Icc.mpr t.le)) (E₁ (right_mem_Icc.mpr e.le)) (.nil ..) (by simp) (by simp)) (by simp [t]) (by simp [e]))
  obtain ⟨g₁, g₂⟩ := (show d w1 = x ∧ d w2 = y by simpa using i');
  let U' := closure B
  let W : support f ⊆ U' := l.symm ▸ subset_closure; let M := ambientFamily T h U U' f W v r m o₁ d
  let L := realizes_ambientFamily T h U U' f W v r m o₁ d 1
  refine ⟨M.step 1, y1, y2, d, f, m, supported_in_window T h U U' f W v r m o₁ d, L, ?_⟩
  rintro _ ⟨p, k, rfl⟩; let p' := c.symm p; have b := g k; rw [show p = c p' from (c.apply_symm_apply b.1).symm, (L _ (show p' ∈ (U.path T).source from c.mem_source b.1)).1]
  refine mem_image_of_mem (U.path T) ⟨?_, b.2.2⟩
  change d.step (1* f p'.2) p'.1 ∈ _
  have j : p' ∈ Q := mem_image_of_mem _ k
  have w := i (mem_image_of_mem _ j); rw [(e₁ p'.2).mp (mem_image_of_mem _ j), one_mul, d.step_one]
  exact ⟨g₁ ▸ (d.mono w.1).le, g₂ ▸ (d.mono w.2).le⟩

variable (F : Region.Filling (U.phasedSector T h D D))

def deviationSet := SeparatingCut.bodies F.slots ∪ (U.closedSector T R ∩ {x | ¬ F.frame=ᶠ[𝓝 x] (D.torusSheet T).frame})

lemma isCompact_deviationSet : IsCompact (deviationSet F) :=
  (bodies_compact _).union ((U.isCompact_closedSector T h).inter_right (by
  apply isOpen_compl_iff.mp
  rw [show {x|¬F.frame=ᶠ[𝓝 x] (D.torusSheet T).frame}ᶜ = {x|F.frame=ᶠ[𝓝 x] (D.torusSheet T).frame} from ?_]; swap; ext; exact Classical.not_not
  exact isOpen_iff_mem_nhds.mpr fun x i => eventually_eventually_nhds.mpr i))

lemma deviationSet_subset : deviationSet F ⊆ U.openSector T R :=
  union_subset F.bodies (fun x p => Classical.byContradiction (fun e => p.2
    ((F.collar x ⟨p.1, e⟩).trans ((D.sectorId T h U).underlying.collar x ⟨p.1, e⟩).symm)))

structure LocalizedIn (F : Region.Filling (U.phasedSector T h D D)) (I : Set S.X) : Prop where
  balls_subset : SeparatingCut.bodies F.slots ⊆ I
  agrees_off : EqOn F.frame (D.torusSheet T).frame (U.closedSector T R \ I)

lemma LocalizedIn.mono {I J} (w : I ⊆ J) (f : LocalizedIn F I) : LocalizedIn F J :=
  ⟨f.balls_subset.trans w, f.agrees_off.mono (sdiff_subset_sdiff Subset.rfl w)⟩

lemma exists_localized_in_interval (i : x < y) (p : Icc x y ⊆ U.interiorInterval) :
    ∃ (m : PositiveDiffeomorph S) (w : m.IsotopicIn (U.openSector T R)),
    LocalizedIn (F.push m w.within) ((U.path T) '' (Icc x y ×ˢ openTube R)) := by
  obtain ⟨m, x, y, d, f, a, w, r, q⟩ :=
    exists_move_into_interval (h := h) (isCompact_deviationSet F) (deviationSet_subset F) i p
  use m, w; constructor
  · erw [Filling.push_slots, push_bodies]; exact (image_mono subset_union_left).trans q
  intro z a'; obtain ⟨v, rfl⟩ := m.f.surjective z
  have j := (w.within.mem (U.openSector_subset_closedSector T)).mp a'.1
  have g : v ∉ deviationSet F := mt (fun p => q (mem_image_of_mem _ p)) a'.2
  exact push_agrees_with_profile T h U D f a d 1 m F w.within r j
    (of_not_not (fun p => g (Or.inr ⟨j, p⟩))).self_of_nhds

end Localization

end

end OAI.Geometry.Skein.CoreLoop

/-! ## All bidegrees after exterior sewing through a single ball -/

namespace OAI.Geometry.Skein.CoreLoop

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open BallSplitting SeparatingCut SeparatingCut.Reparametrization DiskReading
  BallSplitting.Substitution BallSplitting.Substitution.BallExterior ExoticSphere.ParallelCore
  Sector Sector.Region Sector.Region.Filling ExoticSphere.SectorClosure
open Sector.Meridian.Transport Sector.Meridian Sector.Meridian.Arc
open scoped Sector.Meridian Sector.Meridian.Arc SeparatingCut.Straightening
variable {S : Ambient} {A : Region S} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {U : Arc}
namespace ClosedEvaluation
variable {K : Set S.X}

def fullSlice (S : Ambient) : Region.Slab S :=
  ⟨S.lo, S.hi, by simp, PhasedBoundary.low S, PhasedBoundary.high S⟩

@[simp] lemma full_free : (fullSlice S).piece.freeRegion = univ := by
  change S.gap S.lo.time S.hi.time = univ; simp

@[simp] lemma full_carrier : (fullSlice S).piece.carrier = univ := by
  change S.slab S.lo.time S.hi.time = _; simp

lemma respects_relations (W : Region.Slab S) : Respects fun x => (W.representative x).cls where
  linearCombination m := RelativeFilling.cls_linear ⟨m.prefixSlots, m.suffixSlots, m.port, m.link, m.deg, m.x, m.y, m.combined_slots, m.left_slots, m.right_slots, m.left_frame, m.right_frame⟩
  swap {F G} m := RelativeFilling.cls_swap (F := W.representative F) (G := W.representative G) ⟨m.prefixSlots, m.suffixSlots, m.firstSlot, m.secondSlot, m.slots_eq, m.slots_swapped, m.frame_eq⟩
  reparametrization m := RelativeFilling.cls_reparam ⟨m.slots, m.frame⟩
  plug m := RelativeFilling.cls_plug ⟨m.prefixSlots, m.suffixSlots, m.substitution, m.parent_slots, m.child_slots, m.away, m.body⟩
  move x m v := RelativeFilling.cls_move (W.representative x) m v

def toLasagnaModule (S : Ambient) :
    SkeinModule (fullSlice S).piece →ₗ[ℂ] LasagnaModule.ModuleOf S.orientation S.ballData :=
    (ordinaryEquiv S).symm.toLinearMap.comp (SkeinModule.lift (respects_relations (fullSlice S)))

lemma toLasagnaModule_class (F : Region.Filling (fullSlice S).piece) :
    ordinaryEquiv S (toLasagnaModule S F.cls) = ((fullSlice S).representative F).cls := by
  unfold toLasagnaModule; simp; exact SkeinModule.lift_cls _ _

variable (D : PhasedBoundaryLink R) (J : Band)
    (w : closedRegion T R ⊆ S.gap J.lo J.hi) (L : Arc)
    (F : Region.PhasedFilling (L.complement.phasedSector T h D D)) (G : Region.PhasedFilling
        (L.phasedSector T h D D))

def closePair : Region.PhasedFilling (tubeRegion T R h) :=
  (L.completes_complement.phasedGluing T h D D).gluePhasedFilling F G

include w
private abbrev placeInBand (Y : Region.PhasedFilling (tubeRegion T R h)) :=
  (ambientSlab S J).phasedRepresentative (SlabInsertion.insertInSlab T h J w Y)

def extendToAmbient (Y : Region.PhasedFilling (tubeRegion T R h)) :=
  (fullSlice S).filling (((J.above S).glue (placeInBand J w Y)).glue (J.below S)).rep

protected def closeInAmbient := extendToAmbient J w (closePair D L F G)

lemma paste_eq_extend (Y : Region.PhasedFilling (tubeRegion T R h)) :
    CapBoundary.close J (insertIntoSlab (h := h) J w Y.cls) = toLasagnaModule S
      (extendToAmbient J w Y).cls := by
  rw [SlabInsertion.insertInSlab_cls]; apply (ordinaryEquiv S).injective; erw [toLasagnaModule_class, CapBoundary.close_apply]; rfl

lemma extendToAmbient_slots (Y : Region.PhasedFilling (tubeRegion T R h)) :
    (extendToAmbient J w Y).slots = Y.underlying.slots := by
  change (([]++ (Y.underlying.slots++[])) ++ []) = _; simp

lemma extendToAmbient_body (Y : Region.PhasedFilling (tubeRegion T R h)) :
    SeparatingCut.bodies (extendToAmbient J w Y).slots =
      SeparatingCut.bodies Y.underlying.slots := by
  rw [extendToAmbient_slots]

omit w in
private lemma upper_frame (P : SeparatingCut.PhasedFilling (J.α S) (J.β S)) (x : S.X) :
    ((((J.above S).glue P).glue (J.below S)).rep.frame x) = if S.height x <
      J.lo then 0 else if J.hi < S.height x then 0 else P.rep.frame x := by
  rw [PhasedFilling.glue_rep, PhasedFilling.glue_rep]; split_ifs with a b
  · exact RelativeFilling.glue_right _ _ a.le
  · rw [RelativeFilling.glue_left _ _ (not_lt.mp a)]; exact RelativeFilling.glue_left _ _ b.le
  rw [RelativeFilling.glue_left _ _ (not_lt.mp a), RelativeFilling.glue_right _ _ (not_lt.mp b)]

lemma extendToAmbient_agrees (Y : Region.PhasedFilling (tubeRegion T R h)) (x)
    (p : x ∈ closedRegion T R) :
    (extendToAmbient J w Y).frame x = Y.underlying.frame x := by
  change ((fullSlice S).filling _ |>.sheet).frame x = _; change (((J.above S).glue (placeInBand J w Y)).glue (J.below S)).rep.frame x = _
  have k := upper_frame J (placeInBand J w Y) x; rw [ite_eq_right (w p).1.not_gt, ite_eq_right (w p).2.not_gt] at k
  exact k.trans ((gluing_with_complement (P := tubeRegion T R h) TrivialBoundary.idle
        (trivialBoundary_ambientSlab _ _) w).glueFilling_left Y.underlying
      (TrivialBoundary.empty (.idle)).underlying x p).self_of_nhds

lemma extendToAmbient_off (Y : Region.PhasedFilling (tubeRegion T R h)) (x)
    (p : x ∉ closedRegion T R) :
    (extendToAmbient J w Y).frame x = 0 := by
  have k := upper_frame J (placeInBand J w Y) x
  refine k.trans ?_
  split_ifs with a b; all_goals try rfl
  exact ((gluing_with_complement (P := tubeRegion T R h) TrivialBoundary.idle
        (trivialBoundary_ambientSlab _ _) w).glueFilling_right Y.underlying
      (TrivialBoundary.empty (.idle)).underlying x
    (show x ∈ ((ambientSlab S J).piece.complement (tubeRegion T R h)).carrier from ⟨⟨not_lt.mp a, not_lt.mp b⟩, mt (fun x => openRegion_subset T R x) p⟩)).self_of_nhds

lemma localized_closeInAmbient (X : Set S.X) (u : Localization.LocalizedIn F.underlying X)
    (v : Localization.LocalizedIn G.underlying X) :
    let a := ClosedEvaluation.closeInAmbient D J w L F G
    SeparatingCut.bodies a.slots ⊆ X ∧ EqOn a.frame (extendToAmbient J w (D.closure T h)).frame
      Xᶜ := by
  intro a; let Q := L.completes_complement.phasedGluing T h D D
  refine ⟨?_, fun x p => ?_⟩
  · rw [show SeparatingCut.bodies a.slots = _ from extendToAmbient_body J w (Q.gluePhasedFilling F G)]; change SeparatingCut.bodies (F.underlying.slots++G.underlying.slots) ⊆ _; rw [bodies_append]; exact union_subset u.balls_subset v.balls_subset
  by_cases k : x ∈ closedRegion T R; swap; exact (extendToAmbient_off J w (Q.gluePhasedFilling F G) x k).trans (extendToAmbient_off J w _ x k).symm
  unfold a ClosedEvaluation.closeInAmbient; rw [extendToAmbient_agrees J w _ x k, extendToAmbient_agrees J w _ x k]
  rcases (Q.cover ▸ (show x∈(tubeRegion T R h).carrier from k) : x∈(L.complement.phasedSector T h D D).carrier ∪ (L.phasedSector T h D D).carrier) with b|b
  exacts [((Q.glueFilling_left _ _ x b).self_of_nhds).trans (u.agrees_off ⟨b, p⟩), ((Q.glueFilling_right _ _ x b).self_of_nhds).trans (v.agrees_off ⟨b, p⟩)]

omit w

abbrev AmbientDiagram := Region.Filling (fullSlice S).piece

structure Enclosure (p : AmbientDiagram (S := S)) (B : Set S.X) where
  link : FramedLink
  ball : EmbeddedBall S.orientation
  motion : PositiveDiffeomorph S
  isotopic : motion.IsotopicIn (fullSlice S).piece.freeRegion
  image_subset_interior : motion.f '' B ⊆ ball.inside
  matches_cone : ∀ x ∈ ball.boundary, (p.push motion isotopic.within).frame =ᶠ[𝓝 x] (link.cone.pushforward ball.chart).frame

namespace Enclosure
variable {p : AmbientDiagram (S := S)} {B : Set S.X} (R : Enclosure p B)
    (v : p.slots=[])
include v

lemma cuts_background : BallCut (p.push R.motion R.isotopic.within) [] [] R.ball R.link where
  ball_subset := full_free.symm ▸ subset_univ _
  slots_eq := by simp [v]
  inside_subset := by simp
  outside_disjoint := by simp
  matches_link := R.matches_cone

def evaluationMap : Fiber S.ballData R.link →ₗ[ℂ] LasagnaModule.ModuleOf S.orientation S.ballData :=
  (toLasagnaModule S).comp (Substitution.BallExterior.mapFiber (R.cuts_background v).exterior)

variable (F : Region.Filling (fullSlice S).piece) (x : IsCompact B)
  (y : SeparatingCut.bodies F.slots ⊆ B)
    (e : EqOn F.frame p.frame Bᶜ)

omit v in
include e in
private lemma agrees_off_image :
    ∀ x ∈ (R.motion.f '' B)ᶜ, (F.push R.motion R.isotopic.within).frame x =
      (p.push R.motion R.isotopic.within).frame x := by
  intro x d; rw [push_frame, push_frame, e (show R.motion.f.symm x ∈ Bᶜ from fun p => d ⟨_, p, R.motion.f.apply_symm_apply x⟩)]

omit v in
private lemma not_mem_image (x) (h : x ∉ R.ball.inside) : x ∉ R.motion.f '' B :=
  mt (fun x => R.image_subset_interior x) h
include x e y
omit v in
protected theorem cuts_diagram :
    let W := F.push R.motion R.isotopic.within
    BallCut W [] W.slots R.ball R.link := {
    ball_subset := full_free.symm ▸ subset_univ _
    slots_eq := (List.append_nil _).symm
    inside_subset := by rw [Filling.push_slots,push_bodies]; exact (image_mono y).trans R.image_subset_interior
    outside_disjoint := by simp
    matches_link := fun y u => EventuallyEq.trans (eventuallyEq_of_mem (s := (R.motion.f '' B)ᶜ) (((x.image R.motion.f.continuous).isClosed.isOpen_compl.mem_nhds (R.not_mem_image y (Set.disjoint_right.mp R.ball.inside_disj_boundary u)))) (fun z b => R.agrees_off_image F e z b)) (R.matches_cone y u) }

protected theorem class_eq_evaluationMap :
    toLasagnaModule S F.cls = R.evaluationMap v
      ((R.cuts_diagram F x y e).innerFilling.list.evaluation) := by
  let r := R.cuts_diagram F x y e
  let t := F.push R.motion R.isotopic.within
  have h : r.exterior.mapFiber = r.exterior.mapFiber := rfl
  have u : r.exterior.mapFiber = (R.cuts_background v).exterior.mapFiber := by
    unfold BallExterior.mapFiber; congr 1; funext j; ext1 u
    apply respects.reparametrization; constructor; exact List.forall₂_refl _
    intro z m
    have d : z ∉ R.ball.inside :=
      fun p => m.2 ((mem_holes _).mpr ⟨_,
            show _ from (by simp : (Slot.mk R.ball R.link j u) ∈ [Slot.mk R.ball R.link j u]), p⟩)
    exact (r.exterior.attachLabel_outside j u d).self_of_nhds.trans
      ((R.agrees_off_image F e z (R.not_mem_image z d)).trans
        ((R.cuts_background v).exterior.attachLabel_outside j u d).self_of_nhds.symm)
  rw [respects.move F R.motion R.isotopic, r.class_eq_map_evaluation, u]; rfl

omit v e y

lemma exists_enclosure (T : RadialChart S (fullSlice S).piece) (u : B ⊆ T.chart.target)
    (v : p.slots=[]) :
    Nonempty (Enclosure p B) := by
  obtain ⟨t, i⟩ := T.enclose u x; obtain ⟨τ, j, k⟩ := T.exists_straight_slice p (x := t) (y := t+1) (by simp [v]) (lt_add_one t)
  let V : Set SphereCylinder := Icc t (t+1) ×ˢ univ
  obtain ⟨γ, b, f, a, g⟩ :=
    Straightening.realize_by_isotopy (P := Euclidean 3) T.cylinderChart k (show V ⊆
        T.cylinderChart.source from T.cylinderChart_source.symm ▸ subset_univ _)
    (Icc_mem_nhds j.1 j.2) isCompact_Icc k.closed.isCompact isOpen_univ (subset_univ _)
  have s : γ.IsotopicIn (fullSlice S).piece.freeRegion := b.mono (full_free.symm ▸ subset_univ _)
  refine ⟨⟨_, T.ball τ, γ, s, ?_, RadialChart.Straighten.aligned T p k f s.within a
        (fun i => g _ (by simp))⟩⟩
  rintro _ ⟨y,p,rfl⟩; have a : y∉T.cylinderChart '' V := by rintro ⟨x,k,rfl⟩; exact T.not_mem_interior_of_ge k.1.1 (i p)
  rw [b.within.apply a]; exact (T.ball_mono j.1.le).1 (i p)

end Enclosure
end ClosedEvaluation

end

end OAI.Geometry.Skein.CoreLoop

namespace OAI.Geometry.Skein.CoreLoop

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open BallSplitting SeparatingCut SeparatingCut.Reparametrization DiskReading
  BallSplitting.Substitution BallSplitting.Substitution.BallExterior ExoticSphere.ParallelCore
  Sector Sector.Region Sector.Region.Filling ExoticSphere.SectorClosure
open Sector.Meridian.Transport Sector.Meridian Sector.Meridian.Arc
open scoped Sector.Meridian Sector.Meridian.Arc SeparatingCut.Straightening
namespace ClosedEvaluation
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
    (U : Arc) {A : Region S}

def tubeSegment (T : FramedTube S.X) (R : ℝ) (U : Arc) (x y : ℝ) :=
  U.path T '' (Icc x y ×ˢ openTube R)

structure ContainsBothSegments (T : FramedTube S.X) (R : ℝ) (U : Arc) (K : Set S.X) : Prop where
  lower : ∃ x y, x < y ∧ Icc x y ⊆ U.interiorInterval ∧ tubeSegment T R U x y ⊆ K
  upper : ∃ x y, x < y ∧ Icc x y ⊆ U.complement.interiorInterval ∧ tubeSegment T R U.complement x y ⊆ K
  compact : IsCompact K

lemma tubeSegment_eq (x y : ℝ) :
    tubeSegment T R U x y = standard T '' ((Circle.exp '' Icc x y) ×ˢ openTube R) := by
  ext X; constructor
  · rintro ⟨⟨w, p⟩, i, rfl⟩; exact ⟨(Circle.exp w, p), ⟨mem_image_of_mem _ i.1, i.2⟩, rfl⟩
  rintro ⟨⟨_, p⟩, ⟨q, t⟩, rfl⟩; change _ ∈ Circle.exp '' _ at q; obtain ⟨b, q, rfl⟩ := q; exact mem_image_of_mem (U.path T) (show (b, p) ∈ Icc x y ×ˢ openTube R from ⟨q, t⟩)

include h in
lemma containsBothSegments_of_lt (V : Arc) (i : V.lo < U.hi) (p : U.hi < V.hi) :
    ContainsBothSegments T R U (V.closedSector T R) := by
  obtain ⟨x, H, J⟩ := exists_between (max_lt i U.pos); obtain ⟨y, I, K⟩ := exists_between J
  have j : Icc x y ⊆ V.extent :=
    Icc_subset_Icc (le_trans (le_max_left ..) H.le) (le_trans K.le p.le)
  have m : Icc x y ⊆ U.interiorInterval := Icc_subset_Ioo (lt_of_le_of_lt (le_max_right ..) H) K
  have t := U.complement.pos; change U.hi < _ at t
  obtain ⟨w, F, L⟩ := exists_between (lt_min t p); obtain ⟨z, a, l⟩ := exists_between L
  have g : Icc w z ⊆ V.extent := Icc_subset_Icc (le_trans i.le F.le) (l.le.trans (min_le_right ..))
  have r : Icc w z ⊆ U.complement.interiorInterval :=
    Icc_subset_Ioo F (lt_of_lt_of_le l (min_le_left ..))
  refine ⟨⟨x, y, I, m, ?_⟩, ⟨w, z, a, r, ?_⟩, V.isCompact_closedSector T h⟩ <;> rw [tubeSegment_eq];
  exacts [image_mono (prod_mono (image_mono j) (openTube_subset_closedTube _)), image_mono (prod_mono (image_mono g) (openTube_subset_closedTube _))]

variable (D : PhasedBoundaryLink R) (J : Band) (w : closedRegion T R ⊆ S.gap J.lo J.hi)
variable (F : Region.PhasedFilling (U.complement.phasedSector T h D D))
  (G : Region.PhasedFilling (U.phasedSector T h D D))
    (K : Set S.X) (d : ContainsBothSegments T R U K)

abbrev background := extendToAmbient J w (D.closure T h)

structure PairEnclosure (U : Arc) (J : Band) (w : closedRegion T R ⊆ S.gap J.lo J.hi)
    (Z : Set S.X) extends Enclosure (background (h := h) D J w) Z where
  contains_segments : ContainsBothSegments T R U Z

namespace PairEnclosure
variable (B : PairEnclosure (h := h) D U J w K)
include d
lemma exists_pairEnclosure (t : RadialChart S (fullSlice S).piece) (p : K ⊆ t.chart.target) :
    Nonempty (PairEnclosure (h := h) D U J w K) :=
    ⟨{ (Enclosure.exists_enclosure d.compact t p (by rw [background, extendToAmbient_slots]; rfl)).some with contains_segments := d}⟩
omit d
variable {U D J w K}

def evaluationMap := B.toEnclosure.evaluationMap (by rw [background, extendToAmbient_slots]; rfl)

structure LocalizedPair (F : Region.PhasedFilling (U.complement.phasedSector T h D D))
    (G : Region.PhasedFilling (U.phasedSector T h D D)) where
  firstMotion : PositiveDiffeomorph S
  first_supported : firstMotion.IsotopicIn (U.complement.openSector T R)
  secondMotion : PositiveDiffeomorph S
  second_supported : secondMotion.IsotopicIn (U.openSector T R)
  first_localized : Localization.LocalizedIn (F.push firstMotion first_supported.within).underlying K
  second_localized : Localization.LocalizedIn (G.push secondMotion second_supported.within).underlying K

namespace LocalizedPair
variable (i : LocalizedPair (T := T) (K := K) F G)

protected def moveFirst := F.push i.firstMotion i.first_supported.within

protected def moveSecond := G.push i.secondMotion i.second_supported.within

lemma class_moveFirst : F.cls = (i.moveFirst F G).cls :=
  (Region.PhasedFilling.respects _).move F i.firstMotion i.first_supported

lemma class_moveSecond : G.cls = (i.moveSecond F G).cls :=
  (Region.PhasedFilling.respects _).move G i.secondMotion i.second_supported

protected def closedDiagram :=
  ClosedEvaluation.closeInAmbient D J w U (i.moveFirst F G) (i.moveSecond F G)

protected lemma localized_closedDiagram :
    SeparatingCut.bodies (i.closedDiagram (w := w) F G).slots ⊆ K ∧
      EqOn (i.closedDiagram (w := w) F G).frame (background (h := h) D J w).frame Kᶜ :=
  ClosedEvaluation.localized_closeInAmbient D J w U _ _ K i.first_localized i.second_localized

protected theorem cuts_closedDiagram :
    let p := (i.closedDiagram (w := w) F G).push B.motion B.isotopic.within
    BallCut p [] p.slots B.toEnclosure.ball B.toEnclosure.link :=
      B.toEnclosure.cuts_diagram _ B.contains_segments.compact (i.localized_closedDiagram F G).1
      (i.localized_closedDiagram F G).2

def innerEvaluation : Fiber S.ballData B.toEnclosure.link :=
  (i.cuts_closedDiagram F G B).innerFilling.list.evaluation

lemma evaluationMap_eq_paste :
    evaluationMap B (i.innerEvaluation F G B) = CapBoundary.close J (insertIntoSlab J w (h := h)
        (closePair D U F G).cls) := by
  rw [show (closePair D U F G).cls = (closePair D U (i.moveFirst F G) (i.moveSecond F G)).cls from
    Eq.trans (Gluing.sew_cls ..).symm (Eq.trans (congrArg₂ (fun x y => (U.completes_complement.phasedGluing T h D D).sew x y) (i.class_moveFirst F G) (i.class_moveSecond F G)) (Gluing.sew_cls ..))]
  rw [paste_eq_extend]; exact (B.toEnclosure.class_eq_evaluationMap (by rw [background, extendToAmbient_slots]; rfl) _ B.contains_segments.compact (i.localized_closedDiagram F G).1 (i.localized_closedDiagram F G).2).symm

end LocalizedPair

include B in
lemma exists_localizedPair : Nonempty (LocalizedPair (K := K) F G) := by
  obtain ⟨x, y, p, q, r⟩ := B.contains_segments.lower; obtain ⟨l, w, t, j, v⟩ := B.contains_segments.upper
  obtain ⟨m, i, b⟩ := Localization.exists_localized_in_interval G.underlying p q; obtain ⟨n, k, c⟩ := Localization.exists_localized_in_interval F.underlying t j
  exact ⟨⟨n, k, m, i, c.mono _ v, b.mono _ r⟩⟩

end PairEnclosure
end ClosedEvaluation

end

end OAI.Geometry.Skein.CoreLoop

namespace OAI.Geometry.Skein.CoreLoop.TubeEnclosure

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open SeparatingCut DiskReading BallSplitting.Substitution ExoticSphere.ParallelCore Sector
  Sector.Region Sector.Region.Filling
open Sector.Meridian.Transport Sector.Meridian Sector.Meridian.Arc
open scoped Sector.Meridian Sector.Meridian.Arc SeparatingCut.Straightening
open Manifold.EmbeddedLoop Manifold.EmbeddedLoop.ChartEnclosure SeparatingCut.Straightening
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (o : 0 ≤ R) (h : R < 1) (U : Arc) (x : ℝ)

-- Circle of core disk sector.
private def coreSection (x : ℝ) (s : Circle) : ℝ × OpenSolidTorus := (x, s, 0)

def coreLoop (s : Circle) := U.path T (coreSection x s)
include o
private lemma coreSection_mem (s : Circle) (i : x ∈ U.extent) :
    coreSection x s ∈ U.extent ×ˢ closedTube R :=
  ⟨i, (by simpa [closedTube, coreSection] using o)⟩

omit o
private lemma smooth_coreSection : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ×SolidTorusModel) ∞ (coreSection x) := by
  intro s; apply Straightening.TimeSpace.pair_sm contMDiffAt_const; rw [modelWithCornersSelf_prod]; exact contMDiffAt_id.prodMk contMDiffAt_const

private lemma injective_mfderiv_coreSection (s) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ×SolidTorusModel) (coreSection x) s) := by
  let f := (Prod.fst (β := Euclidean 2) ∘ Prod.snd (α := ℝ) : ℝ×OpenSolidTorus→Circle)
  have i : ContMDiff 𝓘(ℝ,SolidTorusModel) (𝓡 1) ∞ (Prod.fst : OpenSolidTorus→Circle) := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have j :=
    mfderiv_comp s ((i.comp Straightening.TimeSpace.sm_snd).mdifferentiable (by simp)
        (coreSection x s)) ((smooth_coreSection x).mdifferentiable (by simp) s)
  rw [show (Prod.fst ∘ Prod.snd) ∘ coreSection x = id from rfl, mfderiv_id] at j
  exact fun y t h => Eq.trans (DFunLike.congr_fun j y) ((congrArg (mfderiv _ _ f _) h).trans
      (DFunLike.congr_fun j t).symm)
include o h
lemma isEmbeddingLoop_core (i : x ∈ U.extent) : IsEmbeddingLoop AmbientSpace (coreLoop T U x) := {
  smooth := fun y => ((U.path T).contMDiffAt (U.path_source T h (coreSection_mem o U x y i))).comp y
    (smooth_coreSection x y)
  inj := fun y z h' => congrArg (fun x : ℝ × OpenSolidTorus => x.2.1)
    ((U.path T).injOn_source (U.path_source T h (coreSection_mem o U x y i))
      (U.path_source T h (coreSection_mem o U x z i)) h')
  immersion y := by
    let p := U.path_source T h (coreSection_mem o U x y i)
    change Injective (mfderiv _ _ ((U.path T)∘ coreSection x) y); rw [mfderiv_comp y ((U.path T).mdifferentiableAt (by simp) p) ((smooth_coreSection x).mdifferentiable (by simp) y)]; exact ((U.path T).tangentIso p).injective.comp (injective_mfderiv_coreSection x y) }

-- Whole shape along factor interval.
private abbrev tubeDomain (R : ℝ) := U.extent ×ˢ closedTube R

omit o h in
def contractToCore (r : ℝ) (y : ℝ × OpenSolidTorus) : ℝ×OpenSolidTorus :=
  (r*y.1+(1-r)*x, y.2.1, r • y.2.2)

omit o h in
private lemma smooth_contractToCore :
    ContMDiff (TimeProductModel (ℝ×SolidTorusModel)) 𝓘(ℝ, ℝ×SolidTorusModel) ∞
      (uncurry (contractToCore x)) := by
  have v : ContMDiff 𝓘(ℝ,SolidTorusModel) (𝓡 2) ∞ (Prod.snd : OpenSolidTorus→Euclidean 2) := by rw [modelWithCornersSelf_prod]; exact contMDiff_snd
  have j : ContMDiff 𝓘(ℝ,SolidTorusModel) (𝓡 1) ∞ (Prod.fst : OpenSolidTorus→Circle) := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have k :
      ContMDiff (TimeProductModel (ℝ × SolidTorusModel)) 𝓘(ℝ, SolidTorusModel) ∞
        (fun x : ℝ×ℝ×OpenSolidTorus => x.2.2) :=
    Straightening.TimeSpace.sm_snd (P := SolidTorusModel) (Y := OpenSolidTorus) |>.comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ×SolidTorusModel)))
  intro s
  apply Straightening.TimeSpace.pair_sm
    (((contMDiff_fst.mul (Straightening.TimeSpace.sm_fst.comp contMDiff_snd)).add
        ((contMDiff_const.sub contMDiff_fst).mul contMDiff_const)).contMDiffAt)
  rw [modelWithCornersSelf_prod]; exact (j.comp k).contMDiffAt.prodMk (contMDiff_fst.smul (v.comp k)).contMDiffAt

omit o h in
@[simp] lemma contractToCore_one (y : ℝ × OpenSolidTorus) : contractToCore x 1 y = y := by
  simp [contractToCore]

omit o h in
lemma contractToCore_mul (r s : ℝ) (y : ℝ×OpenSolidTorus) :
    contractToCore x r (contractToCore x s y) = contractToCore x (r*s) y := by
  obtain ⟨y, z, w⟩ := y; unfold contractToCore; dsimp; apply Prod.ext; · change r* _ +_ = r*s*y+_; ring
  exact Prod.ext rfl (smul_smul ..)

variable (p : x ∈ U.extent)
omit h
include p

omit o in
lemma contractToCore_mem (_o : 0 ≤ R) {r} (k : r ∈ Icc (0 : ℝ) 1) {y} (v : y ∈ tubeDomain U R) :
    contractToCore x r y ∈ tubeDomain U R := by
  let h := ((convex_Icc ..) v.1 p k.1 (sub_nonneg.mpr k.2) (by abel : r+(1-r) = 1))
  refine ⟨h, ?_⟩; change _ ∈ Metric.closedBall _ _; change r•y.2.2 ∈ _; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg k.1]; exact le_trans (mul_le_of_le_one_left (norm_nonneg _) k.2) (mem_closedBall_zero_iff.mp v.2)
include h

omit o p in
private lemma exists_ambient_contraction (_o : 0 ≤ R) (_p : x ∈ U.extent) :
    ∀ᶠ r in 𝓝 (1 : ℝ), ∃ d : S.X ≃ₘ⟮𝓡 4, 𝓡 4⟯ S.X, ∀ t ∈ tubeDomain U R, d (U.path T t) =
      U.path T (contractToCore x r t) := by
  classical
  let c := U.path T
  obtain ⟨V, i, q, f, t⟩ :=
    exists_open_between_and_isCompact_closure (U.isCompact_closedSector T h) c.open_target
    (by rw [U.closedSector_eq_image T]; exact fun _ ⟨x, w, g⟩ => g ▸ c.mem_target (U.path_source T h w))
  obtain ⟨k, d, r, v, e⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, AmbientSpace) (n:=⊤) i
      (U.isCompact_closedSector T h).isClosed q
  let g (z : ℝ × S.X) := c (contractToCore x ((z.1-1)*k z.2+1) (c.symm z.2))
  have G (x : S.X) (h : x∈c.target) : g (1,x)=x := by unfold g; simp [h]
  let F := (Prod.snd ⁻¹' c.target).piecewise g Prod.snd
  have B (y : S.X) :
      ∀ᶠ z in 𝓝 (1, y), ContMDiffAt (TimeProductModel AmbientSpace) 𝓘(ℝ, AmbientSpace) ∞ F z := by
    by_cases a : y ∈ c.target
    · let l := fun z : ℝ × S.X => (((z.1-1)*k z.2+1), c.symm z.2); let b := fun z => contractToCore x (l z).1 (l z).2
      have hp {z : ℝ× S.X} (k : z.2 ∈ c.target) :
          ContMDiffAt (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ×SolidTorusModel) ∞ b z := by
        apply (smooth_contractToCore x).contMDiffAt.comp z (f := l); exact (((contMDiff_fst.sub contMDiff_const).mul
          (d.comp contMDiff_snd)).add contMDiff_const).contMDiffAt.prodMk ((c.symm.contMDiffAt k).comp z contMDiff_snd.contMDiffAt)
      filter_upwards [continuousAt_snd.eventually (c.open_target.eventually_mem a),
          (hp (z := (1, y)) a).continuousAt.eventually
        (c.open_source.eventually_mem (show b (1,y)∈ _ from by simp [b,l]; exact c.mem_source a))] with z k v
      apply ((c.contMDiffAt v).comp z (hp k)).congr_of_eventuallyEq; filter_upwards [continuousAt_snd.eventually (c.open_target.eventually_mem k)] with z w
      exact piecewise_eq_of_mem _ _ _ w
    have v : F=ᶠ[𝓝 ((1 : ℝ), y)] Prod.snd := by
      filter_upwards [continuousAt_snd.eventually (isClosed_closure.isOpen_compl.eventually_mem
            (mt (@f y) a))] with z p
      by_cases j : z.2 ∈ c.target
      · have h : k z.2 = 0 :=
          of_not_not (show z.2 ∉ support k from v.symm ▸ mt (@subset_closure _ _ _ _) p)
        exact (piecewise_eq_of_mem (Prod.snd ⁻¹' c.target) g Prod.snd (i := z) j).trans (by unfold g; rw [h, mul_zero, zero_add, contractToCore_one, c.apply_symm_apply j])
      exact piecewise_eq_of_notMem _ _ _ (show z ∉ Prod.snd ⁻¹' c.target from j)
    exact (eventually_eventually_nhds.mpr v).mono fun _
      w => contMDiff_snd.contMDiffAt.congr_of_eventuallyEq w
  obtain ⟨z, b⟩ := FamilyInverse.exists_local_family (f := F) B (fun x => by by_cases h : x ∈ c.target; exact (ite_eq_left h).trans (G _ h); exact ite_eq_right h)
  filter_upwards [b] with v b; use b.diffeo
  intro y m
  have q : c y∈U.closedSector T R := by rw [U.closedSector_eq_image T]; exact mem_image_of_mem _ m
  have i := U.path_source T h m
  exact (piecewise_eq_of_mem (Prod.snd ⁻¹' c.target) g Prod.snd (i := (v, U.path T y))
      (c.mem_target i)).trans (by
    change c (contractToCore x ((v-1)*k (c y)+1) (c.symm (c y))) = c (contractToCore x v y); rw [(e _).mp q, mul_one, sub_add_cancel, c.symm_apply_apply i])

lemma coveredByChart_of_core (i : CoveredByChart AmbientSpace (range (coreLoop T U x))) :
    CoveredByChart AmbientSpace (U.closedSector T R) := by

  let y : S.X := coreLoop T U x 1; have := Nonempty.intro y
  obtain ⟨r, u, g, t⟩ := mem_nhds_iff_exists_Ioo_subset.mp (exists_ambient_contraction T h U x o p)
  obtain ⟨a, j, s⟩ := exists_between (max_lt g.1 (show (0 : ℝ) < 1 from zero_lt_one)); obtain ⟨d, m⟩ := t (show a ∈ Ioo _ _ from ⟨lt_of_le_of_lt (le_max_left ..) j, s.trans g.2⟩)
  obtain ⟨c, H, hc⟩ := i
  let h₁ := lt_of_le_of_lt (le_max_right ..) j
  have e (k : ℕ) : a^k ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg h₁.le _, pow_le_one₀ h₁.le s.le⟩
  let P := fun t : ℝ×ℝ×OpenSolidTorus => contractToCore x t.1 t.2
  have D : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y : tubeDomain U R, U.path T (contractToCore x r y) ∈ c.target := by
    have : CompactSpace (tubeDomain U R) :=
      isCompact_iff_compactSpace.mp (isCompact_Icc.prod (compact_closedTube R))
    apply tube_around (p := fun z : ℝ × tubeDomain U R => U.path T (P (z.1, z.2.val)) ∈ c.target); intro y
    let g : P (0,y.val)=coreSection x y.val.2.1 := by simp [P,contractToCore,coreSection];
    let j := ((smooth_contractToCore x).continuous.comp (continuous_id.prodMap continuous_subtype_val)).continuousAt (x := ((0 : ℝ), y)); let k := (U.path T).continuousAt (x := P (0, y.val)) (g.symm ▸ U.path_source T h (coreSection_mem o U x y.val.2.1 p));
    apply ((k.comp (f := fun p : ℝ × tubeDomain U R => P (p.1, p.2.val)) j).eventually
        (c.open_target.eventually_mem
      (hc (show U.path T (P (0, y.val)) ∈ range _ from ⟨y.val.2.1, congrArg _ g.symm⟩))))
  obtain ⟨n, b⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one h₁.le s |>.eventually D).exists
  let f (v : ℕ) : S.X ≃ₘ⟮𝓡 4, 𝓡 4⟯ S.X :=
    Nat.rec (Diffeomorph.refl (𝓡 4) S.X ∞) (fun _ G => G.trans d) v
  have k (t : tubeDomain U R) (n : ℕ) : f n (U.path T t) = U.path T (contractToCore x (a^n) t) := by
    induction n with
    | zero => rw [pow_zero,contractToCore_one]; rfl
    | succ n k => change d (f n _) = _; rw [k,m _ (contractToCore_mem U x p o (e n) t.prop),contractToCore_mul,pow_succ'];
  rw [U.closedSector_eq_image T]; apply coveredByChart_of_image (f n)
  refine ⟨c, H, ?_⟩; rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩; let b' : tubeDomain U R := ⟨t, m⟩
  exact (k b' n).symm ▸ b b'

end

end OAI.Geometry.Skein.CoreLoop.TubeEnclosure

namespace OAI.Geometry.Skein.Isotopy

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein SeparatingCut
noncomputable section

open CoreLoop.ClosedEvaluation Sector Sector.Region Sector.Region.Filling

variable {S : Ambient}

abbrev SkeinDiagram (S : Ambient) := Region.Filling (fullSlice S).piece

def SlotsIn (B : Set S.X) (F : SkeinDiagram S) := bodies F.slots ⊆ B

end

end OAI.Geometry.Skein.Isotopy

/-! ## Internal compression identities -/

namespace OAI.Geometry.Skein.Isotopy

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein SeparatingCut
noncomputable section

open CoreLoop.ClosedEvaluation Sector Sector.Region Sector.Region.Filling
open BallSplitting BallSplitting.Substitution DiskReading

variable {S : Ambient} {F G Q : SkeinDiagram S} {f : EmbeddedBall S.orientation} {L : FramedLink}

abbrev AgreesNearRim (p : FramedSubmanifold AmbientSpace S.X 2) (f : EmbeddedBall S.orientation)
    (L : FramedLink) :=
  ∀ x ∈ f.boundary, p.frame =ᶠ[𝓝 x] (L.cone.pushforward f.chart).frame

structure BallBoundary (F : SkeinDiagram S) (f : EmbeddedBall S.orientation) (L : FramedLink) :
    Prop where
  slots_inside : SlotsIn f.inside F
  boundary_germ : AgreesNearRim F.sheet f L

end

end OAI.Geometry.Skein.Isotopy
