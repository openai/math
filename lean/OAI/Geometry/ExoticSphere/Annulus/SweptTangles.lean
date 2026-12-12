import OAI.Geometry.ExoticSphere.Annulus.SortedCharts
import OAI.Geometry.Skein.FramingTransport
import OAI.Geometry.Skein.Projection.Braid

/-!
A moving configuration traces a tangle in the disk cylinder. Evaluating its product with a circle
agrees with transport along the path.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.ParallelCores.FramedConfigurations

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein Skein.TangleCategory Decomposition Skein.SignedDisk MeridianTrace Skein.FramedFamily
  Skein.EnhancedSewing AnnularWords Holonomy
open Skein.PhasedTangle

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG unitInterval Skein.CylinderMovie

namespace FramedPath

variable {w : SignedWords} {a b : FramedConfigurations.FramedPoints w} (p : FramedPath a b)

abbrev bandParameter (x : ℝ) := CylinderMovie.transition ((x+1)/2)

abbrev easedConfig (x : Band) := p.curve (bandParameter x.val)

abbrev sweptFrame := sweepFrame openBand (fun x => (p.easedConfig x).conf.w)

lemma smoothFrames_easedConfig : SmoothFrames openBand univ p.easedConfig := by
  have v (x) : SmoothAt openBand R Subtype.val x :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular x)
  have u (x) : SmoothAt R R (fun t : ℝ => (t+1)/2) x :=
    smoothAt_of_global (show ContDiff ℝ _ (fun t : ℝ => (t+1)/2) by fun_prop).contMDiff _
  exact p.smoothFrames.change ⟨fun _ _ => ease_mem _, fun x _ =>
    ((ease_smoothAt _).comp ((u _).comp (v x))).smoothGermWithin⟩

lemma sweptFrame_nice (x) :
    RegularFrameAt (TangleCategory.cylinder Manifold.Collars.planeDisk) p.sweptFrame x :=
  (p.smoothFrames_easedConfig.nice x.2 trivial x.1).sweep_one

private lemma steady (c : FramedConfigurations.FramedPoints w)
    (x : (TangleCategory.cylinder Manifold.Collars.planeDisk).X)
    (h : ∀ᶠ t : Band in 𝓝 x.2, p.easedConfig t = c) :
    makeField p.sweptFrame 1 x =
      gaugePull (TangleCategory.cylinder Manifold.Collars.planeDisk) Prod.fst 1
        (makeField c.conf.w 1) x := by
  refine Fiber.ext ?_ (div_one (1 : Circle)).symm
  change p.sweptFrame x = pullFrame (TangleCategory.cylinder Manifold.Collars.planeDisk) Prod.fst
    c.conf.w x
  rw [← sweepFrame_const]
  exact sweepFrame_germ ((continuous_snd.continuousAt.eventually h).mono
    (fun _ e => by rw [e]))

open Skein.Cylinder in
lemma sweptFrame_collar :
    Collared Manifold.Collars.planeDisk.cylinder p.sweptFrame
      (FramedPoints.ends a.conf b.conf).w := by
  refine ⟨midTime, fun z hz => (MatchesBoundary.sep.mp
    (show MatchesBoundary Manifold.Collars.planeDisk.cylinder (disjointUnion (unphasedBoundary a.conf) (unphasedBoundary b.conf)).field
      (makeField p.sweptFrame 1) z from ?_)).1⟩
  rcases z with ⟨x|x,t⟩ <;> change t.val < 1/2 at hz
  · refine (fromBoundary_inl ..).mpr (p.steady a _ ?_)
    have k : (ClosedBand.innerLeft t).val < -1/3 := by change t.val-1 < _; linarith
    exact (continuous_subtype_val.continuousAt.eventually (gt_mem_nhds k)).mono fun u hu =>
      (congrArg _ (show bandParameter u.val = 0 from Real.smoothTransition.zero_of_nonpos (by linarith))).trans p.left
  · refine (fromBoundary_inr ..).mpr (p.steady b _ ?_)
    have k : 1/3 < (ClosedBand.innerRight t).val := by change _ < -(t.val-1); linarith
    exact (continuous_subtype_val.continuousAt.eventually (lt_mem_nhds k)).mono fun u hu =>
      (congrArg _ (show bandParameter u.val = 1 from Real.smoothTransition.one_of_one_le (by linarith))).trans p.right

def sweptFrameSpec : CylinderTangle a.conf b.conf :=
  ofRegularFrameAt p.sweptFrame_nice p.sweptFrame_collar (by
    obtain ⟨K, c, h⟩ := p.smoothFrames.conf_compact cell.compact
    refine ⟨_, c.prod (isCompact_univ (X := ClosedBand)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨h _ (ease_mem _) (supp_sweepFrame.mp hz), trivial⟩)

private opaque sweptRepresentative :
    {g : FramedPath a b → CylinderTangle a.conf b.conf // g = sweptFrameSpec} := ⟨_, rfl⟩

def sweptTangle := sweptRepresentative.val p

lemma sweptTangle_w : p.sweptTangle.w = p.sweptFrame :=
  congrArg (fun c => c.w) (congrFun sweptRepresentative.prop p)

lemma sweptTangle_shot (t) : sliceFrame t p.sweptTangle.w = (p.easedConfig t).conf.w := by
  rw [sweptTangle_w]
  exact slice_sweepFrame _ t

lemma layer_shot (t) :
    sliceFrame t (Layer p.sweptTangle) =
      (p.curve (CylinderMovie.transition t.val)).wire.tangle.w := by
  have et : p.easedConfig (rescaleHeight t) = p.curve (CylinderMovie.transition t.val) :=
    congrArg (p.curve ∘ CylinderMovie.transition) (show (_+1)/2 = _ from
      show (2*t.val-1+1)/2 = t.val by ring)
  rw [← et, FramedPoints.wire, meridianWire_w, ← sweptTangle_shot]
  funext x
  exact ((smoothAt_id.pair (smoothAt_const t)).pullFrame_comp
      (smooth_meridianProjection Manifold.Collars.planeDisk _) _).trans
    (smoothAt_fst.pullFrame_comp (smoothAt_id.pair (smoothAt_const (B := openBand) (rescaleHeight t))) p.sweptTangle.w (x := x)).symm

def decoratedWirePath : ObjectPath (decoratedTangle a.wire) (decoratedTangle b.wire) where
  curve t := decoratedTangle (p.curve t).wire
  start := by rw [p.left]
  finish := by rw [p.right]
  smoothFamily := p.smoothFrames.wide cell.compact

lemma realizesTransport {K : BallOperations} (a' : WireMovie K a.wire b.wire)
    (h : Traces (p.decoratedWirePath.flattenEnds.curve ∘ Subtype.val) a'.val) :
    BallGerm.RepresentsGerms a'.val (sheet K p.sweptTangle).toPhasedDiagram := by
  refine ⟨⟨?_, h.pins.symm⟩, fun _ _ => congrFun (a'.admissible.bare rfl) _⟩
  change Layer p.sweptTangle = _
  funext z
  let W (t : OpenUnit) := (p.curve (CylinderMovie.transition t.val)).wire.tangle.w
  have off : z ∉ a'.val.centers := by
    rw [BallGerm.GermDiagram.centers, h.pins]
    simp [BallGerm.centers]
  have reg : z.1 ∈ TangleCategory.support (W z.2) → Surjective (W z.2 z.1) :=
    (regularFrameAt_tangle _ _).surjective
  exact (sweepFrame_unique_scalar (regular_layer p.sweptTangle z)
    (.of_forall fun _ => congrFun (p.layer_shot _) _) reg).symm.trans
    (sweepFrame_unique_scalar (a'.admissible.phaseCompatible z off).regularFrame
      (.of_forall fun _ => congrArg Fiber.frame (congrFun (h.slices _) _)) reg)

variable [HasMovieOperations] {K : BallOperations} {S : PhasedCategories} {r : FilmEvaluation K S}
  {m : WireTransport S .bare} {P : GradedEvaluation r}

lemma evaluate_trace_decoratedWirePath (H : TransportsEvaluation m P) :
    P.evaluate (p.decoratedWirePath.trace K) = p.transport m := by
  rcases p with ⟨f, rfl, rfl, h⟩
  rw [transport_eq]
  let p : FramedPath (f 0) (f 1) := ⟨f, rfl, rfl, h⟩
  exact H _ p.wire_smoothMotion p.decoratedWirePath (fun _ => rfl)

theorem transport_roll (H : TransportsEvaluation m P) :
    p.transport m = sheetValue r p.sweptTangle :=
  (p.evaluate_trace_decoratedWirePath H).symm.trans
    (P.via _ _ (p.realizesTransport _ (p.decoratedWirePath.flattenEnds.run_spec K
            p.decoratedWirePath.flattenEnds_constantNearEnds)))

end FramedPath

namespace FramedPath

open Skein.Projection.Braid
open scoped ContDiff
variable {w : SignedWords} {a b : FramedConfigurations.FramedPoints w} (p : FramedPath a b)

private lemma half (u : ℝ) : Real.smoothTransition u = 1/2 ↔ u = 1/2 := by
  constructor
  · intro h
    have e := (div_eq_iff (Real.smoothTransition.pos_denom u).ne').mp h
    have k : 0 < u := lt_of_not_ge fun n => by
      rw [Real.smoothTransition.zero_of_nonpos n] at h
      norm_num at h
    have l : u < 1 := lt_of_not_ge fun n => by
      rw [Real.smoothTransition.one_of_one_le n] at h
      norm_num at h
    have g : expNegInvGlue u = expNegInvGlue (1-u) := by linarith
    simp [expNegInvGlue, k.not_ge, (sub_pos.mpr l).not_ge] at g
    linarith
  · rintro rfl
    apply (div_eq_iff (Real.smoothTransition.pos_denom _).ne').mpr
    rw [show (1 : ℝ)-1/2 = 1/2 by norm_num]
    ring

lemma bandParameter_half (x : ℝ) : bandParameter x = 1/2 ↔ x = 0 :=
  (half _).trans (by constructor <;> intro h <;> linarith)

private lemma transition_speed :
    HasDerivAt Real.smoothTransition 2 (1/2) := by
  have d (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹^2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have r := d (1/2)
  have c := (d _).comp _ ((hasDerivAt_id' (1/2 : ℝ)).const_sub 1)
  have nz := (Real.smoothTransition.pos_denom (1/2)).ne'
  convert! r.div (r.add c) nz using 1
  dsimp
  rw [eq_div_iff (pow_ne_zero _ nz), show (1 : ℝ)-1/2 = 1/2 by norm_num]
  ring

lemma bandParameter_speed : HasDerivAt bandParameter 3 0 := by
  have g := ((((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2).const_mul 3).sub_const 1
  have e := transition_speed
  rw [show (1 : ℝ)/2 = 3*((0+1)/2)-1 by norm_num] at e
  convert! e.comp (h := fun x => 3*((x+1)/2)-1) 0 g using 1
  norm_num

abbrev view (x : V) := (y x, z x)

def outline (A : SortedChart a) (i : Fin w.n) (t : ℝ) :=
  view ((p.curve (bandParameter t)).pos (A.e i))

lemma outline_inj (A : SortedChart a) (t) : Injective (strandAt (p.outline A) t) := by
  have v : Injective view := by
    intro x z h
    ext k
    fin_cases k
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  exact v.comp ((p.curve (bandParameter t)).inj.comp A.e.injective)

lemma outline_range (A : SortedChart a) (t : Band) :
    (fun x : Manifold.Collars.planeDisk.X => view x.val) '' {x | (x,t) ∈ TangleCategory.support p.sweptTangle.w} =
      range (strandAt (p.outline A) t.val) := by
  have e : {x | (x,t) ∈ TangleCategory.support p.sweptTangle.w} = range (p.easedConfig t).pt := by
    ext x
    rw [sweptTangle_w, mem_ofPred, supp_sweepFrame, spot_support, SetLike.mem_coe,
        FramedPoints.conf_shows]
  rw [e, ← A.e.surjective.range_comp (p.easedConfig t).pt, ← range_comp]
  rfl

namespace Linear
variable {p} (h : p.Linear)
include h

private lemma formula (A : SortedChart a) (i) :
    p.outline A i = fun t =>
      view ((1-bandParameter t) • a.pos (A.e i) + bandParameter t • b.pos (A.e i)) := by
  funext t
  rw [outline, h _ (ease_mem _)]
  rfl

lemma diff (A : SortedChart a) (i) : Differentiable ℝ (p.outline A i) := by
  have u : Differentiable ℝ bandParameter :=
    (show ContDiff ℝ ∞ bandParameter from Real.smoothTransition.contDiff.comp
      (by fun_prop)).differentiable (by simp)
  rw [h.formula]
  unfold view y z
  fun_prop

lemma head (A : SortedChart a) (i t) :
    (p.outline A i t).1 =
      (1-bandParameter t) * y (a.pos (A.e i)) + bandParameter t * y (b.pos (A.e i)) := by
  rw [h.formula]
  rfl

lemma speed (A : SortedChart a) (i) :
    slopeY (p.outline A) 0 i = -3*y (a.pos (A.e i)) + 3*y (b.pos (A.e i)) := by
  unfold slopeY
  simp only [h.head]
  exact (((bandParameter_speed.const_sub 1).mul_const _).add
      (bandParameter_speed.mul_const _)).deriv

variable {A : SortedChart a} {B : SortedChart b}

private lemma keeps {i j} (ij : i < j)
    (g : y (b.pos (A.e i)) < y (b.pos (A.e j))) (t) :
    (p.outline A i t).1 < (p.outline A j t).1 := by
  rw [h.head, h.head]
  have k := A.inc ij
  have r : bandParameter t ∈ unitIntervalSet := ease_mem _
  rcases r.1.eq_or_lt with e | lt
  · rw [← e]; simpa using k
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left k.le (sub_nonneg.mpr r.2))
    (mul_lt_mul_of_pos_left g lt)

theorem empty (e : A.e = B.e) :
    Projection.Braid.Diagram (p.outline A) [] := by
  refine ⟨fun i _ _ => h.diff A i _, fun _ _ => outline_inj .., .nil, nofun, ?_⟩
  intro x _ _ _ tie
  have inc : StrictMono (fun i => (p.outline A i x).1) :=
    fun _ _ ij => h.keeps ij (by rw [e]; exact B.inc ij) x
  exact (tie.ne (inc.injective tie.eq)).elim

variable {i j : Fin w.n} (s : AdjacentSwap A B i j)
include s

private lemma crossed (x) :
    (p.outline A i x).1 = (p.outline A j x).1 ↔ x = 0 := by
  rw [h.head, h.head, s.ordinate_swap, s.ordinate_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ← bandParameter_half]
  constructor
  · intro e
    have ne := sub_ne_zero.mpr (A.inc s.lt).ne
    apply mul_left_cancel₀ ne
    linear_combination - e / 2
  · intro e; rw [e]; ring

private lemma other {k l} (lt : k < l) (exc : ¬ (k = i ∧ l = j)) (x) :
    (p.outline A k x).1 < (p.outline A l x).1 :=
  h.keeps lt (by
    rw [s.ordinate_swap, s.ordinate_swap]; exact A.inc (swapped_lt s.adj lt exc)) _

private lemma ties {x k l} (t : Tie (p.outline A) x k l) :
    x = 0 ∧ (k = i ∧ l = j ∨ k = j ∧ l = i) := by
  rcases t.ne.lt_or_gt with kl|lk
  · by_cases r : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := r
      exact ⟨(h.crossed s x).mp t.eq, .inl ⟨rfl, rfl⟩⟩
    exact ((h.other s kl r x).ne t.eq).elim
  · by_cases r : l = i ∧ k = j
    · obtain ⟨rfl, rfl⟩ := r
      exact ⟨(h.crossed s x).mp t.eq.symm, .inr ⟨rfl, rfl⟩⟩
    exact ((h.other s lk r x).ne' t.eq).elim

theorem single : ∃ e, Projection.Braid.Diagram (p.outline A) [⟨0, i.val, e⟩] := by
  let bit := decide ((p.outline A i 0).2 < (p.outline A j 0).2)
  have tie : Tie (p.outline A) 0 i j := ⟨s.lt.ne, (h.crossed s _).mpr rfl⟩
  refine ⟨bit,fun i _ _ => h.diff A i _,fun _ _ => outline_inj ..,by simp,?_,
    fun x _ _ _ t => ⟨_, List.mem_cons_self, (h.ties s t).1.symm⟩⟩
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  refine ⟨(show 0 ∈ strandInterval by constructor <;> norm_num), i, j, tie,
    fun t => (h.ties s t).2, ?_, ?_, rfl⟩
  · rw [h.speed, h.speed, s.ordinate_swap, s.ordinate_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
    linarith [A.inc s.lt]
  · have lower : {k | (p.outline A k 0).1 < (p.outline A i 0).1} = Iio i := by
      ext k
      constructor
      · intro lt
        change k < i
        rcases lt_trichotomy k i with r | rfl | r
        · exact r
        · exact (lt_irrefl (p.outline A k 0).1 lt).elim
        · by_cases e : k = j
          · subst k; exact (tie.eq.not_gt lt).elim
          exact ((h.other s r (fun w => e w.2) 0).not_gt lt).elim
      exact fun ki => h.other s ki (fun w => s.lt.ne w.2) 0
    change _ = i.val
    rw [lower, ← Finset.coe_Iio, ncard_coe_finset, Fin.card_Iio]

end Linear
end FramedPath

end Annulus.ParallelCores.FramedConfigurations

end

end OAI.Geometry.ExoticSphere
