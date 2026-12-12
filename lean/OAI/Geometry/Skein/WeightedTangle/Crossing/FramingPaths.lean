import OAI.Analysis.PositiveDeterminant.SmoothPath
import OAI.Geometry.Skein.WeightedTangle.Crossing.Model

/-!
Smooth paths of framings connect the collar data used in braid presentations. Concatenation and
sweeping preserve the endpoint conditions.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open _root_.CategoryTheory
variable {P Q : Topology.Prism}

/-- Smooth one-parameter family with a stop at each end. -/
structure SmoothFramingPath (m : ℝ → Framing) : Prop where
  smooth (i) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (m z.1).frame i z.2)
  stop : ∃ r, InteriorRadius r ∧ ∀ t i, ConstantNearEnds ((m t).frame i) r
  left : m =ᶠ[𝓝 0] (fun _ => m 0)
  right : m =ᶠ[𝓝 1] (fun _ => m 1)

namespace SmoothFramingPath

variable {m n : ℝ → Framing}

lemma plot (h : SmoothFramingPath m) :
    FramingPlot (fun t : Topology.Prism.interval => m t.val) where
  frame i p x := by
    apply Eventually.of_forall
    intro _ _
    have d : SmoothAt ((vec Topology.Prism.interval.E).prod R) (vec (ℝ × ℝ))
        (fun z => (z.1, z.2)) (p.val, x) :=
      smoothAt_fst.prodVec smoothAt_snd
    exact ⟨_, d.post _ (h.smooth i) rfl, .of_forall fun _ _ => rfl⟩
  constantNearEnds := let ⟨_, d, s⟩ := h.stop; ⟨_, d, fun _ => s _⟩

lemma const (a : Framing) : SmoothFramingPath (fun _ => a) :=
  ⟨fun i => (a.smooth i).comp contDiff_snd,
    let ⟨_, d, t⟩ := a.constantNearEnds; ⟨_, d, fun _ => t⟩, .refl _ _, .refl _ _⟩

lemma rev (h : SmoothFramingPath m) : SmoothFramingPath (fun t => m (1-t)) where
  smooth i := (h.smooth i).comp
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  stop := let ⟨_, d, t⟩ := h.stop; ⟨_, d, fun _ => t _⟩
  left := by
    rw [sub_zero]
    refine h.right.comp_tendsto (g := fun t => 1-t) ?_
    simpa using! (continuous_const (y := (1 : ℝ))).sub continuous_id' |>.tendsto 0
  right := by
    rw [sub_self]
    refine h.left.comp_tendsto (g := fun t => 1-t) ?_
    simpa using! (continuous_const (y := (1 : ℝ))).sub continuous_id' |>.tendsto 1

def join (m n : ℝ → Framing) (t : ℝ) : Framing :=
  if t ≤ 1/2 then m (2*t) else n (2*t - 1)

lemma join_left (t : Topology.Prism.interval) :
    join m n (t.val / 2) = m t.val := by
  have h : (t.val : ℝ) ≤ 1 := t.prop.2
  rw [join, ite_eq_left (by linarith), show 2 * ((t.val : ℝ) / 2) = t.val by ring]

lemma join_right (e : m 1 = n 0) (t : Topology.Prism.interval) :
    join m n ((1+t.val)/2) = n t.val := by
  have h : 0 ≤ (t.val : ℝ) := t.prop.1
  rw [join]

  generalize (t.val : ℝ) = x at *
  split
  · have : x = 0 := by linarith
    rw [this, ← e]; norm_num
  · congr 1; ring

lemma join_zero : join m n 0 = m 0 := by norm_num [join]

lemma join_one : join m n 1 = n 1 := by norm_num [join]

lemma smooth_join (h : SmoothFramingPath m) (k : SmoothFramingPath n) (e : m 1 = n 0) :
    SmoothFramingPath (join m n) := by
  let a (t : ℝ) := 2*t
  let b (t : ℝ) := a t - 1
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul contDiff_id
  have hb : ContDiff ℝ ∞ b := ha.sub contDiff_const
  have ea {t} (l : t < 1/2) : join m n =ᶠ[𝓝 t] m ∘ a :=
    (gt_mem_nhds l).mono fun _ i => ite_eq_left (le_of_lt i)
  have eb {t} (l : 1/2 < t) : join m n =ᶠ[𝓝 t] n ∘ b :=
    (lt_mem_nhds l).mono fun _ i => ite_eq_right (not_le.mpr i)
  have seam : join m n =ᶠ[𝓝 (1/2)] m ∘ a := by
    have A := ha.continuous.tendsto (1/2)
    have B := hb.continuous.tendsto (1/2)
    rw [show a _ = 1 by norm_num [a]] at A
    rw [show b _ = 0 by norm_num [a, b]] at B
    filter_upwards [h.right.comp_tendsto A, k.left.comp_tendsto B] with t am bn
    rw [join]; split; rfl
    exact bn.trans (am.trans e).symm
  constructor

  · intro i
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases le_or_gt z.1 (1/2) with l|l
    · have u : join m n =ᶠ[𝓝 z.1] m ∘ a :=
        l.lt_or_eq.elim ea (fun d => d.symm ▸ seam)
      refine ((h.smooth i).comp
        ((ha.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq ?_
      exact (continuous_fst.continuousAt.eventually u).mono fun y v =>
        congrArg (fun b : Framing => b.frame i y.2) v
    · refine ((k.smooth i).comp
        ((hb.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq ?_
      exact (continuous_fst.continuousAt.eventually (eb l)).mono fun y v =>
        congrArg (fun b : Framing => b.frame i y.2) v
  · obtain ⟨_, d, u⟩ := h.stop
    obtain ⟨_, d', v⟩ := k.stop
    refine ⟨_, d.max d', fun t i => ?_⟩
    rw [join]; split
    · exact (u _ _).sub (le_max_left ..)
    exact (v _ _).sub (le_max_right ..)
  · have A := ha.continuous.tendsto 0
    rw [show a _ = 0 by norm_num [a]] at A
    rw [join_zero]
    exact (ea (by norm_num)).trans (h.left.comp_tendsto A)
  · have B := hb.continuous.tendsto 1
    rw [show b _ = 1 by norm_num [a, b]] at B
    rw [join_one]
    exact (eb (by norm_num)).trans (k.right.comp_tendsto B)

def Reach (x y : Framing) : Prop := ∃ f : ℝ → Framing, SmoothFramingPath f ∧ f 0 = x ∧ f 1 = y

lemma Reach.symm {a b} (h : Reach a b) : Reach b a :=
  let ⟨_, f, l, r⟩ := h
  ⟨_, f.rev, (by simpa using r), (by simpa using l)⟩

lemma Reach.trans {a b c} (i : Reach a b) (j : Reach b c) : Reach a c :=
  let ⟨_, f, l, r⟩ := i
  let ⟨_, g, u, v⟩ := j
  ⟨_, f.smooth_join g (r.trans u.symm), join_zero.trans l, join_one.trans v⟩

def smoothStep (t : ℝ) := Real.smoothTransition (2*t - 1/2)

lemma smoothStep_smooth : ContDiff ℝ ∞ smoothStep :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma smoothStep_mem (t) : smoothStep t ∈ unitInterval :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma smoothStep_left : smoothStep =ᶠ[𝓝 0] (fun _ => 0) :=
  (gt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num)).mono fun t (i : _ < _) =>
    Real.smoothTransition.zero_of_nonpos (by linarith)

lemma smoothStep_right : smoothStep =ᶠ[𝓝 1] (fun _ => 1) :=
  (lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num)).mono fun t (i : _ < _) =>
    Real.smoothTransition.one_of_one_le (by linarith)

private lemma cap (r : ℝ) (d : InteriorRadius r) :
    ∃ (c : ℝ → ℝ) (s : ℝ), ContDiff ℝ ∞ c ∧ InteriorRadius s ∧ ConstantNearEnds c s ∧
      ∀ x, c x = x ∨ ∃ e, far r e x ∧ far r e (c x) := by
  obtain ⟨s, j, hs⟩ := exists_between d.2
  have sd : InteriorRadius s := ⟨d.1.trans j, hs⟩
  have d0 := d.1
  let b (x : ℝ) := Real.smoothTransition ((x-r)/(s-r))
  have b0 {x} (h : x ≤ r) : b x = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have b1 {x} (h : s ≤ x) : b x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith))
  let c (x : ℝ) := x + (b x * (1-x) - b (-x) * (1+x))
  have flip (x) : c (-x) = -c x := by unfold c; rw [neg_neg]; ring
  have pos {x} (h : r < x) : r < c x := by
    have bnn : 0 ≤ b x := Real.smoothTransition.nonneg _
    have bl : b x ≤ 1 := Real.smoothTransition.le_one _
    have l := convex_Ioi r (𝕜 := ℝ) h d.2
      (sub_nonneg.mpr bl) bnn (by ring)
    rw [show c x = (1-b x) • x + b x • (1 : ℝ) by
      unfold c; rw [b0 (x:= -x) (by linarith),smul_eq_mul]; ring]

    exact l
  have tail (e x) (h : far s e x) : c x = tip e := by
    have rt (y) (k : s < y) : c y = 1 := by
      unfold c; rw [b1 k.le, b0 (by linarith)]; ring
    cases e
    · rw [← neg_neg x, flip (-x), rt _ (lt_neg.mpr h)]
      rfl
    exact rt x h
  refine ⟨c, s, ?_, sd, fun e x h => (tail e x h).trans (tail e _ (sd.far e)).symm, fun x => ?_⟩
  · have : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
    unfold c; fun_prop
  rcases le_or_gt x r with h|h
  · rcases le_or_gt (-x) r with j|j
    · left; unfold c; rw [b0 h, b0 j]; ring
    exact .inr ⟨false, lt_neg.mpr j, lt_neg.mpr (by rw [← flip]; exact pos j)⟩
  exact .inr ⟨true, h, pos h⟩

lemma framing_ext {u v : Framing} (h : ∀ i x, u.frame i x = v.frame i x) : u = v := by
  cases u; cases v
  congr
  funext i x
  exact h i x

lemma smoothFramingPath_smoothStep (g : ℝ → Framing)
    (sm : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × ℝ => (g z.1).frame i z.2))
    (stop : ∃ r, InteriorRadius r ∧ ∀ t i, ConstantNearEnds ((g t).frame i) r) :
    SmoothFramingPath (g ∘ smoothStep) where
  smooth i := (sm i).comp ((smoothStep_smooth.comp contDiff_fst).prodMk contDiff_snd)
  stop := let ⟨_, d, s⟩ := stop; ⟨_, d, fun _ => s _⟩
  left := by
    rw [comp_apply, smoothStep_left.eq_of_nhds]
    exact smoothStep_left.fun_comp g
  right := by
    rw [comp_apply, smoothStep_right.eq_of_nhds]
    exact smoothStep_right.fun_comp g

lemma connected (a b : Framing) (F : Bool → ℝ × ℝ → FrameMap)
    (sm : ∀ i, ContDiff ℝ ∞ (F i)) (p : ∀ i z, 0 < (F i z).det)
    {r} (d : InteriorRadius r) (s : ∀ i t, ConstantNearEnds (fun x => F i (t, x)) r)
    (l : ∀ i x, F i (0, x) = a.frame i x)
    (u : ∀ i x, F i (1, x) = b.frame i x) : Reach a b := by

  let g (t) : Framing := ⟨fun i x => F i (t, x), fun i _ => p i _,
    fun i => (sm i).comp (contDiff_const.prodMk contDiff_id),
    r, d, fun i => s i t⟩
  refine ⟨_, smoothFramingPath_smoothStep g sm ⟨r, d, fun t i => s i t⟩, ?_, ?_⟩
  · rw [comp_apply, smoothStep_left.eq_of_nhds]; exact framing_ext l
  rw [comp_apply, smoothStep_right.eq_of_nhds]; exact framing_ext u

private lemma connected_to_id (a : Framing) (id : Framing)
    (hi : ∀ i x, id.frame i x = .id ℝ _) : Reach a id := by
  let mid : Framing :=
    ⟨fun i _ => a.frame i 0, fun i _ => a.pos i _, fun _ => contDiff_const,
      _, interiorRadius_shape, fun _ _ _ _ => rfl⟩
  apply Reach.trans (b := mid)
  · obtain ⟨r, d, t⟩ := a.constantNearEnds
    obtain ⟨c, s, sm, d', e, reg⟩ := cap r d
    refine connected _ _ (fun i z => a.frame i ((1-z.1) * c z.2))
      (fun i => (a.smooth i).comp (by fun_prop)) (fun i _ => a.pos i _) d'
      (fun _ _ w x h => by dsimp; rw [e w x h]) (fun i x => ?_) (fun _ _ => by simp [mid])
    simp only [sub_zero, one_mul]
    rcases reg x with h|⟨w,k,l⟩
    · rw [h]
    exact (t i w _ l).trans (t i w _ k).symm

  choose g sm l u p _ using fun i =>
    Analysis.PositiveDeterminant.exists_smooth_path_of_det_pos (a.pos i 0)
  exact (connected id mid (fun i z => g i z.1) (fun i => (sm i).comp contDiff_fst)
    (fun i _ => p i _) interiorRadius_shape (fun _ _ _ _ _ => rfl)
    (fun i x => (l i).trans (hi i x).symm) (fun i _ => u i)).symm

/-- Smooth connectivity. -/
theorem reaches (a b : Framing) : Reach a b :=
  let id : Framing :=
    ⟨fun _ _ => .id ℝ _,fun _ _ => by simp [ContinuousLinearMap.det],
      fun _ => contDiff_const, _, interiorRadius_shape, fun _ _ _ _ => rfl⟩
  (connected_to_id a id (fun _ _ => rfl)).trans (connected_to_id b id (fun _ _ => rfl)).symm

end SmoothFramingPath

theorem exists_framing_path (a b : Framing) :
    ∃ (P : Topology.Prism) (p q : P) (w : P → Framing), FramingPlot w ∧ w p = a ∧ w q = b :=
  let ⟨_, h, l, r⟩ := SmoothFramingPath.reaches a b
  ⟨Topology.Prism.interval, 0, 1, _, h.plot, l, r⟩

end

end OAI.Geometry.Skein.WeightedTangle.Crossing

/-! On each piece of a finite cover, replace a straight path by an eased one. This is a genuine
`SmoothFramingPath` because of the smooth patches through points of the piece (including the
boundary) and because easing has unrestricted smoothness. -/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open _root_.CategoryTheory
variable {P Q : Topology.Prism}

open OAI.Topology.AffinePlot

namespace SmoothPaths

variable {m : P → Framing} {s : Piece P.s}

def SmoothOnPiece (m : P → Framing) (s : Piece P.s) : Prop :=
  ∀ i z, PlotAt.patch (A := R) (B := FrameSpace) (fun p x => (m p).frame i x) z s

lemma smoothOnPiece (h : FramingPlot m) : ∀ᶠ s in cover P.s, SmoothOnPiece m s :=
  let ⟨_, d, t⟩ := h.constantNearEnds
  eventually_all.mpr fun i =>
    patch_all d (h.frame i) (fun p => t p i)

lemma SmoothOnPiece.path (j : SmoothOnPiece m s)
    {f : ℝ → s.v} (sm : ContDiff ℝ ∞ (fun x => (f x).val))
    (i) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (m (s.i (f z.1))).frame i z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨g, w, e⟩ := j i (s.i (f z.1), z.2) (f z.1).prop
  have h : SmoothAt (vec (ℝ × ℝ)) ((vec P.E).prod R)
      (fun p => ((f p.1).val, p.2)) z :=
    (smoothAt_id.post _ (sm.comp contDiff_fst) rfl).pair (smoothAt_id.post _ contDiff_snd _)

  refine ((smoothAt_self_iff ..).mp ((fun a => SmoothAt.comp (p := h) a)
        w)).self_of_nhds.congr_of_eventuallyEq ?_
  have ct : Continuous (fun p : ℝ × ℝ => (s.i (f p.1), p.2)) := by
    refine Continuous.prodMk ?_ continuous_snd
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact sm.continuous.comp continuous_fst
  exact ((ct.tendsto z).eventually e).mono fun x a => (a (f _).prop).symm

lemma SmoothOnPiece.plot (j : SmoothOnPiece m s) (mpp : FramingPlot m)
    {f : Q.E → P.E} (sm : ContDiff ℝ ∞ f)
    (v : ∀ q : Q, f q.val ∈ s.v) :
    FramingPlot (fun q => m ⟨_, s.sub (v q)⟩) where
  constantNearEnds := let ⟨_, d, t⟩ := mpp.constantNearEnds; ⟨_, d, fun _ => t _⟩
  frame i q x := by
    let k (q : Q) : P := ⟨_, s.sub (v q)⟩
    obtain ⟨g, w, e⟩ := j i (k q, x) (v q)
    have h : SmoothAt ((vec Q.E).prod R) ((vec P.E).prod R)
        (fun z => (f z.1, z.2)) (q.val, x) :=
      (smoothAt_fst.post _ sm rfl).pair smoothAt_snd
    refine .of_forall fun _ _ => ⟨_, (fun a => SmoothAt.comp (p := h) a) w, ?_⟩
    have ct : Continuous (fun p : Q × ℝ => (k p.1, p.2)) := by
      refine Continuous.prodMk ?_ continuous_snd
      apply IsInducing.subtypeVal.continuous_iff.mpr
      exact sm.continuous.comp (continuous_subtype_val.comp continuous_fst)
    exact ((ct.tendsto (q, x)).eventually e).mono fun z a _ => a (v _)

open SmoothFramingPath

variable (p q : s.v)

def affineLine : ℝ →ᵃ[ℝ] P.E :=
  AffineMap.lineMap p.val q.val

def route (t : Topology.Prism.interval) : s.v :=
  ⟨affineLine p q t.val, s.cell.convex.mapsTo_lineMap p.prop q.prop t.prop⟩

def affineSegment : Topology.Prism.interval ⟶ P :=
  ⟨fun t => s.i (route p q t), .affine Topology.Prism.interval.cell (affineLine p q) (fun _ => rfl)⟩

lemma affineSegment_zero : affineSegment p q 0 = s.i p :=
  Subtype.ext (AffineMap.lineMap_apply_zero (k := ℝ) _ _)

lemma affineSegment_one : affineSegment p q 1 = s.i q :=
  Subtype.ext (AffineMap.lineMap_apply_one (k := ℝ) _ _)

lemma smooth : ContDiff ℝ ∞ (affineLine p q) :=
  (contDiff_id.smul (contDiff_const (c := q.val - p.val))).add (contDiff_const (c := p.val))

def smoothedSegment (t : ℝ) : P := affineSegment p q ⟨_, smoothStep_mem t⟩

lemma smoothedSegment_left : smoothedSegment p q =ᶠ[𝓝 0] fun _ => s.i p :=
  smoothStep_left.mono fun _ e =>
    (congrArg (affineSegment p q) (Subtype.ext e)).trans (affineSegment_zero p q)

lemma smoothedSegment_right : smoothedSegment p q =ᶠ[𝓝 1] fun _ => s.i q :=
  smoothStep_right.mono fun _ e =>
    (congrArg (affineSegment p q) (Subtype.ext e)).trans (affineSegment_one p q)

lemma SmoothOnPiece.smoothFramingPath (j : SmoothOnPiece m s) (mpp : FramingPlot m) :
    SmoothFramingPath (m ∘ smoothedSegment p q) where
  smooth i := j.path (f := fun t => route p q ⟨_, smoothStep_mem t⟩)
    ((smooth p q).comp smoothStep_smooth) i
  stop := let ⟨_, d, t⟩ := mpp.constantNearEnds; ⟨_, d, fun _ => t _⟩
  left := by
    rw [comp_apply, (smoothedSegment_left p q).eq_of_nhds]
    exact (smoothedSegment_left p q).fun_comp m
  right := by
    rw [comp_apply, (smoothedSegment_right p q).eq_of_nhds]
    exact (smoothedSegment_right p q).fun_comp m

abbrev Square := Topology.Prism.interval.prod Topology.Prism.interval

private def time (z : Square) : Topology.Prism.interval :=
  ⟨(1-z.val.2)*z.val.1 + z.val.2*smoothStep z.val.1,
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1) z.prop.1 (smoothStep_mem _)
      (sub_nonneg.mpr z.prop.2.2) z.prop.2.1 (sub_add_cancel ..)⟩

def sweep (z : Square) : P := affineSegment p q (time z)

lemma SmoothOnPiece.sweep_plot (j : SmoothOnPiece m s) (mpp : FramingPlot m) :
    FramingPlot (m ∘ sweep p q) := by
  have sm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => affineLine p q ((1-z.2)*z.1+z.2*smoothStep z.1)) :=
    (smooth p q).comp
      (((contDiff_const.sub contDiff_snd).mul contDiff_fst).add
        (contDiff_snd.mul (smoothStep_smooth.comp contDiff_fst)))
  exact j.plot (Q := Square) mpp sm (fun z => (route p q (time z)).prop)

open OAI.Topology.Prism

lemma sweep_bot (t : Topology.Prism.interval) :
    sweep p q (Topology.Prism.pair t 0) = affineSegment p q t :=
  congrArg (affineSegment p q) (Subtype.ext (by
    change ((1 : ℝ)-0)*_ + 0*_ = _
    rw [sub_zero, one_mul, zero_mul, add_zero]; rfl))

lemma sweep_top (t : Topology.Prism.interval) :
    sweep p q (Topology.Prism.pair t 1) = smoothedSegment p q t.val :=
  congrArg (affineSegment p q) (Subtype.ext (by
    change ((1 : ℝ)-1)*_ + 1*_ = _
    rw [sub_self, zero_mul, one_mul, zero_add]
    rfl))

lemma sweep_0 (t : Topology.Prism.interval) :
    sweep p q (Topology.Prism.pair 0 t) = s.i p := by
  rw [← affineSegment_zero p q]
  refine congrArg (affineSegment p q) (Subtype.ext ?_)
  change _ * (0 : ℝ) + _ * smoothStep 0 = 0
  rw [smoothStep_left.eq_of_nhds, mul_zero, mul_zero, add_zero]

lemma sweep_1 (t : Topology.Prism.interval) :
    sweep p q (Topology.Prism.pair 1 t) = s.i q := by
  rw [← affineSegment_one p q]
  refine congrArg (affineSegment p q) (Subtype.ext ?_)
  change _ * (1 : ℝ) + _ * smoothStep 1 = 1
  rw [smoothStep_right.eq_of_nhds, mul_one, mul_one, sub_add_cancel]

/-- Finite chain argument. -/
lemma chain (T : P → P → Prop)
    (trans : ∀ p q r, T p q → T q r → T p r)
    (refl : ∀ p, T p p)
    (localStep : ∀ᶠ s in cover P.s, ∀ p q, T (s.i p) (s.i q))
    (u v : P) : T u v := by
  classical
  let f (x : P.E) : Prop := ∀ h, T u ⟨x, h⟩
  have h : (discrete Prop).Piecewise f P.s := by
    apply Piecewise.of_cover P.cell
    filter_upwards [localStep] with s step
    let p : s.v := ⟨_, s.cell.nonempty.choose_spec⟩
    refine ⟨T u (s.i p), fun x hx => propext ⟨fun a => ?_, fun b _ => ?_⟩⟩
    · exact trans _ _ _ (a _) (step ⟨x, hx⟩ p)
    · exact trans _ _ _ b (step p ⟨x, hx⟩)
  have a : f u.val := fun _ => refl u
  rw [h.eq_of_discrete P.cell.convex.isPreconnected u.prop v.prop] at a
  exact a _

end SmoothPaths

end

end OAI.Geometry.Skein.WeightedTangle.Crossing
