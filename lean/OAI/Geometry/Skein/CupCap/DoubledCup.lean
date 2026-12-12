import OAI.Geometry.Skein.CupCap.SnakeIsotopies

/-!
The nested pair of cups deforms to a single cup on the concatenated cylinder. Reparametrization
controls the two halves of the deformation.
-/

/-! Given x literally reads from the band a by a suitable monotone profile p, bands read from x
read also from a, by postcomposing the scalar with p. -/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open LittleDisks CylinderReparam
open scoped ContDiff

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {K : BallOperations}

variable {e d d' : Cylinder.Boundary h Y} {x : DecoratedTangle e.signature}
  {a : DecoratedTangle d.signature}
  {A : Set ℝ} {p : ℝ → ℝ} {B : ℝ × ℝ → ℝ} {w v : ℝ}

structure Reparametrizes (x : DecoratedTangle e.signature) (a : DecoratedTangle d.signature)
    (A : Set ℝ) (p : ℝ → ℝ) :
    Prop where
  weight : d.src.phases = e.src.phases
  activeRegion : ActiveRegion a.flat.field A
  smooth : ContDiff ℝ ∞ p
  mono : Monotone p
  mem : MapsTo p (Icc (-1) 1) (Icc (-1) 1)
  sub : ∀ r ∈ Icc (-1 : ℝ) 1, p r ∈ A → r ∈ Ioo (-1) 1 ∧ deriv p r ≠ 0
  read : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ y, pullProfile a.flat p (y, r) = x.flat.field (y, r)

namespace Reparametrizes

variable (hp : Reparametrizes x a A p)
include hp

lemma flow (h : Flow B) : Flow (p ∘ B) A where
  smooth := hp.smooth.comp h.smooth
  mem z := hp.mem (h.mem z)
  mono r := hp.mono.comp (h.mono r)
  collar :=
    let ⟨_, t, c⟩ := h.collar
    ⟨_, t, fun r s => ⟨fun hs => congrArg p ((c r s).1 hs), fun hs => congrArg p ((c r s).2 hs)⟩⟩
  sub z hz := by
    obtain ⟨i, d⟩ := hp.sub _ (h.mem z) hz
    have surj := d_pair_surj (h.sub z i)
    rw [show derivAt vecR2 straightR B z = fderiv ℝ B z from d_self ..] at surj
    change Surjective (fderiv ℝ B z) at surj
    obtain ⟨u, eu⟩ := surj 1
    rw [fderiv_comp _ (hp.smooth.differentiable (by simp) _) (h.smooth.differentiable (by simp) _)]
    intro e
    apply d
    have h : fderiv ℝ p (B z) ((fderiv ℝ B z) u) = 0 := DFunLike.congr_fun e u
    rw [eu, fderiv_apply_one_eq_deriv] at h
    exact h

lemma pullFlow (h : Flow B) : CupCap.pullFlow a.flat (p ∘ B) = CupCap.pullFlow x.flat B := by
  rw [← pullProfile_pullParam _ hp.smooth h.smooth]
  exact funext fun z => pullParam_congr (hp.read _ (h.mem z.2) z.1)

lemma pullProfile {q} (h : RegularProfile q) :
    CupCap.pullProfile a.flat (p ∘ q) = CupCap.pullProfile x.flat q :=
  funext fun z => (pullParam_pullParam _ (smooth_line h.smooth) (smooth_line hp.smooth)).symm.trans
    (pullParam_congr (hp.read _ (h.mem z.2) z.1))

variable {y z : DecoratedTangle d'.signature}

lemma flowMovie (h : FlowMovie x (Ioo (-1) 1) B w v y z) :
    FlowMovie a A (p ∘ B) (p w) (p v) y z :=
  let ⟨_, t, c⟩ := h.flanks
  ⟨hp.weight.trans h.weight, hp.activeRegion, hp.flow h.flow,
    ⟨_, t, fun r s => ⟨fun hr => congrArg p ((c r s).1 hr), fun hr => congrArg p ((c r s).2 hr)⟩⟩,
    (hp.pullProfile h.flow.initial).trans h.start,
    (hp.pullProfile h.flow.regular_at_one).trans h.finish⟩

lemma realizedByFlow {f : Movie K y z} {q u : ℝ → ℝ}
    (h : RealizedByFlow x (Ioo (-1) 1) w v q u f) :
    RealizedByFlow a A (p w) (p v) (p ∘ q) (p ∘ u) f := by
  obtain ⟨_, h, rfl, rfl, rfl⟩ := h
  exact ⟨_, hp.flowMovie h, rfl, rfl,
    Subtype.ext (GermDiagram.ext (congrArg restrictDomain (hp.pullFlow h.flow)) rfl)⟩

omit hp in
lemma compose_cupFlow (p : ℝ → ℝ) (s : SmoothCutoff) (g : OrderedPair) :
    p ∘ joinProfiles g 1 s.f (-s.f) =
      joinProfiles g (p 1) (p ∘ s.f) (p ∘ (-s.f)) := by
  funext r
  simp only [joinProfiles, inInterval, comp_apply, Pi.neg_apply]
  rcases le_total r g.r.lo with h|h
  · rw [s.west ((g.r.low _).mpr h), neg_neg, add_sub_cancel_right, add_sub_cancel_right]
  · rw [s.east ((g.l.high _).mpr (g.le.trans h)),
      add_sub_cancel_left, add_sub_cancel_left]

lemma realizedByFlow_cup [IntervalOperations] {s : SmoothCutoff} (hx : Covers s x.flat)
    (g : OrderedPair) :
    RealizedByFlow a A (p (-1)) (p (-1)) (fun _ => p (-1))
      (joinProfiles g (p 1) (p ∘ s.f) (p ∘ (-s.f))) (cupSmoothCutoff K x g hx) := by
  rw [← compose_cupFlow]
  exact hp.realizedByFlow (RealizedByFlow.cup hx g)

end Reparametrizes

/-- Horizontal reflection of a scalar profile. -/
def backward (p : ℝ → ℝ) (r : ℝ) : ℝ := p (-r)

lemma RealizedByFlow.cup_of_reparam [IntervalOperations] {y : DecoratedTangle e.signature}
    {f : Movie K x y} {u : ℝ → ℝ}
    (h : RealizedByFlow a A w v p u f)
    (mono : Monotone p) (hw : w ∉ A) (hv : v ∉ A) :
    ∃ (s : SmoothCutoff) (hx : Covers s x.flat), ∀ g : OrderedPair,
      RealizedByFlow a A w w (fun _ => w) (joinProfiles g v p (CupCap.backward p))
        (cupSmoothCutoff K x g hx) := by
  obtain ⟨b, hb, ep, _, _⟩ := h
  have span : RegularProfile p A := ep ▸ hb.flow.initial
  obtain ⟨d, hd, F⟩ := hb.flanks
  have west (r : ℝ) (hr : r ≤ -d) : p r = w := by rw [← ep]; exact (F r _).1 hr
  have east (r : ℝ) (hr : d ≤ r) : p r = v := by rw [← ep]; exact (F r _).2 hr
  have ew := west (-1) (neg_le_neg hd.le)
  have ev := east 1 hd.le
  have tell : Reparametrizes x a A p := by
    refine ⟨hb.weight, hb.activeRegion, span.smooth, mono, fun {r} _ => span.mem r,
      fun r _ ha => ⟨⟨?_, ?_⟩, span.sub _ ha⟩, ?_⟩
    · exact lt_of_not_ge (fun h => hw ((west r (h.trans (neg_le_neg hd.le))) ▸ ha))
    · exact lt_of_not_ge (fun h => hv ((east r (hd.le.trans h)) ▸ ha))
    · rw [← ep]
      exact fun _ _ _ => congrFun hb.start _
  obtain ⟨c, hc, hc', hc''⟩ := x.flat.constantEnds
  obtain ⟨s, hs⟩ := SmoothCutoff.available (max_lt hd hc')
  have hx : Covers s x.flat := ⟨c, hc, hc'', fun r hr =>
    hs r ⟨(neg_le_neg (le_max_right ..)).trans hr.1, hr.2.trans (le_max_right ..)⟩⟩
  have id (r) : p (s r) = p r := by
    have dc := le_max_left d c
    have g := neg_le_self (show 0 ≤ max d c from hc.le.trans (le_max_right ..))
    rcases le_or_gt r (-(max d c)) with h|h
    · have l := s.mono h
      rw [hs _ ⟨le_rfl, g⟩] at l
      rw [west _ (l.trans (neg_le_neg dc)), west r (h.trans (neg_le_neg dc))]
    rcases le_or_gt (max d c) r with k|k
    · have l := s.mono k
      rw [hs _ ⟨g, le_rfl⟩] at l
      rw [east _ (dc.trans l), east r (dc.trans k)]
    rw [hs _ ⟨h.le, k.le⟩]
  refine ⟨s, hx, fun g => ?_⟩
  have c := tell.realizedByFlow_cup (K := K) hx g
  rw [ew, ev, show p ∘ s.f = p from funext id,
    show p ∘ (-s.f) = CupCap.backward p from
      funext (fun r => by rw [comp_apply,Pi.neg_apply,← s.neg,id]; rfl)] at c
  exact c

end

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open LittleDisks CylinderReparam
open scoped ContDiff

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {K : BallOperations}

namespace Doubled

abbrev left := OrderedPair.half.l

abbrev right := OrderedPair.half.r

lemma l_start : left.f (-1) = -1 := by rw [OrderedPair.half_l]; norm_num

lemma l_end : left.f 1 = 0 := by rw [OrderedPair.half_l]; norm_num

lemma r_start : right.f (-1) = 0 := by rw [OrderedPair.half_r]; norm_num

lemma r_end : right.f 1 = 1 := by rw [OrderedPair.half_r]; norm_num

def active : Set ℝ := Ioo (-1) 1 \ {0}

lemma low : -1 ∉ active := fun h => lt_irrefl _ h.1.1

lemma high : 1 ∉ active := fun h => lt_irrefl _ h.1.2

lemma seam : 0 ∉ active := fun h => h.2 rfl

private lemma orderedPair_reparametrizes {e d : Cylinder.Boundary h Y}
    (x : DecoratedTangle e.signature) (z : DecoratedTangle d.signature) (g : Interval)
    (weight : d.src.phases = e.src.phases)
    (core : ActiveRegion z.flat.field active)
    (start : g.f (-1) ∉ active)
    (finish : g.f 1 ∉ active)
    (read : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ y,
      z.flat.field (y, g.f r) = g.pushMark x.flat.field (y, g.f r)) :
    Reparametrizes x z active g.f := by
  refine ⟨weight, core, scale_smooth _, g.mono.monotone, ?_, ?_, ?_⟩
  · rintro r ⟨u, v⟩
    exact ⟨g.neg_one_le_lo.trans (g.mono.monotone u), (g.mono.monotone v).trans g.hi_le_one⟩
  · intro r hr ar
    rw [(SmoothCutoff.scale_deriv _ _).deriv]
    exact ⟨⟨lt_of_le_of_ne hr.1 (by rintro rfl; contradiction),
      lt_of_le_of_ne hr.2 (by rintro rfl; contradiction)⟩,
      g.pos.ne'⟩
  · intro r hr y
    refine (pullParam_congr (read r hr y)).trans ?_
    rw [pushMark_eq_reparam, pullParam_pullParam _ (smooth_line (scale_smooth _))
        (smooth_line (scale_smooth _)),
      show g.toHomothety⁻¹.f ∘ g.f = id from funext g.inv_cancel, pullParam_id]

section

variable [IntervalOperations] {e d : Cylinder.Boundary h Y}
  (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature) (ed : e.tgt = d.src)

abbrev concatHalf : DecoratedTangle (e.seq d ed).signature :=
  CylinderReparam.concat x y ed .half

lemma activeRegion : ActiveRegion (concatHalf x y ed).flat.field active := by
  intro r hr
  by_cases ir : r ∈ Ioo (-1) 1
  · have : r = 0 := Classical.byContradiction fun h => hr ⟨ir, h⟩
    subst r
    refine ⟨e.tgt.field, fun z => ?_⟩
    unfold concatHalf
    rw [concat_left _ _ _ _ _ (show 0 ≤ right.lo from r_start.ge), pushMark_eq_reparam]
    apply pullParam_constantDecoration (smooth_line (scale_smooth _))
    exact fun _ => x.flat.east _ ((left.high 0).mpr l_end.le)
  · exact flat_activeRegion _ _ ir

lemma reparametrizes_left :
    Reparametrizes x (concatHalf x y ed) active left.f :=
  orderedPair_reparametrizes _ _ _ rfl (activeRegion x y ed)
    (by rw [l_start]; exact low)
    (by rw [l_end]; exact seam)
    (fun _ hr _ => concat_left _ _ _ _ _ ((left.mono.monotone hr.2).trans OrderedPair.half.le))

lemma reparametrizes_right :
    Reparametrizes y (concatHalf x y ed) active right.f :=
  orderedPair_reparametrizes _ _ _ (e.same.symm.trans (congrArg Boundary.phases ed))
    (activeRegion x y ed)
    (by rw [r_start]; exact seam)
    (by rw [r_end]; exact high)
    (fun _ hr _ => concat_right _ _ _ _ _ (OrderedPair.half.le.trans (right.mono.monotone hr.1)))

end

lemma backward_half (p q : ℝ → ℝ) (u : ℝ) :
    CupCap.backward (joinProfiles .half u p q) = joinProfiles .half u (CupCap.backward q)
      (CupCap.backward p) := by
  funext r
  have l : left.toHomothety⁻¹.f (-r) = - right.toHomothety⁻¹.f r := by
    apply left.mono.injective
    rw [left.f_inv, OrderedPair.half_l]
    have h := right.f_inv r
    rw [OrderedPair.half_r] at h; linarith
  have m : right.toHomothety⁻¹.f (-r) = - left.toHomothety⁻¹.f r := by
    apply right.mono.injective
    rw [right.f_inv, OrderedPair.half_r]
    have h := left.f_inv r
    rw [OrderedPair.half_l] at h; linarith
  simp only [CupCap.backward, joinProfiles, inInterval, l, m]
  rw [add_comm]

lemma backward_smoothCutoff (p : ℝ → ℝ) (s : SmoothCutoff) :
    CupCap.backward (p ∘ s.f) = p ∘ (-s.f) :=
  funext fun r => congrArg p (s.neg r)

lemma joinProfiles_mono (g : OrderedPair) (u : ℝ) {p q : ℝ → ℝ} (hp : Monotone p)
    (hq : Monotone q) :
    Monotone (joinProfiles g u p q) :=
  fun _ _ h => sub_le_sub
    (add_le_add (hp (g.l.toHomothety⁻¹.mono.monotone h)) (hq (g.r.toHomothety⁻¹.mono.monotone h)))
      le_rfl

lemma joinProfiles_outer (p q : ℝ → ℝ) (u : ℝ) :
    joinProfiles thick u (joinProfiles .early u p (fun _ => u)) q =
      joinProfiles outer u p q := by
  funext
  rw [joinProfiles_constantDecoration]
  dsimp only [joinProfiles]
  rw [← inInterval_mul, quarter_first]
  rfl

lemma joinProfiles_doubled (p q m n : ℝ → ℝ) (u v : ℝ) :
    joinProfiles thick u (joinProfiles .early u p (joinProfiles .half v q n)) m =
      joinProfiles .half v (joinProfiles .half u p q) (joinProfiles .half u n m) := by
  rw [← joinProfiles_align OrderedPair.alignL OrderedPair.alignM OrderedPair.alignR,
    joinProfiles_align quarterAlign.left quarterAlign.middle quarterAlign.right]

variable [IntervalOperations] [HasMovieOperations] {e d : Cylinder.Boundary h Y}
    {x : DecoratedTangle e.signature} {y : DecoratedTangle d.signature} (ed : e.tgt = d.src)

abbrev nested (mx : Movie K (constantDecoration e.src) (cupTarget x outer))
    (my : Movie K (constantDecoration d.src) (cupTarget y .half)) :
    Movie K (constantDecoration e.src) (without_expected_type cupTarget
        (concatHalf x y ed) .half) :=
  splice
    (castEndpoints
      (concatPathClass (concatPathClass (idle K x) my ed .early) (idle K x.mirror) ed.symm thick)
      (enclose_constantDecoration x ed) (enclose_target x y ed))
    mx

theorem movieIsotopy {s t : SmoothCutoff} (hx : Covers s x.flat) (hy : Covers t y.flat) :
    ∃ (u : SmoothCutoff) (hz : Covers u (concatHalf x y ed).flat),
      MovieIsotopy (cupSmoothCutoff K (concatHalf x y ed) .half hz)
        (nested ed (cupSmoothCutoff K x outer hx) (cupSmoothCutoff K y .half hy)) := by
  have l := reparametrizes_left x y ed
  have r := reparametrizes_right x y ed
  have sx := l.realizedByFlow (K := K) (RealizedByFlow.positiveCount hx)
  have mx := l.realizedByFlow (K := K) (RealizedByFlow.minus hx)
  have cx := l.realizedByFlow_cup (K := K) hx outer
  have sy := r.realizedByFlow (K := K) (RealizedByFlow.positiveCount hy)
  have cy := r.realizedByFlow_cup (K := K) hy .half
  rw [l_start, l_end] at sx mx cx
  rw [r_start, r_end] at sy cy

  obtain ⟨u, hz, read⟩ := (sx.joinFlows sy ed .half).cup_of_reparam
    (joinProfiles_mono _ _ (left.mono.monotone.comp s.mono) (right.mono.monotone.comp t.mono))
    low high
  specialize read .half
  rw [backward_half, backward_smoothCutoff, backward_smoothCutoff] at read

  have inlay := (sx.joinFlows cy ed .early).joinFlows mx ed.symm thick
  rw [joinProfiles_outer, joinProfiles_doubled] at inlay
  exact ⟨u, hz, read.motion (cx.splice
    (inlay.castEndpoints (enclose_constantDecoration x ed) (enclose_target x y ed)))⟩

end Doubled

end

end OAI.Geometry.Skein.CupCap
