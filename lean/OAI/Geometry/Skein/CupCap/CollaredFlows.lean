import OAI.Geometry.Skein.CupCap.FlowHomotopy
import OAI.Geometry.Skein.CylinderSpacing

/-!
Collared flows compose along a common end. Interpolation between compatible flows preserves
regularity and gives a homotopy with fixed tails.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff

open LittleDisks
open OAI.Geometry.Skein.CylinderReparam hiding concat

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2}
variable {A : Set ℝ} {b c : ℝ × ℝ → ℝ} {w v u : ℝ}

lemma flowHomotopy_full (hb : Flow b A) (hc : Flow c A)
    (low : ∀ x, b (x, -1) = c (x, -1)) (high : ∀ x, b (x, 1) = c (x, 1)) :
    Nonempty (FlowHomotopy A ∅ b c) := by
  obtain ⟨d, ⟨f⟩, ⟨g⟩⟩ := flowHomotopy hb hc low high (k := fun _ => 1)
    (fun _ => right_mem_Icc.mpr zero_le_one) contDiff_const (fun _ h => (h rfl).elim)
  obtain ⟨s, _⟩ := SmoothCutoff.available zero_lt_one
  let r (p : ℝ) (z : ℝ × ℝ) :=
    f.f (s (2*p+1)) z + g.f (s (1-2*p)) z - d z
  have jl (p) (hp : p ≤ 0) : r p = f.f (s (2*p+1)) := by
    ext; dsimp only [r]
    rw [s.east (show 1 ≤ 1-2*p by linarith), g.finish, add_sub_cancel_right]
  have jr (p) (hp : 0 ≤ p) : r p = g.f (s (1-2*p)) := by
    ext; dsimp only [r]
    rw [s.east (show 1 ≤ 2*p+1 by linarith), f.finish, add_sub_cancel_left]
  refine ⟨⟨r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ h => h.elim⟩⟩
  · have a := f.smooth.comp
      ((s.smooth.comp ((contDiff_const (c := 2) |>.mul
        (contDiff_fst (F := ℝ × ℝ))).add (contDiff_const (c := 1)))).prodMk contDiff_snd)
    have b := g.smooth.comp
      ((s.smooth.comp ((contDiff_const (c := 1)).sub ((contDiff_const (c := 2)).mul
        (contDiff_fst (F := ℝ × ℝ))))).prodMk contDiff_snd)
    have v := (f.flow 1).smooth
    rw [f.finish] at v
    exact (a.add b).sub (v.comp contDiff_snd)
  · intro p; rcases le_total p 0 with h|h
    · rw [jl p h]; exact f.flow _
    · rw [jr p h]; exact g.flow _
  · obtain ⟨i, hi, fi⟩ := f.collar
    obtain ⟨j, hj, gj⟩ := g.collar
    refine ⟨_, max_lt hi hj, fun p => ?_⟩
    rcases le_total p 0 with h|h
    · rw [jl p h]; exact (fi _).mono (le_max_left ..)
    · rw [jr p h]; exact (gj _).mono (le_max_right ..)
  · rw [jl _ (by norm_num), s.west (by norm_num), f.start]
  · rw [jr _ (by norm_num), s.west (by norm_num), g.start]
  · intro p x; rcases le_total p 0 with h|h
    · rw [jl p h, f.west]
    · rw [jr p h, g.west, low]
  · intro p x; rcases le_total p 0 with h|h
    · rw [jl p h, f.east]
    · rw [jr p h, g.east, high]

variable {e d d' : Cylinder.Boundary h Y} {a : DecoratedTangle e.signature}
  {x y z : DecoratedTangle d.signature}

lemma FlowMovie.motion
    (hb : FlowMovie a A b w v x y)
    (hc : FlowMovie a A c w v x y)
    (low : ∀ x, b (x, -1) = c (x, -1)) (high : ∀ x, b (x, 1) = c (x, 1)) (K : BallOperations) :
    Motion h (ambientWeight d.signature) (hb.movie K).val (hc.movie K).val :=
  hb.motion_of_flowHomotopy (flowHomotopy_full hb.flow hc.flow low high).some K

lemma FlowMovie.concat
    (hb : FlowMovie a A b w v x y)
    (hc : FlowMovie a A c w v y z)
    (meet : ∀ r, b (r, 1) = c (r, -1)) :
    FlowMovie a A (CupCap.concat b c) w v x z := by
  have hf := hb.flow.concat hc.flow meet
  refine ⟨hb.weight, hb.activeRegion, hf, ?_, ?_, ?_⟩
  · obtain ⟨f, hf', p⟩ := hb.flanks
    obtain ⟨g, hg', q⟩ := hc.flanks
    have p' := p.mono (le_max_left f g)
    have q' := q.mono (le_max_right f g)
    refine ⟨_, max_lt hf' hg', Flanks.of_ends hf fun r => ?_⟩
    rw [concat_initial, concat_at_one]
    exact ⟨fun h => ⟨(p' _ _).1 h, (q' _ _).1 h⟩, fun h => ⟨(p' _ _).2 h, (q' _ _).2 h⟩⟩
  · rw [funext (concat_initial _ _), hb.start]
  · rw [funext (concat_at_one _ _), hc.finish]

structure CollaredFlow (A : Set ℝ) (b : ℝ × ℝ → ℝ) (w v : ℝ) : Prop where
  flow : Flow b A
  flanks : ∃ c, c < 1 ∧ Flanks b w v c

lemma FlowMovie.collaredFlow (hb : FlowMovie a A b w v x y) : CollaredFlow A b w v :=
  ⟨hb.flow, hb.flanks⟩

def joinFlows (f : OrderedPair) (u : ℝ) (b c : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  b (f.l.toHomothety⁻¹.f z.1, z.2) + c (f.r.toHomothety⁻¹.f z.1, z.2) - u

lemma scale_smooth (g : Homothety ℝ) : ContDiff ℝ ∞ g.f :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

variable {f : OrderedPair} {r t : ℝ}

lemma CollaredFlow.west (hb : CollaredFlow A b w v) {s : Homothety ℝ}
    (hr : r ≤ s.lo) :
    ∀ᶠ x in 𝓝 r, ∀ t, b (s⁻¹.f x, t) = w := by
  obtain ⟨d, hd, p⟩ := hb.flanks
  filter_upwards [(scale_smooth s⁻¹).continuous.continuousAt (x := r)
    (eventually_le_nhds (((s.low _).mpr hr).trans_lt (neg_lt_neg hd)))] with x hx t
  exact (p _ _).1 hx

lemma CollaredFlow.east (hb : CollaredFlow A b w v) {s : Homothety ℝ}
    (hr : s.hi ≤ r) :
    ∀ᶠ x in 𝓝 r, ∀ t, b (s⁻¹.f x, t) = v := by
  obtain ⟨d, hd, p⟩ := hb.flanks
  filter_upwards [(scale_smooth s⁻¹).continuous.continuousAt (x := r)
    (eventually_ge_nhds (hd.trans_le ((s.high _).mpr hr)))] with x hx t
  exact (p _ _).2 hx

lemma width {g : Interval} {m d : ℝ} (mle : m ≤ g.r) (hd : d < 1) (x : ℝ) :
    (x ≤ -(1-m*(1-d)) → g.toHomothety⁻¹.f x ≤ -d) ∧
    (1-m*(1-d) ≤ x → d ≤ g.toHomothety⁻¹.f x) := by
  have h := mul_le_mul_of_nonneg_right mle (show 0 ≤ 1-d by linarith)
  constructor
  · intro hx
    rw [← g.mono.le_iff_le, g.f_inv, Homothety.f, smul_eq_mul]
    have v := g.neg_one_le_lo
    rw [Homothety.lo_eq] at v
    linarith
  · intro hx
    rw [← g.mono.le_iff_le, g.f_inv, Homothety.f, smul_eq_mul]
    have v := g.hi_le_one
    rw [Homothety.hi_eq] at v
    linarith

lemma CollaredFlow.rescale (hb : CollaredFlow A b w v) (g : Interval) :
    CollaredFlow A (fun z => b (g.toHomothety⁻¹.f z.1, z.2)) w v := by
  obtain ⟨d, hd, p⟩ := hb.flanks
  exact ⟨hb.flow.reframe _, 1-g.r*(1-d), sub_lt_self _ (mul_pos g.pos (sub_pos.mpr hd)),
    fun x t => ⟨fun hx => (p _ _).1 ((width le_rfl hd x).1 hx),
      fun hx => (p _ _).2 ((width le_rfl hd x).2 hx)⟩⟩

lemma joinFlows_left (hc : CollaredFlow A c u v) (hr : r ≤ f.r.lo) :
    joinFlows f u b c =ᶠ[𝓝 (r, t)] fun z => b (f.l.toHomothety⁻¹.f z.1, z.2) := by
  filter_upwards [continuous_fst.continuousAt (hc.west hr)] with z hz
  rw [joinFlows, hz z.2, add_sub_cancel_right]

lemma joinFlows_right (hb : CollaredFlow A b w u) (hr : f.l.hi ≤ r) :
    joinFlows f u b c =ᶠ[𝓝 (r, t)] fun z => c (f.r.toHomothety⁻¹.f z.1, z.2) := by
  filter_upwards [continuous_fst.continuousAt (hb.east hr)] with z hz
  rw [joinFlows, hz z.2, add_sub_cancel_left]

lemma CollaredFlow.joinFlows (hb : CollaredFlow A b w u) (hc : CollaredFlow A c u v)
    (f : OrderedPair) :
    CollaredFlow A (joinFlows f u b c) w v := by
  constructor
  · apply Flow.of_clear
    · rintro ⟨x, t⟩
      rcases le_total x f.r.lo with h|h
      · exact ((hb.rescale f.l).flow.clear _).congr (joinFlows_left hc h)
      · exact ((hc.rescale f.r).flow.clear _).congr (joinFlows_right hb (f.le.trans h))
    · exact fun _ _ _ h => sub_le_sub (add_le_add (hb.flow.mono _ h) (hc.flow.mono _ h)) le_rfl
    · obtain ⟨d, hd, p⟩ := hb.flow.collar
      obtain ⟨e, he, q⟩ := hc.flow.collar
      have p' := Collar.mono p (le_max_left d e)
      have q' := Collar.mono q (le_max_right d e)
      refine ⟨_, max_lt hd he, fun x t => ?_⟩
      dsimp only [CupCap.joinFlows]
      constructor
      · intro h
        rw [(p' _ t).1 h, (q' _ t).1 h]
      · intro h
        rw [(p' _ t).2 h, (q' _ t).2 h]
  · obtain ⟨d, hd, p⟩ := (hb.rescale f.l).flanks
    obtain ⟨e, he, q⟩ := (hc.rescale f.r).flanks
    have p' := p.mono (le_max_left d e)
    have q' := q.mono (le_max_right d e)
    refine ⟨_, max_lt hd he, fun x t => ?_⟩
    dsimp only [Flanks] at p' q'
    dsimp only [CupCap.joinFlows]
    constructor
    · intro h
      rw [(p' x t).1 h, (q' x t).1 h, add_sub_cancel_right]
    · intro h
      rw [(p' x t).2 h, (q' x t).2 h, add_sub_cancel_left]

/-- A single endpoint scalar line. -/
def timeSlice (b : ℝ × ℝ → ℝ) (t : ℝ) (r : ℝ) := b (r, t)

def inInterval (g : Interval) (p : ℝ → ℝ) (r : ℝ) :=
  p (g.toHomothety⁻¹.f r)

def joinProfiles (f : OrderedPair) (u : ℝ) (p q : ℝ → ℝ) (r : ℝ) :=
  inInterval f.l p r + inInterval f.r q r - u

lemma inInterval_mul (g h : Interval) (p : ℝ → ℝ) :
    inInterval (g*h) p = inInterval g (inInterval h p) := by
  funext r
  dsimp only [inInterval]
  change p ((g.toHomothety * h.toHomothety)⁻¹.f r) = _
  rw [mul_inv_rev, Homothety.mul_f]

lemma joinProfiles_constantDecoration (f : OrderedPair) (u : ℝ) (p : ℝ → ℝ) :
    joinProfiles f u p (fun _ => u) = inInterval f.l p := by
  funext; simp only [joinProfiles, inInterval, add_sub_cancel_right]

lemma constantDecoration_joinProfiles (f : OrderedPair) (u : ℝ) (p : ℝ → ℝ) :
    joinProfiles f u (fun _ => u) p = inInterval f.r p := by
  funext; simp only [joinProfiles, inInterval, add_sub_cancel_left]

lemma inInterval_joinProfiles (g : Interval) (f : OrderedPair) (u : ℝ) (p q : ℝ → ℝ) (r : ℝ) :
    inInterval g (joinProfiles f u p q) r =
      inInterval (g*f.l) p r + inInterval (g*f.r) q r - u := by
  rw [inInterval_mul, inInterval_mul]
  rfl

lemma joinProfiles_align {i j k l : OrderedPair}
    (hl : j.l * i.l = k.l) (hm : j.l * i.r = k.r * l.l) (hr : j.r = k.r * l.r)
    (u v : ℝ) (p q t : ℝ → ℝ) :
    joinProfiles j v (joinProfiles i u p q) t =
      joinProfiles k u p (joinProfiles l v q t) := by
  funext r
  conv_lhs => rw [joinProfiles]
  conv_rhs => rw [joinProfiles]
  rw [inInterval_joinProfiles, inInterval_joinProfiles, hl, hm, hr]
  ring

lemma timeSlice_smooth (hb : Flow b A) (t : ℝ) : ContDiff ℝ ∞ (timeSlice b t) :=
  hb.smooth.comp (contDiff_id.prodMk contDiff_const)

lemma pushMark_eq_reparam (g : Interval) (p : Field (infiniteCylinder Y)) :
    g.pushMark p = pullParam straightR p g.toHomothety⁻¹.f := by
  rw [Interval.pushMark_def, ← gaugePull_one]
  rfl

lemma inInterval_pullProfile (a : ExtendedDecoration e) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (g : Interval) :
    pullProfile a (inInterval g p) = g.pushMark (pullProfile a p) := by
  rw [pushMark_eq_reparam]
  exact funext fun _ =>
    (pullParam_pullParam a.field (smooth_line (scale_smooth _)) (smooth_line hp)).symm

variable [IntervalOperations]
variable {x' y' : DecoratedTangle d'.signature}

lemma joinFlows_pullProfile (hb : CollaredFlow A b w u) (hc : CollaredFlow A c u v)
    (hx : pullProfile a.flat (timeSlice b t) = x.flat.field)
    (hx' : pullProfile a.flat (timeSlice c t) = x'.flat.field)
    (ed : d.tgt = d'.src) (f : OrderedPair) :
    pullProfile a.flat (timeSlice (joinFlows f u b c) t) =
      (CylinderReparam.concat x x' ed f).flat.field := by
  funext ⟨y, r⟩
  have tn : Tendsto (fun s : ℝ => (s, t)) (𝓝 r) (𝓝 (r, t)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  rcases le_total r f.r.lo with hr|hr
  · rw [concat_left _ _ _ _ _ hr, ← hx, ← inInterval_pullProfile _ (timeSlice_smooth hb.flow t)]
    exact pullParam_germ a.flat.field ((joinFlows_left hc hr).comp_tendsto tn)
  · rw [concat_right _ _ _ _ _ (f.le.trans hr), ← hx', ← inInterval_pullProfile _
        (timeSlice_smooth hc.flow t)]
    exact pullParam_germ a.flat.field ((joinFlows_right hb (f.le.trans hr)).comp_tendsto tn)

lemma FlowMovie.joinFlows
    (hb : FlowMovie a A b w u x y) (hc : FlowMovie a A c u v x' y')
    (ed : d.tgt = d'.src) (f : OrderedPair) :
    FlowMovie a A (joinFlows f u b c) w v (CylinderReparam.concat x x' ed f)
      (CylinderReparam.concat y y' ed f) :=
  let h := hb.collaredFlow.joinFlows hc.collaredFlow f
  ⟨hb.weight, hb.activeRegion, h.flow, h.flanks,
    joinFlows_pullProfile hb.collaredFlow hc.collaredFlow hb.start hc.start ed f,
    joinFlows_pullProfile hb.collaredFlow hc.collaredFlow hb.finish hc.finish ed f⟩

lemma FlowMovie.rescale
    (hb : FlowMovie a A b w v x y) (g : Interval) :
    FlowMovie a A (fun z => b (g.toHomothety⁻¹.f z.1, z.2)) w v (rescale x g) (rescale y g) := by
  have hf := hb.collaredFlow.rescale g
  refine ⟨hb.weight, hb.activeRegion, hf.flow, hf.flanks, ?_, ?_⟩
  · rw [rescale_flat, ← hb.start]
    exact inInterval_pullProfile _ (timeSlice_smooth hb.flow (-1)) _
  · rw [rescale_flat, ← hb.finish]
    exact inInterval_pullProfile _ (timeSlice_smooth hb.flow 1) _

end

end OAI.Geometry.Skein.CupCap

/-! Scalar cups and caps at a `OrderedPair`, and their bounds in compact families. -/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff

open LittleDisks CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}

namespace SmoothCutoff
variable (s : SmoothCutoff) (g : OrderedPair)

abbrev cupFlow := s.cup g.l.toHomothety g.r.toHomothety

abbrev capFlow := s.cap g.l.toHomothety g.r.toHomothety

lemma cupFlow_regular : Flow (s.cupFlow g) := s.cup_flow g.le

lemma capFlow_regular : Flow (s.capFlow g) := s.cap_flow g.le

lemma cupFlow_start : timeSlice (s.cupFlow g) (-1) = fun _ => -1 :=
  funext fun _ => s.sweep_bot ..

lemma cupFlow_finish : timeSlice (s.cupFlow g) 1 = joinProfiles g 1 s.f (-s.f) := by
  funext x
  rw [timeSlice, cupFlow, cup, sweep_top]
  dsimp only [joinProfiles, inInterval, Pi.neg_apply, doubleProfile, SmoothCutoff.interval]
  ring

lemma capFlow_start : timeSlice (s.capFlow g) (-1) = joinProfiles g (-1) (-s.f) s.f := by
  funext x
  rw [timeSlice, capFlow, cap, sweep_bot]
  dsimp only [joinProfiles, inInterval, Pi.neg_apply, doubleProfile, SmoothCutoff.interval]
  ring

lemma capFlow_finish : timeSlice (s.capFlow g) 1 = fun _ => 1 :=
  by funext; rw [timeSlice,capFlow,cap,sweep_top]

lemma constantOnTail : CollaredFlow (Ioo (-1) 1) (s.f ∘ Prod.fst) (-1) 1 := by
  obtain ⟨c, hc, e⟩ := s.tail
  have hn : RegularProfile s.f := ⟨s.smooth, s.mem, fun x hx => (s.pos x hx).ne'⟩
  refine ⟨hn.constantParam, c, hc, fun x t => ⟨?_, e x⟩⟩
  intro hx
  change s x = _
  rw [← neg_neg x, s.neg, e (-x) (by linarith)]

lemma constantOnTail_neg : CollaredFlow (Ioo (-1) 1) ((-s.f) ∘ Prod.fst) 1 (-1) := by
  have hn : RegularProfile s.f := ⟨s.smooth, s.mem, fun x hx => (s.pos x hx).ne'⟩
  obtain ⟨c, hc, e⟩ := s.constantOnTail.flanks
  exact ⟨hn.opposite.constantParam, c, hc, fun x t =>
    ⟨fun hx => neg_eq_iff_eq_neg.mpr ((e x t).1 hx),
      fun hx => congrArg Neg.neg ((e x t).2 hx)⟩⟩

variable {k : ℕ}

structure Family (P : OpenManifold k) (t : Set P.X) (s : P.X → SmoothCutoff) : Prop where
  smooth : Smoothly P t straightR straightR (fun p => (s p).f)
  tail : ∃ c, c < 1 ∧ ∀ p ∈ t, ∀ x, c ≤ x → s p x = 1

namespace Family

variable {P : OpenManifold k} {t : Set P.X} {s : P.X → SmoothCutoff}
variable {f : P.X → OrderedPair}

lemma const (s : SmoothCutoff) : Family P t (fun _ => s) :=
  let ⟨_, hc, e⟩ := s.tail
  ⟨.fixed (fun _ => smooth_line s.smooth), _, hc, fun _ _ => e⟩

private theorem both (hs : Family P t s) :
    ∃ c, c < 1 ∧ ∀ p ∈ t, ∀ x,
      (x ≤ -c → s p x = -1) ∧ (c ≤ x → s p x = 1) := by
  obtain ⟨c, hc, e⟩ := hs.tail
  refine ⟨_, hc, fun p hp x => ⟨?_, e p hp x⟩⟩
  intro hx
  rw [← neg_neg x, (s p).neg, e p hp (-x) (by linarith)]

lemma collars (hs : Family P t s) (f : P.X → OrderedPair) :
    ∃ c, c < 1 ∧ ∀ p ∈ t,
      CupCap.Collar ((s p).cupFlow (f p)) c ∧ CupCap.Collar ((s p).capFlow (f p)) c := by
  obtain ⟨c, hc, e⟩ := hs.both
  have col (p : P.X) (hp : p ∈ t) (a b : ℝ → ℝ) : CupCap.Collar ((s p).sweep a b) c := by
    intro x y
    rw [sweep_bot, sweep_top]
    constructor
    · intro hy
      apply sweep_step0
      rw [step, (e p hp y).1 hy]; norm_num
    · intro hy
      apply sweep_step1
      rw [step, (e p hp y).2 hy]; norm_num
  exact ⟨_, hc, fun _ hp => ⟨col _ hp _ _, col _ hp _ _⟩⟩

lemma flanks (hs : Family P t s) (hf : OrderedPair.Family P t f) (ht : IsCompact t) :
    ∃ c, c < 1 ∧ ∀ p ∈ t,
      Flanks ((s p).cupFlow (f p)) (-1) (-1) c ∧
      Flanks ((s p).capFlow (f p)) 1 1 c := by
  obtain ⟨l, hl, hle⟩ := hf.l.radius ht
  obtain ⟨r, hr, hre⟩ := hf.r.radius ht
  obtain ⟨d, hd, e⟩ := hs.both
  refine ⟨1 - min l r * (1-d),
    sub_lt_self _ (mul_pos (lt_min hl hr) (sub_pos.mpr hd)),
    fun p hp => ?_⟩
  have v := width ((min_le_left l r).trans (hle p hp)) hd
  have u := width ((min_le_right l r).trans (hre p hp)) hd
  have hil (x : ℝ)
      (hx : x ≤ -(1 - min l r * (1-d)) ∨ 1 - min l r * (1-d) ≤ x) :
      (s p).doubleProfile (f p).l.toHomothety (f p).r.toHomothety x = -1 := by
    dsimp only [doubleProfile, SmoothCutoff.interval]
    rcases hx with hx|hx
    · rw [(e p hp _).1 ((v x).1 hx), (e p hp _).1 ((u x).1 hx)]; ring
    · rw [(e p hp _).2 ((v x).2 hx), (e p hp _).2 ((u x).2 hx)]; ring
  constructor
  · intro x y
    dsimp only [cupFlow, cup, sweep]
    exact ⟨fun hx => by rw [hil x (.inl hx)]; ring, fun hx => by rw [hil x (.inr hx)]; ring⟩
  · intro x y
    dsimp only [capFlow, cap, sweep]
    exact ⟨fun hx => by rw [hil x (.inl hx)]; ring, fun hx => by rw [hil x (.inr hx)]; ring⟩

lemma smoothly (hs : Family P t s) (hf : OrderedPair.Family P t f) :
    Smoothly P t vecR2 straightR (fun p => (s p).cupFlow (f p)) ∧
    Smoothly P t vecR2 straightR (fun p => (s p).capFlow (f p)) := by
  suffices h : ∀ (z : P.X × (ℝ × ℝ)), z.1 ∈ t →
      SmoothGermWithin (P.prod vecR2) straightR
        (fun w => (s w.1).cupFlow (f w.1) w.2) (Prod.fst ⁻¹' t) z ∧
      SmoothGermWithin (P.prod vecR2) straightR
        (fun w => (s w.1).capFlow (f w.1) w.2) (Prod.fst ⁻¹' t) z
    from ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩
  intro z hz
  let Q (a : P.X × (ℝ × ℝ) → ℝ) :=
    SmoothGermWithin (P.prod vecR2) straightR a (Prod.fst ⁻¹' t) z
  have qc (c : ℝ) : Q (fun _ => c) := (smoothAt_const _).smoothGermWithin
  have qs {x} (hx : Q x) : Q (fun w => s w.1 (x w)) :=
    (hs.smooth _ hz).comp (smoothAt_fst.smoothGermWithin.pair hx) hz self_mem_nhdsWithin
  have qg {g : P.X → Interval} (hg : HeightFamily P t g) :
      Q (fun w => (s w.1).interval (g w.1).toHomothety w.2.1) := by
    apply qs
    have n := (hg z.1 hz).inv hz
    have l :=
      n.comp (A := P.prod vecR2) (t := Prod.fst ⁻¹' t) (a := z) smoothAt_fst.smoothGermWithin hz
        self_mem_nhdsWithin
    exact l.f ((smooth_x.comp smoothAt_snd).smoothGermWithin)
  have qh := ((qg hf.l).sub (qg hf.r)).sub (qc 1)
  have qt : Q (fun w => (s w.1).step w.2.2) := by
    have p := (qc 1).add (qs ((smooth_t.comp smoothAt_snd).smoothGermWithin))
    unfold step
    rw [show (fun (w : P.X × (ℝ × ℝ)) => (1 + s w.1 w.2.2)/2) =
      fun w => (1 + s w.1 w.2.2) * (2 : ℝ)⁻¹ from funext fun _ => div_eq_mul_inv ..]
    exact p.mul (qc _)
  exact ⟨(qc (-1)).add ((qh.sub (qc (-1))).mul qt),
    qh.neg.add (((qc 1).sub qh.neg).mul qt)⟩

end Family

lemma cupFlow_collaredFlow : CollaredFlow (Ioo (-1) 1) (s.cupFlow g) (-1) (-1) :=
  let ⟨_, hc, q⟩ := (Family.const s).flanks (P := straightR) (t := unitIntervalSet)
    (.const g) (show IsCompact unitIntervalSet from isCompact_Icc)
  ⟨s.cupFlow_regular g, _, hc, (q 0 (left_mem_Icc.mpr zero_le_one)).1⟩

lemma capFlow_collaredFlow : CollaredFlow (Ioo (-1) 1) (s.capFlow g) 1 1 :=
  let ⟨_, hc, q⟩ := (Family.const s).flanks (P := straightR) (t := unitIntervalSet)
    (.const g) (show IsCompact unitIntervalSet from isCompact_Icc)
  ⟨s.capFlow_regular g, _, hc, (q 0 (left_mem_Icc.mpr zero_le_one)).2⟩

lemma ext {s t : SmoothCutoff} (h : ∀ x, s x = t x) : s = t := by
  cases s; cases t; cases funext h; rfl

private theorem shared_tail (s t : SmoothCutoff) :
    ∃ c, c < 1 ∧ ∀ x, c ≤ x → s x = 1 ∧ t x = 1 :=
  let ⟨_, cs, ps⟩ := s.tail; let ⟨_, ct, pt⟩ := t.tail
  ⟨_, max_lt cs ct, fun _ hx =>
    ⟨ps _ ((le_max_left ..).trans hx), pt _ ((le_max_right ..).trans hx)⟩⟩

private theorem not_both_saturated {s t : SmoothCutoff} {x : ℝ}
    (hs : s x ∉ Ioo (-1) 1) (ht : t x ∉ Ioo (-1) 1) :
    s x = t x := by
  rcases le_total 0 x with hx|hx
  · have h (s : SmoothCutoff) (hs : s x ∉ Ioo (-1) 1) : s x = 1 :=
      (s.mem x).2.eq_or_lt.resolve_right (fun k => hs ⟨lt_of_lt_of_le (by norm_num)
        (s.zero ▸ s.mono hx), k⟩)
    exact (h s hs).trans (h t ht).symm
  · have h (s : SmoothCutoff) (hs : s x ∉ Ioo (-1) 1) : -1 = s x := by
      have u := s.mono hx
      rw [s.zero] at u
      exact (s.mem x).1.eq_or_lt.resolve_right (fun k => hs ⟨k, u.trans_lt zero_lt_one⟩)
    exact (h s hs).symm.trans (h t ht)

def blend (s t : SmoothCutoff) (r : ℝ) : SmoothCutoff where
  f x := (1-cutoff r)*s x + cutoff r*t x
  smooth := (contDiff_const.mul s.smooth).add (contDiff_const.mul t.smooth)
  neg x := by rw [s.neg,t.neg]; ring
  mem x := convex_Icc _ _ (s.mem x) (t.mem x)
    (sub_nonneg.mpr (cutoff_le r)) (cutoff_nonneg r) (sub_add_cancel ..)
  mono := fun _ _ h => add_le_add
    (mul_le_mul_of_nonneg_left (s.mono h) (sub_nonneg.mpr (cutoff_le r)))
    (mul_le_mul_of_nonneg_left (t.mono h) (cutoff_nonneg r))
  tail := by
    obtain ⟨c, hc, q⟩ := shared_tail s t
    refine ⟨_, hc, fun x hx => ?_⟩
    rw [(q x hx).1, (q x hx).2]
    ring
  pos x hx := by
    have e := (((s.smooth.differentiable (by simp) x).hasDerivAt.const_mul (1-cutoff r)).add
      ((t.smooth.differentiable (by simp) x).hasDerivAt.const_mul (cutoff r))).deriv
    change 0 < deriv ((fun z => (1-cutoff r)*s z) + (fun z => cutoff r*t z)) x
    rw [e]
    rcases (cutoff_nonneg r).eq_or_lt with h|h
    · rw [← h] at hx ⊢
      simpa using s.pos x (by simpa using hx)
    rcases (cutoff_le r).eq_or_lt with k|k
    · rw [k] at hx ⊢
      simpa using t.pos x (by simpa using hx)
    by_cases hs : s x ∈ Ioo (-1) 1
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr k) (s.pos x hs))
        (mul_nonneg h.le t.mono.deriv_nonneg)
    by_cases ht : t x ∈ Ioo (-1) 1
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_pos.mpr k).le s.mono.deriv_nonneg)
        (mul_pos h (t.pos x ht))
    exact (ht (by
      rwa [not_both_saturated hs ht,
        ← add_mul, sub_add_cancel, one_mul] at hx)).elim

lemma blend_apply (s t : SmoothCutoff) (r x : ℝ) :
    s.blend t r x = (1-cutoff r)*s x + cutoff r*t x := rfl

lemma blend_zero (t : SmoothCutoff) : s.blend t 0 = s :=
  ext fun _ => by rw [blend_apply,cutoff_zero]; ring

lemma blend_one (t : SmoothCutoff) : s.blend t 1 = t :=
  ext fun _ => by rw [blend_apply,cutoff_one]; ring

lemma blend_family (s t : SmoothCutoff) : Family straightR unitIntervalSet (s.blend t) := by
  obtain ⟨c, hc, q⟩ := shared_tail s t
  refine ⟨?_, _, hc, fun _ _ x hx => by rw [blend_apply, (q x hx).1, (q x hx).2]; ring⟩
  intro z _
  have h : SmoothGermWithin (straightR.prod straightR) straightR (fun w => cutoff w.1)
      (Prod.fst ⁻¹' unitIntervalSet) z :=
    smoothAt_fst.smoothGermWithin.congr ((eventually_mem_set.mpr self_mem_nhdsWithin).mono
      fun _ h => (cutoff_eq h).symm)
  exact (((smoothAt_const (B := straightR) (1 : ℝ)).smoothGermWithin.sub h).mul
    ((smooth_line s.smooth).comp smoothAt_snd).smoothGermWithin).add
    (h.mul ((smooth_line t.smooth).comp smoothAt_snd).smoothGermWithin)

end SmoothCutoff

lemma Covers.blend {s t : SmoothCutoff} {a : ExtendedDecoration e}
    (hs : Covers s a) (ht : Covers t a) (r : ℝ) :
    Covers (s.blend t r) a := by
  obtain ⟨d, hd, p, fx⟩ := hs
  obtain ⟨c, hc, q, fy⟩ := ht
  refine ⟨min d c, lt_min hd hc, ?_, fun x hx => ?_⟩
  · rcases le_total d c with h|h
    · rw [min_eq_left h]; exact p
    · rw [min_eq_right h]; exact q
  · rw [SmoothCutoff.blend_apply,
      fx x ⟨(neg_le_neg (min_le_left ..)).trans hx.1, hx.2.trans (min_le_left ..)⟩,
      fy x ⟨(neg_le_neg (min_le_right ..)).trans hx.1, hx.2.trans (min_le_right ..)⟩]
    ring

end

end OAI.Geometry.Skein.CupCap
