import OAI.Geometry.Skein.CupCap.NestedProfiles

/-!
Deformation of cup and cap profiles realizes both snake identities by isotopies of decorated
cylinders.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff

open LittleDisks CylinderReparam

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2}
variable {A : Set ℝ} {b : ℝ × ℝ → ℝ} {w v : ℝ}
variable {e d : Cylinder.Boundary h Y} {a : DecoratedTangle e.signature}
  {x y : DecoratedTangle d.signature} {s : SmoothCutoff}

lemma FlowMovie.slice (hb : FlowMovie a A b w v x y) (t : OpenUnit) :
    slice t (hb.movie K).val.field =
      gaugePull (TangleCategory.cylinder Y) bandIncl 1 (pullProfile a.flat
          (timeSlice b (bandTime t))) := by
  change CylinderMovie.slice t (restrictDomain _) = _
  rw [slice_restrictDomain]
  exact congrArg (gaugePull (TangleCategory.cylinder Y) bandIncl 1)
    (pullFlow_slice a.flat hb.flow.smooth
    (contDiff_id.prodMk (contDiff_const (c := bandTime t))))

lemma FlowMovie.stationary_field {p : ℝ → ℝ}
    (hb : FlowMovie a A (p ∘ Prod.fst) w v x x) :
    (hb.movie K).val.field = still x := by
  change restrictDomain (pullFlow a.flat _) = _
  have sm : ContDiff ℝ ∞ p := hb.flow.initial.smooth
  have eq : pullProfile a.flat p = x.flat.field := hb.start
  rw [← pullProfile_pullParam a.flat sm contDiff_fst, eq, restrictDomain_pullParam]

lemma FlowMovie.stationary_movie [HasMovieOperations] {p : ℝ → ℝ}
    (hb : FlowMovie a A (p ∘ Prod.fst) w v x x) :
    hb.movie K = idle K x :=
  Subtype.ext (GermDiagram.ext hb.stationary_field rfl)

lemma FlowMovie.trace [HasMovieOperations] (hb : FlowMovie a A b w v x y) (j : ObjectPath x y)
    (hh : ∀ t : OpenUnit, pullProfile a.flat (timeSlice b (bandTime t)) =
        (j.curve (transition t.val)).flat.field) :
    hb.movie K = j.trace K := by
  refine eq_run _ _ _ ⟨rfl, fun t => ?_⟩
  rw [hb.slice, hh, ← ExtendedDecoration.act_field, DecoratedTangle.flat_decoratedTangle]
  rfl

section Glide

def progress (t : ℝ) := transition ((t+1)/2)

lemma progress_bandTime (t : OpenUnit) : progress (bandTime t) = transition t.val := by
  rw [progress, bandTime]
  congr 1; ring

lemma progress_start : progress (-1) = 0 := by
  rw [progress]; norm_num [transition_zero]

lemma progress_finish : progress 1 = 1 := by
  rw [progress]; norm_num [transition_one]

lemma progress_mono : Monotone progress := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

lemma progress_mem (t) : progress t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma progress_smooth : ContDiff ℝ ∞ progress :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_id.add contDiff_const).div_const _)).sub contDiff_const)

/-- Translate a scalar profile. -/
def resizeFlow (p : ℝ → ℝ) (i j : Interval) (z : ℝ × ℝ) :=
  inInterval (i.slide j (progress z.2)) p z.1

lemma resizeFlow_start (p) (i j : Interval) :
    timeSlice (resizeFlow p i j) (-1) = inInterval i p := by
  funext; rw [timeSlice, resizeFlow, progress_start, Interval.slide_zero]

lemma resizeFlow_finish (p) (i j : Interval) :
    timeSlice (resizeFlow p i j) 1 = inInterval j p := by
  funext; rw [timeSlice, resizeFlow, progress_finish, Interval.slide_one]

variable {p : ℝ → ℝ} {i j : Interval}

lemma CollaredFlow.resizeFlow
    (hp : CollaredFlow A (p ∘ Prod.fst) w v)
    (hm : ∀ x, Monotone (fun t => resizeFlow p i j (x, t))) :
    CollaredFlow A (resizeFlow p i j) w v := by
  have pc : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (i.slide j (progress z.2)).c) := by
    simp only [Interval.slide_c, cutoff_eq (progress_mem _)]
    have h := progress_smooth.comp (contDiff_snd (E := ℝ))
    exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_const)
  have pr : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (i.slide j (progress z.2)).r) := by
    simp only [Interval.slide_r, cutoff_eq (progress_mem _)]
    have h := progress_smooth.comp (contDiff_snd (E := ℝ))
    exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_const)
  have flow : Flow (CupCap.resizeFlow p i j) A := by
    refine Flow.of_clear (fun z => ?_) hm ⟨1/2, by norm_num, ?_⟩
    · refine (hp.flow.clear _).change
        (φ := fun z => ((i.slide j (progress z.2)).toHomothety⁻¹.f z.1, z.2))
        (fun z => ((i.slide j (progress z.2)).f z.1, z.2)) ?_ ?_ ?_ ?_
      · simp only [Homothety.inv_f, smul_eq_mul]
        exact ((pr.inv (fun _ => (Interval.slide ..).pos.ne')).mul (contDiff_fst.sub pc)).prodMk
          contDiff_snd
      · exact (pc.add (pr.mul contDiff_fst)).prodMk contDiff_snd
      · intro; simp only [Homothety.f_inv, Prod.mk.eta]
      · intro; simp only [Homothety.inv_cancel, Prod.mk.eta]
    · intro x t
      dsimp only [CupCap.resizeFlow]
      rw [progress_start, progress_finish]
      constructor
      · intro ht
        rw [show progress t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      · intro ht
        rw [show progress t = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
  obtain ⟨d, hd, f⟩ := (hp.rescale i).flanks
  obtain ⟨e, he, g⟩ := (hp.rescale j).flanks
  have f' := f.mono (le_max_left d e)
  have g' := g.mono (le_max_right d e)
  refine ⟨flow, _, max_lt hd he, Flanks.of_ends flow ?_⟩
  intro x
  dsimp only [CupCap.resizeFlow]
  rw [progress_start, progress_finish, Interval.slide_zero, Interval.slide_one]
  exact ⟨fun h => ⟨(f' x 0).1 h, (g' x 0).1 h⟩, fun h => ⟨(f' x 0).2 h, (g' x 0).2 h⟩⟩

private theorem smoothCutoff_le (s : SmoothCutoff) (i j : Interval) (x : ℝ)
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, j.f y ≤ i.f y) :
    inInterval i s.f x ≤ inInterval j s.f x := by
  dsimp only [inInterval]
  rcases le_or_gt (i.toHomothety⁻¹.f x) (-1) with h₁|h₁
  · rw [s.west h₁]
    exact (s.mem _).1
  rcases le_or_gt (i.toHomothety⁻¹.f x) 1 with h₂|h₂
  · apply s.mono
    rw [← j.mono.le_iff_le, j.f_inv]
    exact (h _ ⟨h₁.le, h₂⟩).trans_eq (i.f_inv _)
  · have u : j.hi ≤ i.hi := h _ (right_mem_Icc.mpr (by norm_num))
    have v := u.trans ((i.high _).mp h₂.le)
    rw [s.east ((j.high _).mpr v)]
    exact (s.mem _).2

lemma resizeFlow_mono (s : SmoothCutoff) (h : j.hi ≤ i.lo) (x : ℝ) :
    Monotone (fun t => resizeFlow s.f i j (x, t)) := by
  intro a b hab
  apply smoothCutoff_le
  intro y hy
  have hl : j.f y ≤ i.f y :=
    (j.mono.monotone hy.2).trans (h.trans (i.mono.monotone hy.1))
  simp only [Interval.slide_f, cutoff_eq (progress_mem _)]
  linarith [mul_nonneg (sub_nonneg.mpr (progress_mono hab)) (sub_nonneg.mpr hl)]

lemma resizeFlow_neg_mono (s : SmoothCutoff) (h : i.hi ≤ j.lo) (x : ℝ) :
    Monotone (fun t => resizeFlow (-s.f) i j (x, t)) := by
  intro a b hab
  change -(inInterval (i.slide j (progress a)) s.f x) ≤
    -(inInterval (i.slide j (progress b)) s.f x)
  apply neg_le_neg
  apply smoothCutoff_le
  intro y hy
  have hl : i.f y ≤ j.f y :=
    (i.mono.monotone hy.2).trans (h.trans (j.mono.monotone hy.1))
  simp only [Interval.slide_f, cutoff_eq (progress_mem _)]
  linarith [mul_nonneg (sub_nonneg.mpr (progress_mono hab)) (sub_nonneg.mpr hl)]

variable [IntervalOperations]

lemma FlowMovie.stationary_rescale
    (hp : FlowMovie a A (p ∘ Prod.fst) w v x x) (g : Interval) :
    pullProfile a.flat (inInterval g p) = (CylinderReparam.rescale x g).flat.field :=
  (hp.rescale g).start

lemma FlowMovie.resizeFlow
    (hp : FlowMovie a A (p ∘ Prod.fst) w v x x)
    (hm : ∀ x, Monotone (fun t => CupCap.resizeFlow p i j (x, t))) :
    FlowMovie a A (CupCap.resizeFlow p i j) w v (CylinderReparam.rescale x i) (CylinderReparam.rescale x j) := by
  have u := hp.collaredFlow.resizeFlow hm
  refine ⟨hp.weight, hp.activeRegion, u.flow, u.flanks, ?_, ?_⟩
  · change pullProfile _ (timeSlice (CupCap.resizeFlow p i j) _) = _
    rw [resizeFlow_start, hp.stationary_rescale]
  · change pullProfile _ (timeSlice (CupCap.resizeFlow p i j) _) = _
    rw [resizeFlow_finish, hp.stationary_rescale]

variable [HasMovieOperations]

lemma FlowMovie.resizeFlow_trace
    (hp : FlowMovie a A (p ∘ Prod.fst) w v x x)
    (hm : ∀ x, Monotone (fun t => CupCap.resizeFlow p i j (x, t))) :
    (hp.resizeFlow hm).movie K = (rescalePath x i j).trace K := by
  apply FlowMovie.trace
  intro t
  change pullProfile _ (inInterval (i.slide j (progress (bandTime t))) p) = _
  rw [progress_bandTime, hp.stationary_rescale, rescalePath_curve]

end Glide

lemma field_injective : Injective (field (Y := Y)) := by
  rintro ⟨⟨y, x⟩, t⟩ ⟨⟨z, u⟩, r⟩ h
  obtain ⟨p, h⟩ := Prod.mk.inj h
  obtain ⟨q, h⟩ := Prod.mk.inj h
  dsimp only [bandTime] at h
  exact Prod.ext (Prod.ext p (Subtype.ext q)) (Subtype.ext (by dsimp; linarith))

lemma smooth_of_field {k : ℕ} {T : OpenManifold k} {f : T.X → (CylinderMovie.cylinder Y.cylinder).X}
    {z}
    (h : SmoothAt T (extendedDomain Y) (field ∘ f) z) :
    SmoothAt T (Ambient Y.cylinder) f z := by
  have p := here_field (Y := Y) (f z)
  refine (p.localDiffeoAt_inv.smoothAt.comp (x := z) (f := field ∘ f) h).congr ?_
  filter_upwards [h.continuous p.right] with y hy
  exact field_injective hy

lemma field_rect
    (a : DecoratedTangle e.signature) {b c : ℝ × ℝ → ℝ} (sm : ContDiff ℝ ∞ c)
    {f : (CylinderMovie.cylinder Y.cylinder).X → (CylinderMovie.cylinder Y.cylinder).X}
    (g : ℝ × ℝ → ℝ × ℝ) (sg : ContDiff ℝ ∞ g)
    (comm : field (Y := Y) ∘ f = Prod.map id g ∘ field)
    (eq : ∀ z : ℝ × ℝ, z.1 ∈ Ioo (-1) 1 → z.2 ∈ Ioo (-1) 1 → c (g z) = b z) :
    gaugePull (Ambient Y.cylinder) f 1 (restrictDomain (pullFlow a.flat c)) =
      restrictDomain (pullFlow a.flat b) := by
  funext z
  have gx : SmoothAt (extendedDomain Y) (extendedDomain Y) (Prod.map id g) (field z) :=
    smoothAt_prodMap_id (smooth_pair2 sg)
  have sf : SmoothAt (Ambient Y.cylinder) (Ambient Y.cylinder) f z :=
    smooth_of_field (by rw [comm]; exact gx.comp (here_field z).smoothAt)
  rw [pull_restrictDomain sf, comm]
  refine (pullField_comp (here_field z).smoothAt gx (pullFlow a.flat c)).symm.trans ?_
  change restrictDomain (pullParam vecR2 (pullFlow a.flat c) g) z = _
  rw [pullFlow_reparam a.flat sm sg]
  apply restrictDomain_congr
  apply pullParam_germ
  have hw : (field z).2.2 ∈ Ioo (-1 : ℝ) 1 := by
    obtain ⟨_, _⟩ := z.2.property
    dsimp only [field, bandTime]; constructor <;> linarith
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    (x := (field z).2) ⟨z.1.2.property, hw⟩] with _ hz
  exact eq _ hz.1 hz.2

variable {c : ℝ × ℝ → ℝ}

lemma seam_germ {b c : ℝ × ℝ → ℝ} (hb : Flow b A) (hc : Flow c A)
    (meet : ∀ r, b (r, 1) = c (r, -1)) (x : ℝ) :
    CupCap.concat b c =ᶠ[𝓝 (x, (0 : ℝ))] (timeSlice b 1 ∘ Prod.fst) := by
  obtain ⟨d, hd, col⟩ := hb.collar
  have h : (d-1)/2 < (0:ℝ) := by linarith
  refine (concat_low_germ hb hc meet le_rfl).trans ?_
  filter_upwards [continuous_snd.continuousAt (eventually_ge_nhds h)] with z hz
  change (d-1)/2 ≤ z.2 at hz
  exact (col _ _).2 (by linarith)

lemma FlowMovie.splice_movie [HasMovieOperations] {z : DecoratedTangle d.signature}
    (hb : FlowMovie a A b w v x y)
    (hc : FlowMovie a A c w v y z)
    (meet : ∀ r, b (r, 1) = c (r, -1)) :
    (hb.concat hc meet).movie K = splice (hc.movie K) (hb.movie K) := by
  apply eq_splice
  have sm := (hb.concat hc meet).flow.smooth
  refine ⟨?_, ?_, ?_, rfl⟩
  · refine field_rect a sm (fun p => (p.1, (p.2-1)/2)) (by fun_prop) ?_ ?_
    · funext z
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp [field, bandTime, lowerMap, TangleCategory.lower]
      ring
    · rintro ⟨r, t⟩ _ ⟨_, ht⟩
      change t < 1 at ht
      change CupCap.concat _ _ (r, (t-1)/2) = _
      rw [concat_low (by linarith),
        show 2*((t-1)/2)+1 = t by ring]
  · refine field_rect a sm (fun p => (p.1, (p.2+1)/2)) (by fun_prop) ?_ ?_
    · funext z
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp [field, bandTime, upperMap, TangleCategory.upper]
      ring
    · rintro ⟨r, t⟩ _ ⟨ht, _⟩
      change -1 < t at ht
      change CupCap.concat _ _ (r, (t+1)/2) = _
      rw [concat_high (by linarith) (meet r),
        show 2*((t+1)/2)-1 = t by ring]
  · intro q
    refine restrictDomain_constantParam (frozen a y hb.flow.regular_at_one.smooth hb.finish ?_)
    have e : bandTime midTime = 0 := by norm_num [bandTime,midTime]
    change CupCap.concat b c =ᶠ[𝓝 (q.2.val, bandTime midTime)] _
    rw [e]
    exact seam_germ hb.flow hc.flow meet _

end

end OAI.Geometry.Skein.CupCap

/-! After matching triple spacings, a snake reads as a single time-monotone scalar. -/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff
open LittleDisks CylinderReparam

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2}
variable {A : Set ℝ} {b c : ℝ × ℝ → ℝ} {w u v : ℝ}
variable {e d d' : Cylinder.Boundary h Y} {a : DecoratedTangle e.signature}
  {x y : DecoratedTangle d.signature} {s : SmoothCutoff}
variable {x' y' : DecoratedTangle d'.signature}

lemma range_intervalEmbedding (g : Interval) (z : Y.X × Band) :
    z ∈ range (Prod.map id g.bandMap) ↔
      g.toHomothety⁻¹.f z.2.val ∈ Ioo (-1) 1 := by
  constructor
  · rintro ⟨⟨_, r⟩, rfl⟩
    change g.toHomothety⁻¹.f (g.f r.val) ∈ _
    rw [Homothety.inv_cancel]
    exact r.property
  · intro h
    exact ⟨(z.1, ⟨_, h⟩), Prod.ext rfl (Subtype.ext (Homothety.f_inv ..))⟩

lemma CollaredFlow.fixed_interval (hb : CollaredFlow A b w v) {g : Interval} {z : Y.X × Band}
    (hz : z ∉ range (Prod.map id g.bandMap)) :
    ∀ᶠ x in 𝓝 z.2.val, ∀ t, b (g.toHomothety⁻¹.f x, t) = b (g.toHomothety⁻¹.f x, -1) := by
  rw [range_intervalEmbedding] at hz
  rcases le_or_gt (g.toHomothety⁻¹.f z.2.val) (-1) with l|r
  · filter_upwards [hb.west ((g.low _).mp l)] with x hx t
    rw [hx, hx]
  · have h : 1 ≤ g.toHomothety⁻¹.f z.2.val := le_of_not_gt fun h => hz ⟨r, h⟩
    filter_upwards [hb.east ((g.high _).mp h)] with x hx t
    rw [hx, hx]

lemma joinFlows_fixed {f : OrderedPair} (hb : CollaredFlow A b w u) (hc : CollaredFlow A c u v)
    {z : Y.X × Band}
    (hl : z ∉ range (Prod.map id f.l.bandMap)) (hr : z ∉ range (Prod.map id f.r.bandMap)) (t) :
    joinFlows f u b c =ᶠ[𝓝 (z.2.val, t)] timeSlice (joinFlows f u b c) (-1) ∘ Prod.fst := by
  filter_upwards [continuous_fst.continuousAt (hb.fixed_interval hl),
    continuous_fst.continuousAt (hc.fixed_interval hr)] with p lb rc
  rw [joinFlows, comp_apply, timeSlice, joinFlows, lb p.2, rc p.2]

lemma joinFlows_left_rect (hc : CollaredFlow A c u v) {r} (hr : r ≤ 1) (f : OrderedPair) (t) :
    joinFlows f u b c (f.l.f r, t) = b (r, t) :=
  have p : f.l.f r ≤ f.r.lo := (f.l.mono.monotone hr).trans f.le
  (joinFlows_left hc p).eq_of_nhds.trans (by rw [Homothety.inv_cancel])

lemma joinFlows_right_rect (hb : CollaredFlow A b w u) {r} (hr : -1 ≤ r) (f : OrderedPair) (t) :
    joinFlows f u b c (f.r.f r, t) = c (r, t) :=
  have p : f.l.hi ≤ f.r.f r := f.le.trans (f.r.mono.monotone hr)
  (joinFlows_right hb p).eq_of_nhds.trans (by rw [Homothety.inv_cancel])

lemma FlowMovie.interval_rect
    (hc : FlowMovie a A c w v x y) (g : Interval)
    (eq : ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ t, c (g.f r, t) = b (r, t)) :
    gaugePull (Ambient Y.cylinder) (B := Ambient Y.cylinder) (Prod.map (Prod.map id g.bandMap) id) 1
      (hc.movie K).val.field =
      restrictDomain (pullFlow a.flat b) :=
  field_rect a hc.flow.smooth (fun z => (g.f z.1, z.2))
    (((scale_smooth _).comp contDiff_fst).prodMk contDiff_snd)
    rfl (fun _ hz _ => eq _ hz _)

lemma FlowMovie.fixed_field
    (hb : FlowMovie a A b w v x y) {z}
    (germ : b =ᶠ[𝓝 (field (Y := Y) z).2] timeSlice b (-1) ∘ Prod.fst) :
    (hb.movie K).val.field z = still x z :=
  restrictDomain_constantParam (frozen a x hb.flow.initial.smooth hb.start germ)

section
variable [IntervalOperations] [HasMovieOperations]

lemma FlowMovie.joinFlows_movie
    (hb : FlowMovie a A b w u x y) (hc : FlowMovie a A c u v x' y')
    (dd : d.tgt = d'.src) (f : OrderedPair) :
    (hb.joinFlows hc dd f).movie K = concatPathClass (hb.movie K) (hc.movie K) dd f := by
  apply eq_placeBinary
  have p := joinSpec dd f
  have ht := hb.joinFlows hc dd f
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [p.placeL, p.gauge]
    exact ht.interval_rect _ (fun _ hr => joinFlows_left_rect hc.collaredFlow hr.2.le f)
  · rw [p.placeR, p.gauge]
    exact ht.interval_rect _ (fun _ hr => joinFlows_right_rect hb.collaredFlow hr.1.le f)
  · intro _ _ z hz
    refine (ht.fixed_field ?_).trans (gaugePull_mono ?_)
    · rw [p.placeL, p.placeR] at hz
      exact joinFlows_fixed hb.collaredFlow hc.collaredFlow (fun h => hz (.inl h))
        (fun h => hz (.inr h)) _
    · apply (joinOp dd f).insert_eq_off
      intro h
      apply hz
      obtain ⟨(_|_),h⟩ := mem_iUnion.mp h
      · exact .inl h
      · exact .inr h

end

/-! ## Reading diagrams -/

def RealizedByFlow (a : DecoratedTangle e.signature) (A : Set ℝ) (w v : ℝ) (p q : ℝ → ℝ)
    (f : Movie K x y) :=
  ∃ b, ∃ h : FlowMovie a A b w v x y,
    timeSlice b (-1) = p ∧ timeSlice b 1 = q ∧ h.movie K = f

variable {p q p' q' : ℝ → ℝ} {f : Movie K x y}

namespace RealizedByFlow

lemma motion {g : Movie K x y} (hf : RealizedByFlow a A w v p q f)
    (hg : RealizedByFlow a A w v p q g) :
    MovieIsotopy f g := by
  obtain ⟨_, hb, rfl, rfl, rfl⟩ := hf
  obtain ⟨_, hc, hl, hh, rfl⟩ := hg
  exact hb.motion hc (congrFun hl.symm) (congrFun hh.symm) K

lemma castEndpoints (hf : RealizedByFlow a A w v p q f)
    {x' y' : DecoratedTangle d.signature} (ex : x = x') (ey : y = y') :
    RealizedByFlow a A w v p q (CupCap.castEndpoints f ex ey) := by
  subst x'; subst y'; exact hf

section
variable [HasMovieOperations]

lemma stationary (hp : FlowMovie a A (p ∘ Prod.fst) w v x x) :
    RealizedByFlow a A w v p p (idle K x) :=
  ⟨_, hp, rfl, rfl, hp.stationary_movie⟩

lemma positiveCount (ha : Covers s a.flat) :
    RealizedByFlow a (Ioo (-1) 1) (-1) 1 s.f s.f (idle K a) :=
  stationary (.positiveCount ha)

lemma minus (ha : Covers s a.flat) :
    RealizedByFlow a (Ioo (-1) 1) 1 (-1) (-s.f) (-s.f) (idle K a.mirror) :=
  stationary (.minus ha)

lemma splice {z : DecoratedTangle d.signature} {g : Movie K y z}
    (hf : RealizedByFlow a A w v p q f) (hg : RealizedByFlow a A w v q q' g) :
    RealizedByFlow a A w v p q' (CylinderMovie.splice g f) := by
  obtain ⟨_, hb, rfl, rfl, rfl⟩ := hf
  obtain ⟨_, hc, hl, rfl, rfl⟩ := hg
  exact ⟨_, hb.concat hc (congrFun hl.symm),
    funext (concat_initial _ _), funext (concat_at_one _ _), hb.splice_movie hc (congrFun hl.symm)⟩

variable [IntervalOperations]

lemma joinFlows {g : Movie K x' y'}
    (hf : RealizedByFlow a A w u p q f) (hg : RealizedByFlow a A u v p' q' g)
    (dd : d.tgt = d'.src) (i : OrderedPair) :
    RealizedByFlow a A w v (joinProfiles i u p p') (joinProfiles i u q q')
      (concatPathClass f g dd i) := by
  obtain ⟨_, hb, rfl, rfl, rfl⟩ := hf
  obtain ⟨_, hc, rfl, rfl, rfl⟩ := hg
  exact ⟨_, hb.joinFlows hc dd i, rfl, rfl, hb.joinFlows_movie hc dd i⟩

lemma resizeFlow {i j : Interval} (hp : FlowMovie a A (p ∘ Prod.fst) w v x x)
    (hm : ∀ x, Monotone (fun t => CupCap.resizeFlow p i j (x, t))) :
    RealizedByFlow a A w v (inInterval i p) (inInterval j p) ((rescalePath x i j).trace K) :=
  ⟨_, hp.resizeFlow hm, resizeFlow_start .., resizeFlow_finish .., hp.resizeFlow_trace hm⟩

end

variable [IntervalOperations]

lemma cup (ha : Covers s a.flat) (g : OrderedPair) :
    RealizedByFlow a (Ioo (-1) 1) (-1) (-1) (fun _ => -1)
      (joinProfiles g 1 s.f (-s.f)) (cupSmoothCutoff K a g ha) :=
  ⟨_, .cup ha g, s.cupFlow_start g, s.cupFlow_finish g, rfl⟩

lemma cap (ha : Covers s a.flat) (g : OrderedPair) :
    RealizedByFlow a (Ioo (-1) 1) 1 1 (joinProfiles g (-1) (-s.f) s.f)
      (fun _ => 1) (capSmoothCutoff K a g ha) :=
  ⟨_, .cap ha g, s.capFlow_start g, s.capFlow_finish g, rfl⟩

end RealizedByFlow

variable {i j k l : OrderedPair}

lemma Align.le (m : Align i j k l) : k.l.hi ≤ j.r.lo := by
  rw [← m.left, Homothety.hi, LittleDisk.mul_f]
  exact (j.l.mono.monotone i.l.hi_le_one).trans j.le

variable [IntervalOperations] [HasMovieOperations]

abbrev zigSmoothCutoff (K : BallOperations) (a : DecoratedTangle e.signature) (m : Align i j k l)
    (ha : Covers s a.flat) :
    Movie K (rescale a j.r) (rescale a k.l) :=
  splice
    (castEndpoints (concatPathClass (idle K a) (capSmoothCutoff K a l ha) rfl k)
      rfl (concat_constantDecoration a k))
    (castEndpoints (concatPathClass (cupSmoothCutoff K a i ha) (idle K a) rfl j)
      (constantDecoration_concat a j)
      (align m.left m.middle m.right a a.mirror a rfl rfl))

abbrev zagSmoothCutoff (K : BallOperations) (a : DecoratedTangle e.signature) (m : Align i j k l)
    (ha : Covers s a.flat) :
    Movie K (rescale a.mirror k.l) (rescale a.mirror j.r) :=
  splice
    (castEndpoints (concatPathClass (capSmoothCutoff K a i ha) (idle K a.mirror) rfl j)
      (align m.left m.middle m.right a.mirror a a.mirror rfl rfl)
      (constantDecoration_concat a.mirror j))
    (castEndpoints (concatPathClass (idle K a.mirror) (cupSmoothCutoff K a l ha) rfl k)
      (concat_constantDecoration a.mirror k) rfl)

lemma RealizedByFlow.zig (ha : Covers s a.flat) (m : Align i j k l) :
    RealizedByFlow a (Ioo (-1) 1) (-1) 1 (inInterval j.r s.f) (inInterval k.l s.f)
      (zigSmoothCutoff K a m ha) := by
  have line := RealizedByFlow.positiveCount (K := K) ha
  have out := (cup ha i).joinFlows line rfl j
  have back := line.joinFlows (cap ha l) rfl k
  rw [constantDecoration_joinProfiles, joinProfiles_align m.left m.middle m.right] at out
  rw [joinProfiles_constantDecoration] at back
  exact (out.castEndpoints _ _).splice (back.castEndpoints _ _)

lemma RealizedByFlow.zag (ha : Covers s a.flat) (m : Align i j k l) :
    RealizedByFlow a (Ioo (-1) 1) 1 (-1) (inInterval k.l (-s.f)) (inInterval j.r (-s.f))
      (zagSmoothCutoff K a m ha) := by
  have line := minus (K := K) ha
  have out := line.joinFlows (cup ha l) rfl k
  have back := (cap ha i).joinFlows line rfl j
  rw [joinProfiles_constantDecoration] at out
  rw [constantDecoration_joinProfiles, joinProfiles_align m.left m.middle m.right] at back
  exact (out.castEndpoints _ _).splice (back.castEndpoints _ _)

lemma zigSmoothCutoff_motion (ha : Covers s a.flat) (m : Align i j k l) :
    MovieIsotopy (zigSmoothCutoff K a m ha) ((rescalePath a j.r k.l).trace K) :=
  (RealizedByFlow.zig ha m).motion (.resizeFlow (.positiveCount ha) (resizeFlow_mono s m.le))

lemma zagSmoothCutoff_motion (ha : Covers s a.flat) (m : Align i j k l) :
    MovieIsotopy (zagSmoothCutoff K a m ha) ((rescalePath a.mirror k.l j.r).trace K) :=
  (RealizedByFlow.zag ha m).motion (.resizeFlow (.minus ha) (resizeFlow_neg_mono s m.le))

theorem snakeIsotopies : SnakeIsotopies where
  zig_rescale _ a _ _ _ _ m := zigSmoothCutoff_motion (covers_some a.flat).choose_spec m
  zag_rescale _ a _ _ _ _ m := zagSmoothCutoff_motion (covers_some a.flat).choose_spec m

end

end OAI.Geometry.Skein.CupCap
