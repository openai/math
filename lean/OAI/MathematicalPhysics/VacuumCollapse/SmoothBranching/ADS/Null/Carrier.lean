module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastNullAPISlotsDemod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroBridgeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeMajor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump

/-!
# Splitting into streams

First step of the demodulation calculus. We convert to an equivalent
form with two independent streams. We also convert from integrated
norm bounds on arrays to a "pointwise at a generic time" formulation
(`Major`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Carrier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Micro Ultra Gauge RM Front MeasureTheory Set
open scoped Matrix Real

section

variable {I J : Type}

structure Regular (d : Set ℝ) (x : ℝ → Arr I) : Prop where
  fits : ∀ t ∈ d, Fits 1 (x t)
  cont : ContinuousOn x d
  lp : MemLp (fun t => wnorm 1 (x t)) 2 (volume.restrict d)

lemma wn_meas [Countable I] {α : Type} [MeasurableSpace α] {μ : Measure α}
    {x : α → Arr I} (hx : ∀ i, AEMeasurable (fun t => x t i) μ) (h : ∀ᵐ t ∂μ, Fits 1 (x t)) :
    AEMeasurable (fun t => wnorm 1 (x t)) μ := by
  apply (AEMeasurable.tsum (L := .unconditional _) (fun i => (hx i).norm.pow_const 2)).sqrt.congr
  filter_upwards [h] with t ht
  simpa [Real.sqrt_sq (wnorm_nonneg ..)] using congrArg Real.sqrt ht.energy.tsum_eq

variable {d : Set ℝ} {x y : ℝ → Arr I}

lemma regular_of [Countable I] (hd : MeasurableSet d) (hx : ContinuousOn x d)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict d))
    (h : ∀ t ∈ d, Ball 1 (x t) (f t)) : Regular d x := by
  have a := (ae_restrict_mem (μ := volume) hd).mono h
  refine ⟨fun t ht => (h t ht).fits, hx, hf.mono (wn_meas
    (fun i => ((continuousOn_pi.mp hx i).aestronglyMeasurable hd).aemeasurable)
    (a.mono fun _ b => b.fits)).aestronglyMeasurable ?_⟩
  filter_upwards [a] with t ht
  rw [Real.norm_of_nonneg (wnorm_nonneg ..)]
  exact ht.wnorm_le.trans (le_abs_self _)

lemma Regular.sub [Countable I] (hd : MeasurableSet d) (hx : Regular d x)
    (hy : Regular d y) : Regular d (x - y) :=
  regular_of hd (hx.cont.sub hy.cont) (hx.lp.add hy.lp)
    fun t ht => (hx.fits t ht).self.sub (hy.fits t ht).self

lemma Regular.map [Countable J] (hd : MeasurableSet d) (hx : Regular d x)
    {M M' : ℝ → MatOp I J} (h : Rake.SmoothRows M M') (hm : ∀ t, MBd 1 1 (M t) 1) :
    Regular d (fun t => M t (x t)) := by
  refine regular_of hd (continuousOn_pi.mpr fun j => ?_) hx.lp ?_
  · rw [funext fun t => h.ap t _ j]
    exact continuousOn_finsetSum _ fun i _ =>
      (h.contDiff j i).continuous.continuousOn.mul (continuousOn_pi.mp hx.cont i)
  · intro t ht; simpa using (hm t).ap (hx.fits t ht).self

lemma lp_cont (hd : IsCompact d) {f : ℝ → ℝ} (h : ContinuousOn f d) :
    MemLp f 2 (volume.restrict d) := by
  obtain ⟨C, hC⟩ := hd.exists_bound_of_continuousOn h
  have := isFiniteMeasure_restrict.mpr (hd.measure_lt_top (μ := volume)).ne
  exact MemLp.of_bound (h.aestronglyMeasurable hd.measurableSet) C
    ((ae_restrict_mem hd.measurableSet).mono hC)

lemma regular_fin [Finite I] (hd : IsCompact d) (hx : ContinuousOn x d) :
    Regular d x := by
  cases nonempty_fintype I
  refine ⟨fun _ _ => Rake.finite_fits .., hx, lp_cont hd ?_⟩
  simp_rw [← Rake.norm_toLp]
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn hx |>.norm

lemma regular_lit [Period] [BaseAPI] [TimeAPI] [Fintype I] (hd : IsCompact d)
    {u : CField I} (hu : Lit u) : Regular d (atTime u) := by
  refine ⟨fun t _ => (hu.slice t).fits, Continuous.continuousOn (continuous_pi fun i => ?_),
    lp_cont hd hu.continuous_slice.continuousOn⟩
  have h := ((cm_sWave i).continuous.comp continuous_snd).star.dotProduct hu.cont
  let g := fun t q => star (sWave i q) ⬝ᵥ toFn u (t, q)
  have hg : Continuous (Function.uncurry g) := h
  apply (continuous_parametric_integral_of_continuous (μ := area3) hg isCompact_univ).congr
  intro t; rw [setIntegral_univ]
  exact ((SRep.wave i).pair_eq (hu.slice t)).symm.trans (pair_unit_left ..)

end

variable [Request] [Design] [Scene]

/-- L² in time of ℓ² arrays. -/
def Post {I : Hy Type} (d : Hy (Set ℝ)) (x : [UIdx] → ℝ → Arr I) (A : Hy ℝ) :=
  Major (volume.restrict d) (fun t B => OBall faint 1 (x t) (A * B))

section
variable {d : Hy (Set ℝ)} {I : Hy Type}
  {x y : [UIdx] → ℝ → Arr I} {A A' : Hy ℝ}

omit [Request] [Design] [Scene] in
lemma post_in (h : Ev (MeasurableSet d)) :
    Major (volume.restrict d) (fun t _ => Ev (t ∈ d)) :=
  Major.ae (h.mono fun g => ae_restrict_mem g)

lemma Post.norm (hx : Post d x A) :
    (fun t => wnorm 1 (x t)) ≲g[faint, L2 (volume.restrict d)] A := by
  apply gbound_major_two.mpr
  majorize [hx] with t B h
  simpa only [Real.norm_of_nonneg (wnorm_nonneg ..)] using h.norm

lemma Post.lp (hx : Post d x A) :
    lpNorm (fun t => wnorm 1 (x t)) 2 (volume.restrict d) ≲[faint] A :=
  hx.norm.llpNorm

lemma Post.of_norm (hd : Ev (MeasurableSet d)) (hx : Ev (∀ t ∈ d, Fits 1 (x t)))
    (h : (fun t => wnorm 1 (x t)) ≲g[faint, L2 (volume.restrict d)] A) :
    Post d x A := by
  majorize [post_in hd, h.major] with t B ht g
  exact RBall.iff.mpr ⟨(hx.and ht).mono fun v => v.1 _ v.2,
    by simpa only [Real.norm_of_nonneg (wnorm_nonneg ..)] using g⟩

lemma Post.of_lp (hd : Ev (MeasurableSet d)) (hx : Ev (Regular d x))
    (h : lpNorm (fun t => wnorm 1 (x t)) 2 (volume.restrict d) ≲[faint] A) :
    Post d x A :=
  .of_norm hd (hx.mono Regular.fits) (.lof_lpNorm (hx.mono Regular.lp) h)

lemma Post.congr (hx : Post d x A) (hd : Ev (MeasurableSet d)) (he : Ev (EqOn x y d)) :
    Post d y A := by
  majorize [hx, post_in hd] with t B g ht
  exact g.congr ((he.and ht).mono fun z => z.1 z.2)

lemma Post.trans (hx : Post d x A) (h : A ≲[faint] A') : Post d x A' :=
  Major.mono hx fun _ _ g => g.trans (h.mul (.refl _))

lemma Post.add (hx : Post d x A) (hy : Post d y A) : Post d (x + y) A := by
  majorize [hx, hy] with t B g g'
  exact g.add g'

lemma Post.smul (hx : Post d x A) (c : Hy ℂ) : Post d (c • x) (‖c‖ * A) := by
  majorize [hx] with t B g
  exact (g.smul (a := c) (.refl _)).trans (.of_ev_eq (.of_forall (mul_assoc ..).symm))

end

def overlap (R tc e : ℝ) := {t | t ∈ dTime R tc ∧ t + e ∈ dTime R tc}

omit [Request] [Design] [Scene] in
lemma overlap_k (R tc e : ℝ) : IsCompact (overlap R tc e) :=
  (isCompact_dTime ..).inter_right
    ((isCompact_dTime ..).isClosed.preimage (continuous_id.add continuous_const))

abbrev Fetch [RakeData] (p R tc : Hy ℝ) (I : Type) :=
  [UIdx] → ℝ → Arr (Fin (rake p R tc).n × I)

abbrev read [RakePt] {I : Type} (p R tc : ℝ) (s : Sense) (t : ℝ) :=
  (rake p R tc).readFiber t (fun _ : I => s)

variable [RakeData] {I : Type}

/-- One sign; no temporal regularity yet. -/
structure Line (p R tc : Hy ℝ) (s : Sense) (x : Hy (CField I)) (b : Fetch p R tc I)
    (A : Hy ℝ) : Prop where
  lit : Ev (Lit x)
  amp (t : Hy ℝ) : OBall faint 1 (atTime x t) A
  cont : Ev (ContinuousOn b (dTime R tc))
  size {t : Hy ℝ} (ht : Ev (t ∈ dTime R tc)) : OBall faint 1 (b t) A
  send : Post (dTime R tc) (fun t => atTime x t - (read p R tc s t)† (b t)) (A / √p)
  recv : Post (dTime R tc) (fun t => read p R tc s t (atTime x t) - b t) (A / √p)

structure Stream (p R tc : Hy ℝ) (s : Sense) (x : Hy (CField I)) (b : Fetch p R tc I)
    (A : Hy ℝ) : Prop extends Line p R tc s x b A where
  jump (e : Hy ℝ) : Post (overlap R tc e) (fun t => b (t + e) - b t) (A * √|e|)

variable {p R tc A A' : Hy ℝ} {s : Sense} {x y : Hy (CField I)}
    {b c : Fetch p R tc I}

lemma Stream.trans (h : Stream p R tc s x b A) (g : A ≲[faint] A') :
    Stream p R tc s x b A' :=
  ⟨⟨h.lit, fun t => (h.amp t).trans g, h.cont, fun ht => (h.size ht).trans g,
    h.send.trans (by price [g]), h.recv.trans (by price [g])⟩,
    fun e => (h.jump e).trans (g.mul (.refl _))⟩

omit [Request] [Design] [Scene] [RakeData] in
lemma sub_m : Ev (MeasurableSet (dTime R tc)) := .of_forall (isCompact_dTime ..).measurableSet

omit [Request] [Design] [Scene] [RakeData] in
lemma overlap_m {e : Hy ℝ} : Ev (MeasurableSet (overlap R tc e)) :=
  .of_forall (overlap_k ..).measurableSet

lemma Stream.congr (h : Stream p R tc s x b A) (he : Ev (x = y))
    (hb : Ev (EqOn b c (dTime R tc))) : Stream p R tc s y c A where
  lit := by filter_upwards [h.lit, he] with _ g e; rwa [← e]
  amp t := (h.amp t).congr (by filter_upwards [he] with _ e; rw [e])
  cont := (h.cont.and hb).mono fun g => g.1.congr g.2.symm
  size ht := (h.size ht).congr ((hb.and ht).mono fun g => g.1 g.2)
  send := h.send.congr sub_m (by filter_upwards [he, hb] with _ e g t ht; simp only [e, g ht])
  recv := h.recv.congr sub_m (by filter_upwards [he, hb] with _ e g t ht; simp only [e, g ht])
  jump e := (h.jump e).congr overlap_m (by
    filter_upwards [hb] with _ g t ht; simp only [g ht.2, g ht.1])

lemma Line.add (h : Line p R tc s x b A) (g : Line p R tc s y c A) :
    Line p R tc s (x + y) (b + c) A where
  lit := (h.lit.and g.lit).mono fun u => u.1.add u.2
  amp t := ((h.amp t).add (g.amp t)).congr (.of_forall (by intro; rw [map_add]; rfl))
  cont := (h.cont.and g.cont).mono fun u => u.1.add u.2
  size ht := (h.size ht).add (g.size ht)
  send := (h.send.add g.send).congr sub_m (.of_forall fun _ => by
    simp only [map_add, Pi.add_apply]; abel)
  recv := (h.recv.add g.recv).congr sub_m (.of_forall fun _ => by
    simp only [map_add, Pi.add_apply]; abel)

lemma Stream.add (h : Stream p R tc s x b A) (g : Stream p R tc s y c A) :
    Stream p R tc s (x + y) (b + c) A :=
  ⟨h.toLine.add g.toLine, fun e => ((h.jump e).add (g.jump e)).congr overlap_m
    (.of_forall fun _ => by simp only [Pi.add_apply]; abel)⟩

lemma Stream.smul (h : Stream p R tc s x b A) (c : Hy ℂ) :
    Stream p R tc s (c • x) (c • b) (‖c‖ * A) where
  lit := h.lit.mono fun g => g.smul _
  amp t := ((h.amp t).smul (a := c) (.refl _)).congr (.of_forall (by intro; rw [map_smul]; rfl))
  cont := h.cont.mono fun g => g.const_smul _
  size ht := (h.size ht).smul (.refl _)
  send := ((h.send.smul c).trans (by price [])).congr sub_m (.of_forall fun _ => by
    simp only [map_smul, Pi.smul_apply, smul_sub])
  recv := ((h.recv.smul c).trans (by price [])).congr sub_m (.of_forall fun _ => by
    simp only [map_smul, Pi.smul_apply, smul_sub])
  jump e := (((h.jump e).smul c).trans (by price [])).congr overlap_m (.of_forall fun _ => by
    simp only [Pi.smul_apply, smul_sub])

abbrev row {p R tc : ℝ} [RakePt] (b : Mail p R tc I) (s : Sense) := fun t => b.flat t s

variable [Fintype I]
    {u v : Hy (CField I)}
    {m : HMail p R tc I}

omit [Fintype I] in
lemma join (k : RakeScale p R) (he : Ev (x = u + v))
    (h : Stream p R tc .pos u (row m .pos) A)
    (g : Stream p R tc .neg v (row m .neg) A) :
    Demod p R tc A x m where
  scale := k
  lit := by filter_upwards [h.lit, g.lit, he] with _ b c e; rw [e]; exact b.add c
  slice t := (((h.amp t).add (g.amp t)).congr (by
    filter_upwards [he] with _ e; rw [e, map_add]; rfl)).norm
  cont := by
    filter_upwards [h.cont, g.cont] with _ b c
    apply continuousOn_pi.mpr
    intro s
    have a : ContinuousOn (row m s) (dTime R tc) := by cases s <;> assumption
    exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      continuousOn_pi.mp a (i, j)
  size ht s := by
    cases s
    · exact (h.size ht).norm
    · exact (g.size ht).norm
  jump s e := by cases s; exact (h.jump e).lp; exact (g.jump e).lp
  branches := ⟨_, _, he,
    ⟨h.lit, fun t => (h.amp t).norm, h.send.lp, h.recv.lp⟩,
    ⟨g.lit, fun t => (g.amp t).norm, g.send.lp, g.recv.lp⟩⟩

variable [RakeBasic] [BaseAPI] [TimeAPI]

omit [RakeBasic] [Request] [Design] [Scene] [RakeData] in
lemma regular_err [RakePt] [Period] {p R tc : ℝ} {u : CField I} (hu : Lit u)
    {b : ℝ → Arr (Fin (rake p R tc).n × I)} (hb : ContinuousOn b (dTime R tc))
    (k : (rake p R tc).Tight p) (s : Sense) :
    Regular (dTime R tc) (fun t => atTime u t - (read p R tc s t)† (b t)) ∧
    Regular (dTime R tc) (fun t => read p R tc s t (atTime u t) - b t) := by
  have hc := isCompact_dTime R tc; have hd := hc.measurableSet
  have hx := regular_lit hc hu
  have hy := regular_fin hc hb
  have l := k.readFiber_smooth (fun _ : I => s)
  exact ⟨hx.sub hd (hy.map hd l.dag_fin fun t => by simpa using
    (k.readFiber_mbd t (fun _ : I => s)).dag),
    (hx.map hd l fun t => k.readFiber_mbd ..).sub hd hy⟩

lemma form_stream (h : Demod p R tc A x m) (g : DBranch p R tc A u m s) :
    Stream p R tc s u (row m s) A := by
  have hc : Ev (ContinuousOn (row m s) (dTime R tc)) := h.cont.mono fun hc =>
    continuousOn_pi.mpr fun i => continuousOn_pi.mp
      (continuousOn_pi.mp (continuousOn_pi.mp hc s) i.1) i.2
  have e := ((g.lit.and hc).and (RakeBasic.structured h.scale tc)).mono
    fun z => regular_err z.1.1 z.1.2 z.2.toTight s
  refine ⟨⟨g.lit, fun t => RBall.iff.mpr ⟨g.lit.mono fun z => (z.slice _).fits, g.slice t⟩,
    hc, fun ht => RBall.iff.mpr ⟨.of_forall (Rake.finite_fits ..), h.size ht s⟩,
    .of_lp sub_m (e.mono And.left) g.synthesis, .of_lp sub_m (e.mono And.right) g.analysis⟩,
    fun d => .of_lp overlap_m (hc.mono fun z => regular_fin (overlap_k ..)
      ((z.comp (continuous_id.add continuous_const).continuousOn fun _ v => v.2).sub
        (z.mono fun _ v => v.1))) (h.jump s d)⟩

lemma split_stream (h : Demod p R tc A x m) :
    ∃ u v : Hy (CField I), Ev (x = u + v) ∧ Stream p R tc .pos u (row m .pos) A ∧
    Stream p R tc .neg v (row m .neg) A :=
  let ⟨u, v, e, g, l⟩ := h.branches
  ⟨u, v, e, form_stream h g, form_stream h l⟩

variable {n : HMail p R tc I}

lemma dem_mono (h : Demod p R tc A x m) (e : A ≲[faint] A') :
    Demod p R tc A' x m :=
  let ⟨_, _, f, g, l⟩ := split_stream h
  join h.scale f (g.trans e) (l.trans e)

lemma dem_congr (h : Demod p R tc A x m) (e : Ev (x = y)) (d : Ev (EqOn m n (dTime R tc))) :
    Demod p R tc A y n := by
  obtain ⟨u, v, f, g, l⟩ := split_stream h
  have q (s : Sense) : Ev (EqOn (row m s) (row n s) (dTime R tc)) :=
    d.mono fun b _ ht => by unfold row Mail.flat; rw [b ht]
  exact join h.scale ((e.and f).mono fun b => b.1.symm.trans b.2)
    (g.congr (.of_forall rfl) (q _)) (l.congr (.of_forall rfl) (q _))

lemma dem_add (h : Demod p R tc A x m) (g : Demod p R tc A y n) :
    Demod p R tc A (x + y) (m + n) := by
  obtain ⟨_, _, e, h1, h2⟩ := split_stream h
  obtain ⟨_, _, f, g1, g2⟩ := split_stream g
  exact join h.scale (by filter_upwards [e, f] with _ a b; rw [a, b]; abel) (h1.add g1) (h2.add g2)

lemma dem_smul (h : Demod p R tc A x m) (c : Hy ℂ) :
    Demod p R tc (‖c‖ * A) (c • x) (c • m) := by
  obtain ⟨_, _, e, h1, h2⟩ := split_stream h
  exact join h.scale (by filter_upwards [e] with _ a; rw [a, smul_add]) (h1.smul c) (h2.smul c)

lemma dem_sub (h : Demod p R tc A x m) (g : Demod p R tc A y n) :
    Demod p R tc A (x - y) (m - n) := by
  simpa [sub_eq_add_neg] using dem_add h (dem_mono (dem_smul g (-1)) (by simp; exact .refl _))

omit [BaseAPI] [TimeAPI] in
lemma read_omb (k : RakeScale p R) (tc : Hy ℝ) (s : Sense) (t : Hy ℝ) :
    OMB faint 1 1 (read (I := I) p R tc s t) 1 :=
  .of_mbd ((RakeBasic.structured k tc).mono fun b => b.toTight.readFiber_mbd ..)

omit [BaseAPI] [TimeAPI] in
lemma small_stream (k : RakeScale p R) (hl : Ev (Lit x))
    (hs : ∀ t : Hy ℝ, OBall faint 1 (atTime x t) A)
    (hd : Post (dTime R tc) (atTime x) (A / √p)) :
    Stream p R tc s x 0 A where
  lit := hl
  amp := hs
  cont := .of_forall continuousOn_const
  size _ := .zero
  send := hd.congr sub_m (.of_forall fun _ => by simp)
  recv := by
    majorize [hd] with t B h
    exact (((read_omb k tc s t).ap h).trans (.of_ev_eq (.of_forall (one_mul _)))).congr
      (.of_forall (sub_zero _).symm)
  jump e := Major.of_forall fun t B => RBall.zero.congr (.of_forall (sub_zero _).symm)

omit [BaseAPI] [TimeAPI] in
lemma zero_stream (k : RakeScale p R) : Stream p R tc s (0 : Hy (CField I)) 0 A :=
  small_stream k (.of_forall Lit.zero)
    (fun _ => RBall.zero.congr (.of_forall (by intro; simp)))
    (Major.of_forall fun _ _ => RBall.zero.congr (.of_forall (by intro; simp)))

lemma dem_of_small (k : RakeScale p R) (hl : Ev (Lit x))
    (hs : ∀ t : Hy ℝ, wnorm 1 (atTime x t) ≲[faint] A)
    (hd : dStrip R tc x ≲[faint] A / √p) :
    Demod p R tc A x 0 :=
  join k (.of_forall (add_zero _).symm) (small_stream k hl
    (fun t => RBall.iff.mpr ⟨hl.mono fun b => (b.slice t).fits, hs t⟩)
    (.of_lp sub_m (hl.mono (regular_lit (isCompact_dTime ..))) hd)) (zero_stream k)

omit [BaseAPI] [TimeAPI] in
lemma Line.small (h : Line p R tc s x b A) (k : RakeScale p R) (he : A / √p ≲[faint] A')
    (hb : Post (dTime R tc) b A') : Post (dTime R tc) (atTime x) A' := by
  majorize [h.send.trans he, hb] with t B g v
  exact (g.add (((read_omb k tc s t).dag_one.ap v).trans (by price []))).congr
    (.of_forall (sub_add_cancel ..))

lemma dem_bound (h : Demod p R tc A x m) :
    dStrip R tc x ≲[faint] m.mass + |A|/√p := by
  let B : Hy ℝ := m.mass + |A|/√p
  have hn : Ev (0 ≤ m.mass) := .of_forall (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
  have he : A / √p ≲[faint] B := by unfold B; price [hn]
  have aux {s : Sense} {u : Hy (CField I)} (g : Stream p R tc s u (row m s) A) :
      Post (dTime R tc) (atTime u) B := by
    refine g.toLine.small h.scale he (.of_lp sub_m
      (g.cont.mono (regular_fin (isCompact_dTime ..))) (.of_le (.of_forall lpNorm_nonneg) ?_))
    exact .of_forall (le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun s => lpNorm (fun t => m.size t s) 2 _)
        (fun _ _ => lpNorm_nonneg) (Finset.mem_univ s)) (by positivity))
  obtain ⟨_, _, e, a, b⟩ := split_stream h
  exact (((aux a).add (aux b)).congr sub_m (by
    filter_upwards [e] with _ f t _; rw [f, map_add])).lp

lemma dem_small (h : Demod p R tc A x m) (e : Ev (EqOn m 0 (dTime R tc))) :
    dStrip R tc x ≲[faint] A / √p := by
  have hz : Ev (Mail.mass (p := p) (R := R) (tc := tc) (I := I) 0 = 0) :=
    .of_forall (by
      intro
      simp [Mail.mass, Mail.size, show ∀ t s, (0 : Mail p R tc I).flat t s = 0 from fun _ _ => rfl])
  exact (dem_bound (dem_congr h (.of_forall rfl) e)).trans (by price [hz])

omit [RakeBasic] [BaseAPI] [TimeAPI] [RakeData] [Fintype I] in
lemma bar_space {z : Hy (SField I)} (h : OBall faint 1 z A) :
    OBall faint 1 (sbarOp z) A :=
  let ⟨_, g, l⟩ := h
  ⟨_, g.mono (sbar_ball (w := 1) (fun _ _ _ => rfl)), l⟩

omit [RakeBasic] [BaseAPI] [TimeAPI] [RakeData] in
lemma bar_star {J : Hy Type} {z : [UIdx] → Arr J} (h : OBall faint 1 z A) :
    OBall faint 1 (star z) A :=
  let ⟨_, g, l⟩ := h
  ⟨_, g.mono Ball.star, l⟩

lemma Stream.bar (h : Stream p R tc s x b A) (k : RakeScale p R) :
    Stream p R tc (-s) (barOp x) (star b) A := by
  have l := RakeBasic.structured k tc
  have e (t : Hy ℝ) : Ev (atTime (barOp x) t = sbarOp (atTime x t)) := by
    filter_upwards [h.lit] with _ g
    rw [← (g.bar.slice t).coeff_eq, ← (g.slice t).coeff_eq, sbarOp_scoeff]
    simp_rw [toFn_barOp g.fits]
  refine ⟨⟨h.lit.mono Lit.bar, fun t => (bar_space (h.amp t)).congr ((e t).mono Eq.symm),
    h.cont.mono fun g => g.star, fun ht => bar_star (h.size ht), ?_, ?_⟩, ?_⟩
  · majorize [h.send] with t B g
    apply (bar_space g).congr
    filter_upwards [e t, l] with _ a c
    rw [map_sub, a, sub_right_inj]; symm; funext ⟨j, i⟩
    exact c.conj_readFiber_dag _ (a := i) (b := i) rfl (fun _ => rfl) j
  · majorize [h.recv] with t B g
    apply (bar_star g).congr
    filter_upwards [e t, l] with _ a c
    rw [star_sub, a, Pi.star_apply, sub_left_inj]; symm; funext ⟨j, i⟩
    exact c.conj_readFiber _ (a := i) (b := i) rfl (fun _ => rfl) j
  · intro d
    majorize [h.jump d] with t B g
    exact (bar_star g).congr (.of_forall (star_sub ..))

lemma dem_bar (h : Demod p R tc A x m) :
    Demod p R tc A (barOp x) (fun t s j => star (m t (-s) j)) := by
  obtain ⟨_, _, e, a, b⟩ := split_stream h
  exact join h.scale (by filter_upwards [e] with _ g; rw [g, map_add, add_comm])
    (b.bar h.scale) (a.bar h.scale)

end
section

open Micro Ultra Gauge RM Front MeasureTheory Set
open scoped Matrix Real

/-! ## Averaging streams

This will apply to integration in displacement space. We formulate the
average weakly (coordinatewise), so it can be used on both sides of a
frame intertwining relation, including on the labels.
-/

variable {Z : Type} [MeasurableSpace Z]

section
variable {μ : Measure Z} {I J : Type} {x x' : Arr I} {y y' : Z → Arr I}

structure Mean (μ : Measure Z) (x : Arr I) (y : Z → Arr I) : Prop where
  meas (i : I) : Measurable (fun z => y z i)
  eq (i : I) : hintegral μ (fun z => y z i) = x i

lemma Mean.sub (h : Mean μ x y) (g : Mean μ x' y') :
    Mean μ (x - x') (fun z => y z - y' z) :=
  ⟨fun i => (h.meas i).sub (g.meas i),
    fun i => by simp only [Pi.sub_apply, hintegral_sub, h.eq, g.eq]⟩

lemma Mean.test (h : Mean μ x y) {v : Arr I} (hv : FinSupp v) :
    Measurable (fun z => pair v (y z)) ∧
    hintegral μ (fun z => pair v (y z)) = pair v x := by
  simp only [hv.pair_eq_sum_left, hintegral_finsetSum, hintegral_const_mul, h.eq, and_true]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (h.meas i)

lemma Mean.map (h : Mean μ x y) {M : MatOp I J} (hm : M.RowFin) :
    Mean μ (M x) (fun z => M (y z)) where
  meas i := by simp only [MatOp.ap_eq]; exact (h.test (hm i)).1
  eq i := by simp only [MatOp.ap_eq]; exact (h.test (hm i)).2

lemma Mean.ball (h : Mean μ x y) (hy : ∀ z, Fits 1 (y z)) {r : ℝ}
    (g : L1 μ (fun z => wnorm 1 (y z)) r) : Ball 1 x r := by
  apply Ball.of_dual; intro v hv bv
  have b : L1 μ (fun z => pair v (y z)) r :=
    g.ldom fun z => (bv.pair_le (hy z).self).trans (by rw [one_mul]; exact le_abs_self _)
  rw [← (h.test hv).2, hintegral_eq _ (b.lintegrable (h.test hv).1.aestronglyMeasurable)]
  exact b.lintegral

end

lemma wn_joint {I : Type} [Countable I] {μ : Measure Z} {d : Set ℝ} (hd : MeasurableSet d)
    {x : ℝ → Arr I} {y : Z → ℝ → Arr I}
    (hy : ∀ z, Regular d (y z)) (hm : ∀ t ∈ d, Mean μ (x t) (y · t)) :
    AEMeasurable (fun p => wnorm 1 (y p.1 p.2)) (μ.prod (volume.restrict d)) := by
  have ha : ∀ᵐ p ∂μ.prod (volume.restrict d), p.2 ∈ d :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hd)
  refine wn_meas (fun i => ?_) (ha.mono fun _ h => (hy _).fits _ h)
  rcases d.eq_empty_or_nonempty with h|⟨a, ha'⟩
  · exact aemeasurable_const (b := 0) |>.congr
      (ha.mono fun _ ht => (show False by simp [h] at ht).elim)
  have hc : Measurable (fun p : d × Z => y p.2 p.1 i) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun z => continuous_pi_iff.mp (hy z).cont.domRestrict i) (fun t => (hm t t.2).meas i)
  classical
  let r : ℝ → d := fun t => ⟨if t ∈ d then t else a, by split <;> assumption⟩
  have hr : Measurable r := (measurable_id.ite hd measurable_const).subtype_mk
  exact (hc.comp ((hr.comp measurable_snd).prodMk measurable_fst)).aemeasurable.congr
    (ha.mono fun _ h => by simp [r, h])

structure Weight (μ : Measure Z) (w : Z → ℝ) : Prop where
  pos (z : Z) : 0 < w z
  meas : Measurable w
  bound : ∃ C, L2 μ w C

variable [Request] [Design] [Scene]
variable [Nonempty Z] {μ : Measure Z} {w : Z → ℝ} (hw : Weight μ w) {A : Hy ℝ}

include hw

section

variable {I : Hy Type}

omit [Nonempty Z] in
lemma Weight.lp : (fun z => w z) ≲g[faint, L2 μ] 1 := by
  obtain ⟨C, h⟩ := hw.bound
  exact ⟨_, .of_forall h, by price []⟩

lemma mean_ball {x : [UIdx] → Arr I} {y : [UIdx] → Z → Arr I}
    (hm : Ev (Mean μ x y))
    (hy : ∀ z : Hy Z, OBall faint 1 (y z) (w z ^ 2 * A)) :
    OBall faint 1 x A := by
  have h : (fun z => wnorm 1 (y z)) ≲g[faint, L1 μ] A :=
    (hw.lp.lsq.lscale (s := A) (fun z => by price [(hy z).norm])).trans (by price [])
  have yf : Ev (∀ z, Fits 1 (y z)) := ev_forall.mpr (fun z => (hy z).fits)
  obtain ⟨r, g, l⟩ := h
  exact ⟨r, ((hm.and yf).and g).mono (fun z => z.1.1.ball z.1.2 z.2), l⟩

lemma mean_post [SFinite μ] (hi : Ev (Countable I))
    {d : Hy (Set ℝ)} (hd : Ev (MeasurableSet d))
    {x : [UIdx] → ℝ → Arr I} {y : [UIdx] → Z → ℝ → Arr I}
    (hy : ∀ z : Hy Z, Ev (Regular d (y z)))
    (hm : Ev (∀ t ∈ d, Mean μ (x t) (y · t)))
    (h : ∀ z : Hy Z, Post d (y z) (w z ^ 2 * A)) :
    Post d x A := by
  let ν : Hy (Measure ℝ) := volume.restrict d
  have e : Ev (∀ z, Regular d (y z)) := ev_forall.mpr hy
  let f : Hy (Z × ℝ → ℝ) := fun p => wnorm 1 (y p.1 p.2) / w p.1
  have mf : Ev (AEStronglyMeasurable f (μ.prod ν)) := by
    filter_upwards [hi, hd, e, hm] with _ i hd hy hm
    exact ((wn_joint hd hy hm).div (hw.meas.comp measurable_fst).aemeasurable).aestronglyMeasurable
  have n : Ev (SFinite ν) := .of_forall (by intro; unfold ν; infer_instance)
  have m : Ev (SFinite μ) := .of_forall inferInstance
  have g : f ≲g[faint, L2 (μ.prod ν)] A * 1 := by
    apply hw.lp.lunsliceOn m n mf (fun _ => True) (.of_forall (.of_forall fun _ => trivial))
    intro z _
    apply gbound_major_two.mpr
    majorize [(h z)] with t B b
    change ‖wnorm 1 (y z t) / w z‖ ≲[faint] _
    price [b.norm, show Ev (0 < w z) from .of_forall (hw.pos z)]
  obtain ⟨c, hc, g⟩ := (g.lswap m n).lslice n m
  obtain ⟨D, l⟩ := hw.bound
  majorize [post_in hd, hc.major, Major.ae g] with t B ht hb ht'
  refine RBall.trans (RBall.of_ball (r := D * c t) ?_) (by price [hb])
  filter_upwards [hm, e, ht, ht'] with _ m h ht g
  exact (m t ht).ball (fun z => (h z).fits _ ht) (l.lcs g fun z => by
    change ‖wnorm 1 (y z t)‖ ≤ ‖w z‖ * ‖wnorm 1 (y z t) / w z‖
    rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (hw.pos z).ne')])

end

variable [SFinite μ] [RakeData] [RakeBasic] [BaseAPI] [TimeAPI]
    {p R tc : Hy ℝ} {I : Type} [Fintype I] {s : Sense}

lemma mean_stream (k : RakeScale p R)
    {x : Hy (CField I)} {y : Hy (Z → CField I)}
    {b : Fetch p R tc I} {c : [UIdx] → Z → ℝ → Arr (Fin (rake p R tc).n × I)}
    (hl : Ev (Lit x)) (hc : Ev (ContinuousOn b (dTime R tc)))
    (hm : Ev (∀ t, Mean μ (atTime x t) (fun z => atTime (y z) t)))
    (hb : Ev (∀ t ∈ dTime R tc, Mean μ (b t) (fun z => c z t)))
    (h : ∀ z : Hy Z, Stream p R tc s (y z) (c z) (w z ^ 2 * A)) :
    Stream p R tc s x b A := by
  have g := RakeBasic.structured k tc
  have e (z : Hy Z) := (((h z).lit.and (h z).cont).and g).mono
    fun a => regular_err a.1.1 a.1.2 a.2.toTight s
  refine ⟨⟨hl, fun t => mean_ball hw (hm.mono fun a => a t) (fun z => (h z).amp t),
    hc, fun ht => mean_ball hw ((hb.and ht).mono fun a => a.1 _ a.2) (fun z => (h z).size ht),
    ?_, ?_⟩, ?_⟩
  · refine mean_post hw (y := fun z t => atTime (y z) t - (read p R tc s t)† (c z t))
      (.of_forall inferInstance) sub_m (fun z => (e z).mono And.left) ?_
      (fun z => (h z).send.trans (by price []))
    filter_upwards [hm, hb] with _ m l t ht
    exact (m t).sub ((l t ht).map (Rake.finite_rowFin _))
  · refine mean_post hw (y := fun z t => read p R tc s t (atTime (y z) t) - c z t)
      (.of_forall inferInstance) sub_m (fun z => (e z).mono And.right) ?_
      (fun z => (h z).recv.trans (by price []))
    filter_upwards [hm, hb, g] with _ m l i t ht
    exact ((m t).map (i.toTight.readFiber_rowFin _ _)).sub (l t ht)
  · intro d
    refine mean_post hw (y := fun z t => c z (t + d) - c z t) (.of_forall inferInstance)
      overlap_m (fun z => (h z).cont.mono fun a => regular_fin (overlap_k ..)
        ((a.comp (continuous_id.add continuous_const).continuousOn fun _ ht => ht.2).sub
          (a.mono fun _ ht => ht.1)))
      (hb.mono fun a _ ht => (a _ ht.2).sub (a _ ht.1))
      (fun z => ((h z).jump d).trans (by price []))

end
section

open Micro Ultra Gauge RM Front MeasureTheory Set
open scoped Matrix Real

/-! ## The major amplitude for time -/

abbrev Often (d : Hy (Set ℝ)) := Major (volume.restrict d)

variable {d d' : Hy (Set ℝ)}

lemma local_move {P : Hy ℝ → Hy ℝ → Prop} (h : Often d P) (hd : Ev (MeasurableSet d))
    (ϕ : Hy (ℝ → ℝ)) (m : Ev (MeasurePreserving ϕ volume volume)) :
    Often d' (fun t B => Ev (ϕ t ∈ d) → P (ϕ t) B) := by
  classical
  obtain ⟨s, w, hs, hw, h⟩ := h
  refine ⟨fun t => ϕ t ∈ d → s (ϕ t), fun t => d.indicator w (ϕ t), ?_, ?_, ?_⟩
  · filter_upwards [hs, hd, m] with _ hs hd m
    exact ae_restrict_of_ae (m.quasiMeasurePreserving.ae ((ae_restrict_iff' hd).mp hs))
  · filter_upwards [hw, hd, m] with _ hw hd m
    exact ((hw.lindicator hd).lmp m).lmeasure Measure.restrict_le_self
  · intro t B s p v ht
    exact h (ϕ t) B ((s.and ht).mono fun x => x.1 x.2) p
      (.trans (.of_ev_eq (ht.mono fun a => (indicator_of_mem a w).symm)) v)

lemma here {P} (h : Often d P) (hd : Ev (MeasurableSet d)) (d' : Hy (Set ℝ)) :
    Often d' (fun t B => Ev (t ∈ d) → P t B) :=
  local_move h hd id (.of_forall (MeasurePreserving.id _))

lemma there {P} (h : Often d P) (hd : Ev (MeasurableSet d)) (e : Hy ℝ) (d' : Hy (Set ℝ)) :
    Often d' (fun t B => Ev (t + e ∈ d) → P (t + e) B) :=
  local_move h hd (fun t => t + e) (.of_forall (measurePreserving_add_right _ _))

variable [Request] [Design] [Scene]

lemma lower_local (a r : Hy ℝ) (d : Hy (Set ℝ)) :
    Often d (fun t B => Ev (|t - a| ≤ r) → 1 ≲[faint] √r * B) := by
  let D : Hy (Set ℝ) := Icc (a - r) (a + r)
  have h : (fun _ => (1 : ℝ)) ≲g[faint, L2 (volume.restrict D)]
      √((volume.restrict D).real univ) := .lunit (.of_forall (by intro; unfold D; infer_instance))
  majorize [here h.major (.of_forall measurableSet_Icc) d] with t B g ht
  have hp : Ev (0 ≤ r) := ht.mono fun b => (abs_nonneg _).trans b
  simpa only [norm_one] using (g (ht.mono fun b => by
    change _ ≤ _ ∧ _ ≤ _
    obtain ⟨x, y⟩ := abs_le.mp b
    constructor <;> linarith only [x, y])).trans (by
      have e : Ev ((volume.restrict D).real univ = 2 * r) := by
        filter_upwards [hp] with _ hp
        rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
      show _ ≲[faint] √r * B
      price [hp, e])

lemma yard_time (R tc : Hy ℝ) (d : Hy (Set ℝ)) :
    Often d (fun t B => Ev (t ∈ dTime R tc) → 1 ≲[faint] √R * B) := by
  majorize [lower_local tc R d] with t B g ht
  apply g
  filter_upwards [ht] with _ b
  change |t - tc| ≤ _ at b
  linarith only [b, abs_nonneg (t - tc)]

lemma yard (R tc : Hy ℝ) :
    Often (dTime R tc) (fun _ B => 1 ≲[faint] √R * B) := by
  majorize [yard_time R tc (dTime R tc), post_in sub_m] with t B g ht
  exact g ht

lemma border (R tc w : Hy ℝ) :
    Often (dTime R tc) (fun t B => Ev (0.001 * R - w ≤ |t - tc|) → 1 ≲[faint] √w * B) := by
  let d : Hy (Set ℝ) := dTime R tc
  majorize [lower_local (tc + 0.001 * R) w d, lower_local (tc - 0.001 * R) w d, post_in sub_m]
    with t B a b ht hw
  rcases ev_or.mp (.of_forall (le_total (t - tc) 0)) with g|g
  · apply b
    filter_upwards [ht, hw, g] with _ h u v
    change |t - tc| ≤ _ at h
    rw [abs_of_nonpos v] at h u
    exact abs_le.mpr (by constructor <;> linarith only [h, u])
  · apply a
    filter_upwards [ht, hw, g] with _ h u v
    change |t - tc| ≤ _ at h
    rw [abs_of_nonneg v] at h u
    exact abs_le.mpr (by constructor <;> linarith only [h, u])

end

/-!
# Transporting a stream

We explain abstractly how an operator on the field and a corresponding
operator on the mail can approximately intertwine both synthesis and
analysis, allowing us to transport a stream.

We then treat three cases, multiplication, spatial translation, and
time translation.
-/

section

open Micro Ultra Gauge RM Front MeasureTheory Set
open scoped Matrix Real

open scoped Matrix.Norms.Elementwise

abbrev Sorter [RakePt] (p R tc : ℝ) (I J : Type) :=
  MatOp (Fin (rake p R tc).n × I) (Fin (rake p R tc).n × J)
abbrev Catalog [RakeData] (p R tc : Hy ℝ) (I J : Type) :=
  [UIdx] → ℝ → Sorter p R tc I J

lemma delta {R tc u v : ℝ} (hu : u ∈ dTime R tc) (hv : v ∈ dTime R tc) :
    |u - v| ≤ R := by
  change |u - tc| ≤ _ at hu; change |v - tc| ≤ _ at hv
  obtain ⟨_, _⟩ := abs_le.mp hu
  obtain ⟨_, _⟩ := abs_le.mp hv
  exact abs_le.mpr (by constructor <;> linarith)

section
variable [Request] [Design] [Scene] [RakeData]
  {p R tc D C e A : Hy ℝ} {s : Sense}
  {I J : Type}

/-- Estimates for a change of stream. `M` acts on the field with a time
shift by `e`; `N` acts on the mail without shift.
-/
structure Arrow (s : Sense) (e D C : Hy ℝ) (M : Hy (ℝ → SOp I J))
    (N : Catalog p R tc I J) : Prop where
  gap : D * √|e| ≲[faint] C / √p
  cost : D ≲[faint] C
  m (t : Hy ℝ) : OMB faint 1 1 (M t) D
  n (t : Hy ℝ) : OMB faint 1 1 (N t) D
  cont : Ev (∀ b, ContinuousOn b (dTime R tc) →
    ContinuousOn (fun t => N t (b t)) (dTime R tc))
  lip {t t' : Hy ℝ} (ht : Ev (t ∈ dTime R tc)) (ht' : Ev (t' ∈ dTime R tc)) :
    OMB faint 1 1 (N t - N t') (C * (t - t') / R)
  push {t : Hy ℝ} (ht : Ev (t ∈ overlap R tc e)) :
    OMB faint 1 1 (M t ⊚ (read p R tc s (t + e))† -
      (read p R tc s t)† ⊚ N t) (C / √(p * R))
  pull {t : Hy ℝ} (ht : Ev (t ∈ overlap R tc e)) :
    OMB faint 1 1 (read p R tc s t ⊚ M t -
      N t ⊚ read p R tc s (t + e)) (C / √(p * R))

variable {M : Hy (ℝ → SOp I J)} {N : Catalog p R tc I J}
  {x : Hy (CField I)} {b : Fetch p R tc I}

variable [RakeBasic] [Fintype I] [Fintype J]

set_option maxHeartbeats 600000 in
lemma Stream.move [BaseAPI] (h : Stream p R tc s x b A) (k : RakeScale p R)
    (g : Arrow s e D C M N)
    {y : Hy (CField J)} (hl : Ev (Lit y))
    (he : ∀ t : Hy ℝ, Ev (atTime y t = M t (atTime x (t + e)))) :
    Stream p R tc s y (fun t => N t (b t)) (C * A) := by
  have pp := k.p_pos; have rp := k.R_pos
  have gap := g.gap; have cost := g.cost
  let d : Hy (Set ℝ) := dTime R tc
  have both : Often d (fun t B =>
      OBall faint 1 (atTime y t - (read p R tc s t)† (N t (b t))) (C * A / √p * B) ∧
      OBall faint 1 (read p R tc s t (atTime y t) - N t (b t)) (C * A / √p * B)) := by
    majorize [post_in (d := d) sub_m, yard R tc, border R tc |e|,
      there h.send sub_m e d, there h.recv sub_m e d, here (h.jump e) overlap_m d]
      with t B ht hy hb hs hr hj
    have v := read_omb (I := J) k tc s t
    have m := g.m t; have n := g.n t
    have z := h.amp (t + e)
    by_cases hu : Ev (t + e ∈ dTime R tc)
    · have w := ht.and hu
      have a : C / √(p * R) * A ≲[faint] C * A / √p * B := by price [hy, rp, pp]
      have a' : D * (A / √p * B) ≲[faint] C * A / √p * B := by price [cost]

      have j := (n.ap (hj w)).trans (show _ ≲[faint] C * A / √p * B by price [gap])
      constructor
      · apply ((((m.ap (hs hu)).trans a').add (((g.push w).ap (h.size hu)).trans a)).add
          ((v.dag_one.ap j).trans (by price []))).congr
        filter_upwards [he t] with _ eq
        simp only [eq, MatOp.sub_ap, MatOp.mul_ap_finSupp (Rake.finite_finSupp _), map_sub]; abel_nf
      · apply ((((n.ap (hr hu)).trans a').add (((g.pull w).ap z).trans a)).add j).congr
        filter_upwards [he t, RakeBasic.structured k tc] with _ eq l
        simp only [eq, MatOp.sub_ap, (l.toTight.readFiber_rowFin _ _).mul_ap,
          (Rake.finite_rowFin _).mul_ap, map_sub, read]; abel_nf
    · have r := hb (by
        filter_upwards [ev_not.mpr hu] with _ hz
        have hz' : 0.001 * R < |t + e - tc| := lt_of_not_ge hz
        apply sub_le_iff_le_add.mpr
        rw [show t + e - tc = t - tc + e by ring] at hz'
        exact hz'.le.trans (abs_add_le ..))
      have a : D * A ≲[faint] C * A / √p * B := by price [r, gap]
      have u := (m.ap z).congr ((he t).mono Eq.symm)
      have l := n.ap (h.size ht)
      exact ⟨(u.sub ((v.dag_one.ap l).trans (by price []))).trans a,
        (((v.ap u).trans (by price [])).sub l).trans a⟩

  refine ⟨⟨hl, fun t => ((((g.m t).ap (h.amp _)).trans (cost.mul (.refl _))).congr
    ((he t).mono Eq.symm)), (g.cont.and h.cont).mono (fun z => z.1 _ z.2),
    fun ht => ((g.n _).ap (h.size ht)).trans (cost.mul (.refl _)),
    both.mono (fun _ _ z => z.1), both.mono (fun _ _ z => z.2)⟩, ?_⟩
  intro f
  majorize [h.jump f, post_in overlap_m, yard_time R tc (overlap R tc f)] with t B j w hy
  have ht := w.mono And.left; have hu := w.mono And.right
  have l : Ev (|f| ≤ R) := w.mono fun z => by simpa using delta z.2 z.1
  exact ((((g.n (t + f)).ap j).trans (by price [cost])).add
    (((g.lip hu ht).ap (h.size ht)).trans (by simp; price [l, rp, hy ht]))).congr
    (.of_forall (by intro; rw [map_sub, MatOp.sub_ap]; abel_nf))

end
variable {I J : Type}

section
variable [BaseAPI] [Fintype I] [Fintype J] {p : ℝ} {r : Rake}

/-- Entries of a synthesis intertwining error. -/
lemma push_entry (g : r.Tight p) (t : ℝ) (s : Sense)
    (M : SOp I J) (N : MatOp (Fin r.n × I) (Fin r.n × J)) (j i) :
    (M ⊚ (r.readFiber t (fun _ => s))† - (r.readFiber t (fun _ => s))† ⊚ N).entry j i =
      M.entry j i ⊚ (r.read t s)† - (r.read t s)† ⊚ N.entry j i := by
  rw [MatOp.entry_sub, (g.readFiber_rowFin _ _).dag.entry_mul,
    (Rake.finite_rowFin (MatOp.dag _)).entry_mul,
    Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp only [MatOp.entry_dag, Rake.readFiber_entry, ↓reduceIte]
  · intro a _ h
    rw [MatOp.entry_dag, Rake.readFiber_entry, ite_eq_right h, MatOp.dag_zero, MatOp.zero_mul]
  · simp
  · intro a _ h
    rw [MatOp.entry_dag, Rake.readFiber_entry, ite_eq_right (Ne.symm h), MatOp.dag_zero, MatOp.mul_zero]
  · simp

omit [Fintype I] [Fintype J] [BaseAPI] in
lemma scalar_entry (f : S3 → Matrix J I ℂ) (j i) :
    (sscalarOp (fun x => f x j i)).entry () () = (smatrixOp f).entry j i := by
  ext u v; rw [sscalarOp_eq]; simp [smatrixOp, MatOp.entry_get, Modes.mop_get, scalarMat_apply]

end

variable [Fintype I] [Fintype J]

omit [Fintype J] in
lemma cont_block {K : Type} {d : Set ℝ} {x : ℝ → Arr (K × I)}
    {m : ℝ → K → Matrix J I ℂ}
    (hm : ∀ k, ContinuousOn (m · k) d) (hx : ContinuousOn x d) :
    ContinuousOn (fun t => MatOp.mmul (m t) (x t)) d := by
  apply continuousOn_pi.mpr; rintro ⟨k, j⟩; simp only [MatOp.mmul_ap]
  exact continuousOn_finsetSum _ fun i _ => (continuousOn_pi.mp (continuousOn_pi.mp (hm k) j) i).mul
    (continuousOn_pi.mp hx _)

variable [Request] [Design] [Scene] {p R tc C A : Hy ℝ} {s : Sense}

lemma block_cost {K : Hy Type} {m : [UIdx] → K → Matrix J I ℂ} {D : Hy ℝ}
    (h : Ev (0 ≤ D ∧ ∀ k, ‖m k‖ ≤ D)) (a : D ≲[faint] C) :
    OMB faint 1 1 (MatOp.mmul m) C := by
  refine RMB.trans (RMB.of_mbd (h.mono fun h => MBd.mmul (w := 1) (w' := 1) h.1
    (fun k j i => by simpa using ((m k).norm_entry_le_entrywise_sup_norm
      (i := j) (j := i)).trans (h.2 k)))) (by price [a])

variable {f : Hy (ESU → Matrix J I ℂ)}

lemma amp_patch (h : PatchLip R C f) :
    ∃ D : Hy ℝ, (D ≲[faint] C) ∧ Ev (0 ≤ D ∧ ∀ z, ‖f z‖ ≤ D) := by
  obtain ⟨K, hK, hp, g⟩ := faint.uniform (fun _ => True) (fun z => ‖f z‖)
    (fun _ => C) (fun z _ => h.bound z)
  refine ⟨K * |C|, by price [hK], ?_⟩
  filter_upwards [hp, g] with _ hp g
  exact ⟨by positivity, fun z => (le_abs_self _).trans (g _ trivial)⟩

lemma slope_patch (h : PatchLip R C f) :
    ∃ L : Hy ℝ, (L ≲[faint] C / R) ∧ Ev (0 ≤ L) ∧
      Ev (∀ y z, ‖f y - f z‖ ≤ L * dist y z) := by
  obtain ⟨K, hK, hp, g⟩ := faint.uniform (fun _ : ESU × ESU => True)
    (fun z => ‖f z.1 - f z.2‖) (fun z => C / R * dist z.1 z.2)
    (fun z _ => (h.lip ..).trans (by price []))
  refine ⟨K * |C / R|, by price [hK], hp.mono (by intro _ hp; positivity), ?_⟩
  filter_upwards [g] with _ g y z
  simpa [abs_mul, mul_assoc] using g (y, z) trivial

lemma cont_patch (h : PatchLip R C f) : Ev (Continuous f) :=
  let ⟨L, _, a, b⟩ := slope_patch h
  (a.and b).mono fun z => (LipschitzWith.of_dist_le_mul (K := ⟨_, z.1⟩)
    (fun y u => by rw [dist_eq_norm]; exact z.2 ..)).continuous

lemma adj_patch (h : PatchLip R C f) : PatchLip R C (fun z => (f z)ᴴ) where
  per := h.per.mono fun a z => congrArg Matrix.conjTranspose (a z)
  bound z := by simpa using h.bound z
  lip y z := by simpa [← Matrix.conjTranspose_sub] using h.lip y z

omit [Request] [Design] [Scene] in
lemma paint [BaseAPI] [TimeAPI] [Period] {x : CField I} (hx : Lit x)
    {f : ESU → Matrix J I ℂ} (hp : Per f) (hc : Continuous f) :
    Lit (matrixOp f x) ∧
    toFn (matrixOp f x) = (fun z => f z *ᵥ toFn x z) ∧
    ∀ t, atTime (matrixOp f x) t = smatrixOp (fun q => f (t, q)) (atTime x t) := by
  have a := hx.rep.mat hp (memLp_cylVol hc)
  have c := hc.matrix_mulVec hx.cont
  have e := a.toFn_eq c
  have b : Lit (matrixOp f x) := ⟨a.fits, e.symm ▸ c⟩
  refine ⟨b, e, fun t => ?_⟩
  rw [← (b.slice t).coeff_eq,
    ← ((hx.slice t).mat (F := fun q => f (t, q))
      (memLp_area3 (hc.comp (continuous_const.prodMk continuous_id)))).coeff_eq, e]

abbrev stain [RakePt] (p R tc : ℝ) (s : Sense) (f : ESU → Matrix J I ℂ) (t : ℝ) :=
  MatOp.mmul (fun j => f ((rake p R tc).site t s j))

open Action WGeo
variable [RakeData] [RakeBasic] [Yard] [Kit] [RakeDynamics] [BaseAPI]

lemma stain_push (k : RakeScale p R) (s : Sense) (h : PatchLip R C f)
    {t : Hy ℝ} (ht : Ev (t ∈ dTime R tc)) :
    OMB faint 1 1 (smatrixOp (fun q => f (t, q)) ⊚ (read p R tc s t)† -
      (read p R tc s t)† ⊚ stain p R tc s f t) (C / √(p * R)) := by
  obtain ⟨L, a, b, c⟩ := slope_patch h
  apply RMB.of_entry (w := 1) (z := 1); intro j i
  have g := ((RakeDynamics.profile k (tc := tc) (t := t) (ht.mono fun z => dTime_sub z)
    (fun _ : Unit => s)).scalar (fun q => f (t, q) j i) b (by
      filter_upwards [c] with _ g y z
      refine (Matrix.norm_entry_le_entrywise_sup_norm (f (t, y) - f (t, z))
        (i := j) (j := i)).trans ?_
      simpa [Prod.dist_eq] using g (t, y) (t, z)))
  refine ((g.entry (w := 1) (z := 1) () ()).trans
    (by unfold rakeWidth; price [k.p_pos, k.R_pos, a])).congr ?_
  filter_upwards [RakeBasic.structured k tc] with _ u
  unfold read stain
  rw [push_entry u.toTight, push_entry u.toTight,
    scalar_entry (fun q => f (t, q)), MatOp.entry_mmul, MatOp.entry_diag]
  simp
  congr 2

variable [Stage] [LabelAPI]

lemma stain_arrow (k : RakeScale p R) (tc : Hy ℝ) (s : Sense) (h : PatchLip R C f) :
    Arrow s 0 C C (fun t => smatrixOp (fun q => f (t, q))) (stain p R tc s f) := by
  obtain ⟨D, l, g⟩ := amp_patch h
  have hc := cont_patch h
  have r := LabelAPI.labels k tc
  refine ⟨by price [], .refl _, fun t=> ?_,
    fun _ => block_cost (g.mono fun z => ⟨z.1, fun _ => z.2 _⟩) l, ?_, ?_, ?_, ?_⟩
  · refine RMB.trans (d := C) (c := dimCost I J * D) (.of_mbd ?_) (by price [l])
    filter_upwards [hc, g] with _ c u
    exact mbd_smatrixOp (memLp_area3 (p := 2)
      (c.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (.of_forall fun _ => u.2 _)
  · filter_upwards [hc, r] with _ c r b hb
    exact cont_block (fun j => (c.comp (continuous_id.prodMk (r.pos_cont s j))).continuousOn) hb
  · intro t u _ _
    obtain ⟨L, hL, b, g⟩ := slope_patch h
    simp only [stain, ← map_sub]
    refine block_cost (D := L * (2 * |t - u|)) ?_ (by price [hL])
    filter_upwards [r, b, g] with _ r b g
    exact ⟨by positivity, fun j => (g ..).trans (mul_le_mul_of_nonneg_left
      (max_le (by rw [Real.dist_eq]; linarith only [abs_nonneg (t - u)]) (r.pos_lip ..)) b)⟩
  · intro t ht; simpa using stain_push k s h (ht.mono And.left)

  · intro t ht
    refine (stain_push k s (adj_patch h) (ht.mono And.left)).dag_one.congr (.of_forall ?_)
    intro; unfold stain
    rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_dag,
      MatOp.dag_dag, dag_smatrixOp, MatOp.dag_mmul, add_zero]
    simp

variable [TimeAPI] {x : Hy (CField I)} {b : Fetch p R tc I}

lemma Stream.dye (a : Stream p R tc s x b A) (k : RakeScale p R) (h : PatchLip R C f) :
    Stream p R tc s (matrixOp f x) (fun t => stain p R tc s f t (b t)) (C * A) :=
  have g := ((a.lit.and h.per).and (cont_patch h)).mono fun z => paint z.1.1 z.1.2 z.2
  a.move k (stain_arrow k tc s h) (g.mono And.left)
    (fun t => g.mono fun z => by rw [add_zero, z.2.2])

lemma dem_dye {m : HMail p R tc I}
    (hx : Demod p R tc A x m) (h : PatchLip R C f) :
    Demod p R tc (C * A) (matrixOp f x) (carry (fun z _ => f z) m) := by
  have e (s : Sense) : Ev (EqOn (fun t => stain p R tc s f t (row m s t))
      (row (carry (fun z _ => f z) m) s) (dTime R tc)) := .of_forall (fun _ => by
    funext ⟨j, i⟩; simp only [stain, MatOp.mmul_ap]; rfl)
  obtain ⟨_, _, g, a, b⟩ := split_stream hx
  exact join hx.scale (by filter_upwards [g] with _ g; rw [g, map_add])
    ((a.dye hx.scale h).congr (.of_forall rfl) (e _))
    ((b.dye hx.scale h).congr (.of_forall rfl) (e _))

end
section

open Micro Ultra Gauge RM Front Action WGeo MeasureTheory Set
open scoped Matrix Real

/-! ## Phase shifts -/

abbrev tone (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

variable {I : Type}

abbrev dial (f : I → ℝ) := MatOp.diag (tone ∘ f)

lemma cont_dial {d : Set ℝ} {f : ℝ → I → ℝ} {b : ℝ → Arr I}
    (h : ∀ i, Continuous (f · i)) (hb : ContinuousOn b d) :
    ContinuousOn (fun t => dial (f t) (b t)) d := by
  apply continuousOn_pi.mpr; intro i; simp only [dial, MatOp.diag_ap, Function.comp_apply]
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp (h i))).cexp).continuousOn.mul
    (continuousOn_pi.mp hb i)

lemma tone_add (x y : ℝ) : tone (x + y) = tone x * tone y := by
  unfold tone; rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma tone_dif (x y : ℝ) : ‖tone x - tone y‖ ≤ |x - y| := by
  conv_lhs => arg 1; lhs; rw [← sub_add_cancel x y, tone_add]
  rw [← sub_one_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma dial_dag (f : I → ℝ) : (dial f)† = dial (-f) := by
  rw [dial, MatOp.dag_diag]; refine congrArg MatOp.diag ?_; funext i
  simp [tone, ← Complex.exp_conj]

lemma dial_bound (f : I → ℝ) : MBd 1 1 (dial f) 1 :=
  MBd.diag zero_le_one fun _ => by simp [tone]

lemma dial_dif {f g : I → ℝ} {L : ℝ} (hL : 0 ≤ L) (h : ∀ i, |f i - g i| ≤ L) :
    MBd 1 1 (dial f - dial g) L := by
  unfold dial; rw [← map_sub]
  exact MBd.diag hL fun i => by simpa using (tone_dif ..).trans (h i)

lemma freq_cap [StagePt] {r : Rake} {p R tc : ℝ} (g : GoodLabels p R tc r)
    {t : ℝ} (ht : t ∈ dTime R tc) (s j) :
    rad (r.freq t s j) ≤ 2 ^ 46 * p :=
  (g.cov_cmp ..).1.trans (g.cov_band (dTime_sub ht) s j).2

variable [Fintype I]

abbrev spin [RakePt] (p R tc : ℝ) (s : Sense) (v : V 3) (t : ℝ) : Sorter p R tc I I :=
  dial fun j => v ⬝ᵥ (rake p R tc).freq t s j.1

lemma sphere_mul : ContinuousMul S3 :=
  ⟨continuous_induced_rng.mpr
    ((mulQL.continuous.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
      (continuous_subtype_val.comp continuous_snd))⟩

attribute [local instance] sphere_mul

section
variable [Period] [BaseAPI] [TimeAPI]

lemma body {f : ESU → Arr I} (hp : Per f) (hc : Continuous f) :
    Lit (coeff f) ∧ toFn (coeff f) = f ∧
    ∀ t, atTime (coeff f) t = scoeff (fun q => f (t, q)) := by
  have g := CRep.of_continuous hp hc
  have e := g.toFn_eq hc
  have a : Lit (coeff f) := ⟨g.fits, e.symm ▸ hc⟩
  exact ⟨a, e, fun t => by simpa only [e] using (a.slice t).coeff_eq.symm⟩

def turnField (v : V 3) (x : CField I) :=
  coeff (fun z => toFn x (z.1, S3.exp v * z.2))

lemma turn_phys [TranslateAPI] {x : CField I} (h : Lit x) (v : V 3) :
    Lit (turnField v x) ∧
    toFn (turnField v x) = (fun z => toFn x (z.1, S3.exp v * z.2)) ∧
    ∀ t, atTime (turnField v x) t = leftShift (S3.exp v) (atTime x t) := by
  obtain ⟨a, b, c⟩ := body (f := fun z => toFn x (z.1, S3.exp v * z.2))
    (fun z => toFn_per x (z.1, S3.exp v * z.2)) (h.cont.comp (continuous_fst.prodMk
      (continuous_const.mul continuous_snd)))
  exact ⟨a, b, fun t => (c t).trans ((h.slice t).left_shift _).coeff_eq⟩

end

variable [Request] [Design] [Scene] [RakeData] [Yard] [Kit] [RakeDynamics]
  {p R tc : Hy ℝ}

lemma turn_push (k : RakeScale p R) (s : Sense) (v : Hy (V 3)) {t : Hy ℝ}
    (h : Ev (t ∈ dTime R tc)) :
    OMB faint 1 1 (leftShift (S3.exp v) ⊚ (read p R tc s t)† -
      (read p R tc s t)† ⊚ spin (I := I) p R tc s v t) ((1 + p * ‖v‖) / √(p * R)) :=
  ((RakeDynamics.profile k (tc := tc) (t := t) (h.mono fun z => dTime_sub z)
    (fun _ => s)).left v).trans (by unfold rakeWidth; price [k.p_pos, k.R_pos])

variable [Stage] [LabelAPI] [TranslateAPI]

lemma turn_arrow (k : RakeScale p R) (tc : Hy ℝ) (s : Sense) (v : Hy (V 3)) :
    Arrow s 0 1 (1 + p * ‖v‖) (fun _ => leftShift (S3.exp v)) (spin (I := I) p R tc s v) := by
  have g := LabelAPI.labels k tc
  refine ⟨by price [], by price [k.p_pos], fun _ => .of_mbd (.of_forall (mbd_leftShift_one _)),
    fun _ => .of_mbd (.of_forall (dial_bound _)), ?_, ?_, ?_, ?_⟩
  · exact g.mono fun z _ => cont_dial (fun _ => continuous_const.dotProduct (z.freq_cont ..))
  · intro t u a b
    let D : Hy ℝ := (√3 * ‖v‖) * (0.01 * (2 ^ 46 * p) * |t - u|)
    refine RMB.trans (c := D) (.of_mbd ?_) (by unfold D; price [k.p_pos, k.R_pos, k.R_le])

    filter_upwards [g, k.p_pos, k.R_le, a, b] with _ g hp r a b
    apply dial_dif (by unfold D; positivity)
    intro j; rw [← dotProduct_sub]
    refine (abs_dotProduct_le ..).trans (mul_le_mul (by exact_mod_cast rad_le v)
      ((g.freq_lip ((delta a b).trans r) ..).trans ?_) (rad_nonneg _) (by positivity))
    gcongr; exact freq_cap g a ..
  · intro t ht; simp only [add_zero]
    exact turn_push k s v (ht.mono And.left)
  · intro t ht
    have a := (turn_push (I := I) k s (-v) (ht.mono And.left)).dag_one
    simp only [norm_neg] at a
    refine a.congr (.of_forall ?_)
    intro; unfold spin
    rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_dag,
      dag_leftShift, S3.exp_neg, inv_inv, dial_dag, add_zero]
    simp; congr 2; funext j; simp

variable [RakeBasic] [BaseAPI] [TimeAPI]

lemma Stream.turn {s : Sense} {A : Hy ℝ} {x : Hy (CField I)} {b : Fetch p R tc I}
    (h : Stream p R tc s x b A) (k : RakeScale p R) (v : Hy (V 3)) :
    Stream p R tc s (turnField v x) (fun t => spin p R tc s v t (b t)) ((1 + p * ‖v‖) * A) :=
  have a := h.lit.mono fun z => turn_phys z v
  h.move k (turn_arrow k tc s v) (a.mono And.left)
    (fun t => a.mono fun z => by rw [add_zero, z.2.2])

end

open Micro Ultra Gauge RM Front Action WGeo MeasureTheory Set
open scoped Matrix Real

/-! ## Time translation -/

lemma finite_derivative {I J : Type} {x : Arr I} {y : Arr J} (hx : FinSupp x) (hy : FinSupp y)
    {M : ℝ → MatOp I J} {N : MatOp I J} {u : ℝ}
    (h : ∀ j i, HasDerivAt (fun t => (M t).get j i) (N.get j i) u) :
    HasDerivAt (fun t => pair y (M t x)) (pair y (N x)) u := by
  simp only [hy.pair_eq_sum_left, MatOp.ap_eq, hx.pair_eq_sum_right, MatOp.col_apply,
    MatOp.dag_get, starRingEnd_self_apply]
  exact HasDerivAt.fun_sum fun _ _ => HasDerivAt.const_mul _
    (HasDerivAt.fun_sum fun _ _ => (h ..).mul_const _)

lemma slide [Request] [Design] [Scene] {I J : Hy Type}
    {M N : [UIdx] → ℝ → MatOp I J} {t v D : Hy ℝ}
    (h : Ev (∀ u j i, HasDerivAt (fun r => (M r).get j i) ((N u).get j i) u))
    (g : ∀ u : Hy ℝ, Ev (u ∈ uIcc t v) → OMB faint 1 1 (N u) D) :
    OMB faint 1 1 (M v - M t) (D * (v - t)) := by
  apply RMB.of_pair; intro x y hx hy a b
  obtain ⟨C, hC, hp, f⟩ := faint.uniform (fun u => u ∈ uIcc t v)
    (fun u => ‖pair y (N u x)‖) (fun _ => D) (fun u hu =>
      let ⟨_, m, l⟩ := g u hu
      .trans (.of_le (.of_forall (norm_nonneg _)) (by
        filter_upwards [m, hx, a, b] with _ m x a b; exact m.test.pair_le x a b)) l)
  refine Budget.Bound.trans (y := C * |D| * ‖v - t‖) (.of_le (.of_forall (norm_nonneg _)) ?_)
    (by price [hC])
  filter_upwards [f, h, hx, hy] with _ f h hx hy
  have d (u : ℝ) := finite_derivative hx hy (h u)
  rw [MatOp.sub_ap, pair_sub_right]
  exact (convex_uIcc ..).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (d u).differentiableAt) (fun u hu => by
      rw [(d u).deriv]; exact (le_abs_self _).trans (f u hu))
    left_mem_uIcc right_mem_uIcc

lemma curve_deriv {I J : Type} {E E' : ℝ → MatOp I J}
    (h : Rake.SmoothRows E E') (w : I → ℝ) (v u : ℝ) (j i) :
    HasDerivAt (fun z => (E z ⊚ dial (fun i => (z - v) * w i)).get j i)
      (((-Complex.I) • ((Complex.I • E' u - E u ⊚ MatOp.diag (fun i => (w i : ℂ))) ⊚
        dial (fun i => (u - v) * w i))).get j i) u := by
  simp only [dial, MatOp.mul_diag_get, Function.comp_apply, tone,
    MatOp.smul_get, MatOp.sub_get, smul_eq_mul]
  convert (h.deriv u j i).mul (HasDerivAt.const_mul Complex.I
    (((hasDerivAt_id' u).sub_const v).mul_const (w i)).ofReal_comp).cexp using 1; try rfl
  rw [one_mul]
  linear_combination - ((E' u).get j i * Complex.exp (Complex.I * (((u - v) * w i : ℝ) : ℂ))) *
    Complex.I_sq

lemma frozen [Request] [Design] [Scene] {I J : Hy Type}
    {E E' : [UIdx] → ℝ → MatOp I J} {t v D : Hy ℝ}
    (h : Ev (Rake.SmoothRows E E')) (w : [UIdx] → I → ℝ)
    (g : ∀ u : Hy ℝ, Ev (u ∈ uIcc t v) →
      OMB faint 1 1 (Complex.I • E' u - E u ⊚ MatOp.diag (fun i => (w i : ℂ))) D) :
    OMB faint 1 1 (E v - E t ⊚ dial (fun i => (t - v) * w i)) (D * (v - t)) := by
  refine (slide (t := t) (v := v) (h.mono fun a => curve_deriv a w v)
    (fun u hu => (((g u hu).mul (.of_mbd (.of_forall (dial_bound _)))).smul
      (d := 1) (by price [])).trans (by price []))).congr (.of_forall ?_)
  intro; congr 1; ext j i; simp [dial, MatOp.mul_diag_get, tone]

abbrev beat [RakePt] [StagePt] (p R tc : ℝ) (s : Sense) (t : ℝ) (j) :=
  -((rake p R tc).cov t s j 0)

variable {I : Type}

abbrev tick [RakePt] [StagePt] (p R tc : ℝ) (s : Sense) (e t : ℝ) : Sorter p R tc I I :=
  dial fun j => (-e) * beat p R tc s t j.1

lemma beat_lip [RakePt] [StagePt] {p R tc t u : ℝ} (h : GoodLabels p R tc (rake p R tc))
    (r : R ≤ 1) (a : t ∈ dTime R tc) (b : u ∈ dTime R tc) (s j) :
    |beat p R tc s t j - beat p R tc s u j| ≤ 2 ^ 46 * p * |t - u| := by
  unfold beat; rw [neg_sub_neg, abs_sub_comm]
  exact ((norm_le_pi_norm ((rake p R tc).cov t s j - (rake p R tc).cov u s j) 0).trans
    (norm_le_rad _)).trans ((h.cov_lip ((delta a b).trans r) ..).trans
      (mul_le_mul_of_nonneg_right (freq_cap h a ..) (abs_nonneg _)))

variable [Request] [Design] [Scene] [RakeData] [Stage] [Yard] [Soft.Geo.Match]
    {p R tc : Hy ℝ}

lemma beat_eq (p R tc : Hy ℝ) (s : Sense) :
    Ev (∀ t j, beat p R tc s t j = (rake p R tc).rayTau t s j) :=
  Soft.Geo.Match.both.mono fun g t j => by
    simp only [beat, Rake.cov, rootCov, vecT_zero, neg_neg, Rake.rayTau, Ray.Ham, ← g]; rfl

variable [RakeBasic] [LabelAPI] [RakePhase] [BaseAPI] [Fintype I]

lemma time_push (k : RakeScale p R) (s : Sense) (e : Hy ℝ) {t : Hy ℝ}
    (ht : Ev (t ∈ overlap R tc e)) :
    OMB faint 1 1 ((read p R tc s (t + e))† - (read p R tc s t)† ⊚ tick (I := I) p R tc s e t)
      ((1 + p * |e|) ^ 2 / √(p * R)) := by
  let w : [UIdx] → ℝ → Fin (rake p R tc).n × I → ℝ :=
    fun u j => beat p R tc s u j.1
  have g := LabelAPI.labels k tc
  have pp := k.p_pos; have rp := k.R_pos
  refine ((frozen (t := t) (v := t + e) (D := (1 + p * |e|) / √(R / p))
    (g.mono fun z => (z.toTight.readFiber_smooth (fun _ => s)).dag_fin)
    (w t) ?_).trans (by simp; price [pp, rp])).congr (.of_forall (by
      intro; rw [show t - (t + e) = -e by abel]))
  intro u hu
  have a : Ev (u ∈ dTime R tc) :=
    (ht.and hu).mono fun z => by
      have c : Convex ℝ (dTime R tc) := convex_closedBall tc _
      exact c.ordConnected.uIcc_subset z.1.1 z.1.2 z.2
  have h := RakePhase.approx k (tc := tc) (t := u) (a.mono fun z => dTime_sub z)
    (fun _ : I => s)
  dsimp only at h

  have d : OMB faint 1 1
      (MatOp.diag (fun j => (w u j : ℂ)) - MatOp.diag (fun j => (w t j : ℂ)))
      (2 ^ 46 * p * |e|) := by
    apply RMB.of_mbd
    filter_upwards [g, k.R_le, a, ht, hu, pp] with _ g r a b hu pp
    rw [← map_sub]
    apply MBd.diag (by positivity)
    intro j
    have l := abs_sub_left_of_mem_uIcc hu
    rw [add_sub_cancel_left] at l
    change 1 * ‖(w u j : ℂ) - (w t j : ℂ)‖ ≤ _ * 1
    rw [one_mul, mul_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact (beat_lip g r a b.1 s j.1).trans
      (mul_le_mul_of_nonneg_left l (by positivity))
  refine ((h.trans (by unfold rakeWidth; price [pp, rp])).add
    (((read_omb k tc s u).dag_one.mul d).trans (by price [pp, rp, k.high, k.R_le]))).congr ?_
  filter_upwards [beat_eq p R tc s] with _ e
  rw [MatOp.mul_sub]
  simp only [read, w, e]
  abel

lemma time_arrow (k : RakeScale p R) (tc : Hy ℝ) (s : Sense) (e : Hy ℝ) :
    Arrow s e 1 ((1 + p * |e|) ^ 2) (fun _ => 1) (tick (I := I) p R tc s e) := by
  have pp := k.p_pos; have rp := k.R_pos
  have g := LabelAPI.labels k tc
  have n (t : Hy ℝ) : OMB faint 1 1 (tick (I := I) p R tc s e t) 1 :=
    .of_mbd (.of_forall (dial_bound _))
  refine ⟨by price [pp], by price [pp], fun _ => .one, n, ?_, ?_, ?_, ?_⟩
  · exact g.mono fun z _ => cont_dial fun _ =>
      continuous_const.mul ((continuous_pi_iff.mp (z.cov_cont ..) 0).neg)
  · intro t u a b
    refine RMB.trans (c := |e| * (2 ^ 46 * p * |t - u|)) (.of_mbd ?_) (by price [pp, rp, k.R_le])
    filter_upwards [g, pp, k.R_le, a, b] with _ g pp r a b
    apply dial_dif (by positivity); intro j
    rw [← mul_sub, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (beat_lip g r a b ..) (abs_nonneg _)
  · intro t ht; simp only [MatOp.one_mul]; exact time_push k s e ht
  · intro t ht
    refine ((((n t).mul (time_push k s e ht).dag_one).neg).trans (by price [])).congr
      (.of_forall ?_)
    intro; rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_dag, MatOp.dag_dag,
      MatOp.mul_sub, neg_sub, MatOp.mul_one]
    suffices ∀ {U V : Type} (f : V → ℝ) (M : MatOp U V),

        dial f ⊚ ((dial f)† ⊚ M) = M by unfold tick; rw [this]
    intro U V f M; rw [dial_dag]; ext j i
    simp [dial, MatOp.diag_mul_get, ← mul_assoc, ← tone_add]
    simp [tone]

section
omit [Request] [Design] [Scene] [RakeData] [Stage] [Yard] [Soft.Geo.Match]
  [RakeBasic] [LabelAPI] [RakePhase]

variable [TimeAPI]

def rollField [Period] (e : ℝ) (x : CField I) :=
  coeff (fun z => toFn x (z.1 + e, z.2))

lemma roll_phys [Period] {x : CField I} (h : Lit x) (e : ℝ) :
    Lit (rollField e x) ∧
    toFn (rollField e x) = (fun z => toFn x (z.1 + e, z.2)) ∧
    ∀ t, atTime (rollField e x) t = atTime x (t + e) := by
  obtain ⟨a, b, c⟩ := body (f := fun z => toFn x (z.1 + e, z.2)) (fun z => by
    simp only [ESU.shift]; rw [add_right_comm]; exact toFn_per x (z.1 + e, z.2))
    (h.cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
  exact ⟨a, b, fun t => (c t).trans (h.slice (t + e)).coeff_eq⟩

end

lemma Stream.roll [TimeAPI] {s : Sense} {A : Hy ℝ} {x : Hy (CField I)} {b : Fetch p R tc I}
    (h : Stream p R tc s x b A) (k : RakeScale p R) (e : Hy ℝ) :
    Stream p R tc s (rollField e x) (fun t => tick p R tc s e t (b t)) ((1 + p * |e|) ^ 2 * A) :=
  have a := h.lit.mono fun z => roll_phys z e
  h.move k (time_arrow k tc s e) (a.mono And.left)
    (fun t => a.mono fun z => by rw [z.2.2, MatOp.one_ap])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Carrier
