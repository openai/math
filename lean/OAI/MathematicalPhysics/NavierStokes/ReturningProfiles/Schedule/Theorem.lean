module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SettingRealization
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectrumTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingGraph
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinSubmersion
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Events.Theorem
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.ControlProof

/-!
# Prescribing settings (Paper V §16)

See [Statement](Statement.lean) for the hypotheses on the schedule.

* Proposition 16.1 from early preparation.
* The exact correction lemma (`Flexible.correct`), for use in
  both interpolation and unstable-class prescription.
* Charts pulled up to the settings space.
* Proposition 16.2: apply exact correction. Also §16.3 budget
  (remark).
* Theorem 1.7 and Corollary 16.5.
* Theorem 1.6: via a good schedule (or small data).
* Proposition 16.4.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates


namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule

open Set Filter Topology ViscosityControl.Events
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-!
## Uniform preparation of settings

Proposition 16.1 (including Remark 16.3).
-/

section

open ViscosityControl

variable {s : Schedule} {G : Set ℝ}

theorem valid_empty (s : Schedule) : Valid s.K ∅ :=
  ⟨s.positive, isClosed_empty, ⟨1, zero_lt_one, empty_subset _⟩, (disjoint_empty _).symm⟩

variable [SpaceTheory]

/-- Prepare arbitrarily close to a family in E with all the extras. -/
theorem prepare {Q : Type} [MetricSpace Q] [CompactSpace Q] (p : Budget) (ok : Valid s.K G)
    (w : C(Q, C(s.K, E))) {ε : ℝ} (he : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, ∃ a : C(Q, H),
      SmoothFamily ⟨_, continuous_subtype_val.comp a.continuous⟩ ∧
      ∃ r > 0, ∀ q, s.Reaches ε t (a q) (w q) ∧ Extras p G (a q) r := by
  obtain ⟨v, sol, -, δ, hd, hit⟩ := s.targets w 0 he
  obtain ⟨t, prep, ht⟩ := ((preserveGlobal _ _ ok Q v sol δ hd).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT he))).exists
  obtain ⟨b, smooth, r, hr, safe, _, entry⟩ := prep p
  let a : C(Q, H) :=
    ⟨_, b.continuous.subtype_mk fun q => SpaceTheory.mem_Hsub.mpr (safe q).solenoidal⟩
  refine ⟨t, ht, a, smooth, r, hr, fun q =>
    ⟨hit _ _ _ ht.1.le (fun ν => ?_), safe q⟩⟩
  have h := entry q (b q) ⟨(safe q).solenoidal, by simpa⟩ ν
  exact ⟨h.life, h.close⟩

public theorem prove_uniform [FlowTheory] [RecognitionTheory] [BasinTheory] :
    UniformPreparation := by
  intro s h Q _ _ target mem ε he p G ok
  let w : C(Q, C(s.K, E)) :=
    ⟨_, h.continuousOn_ancient.comp_continuous target.continuous mem⟩
  obtain ⟨δ, hd, realize⟩ := h.realize w (fun q => h.ancient_mem (mem q)) he
  obtain ⟨t, ht, a, smooth, r, hr, ha⟩ := Schedule.prepare p ok w hd
  refine ⟨a, smooth, r, hr, fun q => ?_⟩
  obtain ⟨hb, near⟩ := realize q _ t ht.2 (ha q).1
  exact ⟨hb, by rwa [← h.observe_ancient (mem q)], (ha q).2⟩

end

/-!
## Approximation in families gives exact observations

Common final argument in V 16.2 and 16.4. A topological lemma
around V's finite-dimensional Brouwer step `ViscosityControl.exact_reading`.
-/

section

variable {X Z : Type} [MetricSpace X] [NormedAddCommGroup Z]

/-- Every continuous family in s can be approximated uniformly
by continuous families satisfying p. -/
def Flexible (s : Set X) (p : X → Prop) : Prop :=
  ∀ (Q : Type) [MetricSpace Q] [CompactSpace Q] (u : Q → X),
    Continuous u → (∀ q, u q ∈ s) →
    ∀ ε > 0, ∃ v : Q → X, Continuous v ∧ (∀ q, p (v q)) ∧ ∀ q, dist (v q) (u q) < ε

/-- The reading admits a continuous local section through x taking
values in s, and is continuous near x (even off s). -/
def Tunable (s : Set X) (x : X) (f : X → Z) : Prop :=
  (∀ᶠ y in 𝓝 x, ContinuousAt f y) ∧
  ∃ g : Z → X, g 0 = x ∧ ∀ᶠ z in 𝓝 0, ContinuousAt g z ∧ g z ∈ s ∧ f (g z) = z

variable [NormedSpace ℝ Z]

/-- Locally preserve any finite list of continuous linear
observations exactly. -/
theorem Flexible.correct {s : Set X} {p : X → Prop} (hp : Flexible s p) {x : X} {f : X → Z}
    (hf : Tunable s x f)
    {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (L : Z →L[ℝ] R) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, p y ∧ L (f y) = 0 := by
  obtain ⟨hu, g, rfl, hg⟩ := hf
  obtain ⟨ε, he, near⟩ := Metric.eventually_nhds_iff.mp
    (hg.and (hg.self_of_nhds.1.eventually ((hu.and (eventually_mem_set.mpr hU)).eventually_nhds)))
  obtain ⟨r, _, δ, hd, w, cw, hw, correct⟩ := ViscosityControl.exact_reading L 0 ε he
  have := FiniteDimensional.proper_real R
  have c : Continuous (fun q => g (w q)) :=
    continuous_iff_continuousAt.mpr fun q => (near (hw q)).1.1.comp cw.continuousAt
  -- Around this family, keep the error smaller than δ.
  let P q y := (ContinuousAt f y ∧ y ∈ U) ∧ dist (f y) (w q) < δ
  have ht q : ∀ᶠ a in 𝓝 (q, g (w q)), P a.1 a.2 := by
    obtain ⟨⟨_, _, eq⟩, nh⟩ := near (hw q)
    have cd : ContinuousAt (fun a => dist (f a.2) (w a.1)) (q, g (w q)) :=
      (ContinuousAt.comp (f := Prod.snd) (x := (q, g (w q))) nh.self_of_nhds.1
        continuousAt_snd).dist (cw.continuousAt.comp continuousAt_fst)
    exact (continuousAt_snd.eventually nh).and
      (cd.eventually (gt_mem_nhds (by simpa only [eq, dist_self])))
  obtain ⟨d, dpos, htube⟩ := tube c ht
  obtain ⟨v, cv, pv, hv⟩ := hp _ _ c (fun q => (near (hw q)).1.2.1) d dpos
  have h q := htube q _ (hv q)
  obtain ⟨q, eq⟩ := correct (fun q => f (v q))
    (continuous_iff_continuousAt.mpr fun q => (h q).1.1.comp cv.continuousAt)
    (fun q => (h q).2)
  exact ⟨_, (h q).1.2, pv q, eq.trans (map_zero _)⟩

end

/-!
## Error coordinates on settings space

Around each target we have coordinates valued in the section
space (hence a reading with continuous local section).
Lift exp/log germs to spaces of maps by compactness.
-/

section

/-! ### Single setting -/

/-- Common coordinate radii by compactness (apply on each pose
manifold, then take finite minimum). -/
public theorem Coordinates.uniform {X Z : Type} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup Z] (c : Coordinates X Z) :
    (∃ r > 0, ∀ x v, dist v 0 < r →
      ContinuousAt (Function.uncurry c.exp) (x, v) ∧ c.log x (c.exp x v) = v) ∧
    (∃ r > 0, ∀ x y, dist y x < r →
      ContinuousAt (Function.uncurry c.log) (x, y) ∧ c.exp x (c.log x y) = y) :=
  ⟨tube continuous_const c.exp_near, tube continuous_id c.log_near⟩

open PoseGeometry

/-- Canonical coordinates are the orbit charts. -/
public theorem canonical [PoseGeometry] (P : ProfileClass) :
    ∃ c : PoseCoordinates P, (∀ y x, (c.exp y x).val = P.orbit y x) ∧
      (∀ y z, c.log y z = P.coord y z) := by
  let f (y : P.poses) (x : P.Model) : P.poses := ⟨_, orbit_mem y.property x⟩
  let g (y z : P.poses) := P.coord y z
  obtain ⟨r, hr, left, right, c⟩ := charts P
  refine ⟨⟨f, g, fun y => Subtype.ext (orbit_zero y.property), ?_, ?_⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · intro y
    have cf : Continuous (Function.uncurry f) :=
      ((continuous_orbit P).comp_continuous
        (continuous_fst.subtype_val.prodMk continuous_snd) (fun p => ⟨p.1.property, trivial⟩)
        ).subtype_mk _
    filter_upwards [continuousAt_snd.eventually (Metric.ball_mem_nhds _ hr)] with p hp
    exact ⟨cf.continuousAt, left _ p.1.property _ (mem_ball_zero_iff.mp hp)⟩
  · intro y
    let U := {p : P.poses × P.poses | dist p.1 p.2 < r}
    have ho : IsOpen U := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
    have cg : ContinuousOn (Function.uncurry g) U :=
      c.comp (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).continuousOn
        fun p hp => ⟨⟨p.1.property, p.2.property⟩, hp⟩
    filter_upwards [ho.mem_nhds (show (y, y) ∈ U by simpa [U])] with p hp
    exact ⟨cg.continuousAt (ho.mem_nhds hp), Subtype.ext (right _ p.1.property _ p.2.property hp)⟩

theorem settings_coordinates {P : ProfileClass} (c : PoseCoordinates P) :
    ∃ d : Coordinates P.settings (Error P), d.log = error c := by
  let t (a : P.settings) := a.val.1
  let z (a : P.settings) := a.val.2.1
  have cp : Continuous (pose (P := P)) := continuous_subtype_val.snd.snd.subtype_mk _
  have ct : Continuous t := continuous_subtype_val.fst
  have cz : Continuous z := continuous_subtype_val.snd.fst
  have half (a : P.settings) : t a / 2 < t a := half_lt_self a.property.1
  -- Truncate to totalize; near each point, no truncation.
  let f (a : P.settings) (e : Error P) : P.settings :=
    ⟨(max (t a / 2) (t a + e.1), z a + e.2.1, (c.exp (pose a) e.2.2).val),
      mem_Ioi.mpr (lt_max_of_lt_left (half_pos a.property.1)), trivial, (c.exp _ _).property⟩
  refine ⟨⟨f, error c, ?_, ?_, ?_⟩, rfl⟩
  · intro a
    refine Subtype.ext ?_
    simp only [f, Prod.fst_zero, Prod.snd_zero, add_zero, max_eq_right (half a).le, c.zero]
    rfl
  · intro a
    let W := P.settings × Error P
    have hl : Continuous (fun p : W => t p.1 / 2) :=
      (ct.comp continuous_fst).div_const _
    have hr : Continuous (fun p : W => t p.1 + p.2.1) :=
      (ct.comp continuous_fst).add continuous_snd.fst
    have h : Continuous (fun p : W => (pose p.1, p.2.2.2)) :=
      (cp.comp continuous_fst).prodMk continuous_snd.snd.snd
    have ev := (h.tendsto (a, 0)).eventually (c.exp_near _)
    filter_upwards [ev, (isOpen_lt hl hr).mem_nhds (by simpa using half a)] with p hp ht
    refine ⟨tendsto_subtype_rng.mpr ?_, Prod.ext ?_ (Prod.ext ?_ hp.2)⟩
    · exact (hl.max hr).continuousAt.prodMk
        (((cz.comp continuous_fst).add continuous_snd.snd.fst).continuousAt.prodMk
          (continuousAt_subtype_val.comp (hp.1.comp_of_eq (x := p) h.continuousAt rfl)))
    · change max _ _ - t p.1 = _
      rw [max_eq_right (le_of_lt ht), add_sub_cancel_left]
    · exact add_sub_cancel_left _ _
  · intro a
    have h : Continuous (fun p : P.settings × P.settings => (pose p.1, pose p.2)) :=
      (cp.comp continuous_fst).prodMk (cp.comp continuous_snd)
    have ev := (h.tendsto (a, a)).eventually (c.log_near _)
    filter_upwards [ev, (isOpen_lt ((ct.comp continuous_fst).div_const 2)
      (ct.comp continuous_snd)).mem_nhds (half a)] with p hp ht
    refine ⟨((ct.comp continuous_snd).sub (ct.comp continuous_fst)).continuousAt.prodMk
      (((cz.comp continuous_snd).sub (cz.comp continuous_fst)).continuousAt.prodMk
        (hp.1.comp_of_eq (x := p) h.continuousAt rfl)), Subtype.ext ?_⟩
    refine Prod.ext ?_ (Prod.ext (add_sub_cancel ..) (congrArg Subtype.val hp.2))
    change max _ (t p.1 + (t p.2 - t p.1)) = _
    rw [add_sub_cancel]
    exact max_eq_right ht.le

/-! ### Lifting to spaces of maps -/

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace K] [CompactSpace K]

theorem lift_pair [MetricSpace Y] [MetricSpace Z] (a : C(K, X)) (b : C(K, Y))
    (f : X → Y → Z) (g : X → Z → Y) (d : C(K, Z))
    (h : ∀ k, ∀ᶠ p in 𝓝 (a k, b k),
      ContinuousAt (Function.uncurry f) p ∧ g p.1 (f p.1 p.2) = p.2) :
    ∃ F : C(K, Y) → C(K, Z), ∀ᶠ y in 𝓝 b,
      ContinuousAt F y ∧
        ∀ k, F y k = f (a k) (y k) ∧ g (a k) (F y k) = y k := by
  let e (p : C(K, Y) × K) := (a p.2, p.1 p.2)
  have ce : Continuous e :=
    (a.continuous.comp continuous_snd).prodMk (continuous_fst.eval continuous_snd)
  have ev : ∀ᶠ y in 𝓝 b, ∀ k,
      ContinuousAt (Function.uncurry f) (e (y, k)) ∧ g (a k) (f (a k) (y k)) = y k :=
    eventually_compact fun k => by
      have lim := ce.tendsto (b, k)
      change Tendsto _ _ (𝓝 (a k, b k)) at lim
      have h' := lim.eventually (h k)
      exact h'
  obtain ⟨cF, applyF⟩ := mkD_on (fun (y : C(K, Y)) k => f (a k) (y k)) d
    (s := {y | ∀ k, ContinuousAt (Function.uncurry f) (e (y, k))})
    (fun p hp => ((hp.1 p.2).comp ce.continuousAt).continuousWithinAt)
  refine ⟨_, ev.eventually_nhds.mono fun y hy =>
    ⟨cF.continuousAt (hy.mono fun _ hy' k => (hy' k).1), fun k => ?_⟩⟩
  rw [applyF y (fun k => (hy.self_of_nhds k).1)]
  exact ⟨rfl, (hy.self_of_nhds k).2⟩

theorem lift_coordinates [NormedAddCommGroup Z] (a : C(K, X)) (c : Coordinates X Z) :
    ∃ f : C(K, X) → C(K, Z), ∃ g : C(K, Z) → C(K, X),
      g 0 = a ∧
      (∀ᶠ z in 𝓝 0, ContinuousAt g z ∧ f (g z) = z) ∧
      ∀ᶠ b in 𝓝 a, ContinuousAt f b ∧
        ∀ k, f b k = c.log (a k) (b k) ∧ (f b k = 0 → b k = a k) := by
  obtain ⟨f, hf⟩ := lift_pair a a c.log c.exp 0 fun _ => c.log_near _
  obtain ⟨g, hg⟩ := lift_pair a 0 c.exp c.log a fun _ => c.exp_near _
  have e : g 0 = a :=
    ContinuousMap.ext fun k => (hg.self_of_nhds.2 k).1.trans (c.zero _)
  refine ⟨f, g, e, ?_, ?_⟩
  · have lim := hg.self_of_nhds.1.tendsto
    rw [e] at lim
    filter_upwards [hg, lim.eventually hf] with z hz hf
    exact ⟨hz.1, ContinuousMap.ext fun k => (hf.2 k).1.trans (hz.2 k).2⟩
  · refine hf.mono fun b hb => ⟨hb.1, fun k => ⟨(hb.2 k).1, fun he => ?_⟩⟩
    calc
      b k = c.exp (a k) (f b k) := (hb.2 k).2.symm
      _ = a k := by rw [he, c.zero]

end

/-! ### Product chart -/

variable {s : Schedule} {ι : Type} [Fintype ι]

theorem Partition.chart (d : s.Partition ι)
    (c : ∀ i, PoseCoordinates (d.profile i)) (a : s.M) :
    ∃ f : s.M → d.Sections, Tunable univ a f ∧
      ∀ᶠ b in 𝓝 a, d.IsError c a b (f b) ∧
        ∀ i ν, f b i ν = 0 → b.val ν = a.val ν := by
  let X i := C(d.piece i, (d.profile i).settings)
  let e : s.M ≃ᵢ (∀ i, X i) := d.factor ProfileClass.settings
  choose C he using fun i => settings_coordinates (c i)
  choose f g zero hg hf using fun i => lift_coordinates (e a i) (C i)
  let F (b : s.M) : d.Sections := fun i => f i (e b i)
  have cF i : Continuous (fun b => e b i) := (continuous_apply i).comp e.continuous
  have per i := ((cF i).tendsto a).eventually (hf i)
  have ev := eventually_all.mpr per
  let r (z : d.Sections) := e.symm (fun i => g i (z i))
  have zero' : r 0 = a :=
    e.symm_apply_eq.mpr (funext zero)
  refine ⟨F, ⟨ev.mono fun b hb => continuousAt_pi.mpr fun i =>
    (hb i).1.comp_of_eq (cF i).continuousAt rfl, r, zero', ?_⟩, ?_⟩
  · have near : ∀ᶠ z : d.Sections in 𝓝 0, ∀ i,
        ContinuousAt (g i) (z i) ∧ f i (g i (z i)) = z i :=
      eventually_all.mpr fun i => ((continuous_apply i).tendsto (0 : d.Sections)).eventually
        (hg i)
    filter_upwards [near] with z hz
    have hr : ContinuousAt (fun z => fun i => g i (z i)) z :=
      continuousAt_pi.mpr fun i => (hz i).1.comp_of_eq (continuous_apply i).continuousAt rfl
    refine ⟨e.symm.continuous.continuousAt.comp hr, trivial, ?_⟩
    simp only [F, r, IsometryEquiv.apply_symm_apply]
    exact funext fun i => (hz i).2
  · refine ev.mono fun b hb => ⟨fun i ν => ?_, fun i ν h =>
      congrArg Subtype.val ((hb i).2 ν |>.2 h)⟩
    rw [← he]
    exact ((hb i).2 ν).1

end

/-!
## Interpolating at the center

Proposition 16.2 and Remark 16.3.
-/

section

variable {s : Schedule} {G : Set ℝ}

/-- Comparability of settings metrics: ambient sup distance also
controls pointwise settings error (including invariant pose distance). -/
public theorem error_control [PoseGeometry] (hl : IsLocallyConstant s.assign) :
    ∃ C ≥ 1, ∀ a ∈ s.M, ∀ b ∈ s.M, ∀ ν,
      settingsError (a ν) (b ν) ≤ C * dist a b := by
  choose c pos hc using ProfileClass.settingsError_le
  obtain ⟨C, hC⟩ := (hl.comp c).range_finite.bddAbove
  refine ⟨max C 1, le_max_right .., fun a ha b hb ν => ?_⟩
  refine (hc _ _ (ha ν) _ (hb ν)).trans (mul_le_mul_of_nonneg ?_ ?_ ?_ ?_)
  · exact (hC (mem_range_self ν)).trans (le_max_left ..)
  · exact ContinuousMap.dist_apply_le_dist _
  · exact (pos _).le
  · exact dist_nonneg

variable [SpaceTheory] [FlowTheory] [RecognitionTheory] [BasinTheory]

theorem Good.flexible (h : s.Good) (p : Budget) (ok : Valid s.K G) :
    Flexible univ fun b : s.M =>
      ∃ a ∈ s.B, s.map a = b.val ∧ ∃ r > 0, Extras p G a r := by
  intro Q _ _ u cu _ ε he
  obtain ⟨a, -, r, hr, ha⟩ :=
    prove_uniform s h Q ⟨_, continuous_subtype_val.comp cu⟩
      (fun q => (u q).property) ε he p G ok
  have mem q := (ha q).1
  exact ⟨_, (h.continuousOn_map.comp_continuous a.continuous mem).subtype_mk
    (fun q => h.map_mem (mem q)), fun q => ⟨_, mem q, rfl, r, hr, (ha q).2.2⟩,
    fun q => (ha q).2.1⟩

variable [PoseGeometry]

public theorem prove_interpolation : Interpolation := by
  refine ⟨canonical, ?_⟩
  intro s h ι _ d c t
  obtain ⟨ψ, tune, valid⟩ := d.chart c t
  refine ⟨?_, valid.mono (fun b hb => ⟨_, hb.1, fun e he => ?_⟩), ?_⟩
  · have (P : ProfileClass) : CompleteSpace (Error P) := FiniteDimensional.complete ℝ _
    infer_instance
  · exact funext fun i => ContinuousMap.ext fun ν => (he i ν).trans (hb.1 i ν).symm
  intro ε he F R _ _ _ L p G ok
  -- Add evaluations to the observations.
  choose i hi using fun ν : F => (d.cover ν).exists
  let point (ν : F) : d.piece (i ν) := ⟨ν, hi ν⟩
  let eval : d.Sections →L[ℝ] ∀ ν : F, Error (d.profile (i ν)) :=
    .pi fun ν => ContinuousMap.evalCLM ℝ (point ν) ∘L .proj (i ν)
  -- Exact correction
  obtain ⟨C, hC, err⟩ := error_control h.1
  have pos := zero_lt_one.trans_le hC
  have zero : ψ t = 0 := by
    obtain ⟨g, eq, hg⟩ := tune.2
    exact eq ▸ hg.self_of_nhds.2.2
  have small : ∀ᶠ b in 𝓝 t, ‖ψ b‖ < ε ∧ dist b t < ε / C :=
    (tune.1.self_of_nhds.norm.eventually (gt_mem_nhds (by simpa [zero]))).and
      (Metric.ball_mem_nhds _ (div_pos he pos))
  obtain ⟨b, ⟨⟨hb, exactAt⟩, norm, near⟩, ⟨a, ha, map_eq, r, hr, safe⟩, eq⟩ :=
    (h.flexible p ok).correct tune (L.prod eval) (valid.and small)
  have hit (ν : F) : b.val ν = t.val ν :=
    exactAt (i ν) (point ν) (congrFun (congrArg Prod.snd eq) ν)
  -- Now take a sufficiently small ball around a.
  obtain ⟨B, -, unif⟩ := h.uniform isCompact_singleton (singleton_subset_iff.mpr ha)
  rw [nhdsSet_singleton] at unif
  have ev : ∀ᶠ f in 𝓝 a, s.map f ∈ Metric.ball t.val (ε / C) :=
    (h.continuousOn_map.continuousAt (h.isOpen_B.mem_nhds ha)).eventually
      (Metric.isOpen_ball.mem_nhds (by rw [map_eq]; exact near))
  obtain ⟨δ, hd, ball⟩ := Metric.eventually_nhds_iff.mp (unif.and ev)
  refine ⟨a, min r δ, lt_min hr hd, safe.shrink (min_le_left ..),
    ⟨fun ν hν => ?_, B, fun f hf => ?_⟩, b, map_eq, _, hb, norm, congrArg Prod.fst eq⟩
  · rw [map_eq]
    exact hit ⟨ν, hν⟩
  · obtain ⟨⟨mem, tracks⟩, dist⟩ := ball (lt_min_iff.mp hf).2
    exact ⟨mem, (Metric.mem_ball.mp dist).trans_le (div_le_self he.le hC), fun ν =>
      ⟨(err _ (h.map_mem mem) _ t.property ν).trans_lt ((lt_div_iff₀' pos).mp dist), tracks ν⟩⟩

/-- Specialize to finitely many viscosities as observations. -/
public theorem Good.fit (h : s.Good) {t : C(s.K, Settings)} (ht : t ∈ s.M)
    {ε : ℝ} (he : 0 < ε) (F : Finset s.K) (p : Budget) (ok : Valid s.K G) :
    ∃ a, ∃ r > 0, Extras p G a r ∧ s.Fits t ε F a r := by
  let := h.1.range_finite.fintype
  obtain ⟨a, r, hr, safe, fit, -⟩ := (prove_interpolation.2 s h _ (fibers h.1)
    (fun _ => (canonical _).choose) ⟨t, ht⟩).2.2 ε he F ℝ 0 p G ok
  exact ⟨a, r, hr, safe, fit⟩

end

/-!
## Simultaneous tracking, and the range

Theorem 1.7 and Corollary 16.5.
-/

section

/-! ### Criterion and approximation -/

variable {s : Schedule}

section
variable [SpaceTheory] [FlowTheory] [RecognitionTheory] [BasinTheory]

theorem empty_case (hs : ∀ ν, (s.assign ν).Stable) (hn : ¬ IsLocallyConstant s.assign) :
    s.B = ∅ :=
  eq_empty_of_forall_notMem fun _ hf => hn (locallyConstant hf hs)

theorem meagre (h : ¬ s.Good) : IsMeagre s.B := by
  by_cases hs : ∀ ν, (s.assign ν).Stable
  · rw [empty_case hs (fun hl => h ⟨hl, hs⟩)]
    exact .empty
  · obtain ⟨ν, hν⟩ := not_forall.mp hs
    exact meagre_unstable ν hν

omit [SpaceTheory] [FlowTheory] [RecognitionTheory] in
theorem Good.vary (h : s.Good) {f : H} (hf : f ∈ s.B) {U : Set H} (hU : U ∈ 𝓝 f) (ν : s.K) :
    ∀ᶠ b in 𝓝[(s.assign ν).settings] (s.map f ν), ∃ g ∈ U ∩ s.B, s.map g ν = b := by
  -- Apply submersion at this normalized datum.
  have pos := s.pos ν
  have pre : ∀ᶠ x in 𝓝 (ν.val⁻¹ • f), ν.val • x ∈ U ∩ s.B :=
    (continuous_id.const_smul ν.val).continuousAt.eventually (by
      simpa [smul_inv_smul₀ pos.ne'] using inter_mem hU (h.isOpen_B.mem_nhds hf))
  have near := (BasinTheory.basin_submersion (h.2 ν) (hf ν)).local_onto pre
  have c : Continuous (units ν) := continuous_units.comp (continuous_const.prodMk continuous_id)
  have lim : Tendsto (units ν) (𝓝[(s.assign ν).settings] (s.map f ν))
      (𝓝[(s.assign ν).settings] (settingsMap (incl (ν.val⁻¹ • f)))) := by
    rw [map_smul, ← units_readout pos, ← h.map_apply hf]
    exact c.continuousWithinAt.tendsto_nhdsWithin (fun _ => units_mem pos)
  filter_upwards [lim.eventually near] with b hb
  obtain ⟨x, hx, eq⟩ := hb
  change settingsMap (incl x) = units ν b at eq
  refine ⟨_, hx, ?_⟩
  rw [h.map_apply hx.2, readout, map_smul, inv_smul_smul₀ pos.ne', eq, units_inv pos]

variable [PoseGeometry]

theorem Good.fit_test (h : s.Good) {t : C(s.K, Settings)} (ht : t ∈ s.M)
    {ε : ℝ} (he : 0 < ε) (F : Finset s.K) :
    ∃ a, H.IsTest a ∧ ∃ r > 0, s.Fits t ε F a r := by
  obtain ⟨a, r, hr, safe, fit⟩ := h.fit ht he F nonempty_budget.some (valid_empty s)
  exact ⟨a, ⟨safe.smooth, safe.compact⟩, r, hr, fit⟩

public theorem prove_simultaneous : SimultaneousTracking := by
  refine ⟨measurements, fun s => ⟨⟨?_, ?_⟩, meagre, empty_case, fun h => ?_⟩⟩
  · rintro ⟨a, r, hr, sub⟩
    by_contra h
    exact not_isMeagre_of_isOpen Metric.isOpen_ball ⟨a, Metric.mem_ball_self hr⟩
      ((meagre h).mono sub)
  · intro h
    obtain ⟨t, ht⟩ := M_nonempty h.1
    obtain ⟨a, -, r, hr, -, _, ball⟩ := h.fit_test ht zero_lt_one ∅
    exact ⟨a, r, hr, fun f hf => (ball f hf).1⟩
  · exact ⟨h.isOpen_B, h.continuousOn_map, fun _ => h.map_mem, M_nonempty h.1,
      fun _ => h.map_apply, fun _ ht _ he => h.fit_test ht he, fun _ hf _ => h.vary hf⟩

end

/-! ### Obstruction on infinite sets -/

open Real (sqrt)

variable {a b : s.M} {μ : s.K} {n : ℕ} {c : ℝ}

/-- One-point time slope constraint. -/
def slope (μ : s.K) (n : ℕ) : Set s.M :=
  {a | ∀ ν, |(a.val ν).1 - (a.val μ).1| ≤ n * dist ν μ}

theorem slope_closed (μ : s.K) (n : ℕ) : IsClosed (slope μ n) := by
  have ct (ν : s.K) : Continuous fun a : s.M => (a.val ν).1 :=
    (continuous_subtype_val.eval continuous_const).fst
  simp only [slope, ofPred_forall]
  exact isClosed_iInter fun ν => isClosed_le ((ct ν).sub (ct μ)).abs continuous_const

theorem slope_violated (ha : a ∈ slope μ n) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ ν in 𝓝[≠] μ,
      (m : ℝ) * dist ν μ < ((a.val ν).1 + c * sqrt (dist ν μ)) - (a.val μ).1 := by
  have ct : Continuous fun ν => ((n : ℝ) + m) * sqrt (dist ν μ) :=
    continuous_const.mul (continuous_id.dist continuous_const).sqrt
  filter_upwards [ct.continuousWithinAt.eventually
    (gt_mem_nhds (a := c) (by simpa)), self_mem_nhdsWithin] with ν h hne
  have hi := mul_lt_mul_of_pos_right h (Real.sqrt_pos.mpr (dist_pos.mpr hne))
  rw [mul_assoc, Real.mul_self_sqrt dist_nonneg] at hi
  linarith [(abs_le.mp (ha ν)).1]

theorem slope_escape (hμ : (𝓝[≠] μ).NeBot) (ha : a ∈ slope μ n) (hc : 0 < c)
    (hb : ∀ ν, (b.val ν).1 = (a.val ν).1 + c * sqrt (dist ν μ)) (m : ℕ) :
    b ∉ slope μ m := by
  intro h
  obtain ⟨ν, hv⟩ := (slope_violated ha hc m).exists
  have h' := (abs_le.mp (h ν)).2
  rw [hb ν, hb μ, dist_self, Real.sqrt_zero, mul_zero, add_zero] at h'
  exact hv.not_ge h'

theorem perturb (μ : s.K) {U : Set s.M} (hU : U ∈ 𝓝 a) :
    ∃ b ∈ U, ∃ c : ℝ, 0 < c ∧ ∀ ν, (b.val ν).1 = (a.val ν).1 + c * sqrt (dist ν μ) := by
  let cusp : C(s.K, Settings) :=
    ⟨_, (continuous_id.dist (continuous_const (y := μ))).sqrt.prodMk
      (continuous_const (y := 0))⟩
  let b (c : ℝ) := a.val + c • cusp
  rw [nhds_subtype] at hU
  obtain ⟨V, hV, sub⟩ := hU
  have lim : Tendsto b (𝓝[>] 0) (𝓝 a.val) := by
    have cb : Continuous b := continuous_const.add (continuous_id.smul continuous_const)
    simpa [b] using (cb.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨c, hb, hc⟩ := ((lim.eventually (eventually_mem_set.mpr hV)).and
    self_mem_nhdsWithin).exists
  have mem : b c ∈ s.M := by
    intro ν
    refine ⟨add_pos_of_pos_of_nonneg (a.property ν).1
      (mul_nonneg (le_of_lt hc) (Real.sqrt_nonneg _)), ?_⟩
    change (a.val ν).2 + c • 0 ∈ _
    rw [smul_zero, add_zero]
    exact (a.property ν).2
  exact ⟨⟨b c, mem⟩, sub hb, c, hc, fun _ => rfl⟩

theorem thin (hμ : (𝓝[≠] μ).NeBot) (n : ℕ) : IsNowhereDense (slope μ n) := by
  rw [IsNowhereDense, (slope_closed μ n).closure_eq]
  refine eq_empty_of_forall_notMem fun a ha => ?_
  obtain ⟨b, hb, c, hc, eq⟩ := perturb μ (mem_interior_iff_mem_nhds.mp ha)
  exact slope_escape hμ (interior_subset ha) hc eq n hb

variable [SpaceTheory] [FlowTheory] [RecognitionTheory] [BasinTheory]

/-- Settings extend analytically near K. -/
public theorem Good.extend (h : s.Good) (ha : a ∈ s.attained) :
    ∃ g : ℝ → Settings, ∀ ν : s.K, g ν = a.val ν ∧ AnalyticAt ℝ g ν.val ∧
      ∀ᶠ v in 𝓝 ν.val, g v ∈ (s.assign ν).settings := by
  obtain ⟨f, hf, eq⟩ := ha
  refine ⟨fun v => readout v (incl f), fun ν => ?_⟩
  have pos := s.pos ν
  have mem := const_mem_Ω.mpr hf ν
  change ν.val⁻¹ • incl f ∈ _ at mem
  rw [← eq, h.map_apply hf]
  refine ⟨rfl, (analyticAt_readout (h.2 ν) pos mem).comp_of_eq
    (analyticAt_id.prod analyticAt_const) rfl, ?_⟩
  have c : ContinuousAt (fun v => v⁻¹ • incl f) ν.val :=
    (continuousAt_id.inv₀ pos.ne').smul continuousAt_const
  filter_upwards [lt_mem_nhds pos,
    c.eventually ((BasinTheory.isOpen_basinE (h.2 ν)).mem_nhds mem)]
    with v hv hm using readout_mem hv hm

theorem Good.bound (h : s.Good) (ha : a ∈ s.attained) (μ : s.K) :
    ∃ n, a ∈ slope μ n := by
  obtain ⟨g, hg⟩ := h.extend ha
  have loc : LocallyLipschitzOn s.K g := by
    intro v hv
    obtain ⟨C, U, nh, lip⟩ := (hg ⟨v, hv⟩).2.1.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨C, U, mem_nhdsWithin_of_mem_nhds nh, lip⟩
  obtain ⟨C, lip⟩ := loc.exists_lipschitzOnWith_of_compact s.compact
  obtain ⟨n, hn⟩ := exists_nat_gt (C : ℝ)
  refine ⟨n, fun ν => ?_⟩
  have hl := lip.dist_le_mul _ ν.property _ μ.property
  rw [(hg ν).1, (hg μ).1, Prod.dist_eq, Real.dist_eq] at hl
  exact (max_le_iff.mp hl).1.trans (mul_le_mul_of_nonneg_right hn.le dist_nonneg)

/-- In particular, in a family of times differing by multiples
of such a cusp, at most one is attainable. -/
public theorem Good.obstruction (h : s.Good) (hμ : (𝓝[≠] μ).NeBot) (ha : a ∈ s.attained)
    (hc : 0 < c) (eq : ∀ ν, (b.val ν).1 = (a.val ν).1 + c * sqrt (dist ν μ)) :
    b ∉ s.attained := by
  intro hb
  obtain ⟨_, h₁⟩ := h.bound ha μ
  obtain ⟨_, h₂⟩ := h.bound hb μ
  exact slope_escape hμ h₁ hc eq _ h₂

variable [PoseGeometry]

public theorem prove_range : RangeOfSettings := by
  intro s h
  refine ⟨Metric.dense_iff.mpr ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a ε he
    obtain ⟨f, -, _, hr, -, _, fit⟩ := h.fit_test a.property he ∅
    obtain ⟨hf, near, -⟩ := fit _ (Metric.mem_ball_self hr)
    exact ⟨⟨_, h.map_mem hf⟩, near, _, hf, rfl⟩
  · intro all
    by_contra inf
    have := (show s.K.Infinite from inf).to_subtype
    obtain ⟨μ, hμ⟩ := exists_nhds_ne_neBot s.K
    obtain ⟨a⟩ := (M_nonempty h.1).to_subtype
    obtain ⟨b, -, c, hc, eq⟩ := perturb (a := a) μ univ_mem
    have att (x : s.M) : x ∈ s.attained := all.symm ▸ mem_univ x
    exact h.obstruction hμ (att a) hc eq (att b)
  · intro fin
    let := fin.fintype
    refine eq_univ_of_forall fun a => ?_
    obtain ⟨f, -, _, hr, hit, _, fit⟩ := h.fit_test a.property zero_lt_one Finset.univ
    exact ⟨f, (fit _ (Metric.mem_ball_self hr)).1,
      ContinuousMap.ext fun ν => hit ν (Finset.mem_univ ν)⟩
  · intro inf
    have := inf.to_subtype
    obtain ⟨μ, hμ⟩ := exists_nhds_ne_neBot s.K
    exact (isMeagre_iUnion fun n => (thin hμ n).isMeagre).mono
      (fun _ ha => mem_iUnion.mpr (h.bound ha μ))

end

/-!
## Prescribing profiles on one ray

Theorem 1.6.
-/

section

/-! ### Persistence also for nearby amplitudes -/

theorem global_near {a : H} {α : ℝ} (hp : 0 < α)
    (h : ∀ᶠ f in 𝓝 a, lifeH α⁻¹ f = ⊤) :
    ∀ᶠ x in 𝓝 (α, a), lifeH 1 (x.1 • x.2) = ⊤ := by
  have lim : Tendsto (fun x => α⁻¹ • x.1 • x.2) (𝓝 (α, a)) (𝓝 a) := by
    have c : Continuous (fun x : ℝ × H => α⁻¹ • x.1 • x.2) :=
      (continuous_fst.smul continuous_snd).const_smul α⁻¹
    simpa only [inv_smul_smul₀ hp.ne'] using c.tendsto (α, a)
  filter_upwards [lim.eventually h] with x hx
  rw [← smul_inv_smul₀ hp.ne' (x.1 • x.2)]
  exact global_amp hp hx

theorem small_radii {α : ℝ} {a : H} {p : ℝ → H → Prop}
    (h : ∀ᶠ x in 𝓝 (α, a), p x.1 x.2) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ γ in 𝓝 α, ∀ f ∈ Metric.ball a r, p γ f := by
  obtain ⟨d, hd, ball⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr
  refine Metric.eventually_nhds_iff.mpr ⟨d, hd, fun γ hg f hf => ball (y := (γ, f)) ?_⟩
  rw [Prod.dist_eq]
  exact max_lt hg ((Metric.mem_ball.mp hf).trans hr)

variable [SpaceTheory] [FlowTheory] [RecognitionTheory] [BasinTheory] [PoseGeometry]

theorem ray_near {P : ProfileClass} (hs : P.Stable)
    {α : ℝ} {a : H} (ha : α • incl a ∈ P.basinE) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 (α, a), rayMap x.1 x.2 ∈ P.settings ∧
      Realizes 1 (x.1 • x.2) (rayMap x.1 x.2) ∧
      AnalyticAt ℝ (Function.uncurry rayMap) x ∧
      settingsError (rayMap x.1 x.2) (rayMap α a) < ε := by
  let v (x : ℝ × H) := x.1 • incl x.2
  have av x : AnalyticAt ℝ v x :=
    analyticAt_fst.smul ((incl.analyticAt _).comp analyticAt_snd)
  have ar x (hx : v x ∈ P.basinE) : AnalyticAt ℝ (Function.uncurry rayMap) x :=
    (BasinTheory.analytic_settings hs hx).comp (av x)
  obtain ⟨C, hC, err⟩ := P.settingsError_le
  filter_upwards [(av _).continuousAt.eventually ((BasinTheory.isOpen_basinE hs).mem_nhds ha),
    (ar (α, a) ha).continuousAt.eventually (Metric.ball_mem_nhds _ (div_pos he hC))]
    with x hx near
  have mem := P.settingsMap_mem hx
  refine ⟨mem, realizes_of_tracks zero_lt_one ?_, ar x hx,
    (err _ mem _ (P.settingsMap_mem ha)).trans_lt ((lt_div_iff₀' hC).mp near)⟩
  simpa [units, rayMap, v] using P.tracks hx

/-! ### Application of Proposition 16.2 -/

variable {s : Schedule} {G : Set ℝ}

/-- Center with exact unit-viscosity settings. -/
theorem center (fin : s.K.Finite) (hs : ∀ ν, (s.assign ν).Stable)
    (t : s.K → Settings) (ht : ∀ ν, t ν ∈ (s.assign ν).settings)
    (p : Budget) (ok : Valid s.K G) :
    ∃ a : H, a ≠ 0 ∧
      (∀ ν : s.K, ν.val⁻¹ • incl a ∈ (s.assign ν).basinE ∧ rayMap ν.val⁻¹ a = t ν) ∧
      ∃ r > 0, Extras p G a r := by
  cases isEmpty_or_nonempty s.K
  · obtain ⟨v, ne⟩ := exists_ne ((0 : H).val 0)
    obtain ⟨f, rfl⟩ := SpaceTheory.eval_surjective 0 v
    obtain ⟨a, ne, r, hr, safe⟩ := all_global p ok f.solenoidal
      (ne_of_apply_ne (fun u : Sobolev 3 R3 => u 0) ne)
    exact ⟨⟨_, SpaceTheory.mem_Hsub.mpr safe.solenoidal⟩, ne_of_apply_ne Subtype.val ne,
      isEmptyElim, r, hr, safe⟩
  case inr hk =>
    let := fin.fintype
    have h : s.Good := ⟨fun _ => isOpen_discrete _, hs⟩
    let target : C(s.K, Settings) :=
      ⟨fun ν => units ν.val⁻¹ (t ν), continuous_of_discreteTopology⟩
    have mem : target ∈ s.M := fun ν => units_mem (inv_pos.mpr (s.pos ν)) (ht ν)
    obtain ⟨a, r, hr, safe, hit, _, fit⟩ := h.fit mem zero_lt_one Finset.univ p ok
    have hb := (fit _ (Metric.mem_ball_self hr)).1
    have basin (ν : s.K) : ν.val⁻¹ • incl a ∈ (s.assign ν).basinE :=
      const_mem_Ω.mpr hb ν
    refine ⟨a, ?_, fun ν => ⟨basin ν, ?_⟩, r, hr, safe⟩
    · obtain ⟨ν⟩ := hk
      intro eq
      have life := ((s.assign ν).tracks (basin ν)).recognize.1
      rw [eq, map_zero, smul_zero, FlowTheory.life_zero] at life
      exact EReal.coe_ne_top _ life.symm
    · rw [rayMap, ← units_readout (s.pos ν), ← h.map_apply hb, hit ν (Finset.mem_univ ν)]
      exact Prod.ext (mul_inv_cancel_left₀ (s.pos ν).ne' _) rfl

open scoped _root_.Pointwise

public theorem prove_ray : ProfilesOnOneRay := by
  refine ⟨nonempty_budget, ?_⟩
  intro S G fs fg ps pg disj P hs target mem ε he p
  let amp := amplitude S
  have ok := valid_inverse fg ps pg disj.symm
  let s : Schedule := ⟨S⁻¹, fs.inv.isCompact, ok.positive, P ∘ amp⟩
  obtain ⟨a, ne, hit, r, hr, safe⟩ := center (s := s) fs.inv (fun ν => hs (amp ν))
    (target ∘ amp) (fun ν => mem (amp ν)) p ok
  have exactAt (α : S) :
      α.val • incl a ∈ (P α).basinE ∧ rayMap α a = target α := by
    obtain ⟨ν, rfl⟩ := amp.surjective α
    exact hit ν
  refine ⟨a, ne, ⟨safe.smooth, safe.compact⟩, safe.moments, fun α => (exactAt α).2,
    Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_⟩
  let := fs.fintype
  refine Eventually.and self_mem_nhdsWithin (Eventually.and ?_
    ((eventually_all.mpr ?_).and ((eventually_all_finite fg).mpr ?_)))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with δ hd
    exact fun f hf => (safe.shrink hd.le).size _ ⟨f.solenoidal, hf⟩
  · intro α
    rw [← (exactAt α).2]
    exact small_radii (ray_near (hs α) (exactAt α).1 he)
  · intro α hα
    apply small_radii
    apply global_near (pg hα)
    filter_upwards [Metric.ball_mem_nhds a hr] with f hf
    exact safe.life _ ⟨f.solenoidal, hf⟩ _ (Set.inv_mem_inv.mpr hα)

end

/-!
## Finite prescription for arbitrary returning classes

Proposition 16.4 (meagreness already in `meagre_unstable`).
-/

section

/-! ### The reading for a single viscosity -/

/-- Soundness at a pair (early time, velocity). -/
def Sound (ν : ℝ) (a : Settings) (x : ℝ × E) : Prop :=
  ∀ f : H, 0 ≤ x.1 → x.1 < lifeH ν f → incl (SH ν x.1 f) = x.2 →
    Tracks (ν⁻¹ • incl f) (units ν a)

/-- Local test `ψ = 0` enforcing exact settings. At time zero,
`w` is a section, so the readings can be varied freely by varying
the velocity target. -/
structure Detector (ν : ℝ) (a : Settings) where
  Z : Submodule ℝ E
  finite : FiniteDimensional ℝ Z
  ψ : ℝ × E → Z
  w : Z → E
  cw : Continuous w
  right (b : Z) : ψ (0, w b) = b
  valid : ∀ᶠ x in 𝓝 (0, w 0), ContinuousAt ψ x ∧ (ψ x = 0 → Sound ν a x)

variable [SpaceTheory]

section
variable [FlowTheory] {ν : ℝ} {P : ProfileClass}

open Real (sqrt log)

/-- Lemma 7.5 gives the required equations. -/
theorem detector [SpectrumTheory] [TrackingGraphTheory] (hν : 0 < ν)
    {a : Settings} (ha : a ∈ P.settings) : Nonempty (Detector ν a) := by
  rcases a with ⟨d, z, Y⟩
  have hd : 0 < d := ha.1
  have hY : IsReturning Y := P.returning ha.2.2
  let r δ := sqrt (2 * ν * (d - δ))
  let y δ := F (-log (r δ)) Y
  have hy δ : y δ ∈ P.poses := P.F_mem ha.2.2 _
  obtain ⟨D, g, hD, -⟩ := (P.returning (hy 0)).exists_return
  obtain ⟨s⟩ := SpectrumTheory.split (hy 0) hD .all
  obtain ⟨γ, -, hγ⟩ := exists_allowed s D zero_lt_one
  obtain ⟨G⟩ := TrackingGraphTheory.graph (hy 0) hD s hγ
  -- Put the graph equations in physical variables.
  let pair (x : ℝ × E) :=
    (dilate (r x.1) (translate z (ν⁻¹ • x.2)), y x.1)
  let w (b : s.Z) :=
    ν • translate (-z) (dilate (r 0)⁻¹ (y 0 + b))
  have pos {t} (ht : t < d) : 0 < 2 * ν * (d - t) :=
    mul_pos (mul_pos zero_lt_two hν) (sub_pos.mpr ht)
  have hr {t} (ht : t < d) : 0 < r t := Real.sqrt_pos.mpr (pos ht)
  have pw b : pair (0, w b) = (y 0 + b.val, y 0) := by
    simp only [pair, w, inv_smul_smul₀ hν.ne', translate_translate_neg,
      dilate_dilate_inv (hr hd).ne']
  refine ⟨s.Z, inferInstance, G.eqns ∘ pair, w, ?_, fun b => ?_, ?_⟩
  · have c : Continuous (fun b : s.Z => y 0 + b.val) :=
      continuous_const.add continuous_subtype_val
    exact (continuous_const (y := ν)).smul
      ((translate (-z)).continuous.comp ((dilate (r 0)⁻¹).continuous.comp c))
  · rw [Function.comp_apply, pw]
    exact G.normal b
  -- Only joint continuity needed to control both time and velocity errors.
  have cr : Continuous r := by unfold r; fun_prop
  have cp (x : ℝ × E) (hx : x.1 < d) : ContinuousAt pair x := by
    refine ContinuousAt.prodMk ?_ (hY.continuous_F.continuousAt.comp ?_)
    · have c : Continuous (fun x : ℝ × E => ν⁻¹ • x.2) :=
        continuous_snd.const_smul ν⁻¹
      exact (continuous_dilate.comp ((cr.comp continuous_fst).prodMk
        ((translate z).continuous.comp c))).continuousAt
    · exact ((cr.comp continuous_fst).continuousAt.log (hr hx).ne').neg
  have lim : Tendsto pair (𝓝 (0, w 0)) (𝓝 (y 0, y 0)) := by
    simpa [pw] using (cp (0, w 0) hd).tendsto
  obtain ⟨_, tracks⟩ := G.tracks hγ.1
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hd),
    lim.eventually G.analytic.eventually_analyticAt, lim.eventually tracks] with x hx cx tx
  refine ⟨cx.continuousAt.comp (cp x hx), fun eq f ht hl hit => ?_⟩
  -- Undo the scaled restart.
  have pairTracks := (tx (hy x.1) eq).tracks
  have tr : Tracks (restart (ν * x.1) z (r x.1) (ν⁻¹ • incl f)) (1/2, 0, y x.1) := by
    rw [restart, S_incl_unit hν ht hl, hit]
    exact pairTracks
  have undo_eq : undo (ν * x.1) z (r x.1) (1/2, 0, y x.1) = units ν (d, z, Y) := by
    simp only [undo, units, smul_zero, add_zero, y, hY.F_F_neg]
    rw [show r x.1 ^ 2 = _ from Real.sq_sqrt (pos hx).le,
      show ν * x.1 + 2 * ν * (d - x.1) * (1 / 2) = ν * d by ring]
  rw [← undo_eq]
  exact tr.of_restart (mul_nonneg hν.le ht) ((lt_lifeH_iff hν).mp hl) (hr hx)

end

/-! ### Joint correction -/

variable {s : Schedule} {G : Set ℝ}

/-- Early preparation as approximation of pairs (0, target) by
(time, prepared velocities). -/
theorem flexible_entry (p : Budget) (ok : Valid s.K G) :
    Flexible {x : ℝ × C(s.K, E) | x.1 = 0} fun x =>
      ∃ f : H, s.Through x.1 f ∧ s.output x.1 f = x.2 ∧
        ∃ r > 0, Extras p G f r := by
  intro Q _ _ u cu hu ε he
  obtain ⟨t, ht, a, -, r, hr, ha⟩ := Schedule.prepare p ok ⟨_, cu.snd⟩ he
  refine ⟨fun q => (t, s.output t (a q)), continuous_const.prodMk
    ((s.continuousOn_output t).comp_continuous a.continuous fun q => (ha q).1.1),
    fun q => ⟨_, (ha q).1.1, rfl, _, hr, (ha q).2⟩, fun q => ?_⟩
  rw [Prod.dist_eq, show (u q).1 = 0 from hu q]
  exact max_lt (by simpa [abs_of_pos ht.1] using ht.2) (ha q).1.2

attribute [local instance] Detector.finite

public theorem prove_finite [FlowTheory] [RecognitionTheory]
    [SpectrumTheory] [TrackingGraphTheory] : FinitePrescription := by
  intro s fin target mem p G ok
  let := fin.fintype
  let d (ν : s.K) := (detector (s.pos ν) (mem ν)).some
  -- Joint equations and section
  let X := ℝ × C(s.K, E)
  let Z := ∀ ν, (d ν).Z
  let point (ν : s.K) (x : X) := (x.1, x.2 ν)
  have cp ν : Continuous (point ν) :=
    continuous_fst.prodMk (continuous_snd.eval continuous_const)
  let Φ (x : X) : Z := fun ν => (d ν).ψ (point ν x)
  let W (b : Z) : X := (0, ContinuousMap.homeoFnOfDiscrete.symm fun ν => (d ν).w (b ν))
  have cw : Continuous W :=
    continuous_const.prodMk (ContinuousMap.homeoFnOfDiscrete.symm.continuous.comp
      (continuous_pi fun ν => (d ν).cw.comp (continuous_apply ν)))
  have rwΦ (b : Z) : Φ (W b) = b := funext fun ν => (d ν).right _
  have near : ∀ᶠ x in 𝓝 (W 0), ∀ ν,
      ContinuousAt (d ν).ψ (point ν x) ∧
      ((d ν).ψ (point ν x) = 0 → Sound ν.val (target ν) (point ν x)) :=
    eventually_all.mpr fun ν => by
      have lim : Tendsto (point ν) (𝓝 (W 0)) (𝓝 (0, (d ν).w 0)) :=
        (cp ν).continuousAt
      have h := lim.eventually (d ν).valid
      exact h
  have tune : Tunable {x | x.1 = 0} (W 0) Φ :=
    ⟨near.mono fun x hx => continuousAt_pi.mpr fun ν => (hx ν).1.comp (cp ν).continuousAt,
      W, rfl, .of_forall fun b => ⟨cw.continuousAt, rfl, rwΦ b⟩⟩
  -- Exact correction
  obtain ⟨x, hx, ⟨f, hf, out, safe⟩, eq⟩ :=
    (flexible_entry p ok).correct tune (.id ℝ Z) near
  have hit (ν : s.K) : Tracks (ν.val⁻¹ • incl f) (units ν (target ν)) :=
    (hx ν).2 (congrFun (show Φ x = 0 from eq) ν) f hf.nonneg (hf.lt ν)
      (by rw [← s.output_apply hf, out])
  exact ⟨f, const_mem_Ω.mp (fun ν => ⟨_, units_mem (s.pos ν) (mem ν), hit ν⟩),
    fun ν => realizes_of_tracks (s.pos ν) (hit ν), safe⟩

end

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule
