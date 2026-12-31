module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTopology
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SettingRealization
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.ControlProof
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Spectrum
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Topology of the common basin: proof

Proof of Paper V Theorem 1.8 and Lemma 17.2 via relative lifting.

* Preparation for the topology: age a launch; the common clock shift.
* Then the relative lifting proof; the abstract compact-pair criterion
  in Lifting gives the actual homotopy equivalence.

The statement of Theorem 1.8 is `BasinTopology`.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates


noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Set Filter
open scoped Topology Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-!
## Aging a launch (Paper V §17.1)

Age by s ≥ 0 (i.e. ρ = exp(-s) in V): advance to time (1-ρ²)d and
zoom there at scale ρ, keeping the singular site fixed. The time to
singularity remains d, the pose shifts by s (`age_tracks`). Comparison
with the corresponding ancient slice: `age_proximity`; uniformity
on compact families (in stable basins): `age_uniform`.
-/

public section
namespace Schedule

open Real (exp log sqrt)

/-- Time to advance, for lifespan d. -/
@[expose] def advance (s d : ℝ) := d - exp (-s)^2 * d

private def offset (s : ℝ) (z : R3) := z - exp (-s) • z

private theorem advance_nonneg {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) :
    0 ≤ advance s d :=
  sub_nonneg.mpr (mul_le_of_le_one_left hd.le
    (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))))

private theorem offset_add (s : ℝ) (z x : R3) :
    exp (-s) • x + offset s z = z + exp (-s) • (x - z) := by
  rw [offset, smul_sub]; abel

private theorem high : 2 ≤ 3 := by decide

variable [SpaceTheory]

private def frame (s : ℝ) (z : R3) (f : H) : H :=
  ⟨SobolevSolution.rescale (exp (-s)) (exp (-s)) (offset s z) f.val, SpaceTheory.mem_Hsub.mpr
    (SobolevSolution.solenoidal_rescale _ (Real.exp_pos _) _ f.solenoidal)⟩

/-- Age by s units on the clock. -/
def age (ν s : ℝ) (f : H) : H :=
  let a := readout ν (incl f)
  frame s a.2.1 (SH ν (advance s a.1) f)

variable {f : H} {ν s : ℝ} {a : Settings} {P : ProfileClass}

theorem age_zero (hν : 0 < ν) (f : H) : age ν 0 f = f := by
  apply Subtype.ext
  simp [age, advance, frame, offset, SobolevSolution.rescale_one high, SH_zero hν]

private theorem frame_incl (s : ℝ) (z : R3) (f : H) :
    incl (frame s z f) = dilate (exp (-s)) (translate (offset s z) (incl f)) := by
  refine E.ext ((SpaceTheory.incl_ae _).trans (EventuallyEq.trans ?_
    (dilate_rep _ (translate_rep _ (SpaceTheory.incl_ae f))).symm))
  exact Eventually.of_forall (SobolevSolution.rescale_apply high _ (Real.exp_pos _) _ _)

private theorem continuous_frame :
    Continuous (fun p : ℝ × R3 × H ↦ frame p.1 p.2.1 p.2.2) := by
  have h : Continuous (fun p : ℝ × R3 × H ↦
      (exp (-p.1), exp (-p.1), offset p.1 p.2.1, p.2.2.val)) := by
    unfold offset; fun_prop
  exact (SobolevSolution.continuousOn_rescale.comp_continuous h
    (fun _ ↦ Real.exp_pos _)).subtype_mk _

variable [FlowTheory] [RecognitionTheory]

section Formulas

variable (hν : 0 < ν) (hf : Tracks (ν⁻¹ • incl f) (units ν a))
include hν hf

omit [SpaceTheory] [FlowTheory] [RecognitionTheory] in
private theorem d_pos : 0 < a.1 :=
  (mul_pos_iff_of_pos_left hν).mp hf.pos

private theorem life_eq : lifeH ν f = a.1 :=
  lifeH_eq_physical hν hf.recognize.1

private theorem advance_lt_life (s : ℝ) :
    (advance s a.1 : EReal) < lifeH ν f := by
  have hd := d_pos hν hf
  rw [life_eq hν hf, EReal.coe_lt_coe_iff]
  exact sub_lt_self _ (by positivity)

variable (hs : 0 ≤ s)
include hs

/-- In unit viscosity this is a restart. -/
private theorem age_restart :
    ν⁻¹ • incl (age ν s f) = restart (ν * advance s a.1) (offset s a.2.1)
      (exp (-s)) (ν⁻¹ • incl f) := by
  simp only [age, readout, hf.settingsMap_eq, units_inv hν]
  rw [restart, S_incl_unit hν (advance_nonneg hs (d_pos hν hf)) (advance_lt_life hν hf s),
    frame_incl, map_smul, map_smul]

omit hs hν [RecognitionTheory] in
private theorem undo_age (s : ℝ) :
    undo (ν * advance s a.1) (offset s a.2.1) (exp (-s)) (units ν (tick s a)) = units ν a := by
  simp only [undo, advance, offset, tick, units, sub_add_cancel, Real.log_exp]
  have hy : IsReturning a.2.2 := hf.pose
  rw [hy.F_neg_F, mul_sub, mul_left_comm ν, sub_add_cancel]

/-- Settings of the aged launch. -/
theorem age_tracks : Tracks (ν⁻¹ • incl (age ν s f)) (units ν (tick s a)) := by
  rw [age_restart hν hf hs]
  refine (tracks_restart_iff (a := units ν (tick s a))
    (mul_nonneg hν.le (advance_nonneg hs (d_pos hν hf)))
    ((lt_lifeH_iff hν).mp (advance_lt_life hν hf s)) (Real.exp_pos _)
    hf.pos (hf.pose.shift s)).mpr ?_
  rwa [undo_age hf]

/-- At zoom length ℓ, sample at ρ ℓ. -/
theorem age_zoom (u : ℝ) (hu : 0 ≤ ν * a.1 - exp (-u)^2/2) :
    zoom u (ν⁻¹ • incl (age ν s f)) (ν * a.1) a.2.1 =
      zoom (s + u) (ν⁻¹ • incl f) (ν * a.1) a.2.1 := by
  have he : s + u + log (exp (-s)) = u := by rw [Real.log_exp]; abel
  have hz := zoom_undo (a := units ν (tick s a)) (ν⁻¹ • incl f)
    (mul_nonneg hν.le (advance_nonneg hs (d_pos hν hf))) (offset s a.2.1)
    (Real.exp_pos (-s)) (s := s + u) (by rw [he]; exact hu)
  rw [he, undo_age hf, ← age_restart hν hf hs] at hz
  exact hz.symm

/-- Physical velocity throughout the lifespan, including the aged launch at t=0. -/
theorem age_sol {t : ℝ} (ht : t ∈ Ico 0 a.1) (x : R3) :
    SobolevSolution.solution ν 1 (age ν s f).val t x =
      exp (-s) • SobolevSolution.solution ν 1 f.val (advance s a.1 + exp (-s)^2 * t)
        (a.2.1 + exp (-s) • (x - a.2.1)) := by
  have ht' : (t : EReal) < lifeH ν (age ν s f) := by
    rw [life_eq hν (age_tracks hν hf hs)]
    exact EReal.coe_lt_coe ht.2
  have hl : ((advance s a.1 + exp (-s)^2 * t : ℝ) : EReal) < lifeH ν f := by
    rw [life_eq hν hf, EReal.coe_lt_coe_iff, advance, sub_add, sub_lt_self_iff, sub_pos]
    exact mul_lt_mul_of_pos_left ht.2 (by positivity)
  have ha := advance_nonneg hs (d_pos hν hf)
  have hρ := sq_nonneg (exp (-s))
  apply smul_right_injective _ (inv_ne_zero hν.ne')
  dsimp only
  rw [← speed_unit hν ht.1 ht', smul_comm ν⁻¹, ← speed_unit hν
    (add_nonneg ha (mul_nonneg hρ ht.1)) hl, age_restart hν hf hs, restart,
    FlowTheory.S_dilate (Real.exp_pos _), FlowTheory.S_translate,
    ← FlowTheory.S_add _ (mul_nonneg hν.le ha) (mul_nonneg hρ (mul_nonneg hν.le ht.1)),
    bcf_dilate, bcf_translate, offset_add, mul_add, mul_left_comm ν]

end Formulas

/-- Exact distance to the shifted ancient slice, V's proximity formula in zoom notation. -/
theorem age_proximity (hν : 0 < ν) (hf : Tracks (ν⁻¹ • incl f) (units ν a)) (hs : 0 ≤ s) :
    let r := sqrt (2 * (ν * a.1))
    let u := s + -log r
    dist (incl (age ν s f)) (sliceAt ν (tick s a)) =
      ν * r ^ (-(1/4 : ℝ)) * dist
        (zoom u (ν⁻¹ • incl f) (ν * a.1) a.2.1) (F u a.2.2) := by
  intro r
  dsimp only
  have hd := d_pos hν hf
  have hr : 0 < r := by unfold r; positivity
  have ht : ν * a.1 - exp (- -log r)^2/2 = 0 := by
    rw [neg_neg, Real.exp_log hr, Real.sq_sqrt (by positivity)]
    ring
  have hy : IsReturning a.2.2 := hf.pose
  rw [← age_zoom hν hf hs _ ht.ge, hy.F_add, ← zoom_slice (hy.shift s) ht.ge a.2.1,
    zoom, zoom, ht, FlowTheory.S_zero, FlowTheory.S_zero, neg_neg, Real.exp_log hr,
    dist_dilate hr.le, dist_translate, Real.rpow_neg hr.le, mul_assoc,
    inv_mul_cancel_left₀ (by positivity)]
  conv_rhs => lhs; rw [← Real.norm_of_nonneg hν.le]
  rw [← dist_smul₀, smul_inv_smul₀ hν.ne']
  rfl

variable [BasinTheory]

section Uniform

variable {Q : Type*} {L : Filter Q} {μ : Q → ℝ} {g : Q → H}
  (hν : 0 < ν) (hP : P.Stable) (hf : ν⁻¹ • incl f ∈ P.basinE)
  (hμ : Tendsto μ L (𝓝 ν)) (hg : Tendsto g L (𝓝 f))
include hν hP hf hμ hg

omit [SpaceTheory] [FlowTheory] [RecognitionTheory] in
private theorem tendsto_readout :
    Tendsto (fun q ↦ readout (μ q) (incl (g q))) L (𝓝 (readout ν (incl f))) :=
  ((analyticAt_readout hP hν hf).continuousAt.tendsto.comp
    (hμ.prodMk_nhds (incl.continuous.continuousAt.tendsto.comp hg)) : _)

private theorem tendsto_age {t : Q → ℝ} (ht : Tendsto t L atTop) :
    Tendsto (fun q ↦ dist (incl (age (μ q) (t q) (g q)))
      (sliceAt (μ q) (tick (t q) (readout (μ q) (incl (g q)))))) L (𝓝 0) := by
  -- Local uniform tracking.
  obtain ⟨B, hB, hc⟩ := BasinTheory.compact_uniform
    (isCompact_singleton (x := ν⁻¹ • f)) (by
      rintro _ rfl; exact ⟨P, hP, mem_preimage.mpr (by rw [map_smul]; exact hf)⟩)
  rw [nhdsSet_singleton] at hc
  -- The length factor has positive limit; the shifted clock still goes to infinity.
  let r q := sqrt (2 * (μ q * (readout (μ q) (incl (g q))).1))
  let r₀ := sqrt (2 * (ν * (readout ν (incl f)).1))
  have h₀ : 0 < r₀ := Real.sqrt_pos.mpr
    (mul_pos zero_lt_two (tracks_readout hν hf).pos)
  have hr : Tendsto r L (𝓝 r₀) :=
    ((hμ.mul (tendsto_readout hν hP hf hμ hg).fst_nhds).const_mul _).sqrt
  have hu := ht.atTop_add (hr.log h₀.ne').neg
  have hw := hμ.mul (hr.rpow_const (p := -(1/4)) (.inl h₀.ne'))
  have h := hw.mul ((tendsto_decay (C := B) (zero_lt_one.trans_le hB)).comp hu)
  rw [mul_zero] at h
  -- Hence also the desired limit, by the tracking bound.
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h
  filter_upwards [ht.eventually (eventually_ge_atTop 0), hu.eventually (eventually_ge_atTop B),
    hμ.eventually (lt_mem_nhds hν), ((hμ.inv₀ hν.ne').smul hg).eventually hc]
    with q hs hq hpos hb
  rw [map_smul, ← units_readout hpos] at hb
  rw [age_proximity hpos hb.toTracksWith.tracks hs]
  exact mul_le_mul_of_nonneg_left (hb.bound _ hq) (by positivity)

end Uniform

/-- Uniform proximity for compact families in stable basins. -/
theorem age_uniform {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    (μ : C(Q, ℝ)) (g : C(Q, H)) (hμ : ∀ q, 0 < μ q)
    (hg : ∀ q, ∃ P : ProfileClass, P.Stable ∧ (μ q)⁻¹ • incl (g q) ∈ P.basinE)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ q, dist (incl (age (μ q) s (g q)))
      (sliceAt (μ q) (tick s (readout (μ q) (incl (g q))))) < ε := by
  have h : ∀ᶠ p in atTop ×ˢ 𝓝ˢ univ,
      dist (incl (age (μ p.2) p.1 (g p.2)))
        (sliceAt (μ p.2) (tick p.1 (readout (μ p.2) (incl (g p.2))))) < ε := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall fun q _ ↦ ?_
    obtain ⟨P, hP, hf⟩ := hg q
    exact (tendsto_age (hμ q) hP hf ((μ.continuous.tendsto q).comp tendsto_snd)
      ((g.continuous.tendsto q).comp tendsto_snd) tendsto_fst).eventually (gt_mem_nhds hε)
  exact h.curry.mono fun _ hs q ↦ hs.self_of_nhdsSet q (mem_univ q)

theorem continuousAt_age {Q : Type*} [TopologicalSpace Q] {q : Q}
    {μ t : Q → ℝ} {g : Q → H}
    (hμ : ContinuousAt μ q) (ht : ContinuousAt t q) (hg : ContinuousAt g q)
    (hν : 0 < μ q) (hP : P.Stable) (hf : (μ q)⁻¹ • incl (g q) ∈ P.basinE) :
    ContinuousAt (fun y ↦ age (μ y) (t y) (g y)) q := by
  have ca : ContinuousAt (fun y ↦ readout (μ y) (incl (g y))) q :=
    tendsto_readout hν hP hf hμ hg
  have ct : ContinuousAt (fun y ↦ advance (t y) (readout (μ y) (incl (g y))).1) q :=
    ca.fst.sub ((ht.neg.rexp.pow _).mul ca.fst)
  have cs := (continuousAt_SH hμ ct hg hν (advance_lt_life hν (tracks_readout hν hf) _)).2
  exact (continuous_frame.continuousAt.comp (ht.prodMk (ca.snd.fst.prodMk cs)) : _)

end Schedule
end

/-!
## Common clock shift

* `Good.clock`, `Good.clock_uniform`: the common shift on M;
  equicontinuity.
* `Good.slice_tube`: uniform control near ancient sections, even
  for all shifts of a compact family of prescriptions.
* `Good.old`: age a common launch at every viscosity; the resulting
  viscosity-dependent launch observes the shifted settings.
-/

namespace Schedule

variable {s : Schedule} {ε : ℝ}

theorem Good.radius (h : s.Good) (R : ProfileClass → ℝ → Prop)
    (hR : ∀ P, P.Stable → ∃ δ > 0, ∀ r ≤ δ, R P r) :
    ∃ δ > 0, ∀ ν, R (s.assign ν) δ := by
  have : Finite (range s.assign) := h.1.range_finite
  have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ P : range s.assign, R P δ := by
    rw [eventually_all]
    rintro ⟨_, ν, rfl⟩
    obtain ⟨δ, hd, hd'⟩ := hR _ (h.2 ν)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)] using hd'
  obtain ⟨δ, hd, hd'⟩ := (eventually_mem_nhdsWithin.and ev).exists
  exact ⟨δ, hd, fun ν ↦ hd' ⟨_, mem_range_self ν⟩⟩

variable [SpaceTheory] [FlowTheory]

public theorem tick_mem {P : ProfileClass} {a : Settings} (ha : a ∈ P.settings) (t : ℝ) :
    tick t a ∈ P.settings :=
  ⟨ha.1, trivial, P.F_mem ha.2.2 t⟩

namespace Good

variable (h : s.Good)
include h

theorem continuous_shift :
    Continuous (fun z : (ℝ × s.M) × s.K ↦ tick z.1.1 (z.1.2.val z.2)) := by
  have ce : Continuous (fun z : (ℝ × s.M) × s.K ↦ z.1.2.val z.2) :=
    continuous_fst.snd.subtype_val.eval continuous_snd
  refine ce.fst.prodMk (ce.snd.fst.prodMk (continuous_iff_continuousAt.mpr fun z ↦ ?_))
  refine ((s.assign z.2).continuousOn_F _ ⟨trivial, (z.1.2.2 z.2).2.2⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.fst.prodMk ce.snd.snd).continuousAt, ?_⟩)
  filter_upwards [continuousAt_snd.eventually (h.1.eventually_eq z.2)] with y he
  exact ⟨trivial, he ▸ (y.1.2.2 y.2).2.2⟩

/-- The common shift. -/
public def clock : C(ℝ × s.M, s.M) :=
  let c := ContinuousMap.curry ⟨_, h.continuous_shift⟩
  ⟨_, c.continuous.subtype_mk fun z ν ↦ tick_mem (z.2.2 ν) z.1⟩

public theorem clock_apply (t : ℝ) (a : s.M) (ν : s.K) :
    (h.clock (t, a)).val ν = tick t (a.val ν) := by rfl

public theorem clock_zero (a : s.M) : h.clock (0, a) = a :=
  Subtype.ext (ContinuousMap.ext fun _ ↦ Prod.ext rfl (Prod.ext rfl (F_zero _)))

public theorem clock_add (t u : ℝ) (a : s.M) :
    h.clock (t + u, a) = h.clock (u, h.clock (t, a)) :=
  Subtype.ext (ContinuousMap.ext fun ν ↦ Prod.ext rfl (Prod.ext rfl
    (((s.assign ν).returning (a.2 ν).2.2).F_add t u)))

public theorem invariant_iff {U : Set s.M} :
    Invariant U ↔ ∀ a ∈ U, ∀ t, h.clock (t, a) ∈ U := by
  refine ⟨fun hi a ha t ↦ hi t a ha _ (h.clock_apply t a), fun hi t a ha b hb ↦ ?_⟩
  have : b = h.clock (t, a) := Subtype.ext (ContinuousMap.ext hb)
  exact this.symm ▸ hi a ha t

/-- Equicontinuity of the shifts. Use the equivalent uniformity with
the shift-invariant pose distances. -/
public theorem clock_uniform (he : 0 < ε) :
    ∃ δ > 0, ∀ a b, dist a b < δ → ∀ t, dist (h.clock (t, a)) (h.clock (t, b)) < ε := by
  obtain ⟨δ, hd, mod⟩ := h.radius
    (fun P δ ↦ ∀ x ∈ P.poses, ∀ y ∈ P.poses, dist x y < δ → poseDist x y < ε) (fun P _ ↦ by
      obtain ⟨d, hd, hp⟩ := P.small_poseDist he
      exact ⟨d, hd, fun _ hr x hx y hy hxy ↦ hp x hx y hy (hxy.trans_le hr)⟩)
  refine ⟨min ε δ, lt_min he hd, fun a b hab t ↦
    (ContinuousMap.dist_lt_iff he).mpr fun ν ↦ ?_⟩
  have hν := (ContinuousMap.dist_lt_iff (lt_min he hd)).mp hab ν
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hν ⊢
  obtain ⟨ht, hz, hp⟩ := hν
  have hx := (a.2 ν).2.2
  have hy := (b.2 ν).2.2
  exact ⟨(lt_min_iff.mp ht).1, (lt_min_iff.mp hz).1,
    (dist_F_le_poseDist ((s.assign ν).returning hx) ((s.assign ν).returning hy) t).trans_lt
      (mod ν _ hx _ hy (lt_min_iff.mp hp).2)⟩

variable [RecognitionTheory] [BasinTheory] {D : Type} [TopologicalSpace D] [CompactSpace D]

/-- Transfer with uniform radius for *all* clock shifts of a compact
family. Times and sites do not shift, so pointwise we only need the
tube around slices over compact sets of settings. -/
theorem slice_tube (g : C(D, s.M)) (he : 0 < ε) :
    ∃ δ > 0, ∀ d t w,
      dist w (s.ancient (h.clock (t, g d))) < δ →
        w ∈ s.Ω ∧ dist (s.observe w) (h.clock (t, g d)).val < ε := by
  obtain ⟨δ, hd, near⟩ := h.radius
    (fun P δ ↦ ∀ ν : s.K, s.assign ν = P → ∀ d t e,
      dist e (sliceAt ν ((h.clock (t, g d)).val ν)) < δ →
        ν.val⁻¹ • e ∈ P.basinE ∧ dist (readout ν e) ((h.clock (t, g d)).val ν) < ε)
    (fun P hs ↦ by
      have := isCompact_iff_compactSpace.mp P.compact
      let triples (z : s.K × D × P.poses) : ℝ × Settings :=
        let a := (g z.2.1).val z.1
        (z.1, a.1, a.2.1, z.2.2.val)
      have ct : Continuous triples := by unfold triples; fun_prop
      obtain ⟨r, hr, transfer⟩ := transfer_slice hs (isCompact_range ct)
        (by
          rintro _ ⟨⟨ν, d, y⟩, rfl⟩
          exact ⟨s.pos ν, ((g d).2 ν).1, trivial, y.2⟩)
        he
      refine ⟨r, hr, ?_⟩
      rintro _ hδ ν rfl d t e hh
      exact transfer _ _ ⟨(ν, d, ⟨_, ((h.clock (t, g d)).2 ν).2.2⟩), rfl⟩ _ (hh.trans_le hδ))
  refine ⟨δ, hd, fun d t w hw ↦ ?_⟩
  have pt ν := near ν ν rfl d t (w ν) (by
    rw [← h.ancient_apply (h.clock (t, g d)).2]
    exact (ContinuousMap.dist_lt_iff hd).mp hw ν)
  have hm : w ∈ s.Ω := fun ν ↦ (pt ν).1
  refine ⟨hm, (ContinuousMap.dist_lt_iff he).mpr fun ν ↦ ?_⟩
  rw [h.observe_apply hm]
  exact (pt ν).2

/-- The settings map Σ, bundled. -/
public def sigma : C(s.B, s.M) :=
  ⟨_, h.continuousOn_map.domRestrict.subtype_mk fun f ↦ h.map_mem f.2⟩

public theorem sigma_val (f : s.B) : (h.sigma f).val = s.map f := by rfl

/-- Age a common launch; keep as a viscosity-dependent launch in E. -/
def old : C(ℝ × s.B, C(s.K, E)) := ContinuousMap.curry
  ⟨fun z ↦ incl (age z.2 z.1.1 z.1.2),
    incl.continuous.comp (continuous_iff_continuousAt.mpr fun z ↦
      continuousAt_age continuous_snd.subtype_val.continuousAt
        continuousAt_fst.fst continuous_fst.snd.subtype_val.continuousAt
        (s.pos z.2) (h.2 z.2) (const_mem_Ω.mpr z.1.2.2 z.2))⟩

theorem old_zero (f : s.B) :
    h.old (0, f) = ContinuousMap.const _ (incl f) :=
  ContinuousMap.ext fun ν ↦ congrArg incl (age_zero (s.pos ν) f)

theorem old_observe {t : ℝ} (ht : 0 ≤ t) (f : s.B) :
    h.old (t, f) ∈ s.Ω ∧ s.observe (h.old (t, f)) = (h.clock (t, h.sigma f)).val := by
  have key (ν : s.K) := of_tracks (x := h.old (t, f) ν)
    (s.pos ν) ((h.clock (t, h.sigma f)).2 ν) (by
      rw [clock_apply, sigma_val, h.map_apply f.2]
      exact age_tracks (s.pos ν) (tracks_readout (s.pos ν) (const_mem_Ω.mpr f.2 ν)) ht)
  have hm : h.old (t, f) ∈ s.Ω := fun ν ↦ (key ν).1
  exact ⟨hm, ContinuousMap.ext fun ν ↦ (h.observe_apply hm ν).trans (key ν).2⟩

theorem old_close (f : C(D, s.B)) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ d, dist (h.old (t, f d))
      (s.ancient (h.clock (t, h.sigma (f d)))) < ε := by
  let μ : C(D × s.K, ℝ) := ⟨_, continuous_snd.subtype_val⟩
  let g : C(D × s.K, H) := ⟨_, (f.continuous.comp continuous_fst).subtype_val⟩
  filter_upwards [age_uniform μ g (fun z ↦ s.pos z.2)
    (fun z ↦ ⟨_, h.2 z.2, const_mem_Ω.mpr (f z.1).2 z.2⟩) he] with t ht d
  refine (ContinuousMap.dist_lt_iff he).mpr fun ν ↦ ?_
  rw [h.ancient_apply (h.clock (t, h.sigma (f d))).2, clock_apply, sigma_val,
    h.map_apply (f d).2]
  exact ht (d, ν)

end Good
end Schedule

/-! ## Relative lifting and conclusion -/

open ContinuousMap
open scoped unitInterval

variable {D : Type} [MetricSpace D] [CompactSpace D] {A : Set D}

/-- Uniform homotopy tolerance. -/
theorem Thickening.tolerance {X V : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set X}
    (T : Thickening U V) (ho : IsOpen U) (g : C(D, U)) :
    ∃ ε > 0, (∀ d (x : X), dist x (g d) < ε → x ∈ U) ∧
      ∀ y : C(D, U), (∀ d, dist (y d) (g d) < ε) → EqOn g y A → g.HomotopicRel y A := by
  obtain ⟨r, hr, mem⟩ := tube g.continuous.subtype_val (p := fun _ x ↦ x ∈ U)
    (fun d ↦ continuousAt_snd (ho.mem_nhds (g d).2))
  obtain ⟨t, ht, ok⟩ := tube g.continuous (p := fun d x ↦ T.inc x ∈ T.ball (g d)) fun d ↦
    ((g.continuous.comp continuous_fst).prodMk
      (T.inc.continuous.comp continuous_snd)).tendsto (d, g d)
        (T.isOpen_ball.mem_nhds (T.inc_mem_ball (g d)))
  exact ⟨min r t, lt_min hr ht, fun d x hx ↦ mem d x (lt_min_iff.mp hx).1,
    fun y hy ↦ T.homotopicRel _ y fun d ↦ ok d _ (lt_min_iff.mp (hy d)).2⟩

namespace Schedule.Good

variable {s : Schedule} [SpaceTheory] [FlowTheory] [RecognitionTheory] [BasinTheory]
variable {ε : ℝ} {U : Set s.M} (h : s.Good)

include h

section Over

def drop (s : Schedule) (U : Set s.M) : C(s.over U, s.B) :=
  ⟨_, continuous_subtype_val.subtype_mk fun x ↦ x.2.1⟩

public theorem mem_over (x : s.B) : x.val ∈ s.over U ↔ h.sigma x ∈ U :=
  ⟨fun ⟨_, _, ha, he⟩ ↦ (Subtype.ext (he.trans (h.sigma_val x).symm) : _ = h.sigma x) ▸ ha,
    fun hx ↦ ⟨x.2, _, hx, h.sigma_val x⟩⟩

def restricted (U : Set s.M) : C(s.over U, U) :=
  ⟨_, (h.sigma.comp (drop s U)).continuous.subtype_mk fun x ↦ (h.mem_over _).mp x.2⟩

public theorem isOpen_over (ho : IsOpen U) : IsOpen (s.over U) := by
  have eq : s.over U = Subtype.val '' (h.sigma ⁻¹' U) := by
    ext f
    constructor
    · exact fun hf ↦ ⟨⟨f, hf.1⟩, (h.mem_over _).mp hf, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (h.mem_over x).mpr hx
  rw [eq]
  exact h.isOpen_B.isOpenMap_subtype_val _ (ho.preimage h.sigma.continuous)

end Over

/-- Use viscosity-dependent launches as a thickening of M:
ancient section and retraction by observation. -/
def thickening : Thickening s.M C(s.K, E) where
  dom := s.Ω
  isOpen_dom := h.isOpen_Ω
  inc := ⟨_, h.continuousOn_ancient.domRestrict⟩
  inc_mem a := h.ancient_mem a.2
  retract := ⟨_, h.continuousOn_observe.domRestrict.subtype_mk fun w ↦ h.observe_mem w.2⟩
  left_inv a := Subtype.ext (h.observe_ancient a.2)

/-- Viscosity-dependent launch extension (before finding a common launch).
Include also a clock shift: the relation we solve for says that the observations
are close to the prescription with this shift. -/
theorem viscosity_dependent (hA : IsClosed A) (f : C(A, s.B)) (g : C(D, s.M))
    (hg : ∀ a : A, g a = h.sigma (f a)) (he : 0 < ε) :
    ∃ (τ : C(D, ℝ)) (w : C(D, C(s.K, E))),
      (∀ a : A, τ a = 0 ∧ w a = const _ (incl (f a))) ∧
      ∀ d, w d ∈ s.Ω ∧ dist (s.observe (w d)) (h.clock (τ d, g d)).val < ε := by
  -- Choose age T. Interpolation from the shifted ancient slice to
  -- the aged boundary data stays within tolerance.
  obtain ⟨δ, hd, ok⟩ := h.slice_tube g he
  have := isCompact_iff_compactSpace.mp hA.isCompact
  obtain ⟨T, hT, close⟩ := ((eventually_ge_atTop 0).and (h.old_close f hd)).exists
  -- x = shifted ancient family, y = aged boundary family.
  let x := h.thickening.inc.comp (h.clock.comp ((const _ T).prodMk g))
  let y := h.old.comp ((const _ T).prodMk f)
  have near (a : A) : dist (y a) (x a) < δ := by
    have := close a
    rw [← hg] at this
    exact this
  -- First collar: interpolate to the aged data.
  let p : C(A × I, C(s.K, E)) :=
    ⟨fun z ↦ AffineMap.lineMap (x z.1) (y z.1) z.2.val, by fun_prop⟩
  obtain ⟨j, -, jA, hj⟩ := collar hA
    (isOpen_lt (continuous_snd.dist (x.continuous.comp continuous_fst))
      (continuous_const (y := δ))) x (fun _ ↦ Metric.mem_ball_self hd)
    p (fun a t ↦ (convex_ball ..).lineMap_mem (Metric.mem_ball_self hd) (near a) t.2)
    (fun _ ↦ AffineMap.lineMap_apply_zero ..)
  -- Second collar: deform the age back to zero.
  let R : Set (D × ℝ × C(s.K, E)) :=
    {z | z.2.2 ∈ s.Ω ∧ dist (s.observe z.2.2) (h.clock (z.2.1, g z.1)).val < ε}
  have hr : IsOpen R :=
    ((h.continuousOn_observe.comp continuous_snd.snd.continuousOn (mapsTo_preimage ..)).prodMk
      (h.clock.continuous.comp (continuous_snd.fst.prodMk
        (g.continuous.comp continuous_fst))).subtype_val.continuousOn).isOpen_inter_preimage
          (h.isOpen_Ω.preimage continuous_snd.snd)
          (isOpen_lt continuous_dist (continuous_const (y := ε)))
  -- On the boundary, vary both the age and the shift together;
  -- the observation error in R is then zero by `old_observe`.
  let u (t : I) := (1 - t.val) * T
  have u0 : u 0 = T := by simp [u]
  have u1 : u 1 = 0 := by simp [u]
  let q : C(A × I, ℝ × C(s.K, E)) :=
    ⟨fun z ↦ (u z.2, h.old (u z.2, f z.1)), by unfold u; fun_prop⟩
  have hq (a : A) (t : I) : (a.val, q (a, t)) ∈ R := by
    have hu : 0 ≤ u t := mul_nonneg (sub_nonneg.mpr t.2.2) hT
    obtain ⟨hm, ho⟩ := h.old_observe hu (f a)
    simpa only [R, q, mem_ofPred, coe_mk, ho, hg, dist_self] using And.intro hm he
  have q0 (a : A) : q (a, 0) = (T, j (a, 1)) := by
    rw [jA]
    simp [q, p, y, u0]
  obtain ⟨k, -, kA, hk⟩ := collar hA hr
    ⟨fun d ↦ (T, j (d, 1)), by fun_prop⟩ (fun d ↦ ok d T _ (hj d 1))
    q hq q0
  -- The endpoint of this second collar.
  let z : C(D, ℝ × C(s.K, E)) := ⟨fun d ↦ k (d, 1), by fun_prop⟩
  refine ⟨fst.comp z, snd.comp z, fun a ↦ ?_, fun d ↦ hk d 1⟩
  change (k (a, 1)).1 = _ ∧ (k (a, 1)).2 = _
  rw [kA]
  simp [q, u1, old_zero]

/-- Prepare a common launch on the whole parameter space to approximately
realize the settings of a family of viscosity-dependent L⁴ launches.
If these come from given common H launches on A, we can keep those
launches exactly on A. -/
theorem relative (hA : IsClosed A) (f : C(A, s.B)) (w : C(D, C(s.K, E)))
    (hw : ∀ d, w d ∈ s.Ω)
    (hf : ∀ a : A, w a = const _ (incl (f a))) (he : 0 < ε) :
    ∃ k : C(D, s.B), (∀ a : A, k a = f a) ∧
      ∀ d, dist (s.map (k d)) (s.observe (w d)) < ε := by
  -- Tolerance: enough to reach this close in L⁴ to w, at a time < r.
  obtain ⟨r, hr, ok⟩ := h.realize w hw he
  -- Extend boundary launches (b); choose H targets (v) near w,
  -- keeping the boundary data.
  obtain ⟨b, hb⟩ := dugundji hA (V := H) ⟨_, f.continuous.subtype_val⟩
  obtain ⟨v, sol, fixed, δ, hd, reach⟩ := s.targets w b hr
  let c : C(s.K, ℝ) := ⟨_, s.continuous_inv_viscosity⟩
  have hc ν : 0 < c ν := inv_pos.mpr (s.pos ν)
  have zero ν (a : A) : v (ν, a.val) = (b a).val := fixed ν a (by rw [hf, hb]; rfl)
  -- Relative preparation. The difference from b may be large in H,
  -- but is exactly zero on A.
  have ev := ViscosityControl.relative_preparation 3 le_rfl _ c (fun ν ↦ (hc ν).le)
    (fun _ _ eq ↦ Subtype.ext (inv_injective eq))
    D A ⟨_, b.continuous.subtype_val⟩ v (fun d ↦ (b d).solenoidal) sol
    (fun z hz ↦ zero z.1 ⟨z.2, hz.resolve_left (hc _).ne'⟩)
    (fun _ hz ↦ ((hc _).ne' hz).elim) δ hd
  obtain ⟨t, prep, ht⟩ := (ev.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr))).exists
  obtain ⟨χ⟩ := ViscosityControl.Dyadic.inhabited
  obtain ⟨x, y, hx, matchA, -, -, -, out, err⟩ :=
    prep 0 χ ⊤ ENNReal.ofNat_lt_top 1 zero_lt_one
  let z : C(D, H) := ⟨_, x.continuous.subtype_mk fun d ↦ SpaceTheory.mem_Hsub.mpr (hx d)⟩
  have reaches d : s.Reaches r t (z d) (w d) := by
    refine reach d _ t ht.1.le fun ν ↦ ?_
    have := (out (ν, d)).1 (hc ν)
    have cinv : (c ν)⁻¹ = ν.val := inv_inv _
    dsimp only at this
    rw [cinv] at this
    exact ⟨this.1, this.2.symm ▸ (dist_lt_iff hd).mp err (ν, d)⟩
  have fit d := ok d _ _ ht.2 (reaches d)
  exact ⟨⟨_, z.continuous.subtype_mk fun d ↦ (fit d).1⟩,
    fun a ↦ Subtype.ext ((Subtype.ext (matchA a.2)).trans (hb a)), fun d ↦ (fit d).2⟩

/-- Lift on the nose on A, elsewhere up to the common shift and a
small error. In `lifting` the shift will become a homotopy. -/
theorem up_to_clock (hA : IsClosed A) (f : C(A, s.B)) (g : C(D, s.M))
    (hg : ∀ a : A, g a = h.sigma (f a)) (he : 0 < ε) :
    ∃ (k : C(D, s.B)) (τ : C(D, ℝ)),
      (∀ a : A, k a = f a ∧ τ a = 0) ∧
      ∀ d, dist (h.clock (-τ d, h.sigma (k d))) (g d) < ε := by
  obtain ⟨δ, hd, mod⟩ := h.clock_uniform he
  obtain ⟨τ, w, exactA, approx⟩ := h.viscosity_dependent hA f g hg (half_pos hd)
  obtain ⟨k, hk, near⟩ := h.relative hA f w (fun d ↦ (approx d).1)
    (fun a ↦ (exactA a).2) (half_pos hd)
  refine ⟨k, τ, fun a ↦ ⟨hk a, (exactA a).1⟩, fun d ↦ ?_⟩
  have close : dist (h.sigma (k d)) (h.clock (τ d, g d)) < δ := by
    rw [← add_halves δ, Subtype.dist_eq, sigma_val]
    exact (dist_triangle ..).trans_lt (add_lt_add (near d) (approx d).2)
  simpa only [← clock_add, add_neg_cancel, clock_zero] using mod _ _ close (-τ d)

/-- Relative extension, V Lemma 17.2. -/
theorem lifting (ho : IsOpen U) (hi : Invariant U) :
    CompactLifting (h.restricted U) := by
  rw [h.invariant_iff] at hi
  intro D _ _ A hA f g hg
  obtain ⟨ε, he, mem, tol⟩ := (h.thickening.restrict ho).tolerance (A := A) ho g
  obtain ⟨k, τ, fixed, close⟩ := h.up_to_clock hA ((drop s U).comp f)
    ⟨_, g.continuous.subtype_val⟩ (fun a ↦ congrArg Subtype.val (hg a)) he
  -- y = Σ(k) with the shift undone. Within tolerance of g, so in U.
  let y : C(D, U) :=
    ⟨_, (h.clock.continuous.comp
      (τ.continuous.neg.prodMk (h.sigma.continuous.comp k.continuous))).subtype_mk
        fun d ↦ mem d _ (close d)⟩
  have undo d : h.clock (τ d, y d) = h.sigma (k d) :=
    (h.clock_add (-τ d) _ (h.sigma (k d))).symm.trans (by rw [neg_add_cancel, clock_zero])
  -- Hence k itself lands in the basin over U, by invariance.
  let z : C(D, s.over U) :=
    ⟨_, k.continuous.subtype_val.subtype_mk fun d ↦ (h.mem_over _).mpr
      ((undo d) ▸ hi _ (y d).2 _)⟩
  refine ⟨z, fun a ↦ Subtype.ext (congrArg (fun x : s.B ↦ x.val) (fixed a).1), ?_⟩
  -- Nearness homotopy to y, then move the clock.
  have eq (a : A) : g a = y a := by
    have ha := undo a
    rw [(fixed a).1, (fixed a).2, clock_zero] at ha
    exact (hg a).trans (Subtype.ext ha.symm)
  refine (tol y close (fun _ ha ↦ eq ⟨_, ha⟩)).trans ?_
  let path : C(I × D, U) :=
    ⟨fun p ↦ ⟨h.clock (p.1.val * τ p.2, y p.2), hi _ (y _).2 _⟩, by fun_prop⟩
  refine ⟨⟨⟨path, fun d ↦ Subtype.ext ?_, fun d ↦ Subtype.ext ?_⟩,
    fun t d hd ↦ Subtype.ext ?_⟩⟩
  · simp [path, clock_zero]
  · change h.clock (1 * τ d, y d) = h.sigma (k d)
    rw [one_mul, undo]
  · simp [path, show τ d = 0 from (fixed ⟨d, hd⟩).2, clock_zero]

theorem restricted_equiv (ho : IsOpen U) (hi : Invariant U) :
    ∃ e : s.over U ≃ₕ U, (∀ x, (e x).val.val = s.map x) ∧ CompactLifting e.toFun := by
  have lift := h.lifting ho hi
  obtain ⟨e, he⟩ := lift.exists_equiv (.ofOpen (h.isOpen_over ho)) (h.thickening.restrict ho)
  refine ⟨e, fun x ↦ ?_, he.symm ▸ lift⟩
  change (e.toFun x).val.val = _
  rw [he]
  exact h.sigma_val (drop s U x)

theorem full_equiv :
    ∃ e : s.B ≃ₕ s.M, ∀ x, (e x).val = s.map x := by
  obtain ⟨e, he, -⟩ := h.restricted_equiv isOpen_univ (fun _ _ _ _ _ ↦ trivial)
  have all : s.B = s.over univ :=
    Subset.antisymm (fun f hf ↦ (h.mem_over ⟨f, hf⟩).mpr trivial) (fun _ hf ↦ hf.1)
  let i := Homeomorph.setCongr all
  exact ⟨(i.toHomotopyEquiv.trans e).trans (Homeomorph.Set.univ _).toHomotopyEquiv,
    fun x ↦ he (i x)⟩

end Schedule.Good

public theorem proveBasinTopology [SpaceTheory] [FlowTheory] [RecognitionTheory] [BasinTheory] :
    BasinTopology where
  restricted h _ ho hi := h.restricted_equiv ho hi
  full h := h.full_equiv
  poses {s} h _ _ d := by
    obtain ⟨e, he⟩ := h.full_equiv
    exact ⟨(e.trans s.toPoses).trans
      (d.factor ProfileClass.poses).toHomeomorph.toHomotopyEquiv,
      fun x i ν ↦ by rw [← he x]; exact Schedule.toPoses_apply (e x) _⟩

/-! ## Aside: launch distance -/

namespace Schedule.Good

variable {s : Schedule} [SpaceTheory] [BasinTheory]
variable {ε : ℝ} (h : s.Good)
include h

open Real (exp)

/-- Settings don't control launch distance (V introduction; §17 opening):
even with settings arbitrarily close to those of a given launch,
the launches themselves can be arbitrarily far away. -/
public theorem far {f : H} (hf : f ∈ s.B) (M : ℝ) (he : 0 < ε) :
    ∃ g ∈ s.B, M < dist g f ∧ dist (s.map g) (s.map f) < ε := by
  -- Add a spike of large height v at zero; arbitrarily narrow.
  let L : Sobolev 3 R3 →L[ℝ] R3 := HartleySpace.eval high 0
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ R3 (‖L‖ * M)
  obtain ⟨u, hu⟩ := SpaceTheory.eval_surjective 0 v
  let p t := exp t • frame t 0 u
  have height (t) : (p t).val 0 = v := by
    dsimp [p, frame]
    rw [HartleySpace.smul_apply (w := .polynomial 3) high, SobolevSolution.rescale_apply high _ (Real.exp_pos _),
      offset_add, sub_self, smul_zero, add_zero, Real.exp_neg, smul_inv_smul₀ (Real.exp_pos _).ne']
    exact hu
  -- Small in L⁴, so safe to add.
  have small : Tendsto (fun t ↦ incl (p t)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const
      (by norm_num : 0 < (3 / 4 : ℝ)))).mul_const ‖incl u‖
    rw [zero_mul] at this
    exact this.congr fun t ↦ by
      rw [show incl (p t) = _ from map_smul incl _ _, norm_smul, frame_incl,
        norm_dilate (Real.exp_pos _).le, norm_translate, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← mul_assoc, ← Real.exp_mul, ← Real.exp_add,
        show t + -t * (1 / 4) = t * (3 / 4) by ring]
      rfl
  have ht : Tendsto (fun t ↦ const s.K (incl (p t + f))) atBot (𝓝 (const _ (incl f))) := by
    simp only [map_add]
    have := small.add_const (incl f)
    rw [zero_add] at this
    exact (const'.continuous.tendsto _).comp this
  have hf' := const_mem_Ω.mpr hf
  have N := h.isOpen_Ω.mem_nhds hf'
  have close := (h.continuousOn_observe.continuousAt N).tendsto.comp ht
  obtain ⟨t, mem, close⟩ :=
    ((ht.eventually N).and (close.eventually (Metric.ball_mem_nhds _ he))).exists
  refine ⟨_, const_mem_Ω.mp mem, ?_, close⟩
  rw [dist_add_self_left]
  rw [← height t] at hv
  exact lt_of_mul_lt_mul_left (hv.trans_le (L.le_opNorm (p t).val)) (norm_nonneg L)

end Schedule.Good

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
