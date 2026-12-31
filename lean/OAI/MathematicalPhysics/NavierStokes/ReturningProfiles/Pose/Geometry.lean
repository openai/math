module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileClasses
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectrumTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.RecognitionTheory
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# The orbit map

Paper V, Lemma 7.4. From analyticity of sequences of returns
(`SpectrumTheory.orbit_analytic`), we show that the group-exponential
charts `P.orbit y` are analytic immersions and that they
parametrize neighborhoods in the pose set. For the latter point we
use an open mapping theorem on transitive group actions.

As in the paper, to find the kernel we look at one-parameter subgroups,
propagating zero derivatives in the time-forward direction. Axis exclusion
(`RecognitionTheory.axis`) gives injectivity in pure rotation directions;
if moving, also on including phase. If nonmoving the would-be phase
direction is actually in the span of the rotations: indeed all flow
times are implemented by a one-parameter rotation group (`rigid`).
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Function Filter Topology Set

section Calculus

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- An analytic immersion (finite-dimensional source) has an analytic
local left inverse defined on the ambient space. -/
theorem local_left_inverse [FiniteDimensional ℝ X] {f : X → Y} {x}
    (h : AnalyticAt ℝ f x) (inj : Injective (fderiv ℝ f x)) :
    ∃ g : Y → X, AnalyticAt ℝ g (f x) ∧ ∀ᶠ t in 𝓝 x, g (f t) = t := by
  let e := (LinearEquiv.ofInjective (fderiv ℝ f x).toLinearMap inj).toContinuousLinearEquiv
  obtain ⟨L, hL⟩ := e.symm.toContinuousLinearMap.exist_extension_of_finiteDimensional_range
  have hl : L ∘L fderiv ℝ f x = (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v =>
      (DFunLike.congr_fun hL.symm (e v)).trans (e.symm_apply_apply v)
  have := FiniteDimensional.complete ℝ X
  have hf : ContDiffAt ℝ ⊤ (L ∘ f) x := ((L.analyticAt _).comp h).contDiffAt
  have hf' := L.hasFDerivAt.comp x h.differentiableAt.hasFDerivAt
  rw [hl] at hf'
  have hg := (hf.to_localInverse hf' (by simp)).analyticAt
  change AnalyticAt ℝ _ (L (f x)) at hg
  refine ⟨_ ∘ L, hg.comp (L.analyticAt _), ?_⟩
  exact (hf.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse

/-- If a path has zero velocity and this propagates by differentiable
maps to all points, it is constant. -/
public theorem propagate {f : X → Y} {v : X} {s : Set ℝ} (hs : Convex ℝ s) (h0 : 0 ∈ s)
    (hf : DifferentiableAt ℝ f 0) (hv : fderiv ℝ f 0 v = 0)
    (h : ∀ t ∈ s, ∃ g : Y → Y, DifferentiableAt ℝ g (f 0) ∧
      ∀ᶠ u in 𝓝 0, f ((u+t) • v) = g (f (u • v)))
    (t : ℝ) (ht : t ∈ s) : f (t • v) = f 0 := by
  let p := fun u : ℝ => f (u • v)
  have hp : HasDerivAt p 0 0 := by
    simpa [hv] using! hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).smul_const v) (by simp)
  have d a (ha : a ∈ s) : HasDerivAt p 0 a := by
    obtain ⟨g, hg, he⟩ := h a ha
    have d := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp [p])
    rw [map_zero] at d
    have h' : HasDerivAt (fun u => p (u + a)) 0 (a-a) := by
      rw [sub_self]; exact d.congr_of_eventuallyEq he
    simpa using h'.comp_sub_const a a
  have b a (ha : a ∈ s) : ‖deriv p a‖ ≤ 0 := by simp [(d a ha).deriv]
  simpa [p, sub_eq_zero] using hs.norm_image_sub_le_of_norm_deriv_le
    (fun a ha => (d a ha).differentiableAt) b h0 ht

end Calculus

section Orbit

variable {P : ProfileClass} {y : E}

/-- Adjoint action on pose coordinates. -/
@[expose] public def Ad (P : ProfileClass) (Q : O3) : P.Model ≃ₗᵢ[ℝ] P.Model :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => (O3.det Q • Q x.1, x.2)
      map_add' := by simp [smul_add]
      map_smul' := by intro c x; simp [smul_comm (O3.det Q) c]
      norm_map' := by simp [Prod.norm_def, norm_smul] }
    rfl

variable [SpaceTheory] [FlowTheory]

public theorem orbit_zero (P : ProfileClass) (y : E) : P.orbit y 0 = y := by
  simp [ProfileClass.orbit, F_zero]

public theorem orbit_mem (hy : y ∈ P.poses) (x) : P.orbit y x ∈ P.poses :=
  P.rotate_mem (P.F_mem hy _) _

public theorem F_orbit (hy : y ∈ P.poses) (t x) :
    F t (P.orbit y x) = P.orbit (F t y) x := by
  unfold ProfileClass.orbit
  have hy := P.returning hy
  rw [(hy.shift _).F_rotate, ← hy.F_add, ← hy.F_add, add_comm]

public theorem rotate_orbit (hy : y ∈ P.poses) (Q x) :
    rotate Q (P.orbit y x) = P.orbit (rotate Q y) (Ad P Q x) := by
  change _ = rotate (expRot (O3.det Q • Q x.1)) (F x.2 _)
  rw [ProfileClass.orbit, (P.returning hy).F_rotate, ← expRot_conj, rotate_rotate, rotate_rotate,
    inv_mul_cancel_right]

theorem continuous_orbit (P : ProfileClass) :
    ContinuousOn (uncurry P.orbit) (P.poses ×ˢ univ) := by
  have f : ContinuousOn (fun p : E × P.Model => F p.2.2 p.1) (P.poses ×ˢ univ) :=
    P.continuousOn_F.comp (continuous_snd.snd.subtype_val.prodMk continuous_fst).continuousOn
      (fun _ hp => ⟨trivial, hp.1⟩)
  exact (continuous_rotate.comp_continuousOn
    ((continuous_expRot.comp continuous_snd.fst).continuousOn.prodMk f) : _)

/-- The orbit chart is open at the origin into the pose set. -/
public theorem map_nhds_orbit (hy : y ∈ P.poses) :
    map (P.orbit y) (𝓝 0) = 𝓝[P.poses] y := by
  let G := O3 × Multiplicative P.phase
  let : SMul G P.poses :=
    ⟨fun g z => ⟨rotate g.1 (F g.2.toAdd z), P.rotate_mem (P.F_mem z.property _) _⟩⟩
  let : MulAction G P.poses :=
    { one_smul := by
        intro z
        refine Subtype.ext ?_
        change rotate 1 (F 0 _) = _
        rw [F_zero, rotate_one]
      mul_smul := by
        intro g h z
        refine Subtype.ext ?_
        change rotate (g.1 * h.1) (F ((g.2.toAdd : ℝ) + h.2.toAdd) z) =
          rotate _ (F _ (rotate _ _))
        have hz := P.returning z.property
        rw [(hz.shift _).F_rotate, add_comm, hz.F_add, rotate_rotate] }
  have : ContinuousSMul G P.poses := by
    constructor
    have f : Continuous (fun p : G × P.poses => F p.1.2.toAdd p.2) :=
      P.continuousOn_F.comp_continuous
        (((continuous_toAdd.comp continuous_fst.snd).subtype_val).prodMk
          continuous_snd.subtype_val)
        (fun p => ⟨trivial, p.2.property⟩)
    exact (continuous_rotate.comp (continuous_fst.fst.prodMk f)).subtype_mk _
  have : MulAction.IsPretransitive G P.poses := by
    constructor
    intro z w
    obtain ⟨Q, t, h⟩ := P.relate z.property w.property
    by_cases hm : P.Moving
    · have ht : t ∈ P.phase := by simp [ProfileClass.phase, hm]
      exact ⟨(Q, .ofAdd ⟨t, ht⟩), Subtype.ext h⟩
    · unfold ProfileClass.Moving at hm
      push Not at hm
      obtain ⟨R, hR⟩ := hm z z.property t
      refine ⟨(Q * R, 1), Subtype.ext ?_⟩
      change rotate (Q * R) (F 0 z) = _
      rw [F_zero, ← rotate_rotate, ← hR, h]
  let φ : P.Model → G := Prod.map expRot Multiplicative.ofAdd
  have hφ : map φ (𝓝 0) = 𝓝 1 := by
    change map (Prod.map expRot id) (𝓝 (0, (0 : P.phase))) = 𝓝 (1, 0)
    rw [nhds_prod_eq, nhds_prod_eq, ← prod_map_left, map_nhds_expRot]
  have := isCompact_iff_compactSpace.mp P.compact
  let z : P.poses := ⟨y, hy⟩
  change map (Subtype.val ∘ (· • z) ∘ φ) _ = _
  rw [← map_map, ← map_map, hφ,
    (isOpenMap_smul_of_sigmaCompact z).map_nhds_eq (by fun_prop), one_smul, map_nhds_subtype_val]

/-- Shifts realizable by proper rotations, for moving classes. -/
theorem periods (hy : y ∈ P.poses) (hm : P.Moving) :
    ∃ d > 0, ∀ t, (∃ Q, O3.det Q = 1 ∧ F t y = rotate Q y) ↔ t ∈ AddSubgroup.zmultiples d := by
  obtain ⟨t, ht⟩ := (P.moving_iff hy).mp hm
  have hy := P.returning hy
  let H : AddSubgroup ℝ :=
    { carrier := {t | ∃ Q, O3.det Q = 1 ∧ F t y = rotate Q y}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro s t ⟨Q, hQ, h⟩ ⟨R, hR, h'⟩
        exact ⟨Q*R, by simp [hQ, hR], by rw [hy.F_add, h, hy.F_rotate, h', rotate_rotate]⟩
      neg_mem' := by
        rintro s ⟨Q, hQ, h⟩
        refine ⟨Q⁻¹, by rw [map_inv, hQ, inv_one], (rotate_bijective Q).1 ?_⟩
        rw [rotate_rotate_inv, ← hy.F_rotate, ← h, hy.F_neg_F] }
  have hbot : H ≠ ⊥ := by
    obtain ⟨D, g, h, hg⟩ := hy.exists_return
    have hD : D ∈ H := ⟨g, hg, h.2⟩
    intro e
    rw [e] at hD
    exact h.1.ne' hD
  have hd : ¬ Dense (H : Set ℝ) := by
    have hcl : IsClosed (range (fun Q => rotate Q y)) :=
      (isCompact_range (by fun_prop)).isClosed
    intro hd
    have he : F t y ∈ range (fun Q => rotate Q y) := by
      refine closure_minimal ?_ (hcl.preimage hy.continuous_F) (hd t)
      rintro s ⟨Q, _, h⟩
      exact ⟨Q, h.symm⟩
    obtain ⟨Q, he⟩ := he
    exact ht Q he.symm
  obtain ⟨d, hd⟩ := not_not.mp (mt (H.dense_of_no_min hbot) hd)
  refine ⟨d, hd.1.2, fun t => ?_⟩
  rw [AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.cyclic_of_min hd]
  rfl

variable [SpectrumTheory]

theorem analytic_extension (hy : y ∈ P.poses) :
    ∃ f : (R3 →L[ℝ] R3) × ℝ → E, AnalyticAt ℝ f (1, 0) ∧
      ∀ᶠ p : O3 × ℝ in 𝓝 (1, 0), f (O3.op p.1, p.2) = rotate p.1 (F p.2 y) := by
  obtain ⟨_, _, hr, _⟩ := (P.returning hy).exists_return
  obtain ⟨a, ha, h⟩ := SpectrumTheory.orbit_analytic hy hr
  refine ⟨_, ((BoundedContinuousFunction.evalCLM ℝ (0 : ℤ)).analyticAt _).comp ha, ?_⟩
  filter_upwards [h] with p hp
  specialize hp 0
  rw [zpow_zero, inv_one, one_mul, mul_one] at hp
  exact hp

/-- Orbit chart before restricting phase. -/
def full (y : E) (x : R3 × ℝ) :=
  rotate (expRot x.1) (F x.2 y)

/-- Joint orbit analyticity, when the starting pose also varies
(in chart coordinates). -/
theorem full_family (hy : y ∈ P.poses) :
    AnalyticAt ℝ (fun p : (R3 × ℝ) × (R3 × ℝ) => full (full y p.1) p.2) 0 := by
  obtain ⟨f, hf, he⟩ := analytic_extension hy
  let g (p : (R3 × ℝ) × (R3 × ℝ)) :=
    (expRot p.2.1 * expRot p.1.1, p.1.2 + p.2.2)
  have ha : AnalyticAt ℝ (fun p => (O3.op (g p).1, (g p).2)) 0 := by
    simp only [g, map_mul]
    have a (x) : AnalyticAt ℝ (fun p : R3 × ℝ => O3.op (expRot p.1)) x :=
      contDiff_expRot.contDiffAt.analyticAt.comp analyticAt_fst
    exact (((a _).comp analyticAt_snd).mul ((a _).comp analyticAt_fst)).prod
      ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.comp analyticAt_snd))
  apply (hf.comp_of_eq ha (by simp [g])).congr
  have h : Tendsto g (𝓝 0) (𝓝 (1, 0)) := by
    have : Continuous g := by unfold g; fun_prop
    simpa [g] using this.tendsto 0
  filter_upwards [h.eventually he] with p hp
  rw [Function.comp_apply, hp]
  have hy := P.returning hy
  simp only [g, full, (hy.shift _).F_rotate, rotate_rotate, hy.F_add]

theorem full_analytic (hy : y ∈ P.poses) : AnalyticAt ℝ (full y) 0 := by
  have h : AnalyticAt ℝ (full (full y 0)) 0 :=
    (full_family hy).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  rwa [show full y 0 = y by simp [full]] at h

/-- Kernel of orbit differential gives infinitesimal stabilizers.
Written as shifts realized by rotations. -/
theorem kernel (hy : y ∈ P.poses) {v : R3 × ℝ}
    (hv : fderiv ℝ (full y) 0 v = 0) (t : ℝ) :
    F (t * v.2) y = rotate (expRot (-(t • v.1))) y := by
  have hy' := P.returning hy
  suffices h : ∀ w, fderiv ℝ (full y) 0 w = 0 → F w.2 y = rotate (expRot (-w.1)) y from
    h (t • v) (by rw [map_smul, hv, smul_zero])
  intro w hw
  wlog h : 0 ≤ w.2 generalizing w
  · have e := this (-w) (by rw [map_neg, hw, neg_zero]) (by simpa using (not_le.mp h).le)
    change F (-w.2) y = rotate (expRot (- -w.1)) y at e
    apply (rotate_bijective (expRot (- -w.1))).1
    rw [← hy'.F_rotate, ← e, hy'.F_F_neg, expRot_neg, rotate_inv_rotate]
  have e : full y ((1 : ℝ) • w) = full y 0 := by
    refine propagate (convex_Ici (0 : ℝ)) (by simp) (full_analytic hy).differentiableAt
      hw ?_ 1 (by simp)
    intro t ht
    refine ⟨rotate (expRot (t • w.1)) ∘ F (t * w.2), ?_, ?_⟩
    · have : full y 0 = y := by simp [full]
      rw [this]
      exact (rotate _).differentiableAt.comp y
        (hy'.regular _ (mul_nonneg ht h)).analyticAt.differentiableAt
    · filter_upwards with u
      simp only [full, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Function.comp_apply]
      rw [(hy'.shift _).F_rotate, add_mul, hy'.F_add, rotate_rotate, add_comm, expRot_smul_add]
  simp [full] at e
  apply (rotate_bijective (expRot w.1)).1
  rw [e, expRot_neg, rotate_rotate_inv]

def includePhase (P : ProfileClass) : P.Model →L[ℝ] R3 × ℝ :=
  (ContinuousLinearMap.id ..).prodMap P.phase.subtypeL

public theorem orbit_family (hy : y ∈ P.poses) :
    AnalyticAt ℝ (fun p : P.Model × P.Model => P.orbit (P.orbit y p.1) p.2) 0 := by
  let i := (includePhase P).prodMap (includePhase P)
  exact (full_family hy).comp_of_eq (i.analyticAt _) (map_zero _)

public theorem orbit_analytic (hy : y ∈ P.poses) : AnalyticAt ℝ (P.orbit y) 0 := by
  change AnalyticAt ℝ (full y ∘ includePhase P) 0
  exact (full_analytic hy).comp_of_eq ((includePhase P).analyticAt _) (map_zero _)

theorem derivative_orbit (hy : y ∈ P.poses) :
    fderiv ℝ (P.orbit y) 0 = fderiv ℝ (full y) 0 ∘L includePhase P := by
  change fderiv ℝ (full y ∘ includePhase P) 0 = _
  rw [fderiv_comp, map_zero, ContinuousLinearMap.fderiv]
  · rw [map_zero]
    exact (full_analytic hy).differentiableAt
  · exact (includePhase P).differentiableAt

omit [SpaceTheory] [FlowTheory] [SpectrumTheory] in
theorem phase_zero (hm : ¬ P.Moving) (b : P.phase) : (b : ℝ) = 0 := by
  have : (b : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := by
    rw [show (⊥ : Submodule ℝ ℝ) = P.phase by simp [ProfileClass.phase, hm]]
    exact b.property
  exact this

variable [RecognitionTheory]

public theorem immersion (hy : y ∈ P.poses) : Injective (fderiv ℝ (P.orbit y) 0) := by
  rw [injective_iff_map_eq_zero, derivative_orbit hy]
  rintro ⟨a, b⟩ h
  have hk : ∀ t, F (t * b) y = rotate (expRot (-(t • a))) y := kernel hy (v := (a, b)) h
  have hb : (b : ℝ) = 0 := by
    by_cases hm : P.Moving
    · obtain ⟨s, hs⟩ := (P.moving_iff hy).mp hm
      by_contra hb
      specialize hk (s / b)
      rw [div_mul_cancel₀ _ hb] at hk
      exact hs _ hk
    · exact phase_zero hm b
  refine Prod.ext ?_ (Subtype.ext hb)
  change a = 0
  by_contra ha
  obtain ⟨u, hu, he⟩ := exists_unit_dir a
  refine RecognitionTheory.axis (P.returning hy) hu (fun θ => ?_)
  have hk := hk (-(θ / ‖a‖))
  have eq : -(-(θ / ‖a‖) • a) = θ • u := by
    conv_lhs => arg 1; arg 2; rw [← he]
    rw [neg_smul, neg_neg, smul_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)]
  rw [hb, mul_zero, F_zero, eq, expRot_smul hu] at hk
  exact hk.symm

theorem left_inverse (hy : y ∈ P.poses) :
    ∃ c : E → P.Model, AnalyticAt ℝ c y ∧ ∀ᶠ x in 𝓝 0, c (P.orbit y x) = x := by
  simpa only [orbit_zero] using local_left_inverse (orbit_analytic hy) (immersion hy)

theorem finite_stabilizer (hy : y ∈ P.poses) : Set.Finite {Q : O3 | rotate Q y = y} := by
  obtain ⟨c, _, hc⟩ := left_inverse hy
  have hc0 : c y = 0 := by simpa only [orbit_zero] using hc.self_of_nhds
  have h : ∀ᶠ Q in 𝓝 (1 : O3), rotate Q y = y → Q = 1 := by
    rw [← map_nhds_expRot, eventually_map]
    have t : Tendsto (fun a => (a, (0 : P.phase))) (𝓝 (0 : R3)) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [t.eventually hc] with a ha h
    change c (rotate (expRot a) (F 0 y)) = (a, 0) at ha
    rw [F_zero, h, hc0] at ha
    have : a = 0 := congrArg Prod.fst ha.symm
    rw [this, expRot_zero]
  apply IsCompact.finite
  · exact (isClosed_eq (by fun_prop) continuous_const).isCompact
  rw [isDiscrete_iff_nhdsWithin]
  intro Q hQ
  refine le_antisymm (le_pure_iff.mpr ?_) (pure_le_nhdsWithin hQ)
  have t : Tendsto (fun R => Q⁻¹ * R) (𝓝 Q) (𝓝 1) := by
    rw [← inv_mul_cancel Q]
    exact tendsto_const_nhds.mul tendsto_id
  filter_upwards [mem_nhdsWithin_of_mem_nhds (t.eventually h), self_mem_nhdsWithin] with R h hR
  change rotate Q y = y at hQ
  change rotate R y = y at hR
  exact (inv_mul_eq_one.mp (h (by rw [← rotate_rotate, hR, ← hQ, rotate_inv_rotate, hQ]))).symm

/-- If not moving, the motion is literally a rigid rotation, represented
by a one-parameter subgroup (not just a choice of rotation at each time). -/
theorem rigid (hy : y ∈ P.poses) (hm : ¬ P.Moving) :
    ∃ a : R3, ∀ t, F t y = rotate (expRot (t • a)) y := by
  obtain ⟨c, ha, hc⟩ := left_inverse hy
  have hf0 : full y 0 = y := by simp [full]
  have hc0 : c y = 0 := by simpa only [orbit_zero] using hc.self_of_nhds
  let L := c ∘ full y
  have hL : DifferentiableAt ℝ L 0 :=
    (ha.comp_of_eq (full_analytic hy) hf0).differentiableAt
  have hL0 : L 0 = 0 := by simp [L, hf0, hc0]
  have fac : full y =ᶠ[𝓝 0] P.orbit y ∘ L := by
    have h : ∀ᶠ z in 𝓝[P.poses] y, z = P.orbit y (c z) := by
      rw [← map_nhds_orbit hy, eventually_map]
      exact hc.mono fun x hx => by rw [hx]
    have t : Tendsto (full y) (𝓝 0) (𝓝[P.poses] y) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [hf0] using (full_analytic hy).continuousAt.tendsto,
         Eventually.of_forall fun _ => P.rotate_mem (P.F_mem hy _) _⟩
    exact t.eventually h
  have df : fderiv ℝ (full y) 0 =
      fderiv ℝ (P.orbit y) 0 ∘L fderiv ℝ L 0 := by
    rw [fac.fderiv_eq, fderiv_comp _ _ hL, hL0]
    rw [hL0]
    exact (orbit_analytic hy).differentiableAt
  let x := fderiv ℝ L 0 (0, 1)
  have e : (0, 1) - includePhase P x = (-x.1, 1) := by
    change (0, 1) - (x.1, (x.2 : ℝ)) = _
    simp [phase_zero hm]
  have h : fderiv ℝ (full y) 0 (-x.1, 1) = 0 := by
    rw [← e, map_sub, sub_eq_zero]
    rw [derivative_orbit hy] at df
    exact DFunLike.congr_fun df _
  exact ⟨x.1, fun t => by simpa using kernel hy h t⟩

end Orbit

/-!
## Uniform pose estimates

Complete the geometric part of Lemma 7.4 and give some quantitative
corollaries used e.g. for Corollary 7.9.

We exploit homogeneity to get uniform radii and estimates:
transport by rotations and bounded forward times
(affecting coordinates by `Ad`, an isometry).
Thus we can invert orbit charts on uniform neighborhoods.
Likewise, poses respond Lipschitzly to rotations and shifts;
and by shifting a pair of poses expressed in one chart,
we find that the invariant pose distance is actually Lipschitz
with respect to the ambient distance.
-/

theorem cutoff (K M : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ {x y : ℝ}, 0 ≤ x → y ≤ M → (x < r → y ≤ K * x) → y ≤ C * x := by
  obtain ⟨C, hC⟩ := exists_gt (max 0 (max K (M/r)))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ hr] at hC
  refine ⟨C, hC.1, fun {x y} hx hy h => ?_⟩
  rcases lt_or_ge x r with hxr | hxr
  · exact (h hxr).trans (mul_le_mul_of_nonneg_right hC.2.1.le hx)
  · exact hy.trans (hC.2.2.le.trans (mul_le_mul_of_nonneg_left hxr hC.1.le))

theorem continuous_left_inv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} (hs : IsCompact s) {f : X → Y} (hf : ContinuousOn f s)
    {g : Y → X} (hg : LeftInvOn g f s) : ContinuousOn g (f '' s) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨_, ((hs.inter_right ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed,
    Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨h, x, hx, rfl⟩
    have hx' : x ∈ t := by simpa [hg hx] using h
    exact ⟨⟨x, ⟨hx, hx'⟩, rfl⟩, x, hx, rfl⟩
  · rintro _ ⟨⟨x, ⟨hx, hx'⟩, rfl⟩, h⟩
    exact ⟨by simpa [hg hx], h⟩

theorem rotation_bound :
    ∃ C > 0, ∀ a, dist (expRot a) 1 ≤ C * ‖a‖ := by
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := O3)).isBounded
  obtain ⟨K, hK⟩ := ((contDiff_expRot (n := 1)).differentiable (by simp) 0).isBigO_sub.bound
  obtain ⟨r, hr, hK⟩ := Metric.eventually_nhds_iff.mp hK
  obtain ⟨C, hC, h⟩ := cutoff K M hr
  refine ⟨C, hC, fun a => h (norm_nonneg _) (hM trivial trivial) (fun ha => ?_)⟩
  simpa [O3.dist_eq] using hK (y := a) (by simpa)

variable [SpaceTheory] [FlowTheory] {y : E}

/-- Transport poses to one another by rotations and bounded forward
times; uniformly Lipschitz. -/
theorem transport (P : ProfileClass) :
    ∃ C > 0, ∀ y ∈ P.poses, ∀ z ∈ P.poses,
      ∃ Q, ∃ s ≥ (0 : ℝ), rotate Q (F s y) = z ∧
      ∀ x ∈ P.poses, dist (rotate Q (F s x)) z ≤ C * dist x y := by
  obtain ⟨D, hD, hd⟩ := P.uniform_period
  obtain ⟨K, h⟩ := P.uniform_F hD.le
  obtain ⟨C, hC⟩ := exists_gt (K : ℝ)
  refine ⟨C, K.coe_nonneg.trans_lt hC, fun y hy z hz => ?_⟩
  obtain ⟨_, hr⟩ := hd y hy
  obtain ⟨Q, s, hs, rfl⟩ := P.relate_period hy hr hz
  refine ⟨Q, s, hs.1, rfl, fun x hx => ?_⟩
  rw [dist_rotate]
  exact ((h s hs).dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right hC.le dist_nonneg)

variable [SpectrumTheory]

theorem radial {P : ProfileClass} (hy : y ∈ P.poses) :
    ∃ C > 0, ∀ Q t, dist (rotate Q (F t y)) y ≤ C * (dist Q 1 + |t|) := by
  obtain ⟨f, hf, h⟩ := analytic_extension hy
  obtain ⟨K, t, ht, hK⟩ := hf.contDiffAt.exists_lipschitzOnWith
  have h0 : f (1, 0) = y := by simpa using h.self_of_nhds
  have hp : Tendsto (fun p : O3 × ℝ => (O3.op p.1, p.2)) (𝓝 (1, 0)) (𝓝 (1, 0)) := by
    simpa using ((O3.continuous_op.comp continuous_fst).prodMk continuous_snd).tendsto
      (1, (0 : ℝ))
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp (h.and (hp.eventually ht))
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp P.compact.isBounded
  obtain ⟨C, hC, hc⟩ := cutoff K M hr
  refine ⟨C, hC, fun Q s => hc (by positivity)
    (hM (P.rotate_mem (P.F_mem hy _) _) hy) (fun hs => ?_)⟩
  have d : dist (Q, s) (1, 0) ≤ dist Q 1 + |s| := by simp [Prod.dist_eq]
  obtain ⟨he, ht'⟩ := he (d.trans_lt hs)
  have e := hK.dist_le_mul _ ht' _ (mem_of_mem_nhds ht)
  rw [he, h0] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simpa only [Prod.dist_eq, O3.dist_eq, dist_eq_norm, map_one] using! d

theorem orbit_lip (P : ProfileClass) :
    ∃ C > 0, ∀ y ∈ P.poses, ∀ Q t, dist (rotate Q (F t y)) y ≤ C * (dist Q 1 + |t|) := by
  obtain ⟨y, hy⟩ := P.nonempty
  obtain ⟨C, hC, hc⟩ := radial hy
  obtain ⟨L, hL, h⟩ := transport P
  refine ⟨L * C, mul_pos hL hC, fun z hz Q t => ?_⟩
  obtain ⟨R, s, _, rfl, h⟩ := h y hy z hz
  have h := h _ (P.rotate_mem (P.F_mem hy t) (R⁻¹ * (Q * R)))
  have hy := P.returning hy
  rw [(hy.shift s).F_rotate, rotate_rotate, mul_assoc]
  rw [(hy.shift t).F_rotate, rotate_rotate, mul_inv_cancel_left, ← hy.F_add,
    add_comm, hy.F_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
  have he : dist (R⁻¹ * (Q * R)) 1 = dist Q 1 := by
    rw [← dist_mul_left R, mul_inv_cancel_left, mul_one]
    simpa using dist_mul_right Q 1 R
  simpa only [he] using hc (R⁻¹ * (Q * R)) t

variable [RecognitionTheory]

/-- Transport analytic left inverses; radius does not change. -/
theorem coord_spec (P : ProfileClass) :
    (∀ y ∈ P.poses, AnalyticAt ℝ (P.coord y) y) ∧
    ∃ r > 0, ∀ y ∈ P.poses, ∀ x, ‖x‖ < r → P.coord y (P.orbit y x) = x := by
  let p (c : E → E → P.Model) :=
    (∀ y ∈ P.poses, AnalyticAt ℝ (c y) y) ∧
    ∃ r > 0, ∀ y ∈ P.poses, ∀ x, ‖x‖ < r → c y (P.orbit y x) = x
  refine Classical.epsilon_spec (p := p) ?_
  obtain ⟨z, hz⟩ := P.nonempty
  obtain ⟨c, hz', hc⟩ := left_inverse hz
  obtain ⟨r, hr, hc⟩ := Metric.eventually_nhds_iff.mp hc
  obtain ⟨_, _, h⟩ := transport P
  have haux (y) (hy : y ∈ P.poses) :
      ∃ g : E → P.Model, AnalyticAt ℝ g y ∧ ∀ x, ‖x‖ < r → g (P.orbit y x) = x := by
    obtain ⟨Q, s, hs, e, _⟩ := h y hy z hz
    have a := hz'.comp_of_eq
      (((rotate Q).analyticAt _).comp ((P.returning hy).regular _ hs).analyticAt) e
    refine ⟨_, ((Ad P Q).symm.analyticAt _).comp a, fun x hx => ?_⟩
    simp only [Function.comp_apply]
    rw [F_orbit hy, rotate_orbit (P.F_mem hy _), e, hc (by simpa),
      LinearIsometryEquiv.symm_apply_apply]
  choose! g hg hg' using haux
  exact ⟨g, hg, r, hr, hg'⟩

/-- Small, controlled lifts, uniformly for nearby pairs. -/
theorem lift_near (P : ProfileClass) :
    ∃ r > 0, ∃ C > 0, ∀ y ∈ P.poses, ∀ z ∈ P.poses,
      dist z y < r → ∃ x, P.orbit y x = z ∧ ‖x‖ ≤ C * dist z y := by
  obtain ⟨w, hw⟩ := P.nonempty
  obtain ⟨c, ha, hc⟩ := left_inverse hw
  have hc0 : c w = 0 := by simpa [orbit_zero] using hc.self_of_nhds
  obtain ⟨K, hK, hk⟩ := ha.differentiableAt.isBigO_sub.exists_pos
  have h : ∀ᶠ z in 𝓝[P.poses] w, P.orbit w (c z) = z := by
    rw [← map_nhds_orbit hw, eventually_map]
    exact hc.mono fun x hx => by rw [hx]
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp h).and hk.bound)
  obtain ⟨L, hL, hl⟩ := transport P
  refine ⟨r/L, by positivity, K*L, by positivity, fun y hy z hz hd => ?_⟩
  obtain ⟨Q, s, _, e, hq⟩ := hl y hy w hw
  let u := rotate Q (F s z)
  have hd' : dist u w < r := (hq z hz).trans_lt ((lt_div_iff₀' hL).mp hd)
  have h₁ := (h hd').1 (P.rotate_mem (P.F_mem hz _) _)
  have h₂ : ‖c u‖ ≤ K * dist u w := by
    rw [dist_eq_norm, ← sub_zero (c u), ← hc0]
    exact (h hd').2
  refine ⟨(Ad P Q).symm (c u), ?_, ?_⟩
  · have h : F s (P.orbit y ((Ad P Q).symm (c u))) = F s z := by
      apply (rotate_bijective Q).1
      rw [F_orbit hy, rotate_orbit (P.F_mem hy _), e,
        LinearIsometryEquiv.apply_symm_apply]
      exact h₁
    have h' := congrArg (F (-s)) h
    rwa [(P.returning (orbit_mem hy _)).F_neg_F, (P.returning hz).F_neg_F] at h'
  · rw [LinearIsometryEquiv.norm_map, mul_assoc]
    exact h₂.trans (mul_le_mul_of_nonneg_left (hq z hz) hK.le)

theorem poseDist_lip (P : ProfileClass) :
    ∃ C > 0, ∀ y ∈ P.poses, ∀ z ∈ P.poses, poseDist y z ≤ C * dist y z := by
  obtain ⟨r, hr, K, hK, h⟩ := lift_near P
  obtain ⟨L, hL, hl⟩ := orbit_lip P
  obtain ⟨D, hD, hd⟩ := rotation_bound
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp P.compact.isBounded
  obtain ⟨C, hC, hc⟩ := cutoff (L * ((D+1) * K)) M hr
  refine ⟨C, hC, fun y hy z hz => poseDist_le (fun s => ?_)⟩
  refine hc dist_nonneg (hM (P.F_mem hy s) (P.F_mem hz s)) (fun hnear => ?_)
  obtain ⟨x, rfl, hx⟩ := h z hz y hy hnear
  rw [F_orbit hz, ProfileClass.orbit, mul_assoc]
  refine (hl _ (P.F_mem hz _) _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [add_mul, one_mul]
  exact add_le_add ((hd _).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le x) hD.le)) (norm_snd_le x)

public theorem pose_geometry : PoseGeometry where
  orbit_zero _ := orbit_zero _ _
  orbit_mem := orbit_mem
  orbit_analytic := orbit_analytic
  coord_analytic := (coord_spec _).1 _
  continuous_orbit := continuous_orbit
  F_orbit := F_orbit
  orbit_lip := orbit_lip
  poseDist_lip := poseDist_lip
  finite_stabilizer := finite_stabilizer
  periods := periods
  rigid := rigid
  charts P := by
    obtain ⟨r, hr, h⟩ := (coord_spec P).2
    obtain ⟨s, hs, C, hC, hloc⟩ := lift_near P
    obtain ⟨δ, hδ, hδ'⟩ := exists_between
      (lt_min hr (lt_min hs (div_pos (half_pos hr) hC)))
    obtain ⟨hδr, hδ'⟩ := lt_min_iff.mp hδ'
    obtain ⟨hδs, hδc⟩ := lt_min_iff.mp hδ'
    have aux (y) (hy : y ∈ P.poses) (z) (hz : z ∈ P.poses) (hd : dist y z < δ) :
        P.orbit y (P.coord y z) = z ∧ ‖P.coord y z‖ ≤ r/2 := by
      rw [dist_comm] at hd
      obtain ⟨x, rfl, hx⟩ := hloc y hy z hz (hd.trans hδs)
      have hxr := hx.trans_lt ((lt_div_iff₀' hC).mp (hd.trans hδc))
      rw [h y hy x (hxr.trans (half_lt_self hr))]
      exact ⟨rfl, hxr.le⟩
    refine ⟨δ, hδ, fun y hy x hx => h y hy x (hx.trans hδr),
      fun y hy z hz hd => (aux y hy z hz hd).1, ?_⟩
    let K := P.poses ×ˢ Metric.closedBall (0 : P.Model) (r/2)
    have left : LeftInvOn (fun p => (p.1, P.coord p.1 p.2))
        (fun p => (p.1, P.orbit p.1 p.2)) K := by
      rintro ⟨y, x⟩ ⟨hy, hx⟩
      have hx : ‖x‖ ≤ r/2 := by simpa using hx
      exact Prod.ext rfl (h y hy x (hx.trans_lt (half_lt_self hr)))
    have kc : IsCompact K := P.compact.prod (isCompact_closedBall ..)
    have cont : ContinuousOn (uncurry P.orbit) K :=
      (continuous_orbit P).mono fun _ hp => ⟨hp.1, trivial⟩
    refine (continuous_left_inv kc (continuousOn_fst.prodMk cont) left).snd.mono ?_
    rintro ⟨y, z⟩ ⟨⟨hy, hz⟩, hd⟩
    obtain ⟨e, b⟩ := aux y hy z hz hd
    exact ⟨(y, P.coord y z), ⟨hy, by simpa⟩, Prod.ext rfl e⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
