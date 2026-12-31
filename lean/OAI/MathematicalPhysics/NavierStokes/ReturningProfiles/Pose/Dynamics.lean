module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose.Geometry
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TangentDynamics
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingTheory

/-!
# Expanding and neutral directions

Paper V, Lemma 7.4 (dynamics) and contribution to Lemma 7.6.
Two families intertwine with the return in a simple way.
* `nudge`: translating along the physical ancient trajectory.
  The coordinates get stretched.
* `P.orbit`: moving along the pose manifold.
  The coordinates transform by `Ad`, an isometry.

Both have full rank by propagating kernels along forward
evolution. Spectral splitting keeps their tangent directions
independent (also after projecting to the nondecaying directions).
-/

open OAI.Analysis
open VectorCalculus
open scoped NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Function Filter Topology Set
open Real (exp)
open Spectral

section Stretch

/-- Rescale event parameters and rotate. -/
def stretch (D : ℝ) (Q : O3) : ℝ × R3 →L[ℝ] ℝ × R3 :=
  (exp (2 * D) • ContinuousLinearMap.id ℝ ℝ).prodMap (exp D • O3.op Q)

theorem stretch_apply (D : ℝ) (Q : O3) (a) :
    stretch D Q a = (exp (2 * D) * a.1, exp D • Q a.2) := rfl

theorem stretch_inv (D : ℝ) (Q : O3) (a) :
    stretch D Q (stretch (-D) Q⁻¹ a) = a := by
  simp [stretch_apply, smul_smul, Real.exp_neg]

theorem stretch_injective (D : ℝ) (Q : O3) : Injective (stretch D Q) := by
  have h (a) : stretch (-D) Q⁻¹ (stretch D Q a) = a := by
    simpa using stretch_inv (-D) Q⁻¹ a
  exact LeftInverse.injective h

theorem stretch_nonpos {D : ℝ} (hD : D ≤ 0) (Q : O3) (a) :
    ‖stretch D Q a‖ ≤ ‖a‖ * exp D := by
  rw [mul_comm, stretch_apply, norm_prod_le_iff]
  simp only [norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    LinearIsometryEquiv.norm_map]
  exact ⟨mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (norm_fst_le a)
    (norm_nonneg _) (by positivity), mul_le_mul_of_nonneg_left (norm_snd_le a) (by positivity)⟩

end Stretch

section Nudge

variable [SpaceTheory] [FlowTheory] {y : E} {D : ℝ}

omit [FlowTheory] in
theorem nudge_zero (hy : IsReturning y) : nudge y 0 = y := by
  simpa [nudge] using slice_centered hy

theorem nudge_add (hy : IsReturning y) (a b : ℝ × R3) (hb : 0 ≤ b.1)
    (h : a.1 + b.1 < 1/2) :
    translate b.2 (S b.1 (nudge y a)) = nudge y (a + b) := by
  unfold nudge
  rw [S_slice hy hb (by linarith), translate_slice]
  simp only [Prod.fst_add, Prod.snd_add, neg_add, sub_eq_add_neg, add_assoc]

theorem nudge_scale (hy : IsReturning y) (a : ℝ × R3)
    (h : a.1 + elapsed D < 1/2) (Q : O3) :
    rotate Q (dilate (exp (-D)) (nudge y (a.1 + elapsed D, a.2))) =
      nudge (rotate Q (F D y)) (stretch D Q a) := by
  simp only [nudge, stretch_apply]
  have h := sub_pos.mpr h
  rw [dilate_slice hy h _ (Real.exp_pos _), Real.log_exp, neg_neg,
    rotate_slice (hy.shift _) (div_pos h (by positivity)),
    Real.exp_neg, inv_inv, smul_neg, map_neg, map_smul]
  congr 2
  rw [elapsed, Real.exp_neg, two_mul, Real.exp_add]
  field_simp
  ring

/-- Closed return applied to the perturbed slice. -/
theorem nudge_return (hy : IsReturning y) (hD : 0 ≤ D) (g : O3) :
    closedReturn D g ∘ nudge y =ᶠ[𝓝 0]
      nudge (closedReturn D g y) ∘ stretch D g⁻¹ := by
  have h : ∀ᶠ a : ℝ × R3 in 𝓝 0, a.1 + elapsed D < 1/2 :=
    (continuous_fst.add continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using elapsed_lt_half D))
  filter_upwards [h] with a ha
  have e := nudge_add hy a (elapsed D, 0) (elapsed_nonneg.mpr hD) ha
  have e : S (elapsed D) (nudge y a) = nudge y (a.1 + elapsed D, a.2) := by
    rcases a with ⟨t, z⟩; simpa using e
  simp only [Function.comp_apply, closedReturn]
  rw [F_of_nonneg hD, e, nudge_scale hy _ ha]

/-- Varying the settings in a zoom about the ancient slice. -/
theorem zoom_nudge (hD : 0 < D) :
    ∀ᶠ a : ℝ × R3 in 𝓝 0, ∀ y, IsReturning y →
      zoom D y (a.1 + 1/2) a.2 = nudge (F D y) (stretch D 1 a) := by
  have h : ∀ᶠ a : ℝ × R3 in 𝓝 0, a.1 + elapsed D ∈ Ioo 0 (1/2) :=
    (continuous_fst.add continuous_const).continuousAt.eventually
      (Ioo_mem_nhds (by simpa) (by simpa using elapsed_lt_half D))
  filter_upwards [h] with a ha y hy
  have e := nudge_add hy 0 (a.1 + elapsed D, a.2) ha.1.le (by simpa using ha.2)
  rw [nudge_zero hy, zero_add] at e
  rw [zoom, add_sub_assoc, ← elapsed, e]
  simpa using nudge_scale hy a ha.2 1

end Nudge

section Family

variable [SpaceTheory] [FlowTheory] {P : ProfileClass} {y : E}

/-- Chart-wise joint analyticity gives continuous dependence
of derivatives across poses. -/
theorem jet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hy : y ∈ P.poses) {f : E → X → E}
    (h : AnalyticAt ℝ (uncurry (f ∘ P.orbit y)) 0) :
    AnalyticAt ℝ (f y) 0 ∧ ContinuousWithinAt (fun z => fderiv ℝ (f z) 0) P.poses y := by
  constructor
  · have a : AnalyticAt ℝ (f (P.orbit y 0)) 0 :=
      h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    rwa [orbit_zero] at a
  · have d : ContinuousAt (fun x => fderiv ℝ (f (P.orbit y x)) 0) 0 :=
      (h.contDiffAt.fderiv (m := ⊤) contDiffAt_const le_top).continuousAt
    rw [ContinuousWithinAt, ← map_nhds_orbit hy, tendsto_map'_iff]
    rw [ContinuousAt, orbit_zero] at d
    exact d

variable [SpectrumTheory]

/-- For analyticity, express nudges via zooms from the pose
one scale-time unit earlier. -/
theorem nudge_jet (hy : y ∈ P.poses) :
    AnalyticAt ℝ (nudge y) 0 ∧ ContinuousWithinAt eventVec P.poses y := by
  apply jet hy
  let z := F (-1) y
  have hz : z ∈ P.poses := P.F_mem hy _
  let s := stretch (-1) 1
  have hs : AnalyticAt ℝ (s ∘ Prod.snd) (0 : P.Model × (ℝ × R3)) :=
    (s.analyticAt _).comp analyticAt_snd
  have a : AnalyticAt ℝ
      (fun p => (P.orbit z p.1, (s p.2).1 + 1/2, (s p.2).2))
      (0 : P.Model × (ℝ × R3)) :=
    ((orbit_analytic hz).comp_of_eq analyticAt_fst rfl).prod
      (((analyticAt_fst.comp hs).add analyticAt_const).prod (analyticAt_snd.comp hs))
  have b := analyticAt_zoom 0 (elapsed_pos.mpr zero_lt_one)
    ((P.returning hz).regular 1 zero_le_one).2
  apply (b.comp_of_eq a (by simp [orbit_zero])).congr
  have t : Tendsto (s ∘ Prod.snd) (𝓝 (0 : P.Model × (ℝ × R3))) (𝓝 0) := by
    simpa using hs.continuousAt.tendsto
  filter_upwards [t.eventually (zoom_nudge zero_lt_one)] with p hp
  have he := hp _ (P.returning (orbit_mem hz p.1))
  have e : stretch 1 1 ((s ∘ Prod.snd) p) = p.2 := by simpa [s] using stretch_inv 1 1 p.2
  rw [F_orbit hz, show F 1 z = y from (P.returning hy).F_F_neg 1, e] at he
  exact he

end Family

section Kernel

variable [SpaceTheory] [FlowTheory] [RecognitionTheory] {y : E}

theorem nudge_fixed (hy : IsReturning y) {a : ℝ × R3} (ha : a.1 < 1/2)
    (h : nudge y a = nudge y 0) : a = 0 := by
  have ht : Tracks (nudge y a) (1/2 - a.1, -a.2, y) := tracks_slice (sub_pos.mpr ha) hy
  rw [h, nudge_zero hy] at ht
  have e := Tracks.unique ht hy.tracks
  simp at e
  exact Prod.ext e.1 e.2

variable [SpectrumTheory] {P : ProfileClass}

/-- Independence of the four event directions. As in the orbit
argument, we propagate a zero derivative forward to get constancy.
Here that is impossible by uniqueness of the event. -/
theorem event_injective (hy : y ∈ P.poses) : Injective (eventVec y) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  wlog h : 0 ≤ a.1 generalizing a
  · exact neg_eq_zero.mp (this (-a) (by rw [map_neg, ha, neg_zero])
      (by simpa using (not_le.mp h).le))
  obtain ⟨t, ht, ht'⟩ := exists_between
    (div_pos (show (0 : ℝ) < 1/2 by norm_num) (show 0 < a.1+1 by positivity))
  have ht' : t * a.1 < 1/2 := by
    rw [lt_div_iff₀ (by positivity)] at ht'
    linarith
  have hy' := P.returning hy
  refine (smul_eq_zero.mp (nudge_fixed hy' (a := t • a) ht' ?_)).resolve_left ht.ne'
  refine propagate (convex_Icc (0 : ℝ) t) (left_mem_Icc.mpr ht.le)
    (nudge_jet hy).1.differentiableAt ha ?_ t (right_mem_Icc.mpr ht.le)
  intro s hs
  let b := s • a
  have hb : b.1 < 1/2 := (mul_le_mul_of_nonneg_right hs.2 h).trans_lt ht'
  refine ⟨translate b.2 ∘ S b.1, ?_, ?_⟩
  · rw [nudge_zero hy']
    have hl := hy'.tracks.existsUntil
    have hl := (EReal.coe_lt_coe_iff.mpr hb).trans_le hl
    exact (translate _).differentiableAt.comp y (FlowTheory.analytic_S hl).differentiableAt
  · have e : ∀ᶠ u in 𝓝 0, u * a.1 + b.1 < 1/2 :=
      ((continuous_id.mul continuous_const).add continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using hb))
    filter_upwards [e] with u hu
    rw [add_smul]
    exact (nudge_add hy' _ b (mul_nonneg hs.1 h) hu).symm

end Kernel

section Intertwining

variable [SpaceTheory] [FlowTheory] {P : ProfileClass} {y : E} {D : ℝ}

theorem closed_mem (hy : y ∈ P.poses) (D g) : closedReturn D g y ∈ P.poses :=
  P.rotate_mem (P.F_mem hy _) _

/-- Differentiate an equivariance relation. -/
theorem intertwine (hy : y ∈ P.poses) (hD : 0 ≤ D) (g : O3)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : E → X → E) (h0 : f y 0 = y)
    (hf : ∀ {z}, z ∈ P.poses → AnalyticAt ℝ (f z) 0)
    (A : X →L[ℝ] X) (he : closedReturn D g ∘ f y =ᶠ[𝓝 0] f (closedReturn D g y) ∘ A)
    (x) :
    monodromy y D g (fderiv ℝ (f y) 0 x) =
      fderiv ℝ (f (closedReturn D g y)) 0 (A x) := by
  have hc : DifferentiableAt ℝ (closedReturn D g) y :=
    (rotate g⁻¹).differentiableAt.comp y
      ((P.returning hy).regular _ hD).analyticAt.differentiableAt
  have eq := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ _ (hf hy).differentiableAt, h0,
    fderiv_comp _ _ A.differentiableAt, map_zero, A.fderiv] at eq
  · exact DFunLike.congr_fun eq x
  · rw [map_zero]; exact (hf (closed_mem hy D g)).differentiableAt
  · rwa [h0]

variable [SpectrumTheory]

theorem expanding (hy : y ∈ P.poses) (hD : 0 ≤ D) (g : O3) (a) :
    monodromy y D g (eventVec y a) =
      eventVec (closedReturn D g y) (stretch D g⁻¹ a) :=
  intertwine hy hD g nudge (nudge_zero (P.returning hy)) (fun hz => (nudge_jet hz).1)
    (stretch D g⁻¹) (nudge_return (P.returning hy) hD g) a

theorem neutral (hy : y ∈ P.poses) (hD : 0 ≤ D) (g : O3) (x) :
    monodromy y D g (P.poseVec y x) =
      P.poseVec (closedReturn D g y) (Ad P g⁻¹ x) := by
  refine intertwine hy hD g P.orbit (orbit_zero ..) orbit_analytic
    (Ad P g⁻¹).toContinuousLinearMap ?_ x
  filter_upwards with u
  simp only [closedReturn, Function.comp_apply]
  rw [F_orbit hy, rotate_orbit (P.F_mem hy _)]
  rfl

end Intertwining

section Linear

variable {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {M : X →L[ℝ] X}

/-- Intertwining an expanding band puts it in the high spectral
subspace: it has prehistories decaying exponentially. -/
theorem expanding_high (d : Split M .plus) {i : A →L[ℝ] X}
    (e : A → A) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (he : ∀ a, ‖e a‖ ≤ ‖a‖ * r) (h : ∀ a, M (i (e a)) = i a)
    (a : A) : i a ∈ d.Z := by
  refine d.mem_Z_iff.mpr ⟨fun n => i (e^[n] a), ?_, ?_⟩
  · refine Slow.bound (f := fun n => e^[n] a) ?_ (norm_nonneg i) (fun _ => i.le_opNorm _)
    refine ⟨_, hr.1, hr.2, _, norm_nonneg a, ?_⟩
    intro n
    dsimp only
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ, ← mul_assoc]
      exact (he _).trans (mul_le_mul_of_nonneg_right ih hr.1.le)
  · intro n
    dsimp only
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, iterate_succ_apply', h, ih]

/-- Two bands of directions. Those indexed by A are in the expanding
space. Those indexed by B are neutral, by exact intertwining with
an isometry. They are independent, preserved by the high spectral
projection, and count towards the corresponding spectral dimensions. -/
theorem bands (d : Split M .all) (p : Split M .plus)
    {i : A →L[ℝ] X} {j : B →L[ℝ] X} (hi : Injective i) (hj : Injective j)
    (high : ∀ a, i a ∈ p.Z) (e : B ≃ₗᵢ[ℝ] B) (he : ∀ b, M (j b) = j (e b)) :
    Module.finrank ℝ A ≤ p.rank ∧ p.rank + Module.finrank ℝ B ≤ d.rank ∧
    Injective (fun ab : A × B => d.proj (i ab.1 - j ab.2)) := by
  have iter n b : (M ^ n) (j b) = j ((e ^ (n : ℕ)) b) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, he, pow_succ']; rfl
  have mem b : j b ∈ d.Z := by
    refine d.mem_Z_iff.mpr ⟨fun n => j ((e ^ n).symm b), ?_, by simp [iter]⟩
    refine Slow.of_bounded (C := ‖j‖ * ‖b‖) (fun n => (j.le_opNorm _).trans ?_)
    simp
  have low b : p.P (j b) = 0 := by
    refine p.mem_S.mp (p.mem_S_iff.mpr ?_)
    refine Slow.of_bounded (C := ‖j‖ * ‖b‖) ?_
    intro n
    rw [iter]
    exact (j.le_opNorm _).trans (by simp)
  let I := i.toLinearMap.codRestrict p.Z high
  have hI : Injective I := fun _ _ h => hi (congrArg Subtype.val h)
  -- Inject the whole expanding space together with the neutral directions.
  let K : p.Z × B →ₗ[ℝ] d.Z :=
    d.proj.toLinearMap ∘ₗ (p.Z.subtype ∘ₗ LinearMap.fst .. - j.toLinearMap ∘ₗ LinearMap.snd ..)
  have hK : Injective K := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨z, b⟩ h
    have h : d.P ((z : X) - j b) = 0 := congrArg Subtype.val h
    rw [d.mem_Z.mp (d.Z.sub_mem (d.nested p z.property) (mem b)), sub_eq_zero] at h
    have hz : (z : X) = 0 := by rw [← p.mem_Z.mp z.property, h, low]
    have hb : b = 0 := hj (by rw [← h, hz, map_zero])
    exact Prod.ext (Subtype.ext hz) hb
  refine ⟨LinearMap.finrank_le_finrank_of_injective hI, ?_, hK.comp (hI.prodMap injective_id)⟩
  simpa only [Split.rank, Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hK

end Linear

variable [SpaceTheory] [FlowTheory] [SpectrumTheory] [RecognitionTheory]
  {P : ProfileClass} {y : E} {D : ℝ} {g : O3}

theorem projected (hy : y ∈ P.poses) (hr : Returns y D g)
    (d : Split (monodromy y D g) .all) :
    (4 ≤ P.Nplus ∧ P.Nplus + P.b ≤ P.N) ∧
    Injective (fun a : (ℝ × R3) × P.Model => d.proj (eventVec y a.1 - P.poseVec y a.2)) := by
  have hy0 : closedReturn D g y = y := by rw [closedReturn, hr.2, rotate_inv_rotate]
  obtain ⟨p⟩ := SpectrumTheory.split hy hr .plus
  have hD := hr.1
  have high : ∀ a, eventVec y a ∈ p.Z := by
    refine expanding_high p (stretch (-D) g⁻¹⁻¹)
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hD)⟩
      (stretch_nonpos (neg_nonpos.mpr hD.le) _) (fun a => ?_)
    rw [expanding hy hD.le, stretch_inv, hy0]
  have ineut : Injective (P.poseVec y) := immersion hy
  have h := bands d p (event_injective hy) ineut high (Ad P g⁻¹)
    (fun x => by rw [neutral hy hD.le, hy0])
  have rank : Module.finrank ℝ (ℝ × R3) = 4 := by
    simp [R3, VectorCalculus.V]
  rw [SpectrumTheory.rank hy hr d, SpectrumTheory.rank hy hr p, rank, P.finrank_model,
    ← and_assoc] at h
  exact h

theorem independent (hy : y ∈ P.poses) :
    (4 ≤ P.Nplus ∧ P.Nplus + P.b ≤ P.N) ∧
    Injective (fun a : (ℝ × R3) × P.Model => eventVec y a.1 - P.poseVec y a.2) := by
  obtain ⟨_, _, hr, _⟩ := (P.returning hy).exists_return
  obtain ⟨d⟩ := SpectrumTheory.split hy hr .all
  obtain ⟨h, hi⟩ := projected hy hr d
  exact ⟨h, fun _ _ e => hi (congrArg d.proj e)⟩

theorem bounds (P : ProfileClass) : 4 ≤ P.Nplus ∧ P.Nplus + P.b ≤ P.N := by
  obtain ⟨_, hy⟩ := P.nonempty
  exact (independent hy).1

open ContinuousLinearMap (fst snd)

/-- The derivative in settings is the projected difference
of a stretched event vector and a pose tangent vector. -/
theorem fit (hy : y ∈ P.poses) (hr : Returns (F 1 y) D g)
    (d : Split (monodromy (F 1 y) D g) .all) :
    Injective fun b : ℝ × R3 × P.Model => d.proj (
      fderiv ℝ (fun a : ℝ × R3 × P.Model => zoom 1 y a.1 a.2.1) (1/2, 0, 0) b -
      fderiv ℝ (fun a : ℝ × R3 × P.Model => P.orbit (F 1 y) a.2.2) (1/2, 0, 0) b) := by
  let z := F 1 y
  have hz : z ∈ P.poses := P.F_mem hy _
  let A : ℝ × R3 × P.Model →L[ℝ] ℝ × R3 :=
    (fst ..).prod (fst .. ∘L snd ..)
  let B : ℝ × R3 × P.Model →L[ℝ] P.Model := snd .. ∘L snd ..
  let C := stretch 1 1 ∘L A
  let c : ℝ × R3 × P.Model := (1/2, 0, 0)
  let Z (a : ℝ × R3 × P.Model) := zoom 1 y a.1 a.2.1
  have hZ : (fun a => Z (a + c)) =ᶠ[𝓝 0] nudge z ∘ C := by
    have t : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous.tendsto 0
    filter_upwards [t.eventually (zoom_nudge zero_lt_one)] with a ha
    change zoom _ _ _ (a.2.1 + 0) = _
    rw [add_zero]
    exact ha y (P.returning hy)
  have hi : Injective (fun a => (C a, B a)) :=
    ((stretch_injective 1 1).prodMap injective_id).comp
      (Equiv.prodAssoc ℝ R3 P.Model).symm.injective
  have hinj := (projected hz hr d).2.comp hi
  change Injective (fun b => d.proj (fderiv ℝ Z c b - fderiv ℝ (P.orbit z ∘ B) c b))
  have dZ := hZ.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right, zero_add] at dZ
  rw [dZ, fderiv_comp _ _ C.differentiableAt, fderiv_comp _ _ B.differentiableAt,
    map_zero, C.fderiv, B.fderiv]
  · exact hinj
  · exact (orbit_analytic hz).differentiableAt
  · rw [map_zero]; exact (nudge_jet hz).1.differentiableAt

public theorem tangent_dynamics : TangentDynamics where
  nudge_analytic hy := (nudge_jet hy).1
  continuous_event _ _ hy := (nudge_jet hy).2
  continuous_pose P _ hy := (jet hy (f := P.orbit) (orbit_family hy)).2
  independent hy := (independent hy).2
  expanding hy _ hD := expanding hy hD
  neutral hy _ hD := neutral hy hD
  Nplus_bound P := (bounds P).1
  N_bound P := (bounds P).2
  injective_fit hy _ _ hr := fit hy hr

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
