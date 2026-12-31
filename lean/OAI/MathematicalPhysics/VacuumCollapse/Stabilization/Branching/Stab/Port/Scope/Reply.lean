module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Extinct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Parameters
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.FrontSeal
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Port responses and darkness

See Hi1-2, Hj1. We now have the macro response theory and the
microlocal estimates on the testers. Here we:

* realize the sending responses (Hi);
* prove the identities for both sides (`ReplyAPI`);
* prepare the shade equations (`DawnAPI`).

The persistence proof (to be able to take differences)
will come separately.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr SmoothBranching.Bichar MeasureTheory Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped SmoothBranching.FastInstances.Normed

namespace SendFast

scoped instance : FiniteDimensional ℝ (V 4) := by infer_instance
scoped instance : BorelSpace (V 4) := by infer_instance
scoped instance : FiniteDimensional ℝ Sky := by infer_instance
scoped instance : BorelSpace Sky := by infer_instance
scoped instance : FiniteDimensional ℝ (Sky × ℝ) := by infer_instance
scoped instance : BorelSpace (Sky × ℝ) := by infer_instance
scoped instance : FiniteDimensional ℝ (Ten ℝ) := by infer_instance
scoped instance : Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure (V 4)) := by infer_instance

scoped instance : Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure Sky) :=
  Measure.prod.instIsAddHaarMeasure _ _

scoped instance : Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure (Sky × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

end SendFast

open scoped SendFast

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}
variable {z : Sky} {x q : V 4} {s t r : ℝ} {v : V n}

/-!
## Outgoing response (Hi)

We follow a ray out to the far side of the horizon. Along such a
segment we pull back and integrate the adjoint field, with weight.
Any bad covector coming from that field is (up to a multiple) a
wave covector that does not escape. So it cannot annihilate our
segment. The integral can therefore only have wavefront contributions
from the initial endpoint, in fact horizontal null ones (and again
non-escaping).

We glue these distributions on the sending region.
-/

section Response

lemma sm_clm_comp {E F D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {u : E → D →L[ℝ] ℝ} {v : E → F →L[ℝ] D} {x}
    (p : Sm u x) (q : Sm v x) : Sm (fun z => (u z).comp (v z)) x :=
  (p.and q).mono fun _ h => h.1.clm_comp h.2

lemma left_coprod {ξ : Sky →L[ℝ] ℝ} (h : ξ ≠ 0) (η : ℝ →L[ℝ] ℝ) :
    ξ.coprod η ≠ 0 :=
  fun e => h (DFunLike.ext _ _ fun a => by simpa using DFunLike.congr_fun e (a, 0))

lemma right_coprod {η : ℝ →L[ℝ] ℝ} (ne : η ≠ 0) :
    (0 : Sky →L[ℝ] ℝ).coprod η ≠ 0 :=
  fun e => ne (by ext; simpa using DFunLike.congr_fun e (0, 1))

lemma transverse_submersion {E F D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {u : Sq (F → D)} {f : E → F} {x}
    (g : Sm f x) (s : Function.Surjective (fderiv ℝ f x)) (w : Weak u (f x)) :
    Transverse u f x :=
  ⟨g, w, fun _ ne h => False.elim (ne (by
    ext y
    obtain ⟨v, rfl⟩ := s y
    exact DFunLike.congr_fun h v))⟩

section
variable [Cal.SiteCore] [Tracks] [Cusp.Engine]

/-- The scopes we use here. -/
structure Terminal (b : Scope e n) : Prop extends b.Stand where
  wavefront : b.Wavefront
end

/-! ### Segment geometry -/

abbrev Leg (b : Scope e n) (z : Sky) (s : ℝ) := b.Segment z (z.t+s)

lemma send_escape (hz : z ∈ b.send) : b.Escapes z := by
  obtain ⟨_, t, ht, l, f⟩ := hz
  exact ⟨t, ht, l.mono (fun _ g => g.2), f⟩

lemma send_punctured (hz : z ∈ b.send) : z.1 ∈ b.punctured :=
  (send_iff.mp hz).choose_spec.2.1.start.1

lemma Zones.leg (p : b.Zones) (hz : z ∈ b.region .send) : ∃ s, b.Leg z s := by
  obtain ⟨t, h⟩ := p.segment hz.1 hz.2
  exact ⟨t-z.t, by rwa [Leg, add_sub_cancel]⟩

lemma Zones.leg_O (p : b.Zones) (hz : z ∈ b.O) : ∃ s, b.Leg z s :=
  p.leg ⟨p.O_send hz, p.inside_heart (p.patch_inside hz.1)⟩

lemma Zones.leg_cases (p : b.Zones) (hz : z ∈ b.send) :
    (∃ s, b.Leg z s) ∨ z.1 ∈ b.exterior :=
  or_iff_not_imp_right.mpr fun h =>
    p.leg ⟨hz, by simpa [exterior_eq] using h, send_punctured hz⟩

namespace Leg

variable (l : b.Leg z s)
include l

lemma positive : 0 ≤ s := le_of_lt (by simpa using l.pos)

lemma left : 0 ∈ Icc 0 s := left_mem_Icc.mpr l.positive
lemma right : s ∈ Icc 0 s := right_mem_Icc.mpr l.positive

lemma stays (p : b.Zones) : ∀ᶠ w in 𝓝 z, b.Leg w s :=
  (continuousAt_id.prodMk (Sky.continuous_t.continuousAt.add continuousAt_const)).eventually
    (p.segment_open l)

variable (ht : t ∈ Icc 0 s)
include ht

omit l in
lemma time_mem : z.t + t ∈ Icc z.t (z.t+s) :=
  ⟨le_add_of_nonneg_right ht.1, by gcongr; exact ht.2⟩

lemma sends : z.advance b.g t ∈ b.send :=
  l.send_along (time_mem ht)

lemma passes : z.ThroughTo b.g b.warm (z.t+t) :=
  l.warm.sub (Icc_subset_uIcc (time_mem ht))

lemma lives : z.LivesFor b.g t := (l.passes ht).livesTo

lemma hot : b.path z t ∈ b.warm := (l.passes ht).finish

lemma regular : Regular b.g (b.path z t) :=
  (l.passes ht).livesTo.finish.1

lemma advance :
    Sm (fun u : Sky × ℝ => u.1.advance b.g u.2) (z, t) :=
  (l.lives ht).sm fun _ hr =>
    (l.hot (by rw [uIcc_of_le ht.1] at hr; exact ⟨hr.1, hr.2.trans ht.2⟩)).2.2.1

lemma sm :
    Sm (Function.uncurry b.path) (z, t) :=
  (Sm.comp (.of_forall (fun _ => contDiffAt_fst)) (l.advance ht))

lemma sm_slice : Sm (b.path z) t :=
  Sm.comp (f := fun r => (z, r)) (l.sm ht) (.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id)

lemma velocity : deriv (b.path z) t = ((z.advance b.g t).rayGen b.g).1 :=
  HasDerivAt.deriv (l.lives ht).deriv.fst

lemma row_d (w) :
    fderiv ℝ (Function.uncurry b.path) (z, t) (w, 0) =
      fderiv ℝ (fun y => b.path y t) z w :=
  DFunLike.congr_fun (fderiv_slice1 (l.sm ht).diff).symm w

lemma column_d :
    fderiv ℝ (Function.uncurry b.path) (z, t) (0, 1) = deriv (b.path z) t :=
  DFunLike.congr_fun (fderiv_slice2 (l.sm ht).diff).symm 1

omit ht in
lemma start_d (w) :
    fderiv ℝ (Function.uncurry b.path) (z, 0) (w, 0) = w.1 := by
  have eq : (fun y => b.path y 0) = Prod.fst := funext fun y => by simp [path]
  rw [l.row_d l.left, eq, fderiv_fst]; rfl

lemma surj_row :
    Function.Surjective (fderiv ℝ (fun y => b.path y t) z) := by
  have d := (l.lives ht).diff.hasFDerivAt.fst
  rw [show (fun y => b.path y t) = fun y => (y.advance b.g t).1 from rfl, d.fderiv]
  exact Prod.fst_surjective.comp (l.lives ht).surjective

lemma surj : Function.Surjective (fderiv ℝ (Function.uncurry b.path) (z, t)) :=
  fun x => by
    obtain ⟨w, rfl⟩ := l.surj_row ht x
    exact ⟨_, l.row_d ht w⟩

end Leg

lemma Trapped.not_patch (h : b.Trapped x q) (p : b.Zones) : ¬ b.Patch x := by
  obtain ⟨y, rfl, n, _, e⟩ := h
  exact fun w => e (p.patch_escapes w n)

lemma Trapped.not_exterior (h : b.Trapped x q) (m : x ∈ room) (g : Regular b.g x) :
    x ∉ b.exterior := by
  obtain ⟨y, rfl, n, _, e⟩ := h
  exact fun w => e ⟨_, le_rfl, Sky.throughTo_self g n m, by rw [Sky.atTime_self]; exact w⟩

lemma Trapped.null (h : b.Trapped x q) (g : Sliced (b.g x)) :
    bil (b.g x)⁻¹ q q = 0 := by
  obtain ⟨y, rfl, n, ⟨r, rfl⟩, _⟩ := h
  rw [bil_smul_left, bil_smul_right, (Sky.cov_wav g n).null, mul_zero, mul_zero]

lemma Trapped.dot (h : b.Trapped z.1 q) (p : b.Zones) (hz : z ∈ b.send)
    (g : Sliced (b.g z.1)) (nz : q ≠ 0) :
    q ⬝ᵥ (z.rayGen b.g).1 ≠ 0 := by
  obtain ⟨y, eq, n, ⟨r, rfl⟩, e⟩ := h
  have nr : r ≠ 0 := fun he => nz (by rw [he, zero_smul])
  rw [smul_dotProduct, smul_eq_mul, Sky.cov, eq, Sky.fst_rayGen]
  refine mul_ne_zero nr (fun d => ?_)
  obtain ⟨c, hc, t⟩ := align_cov g n hz.1 d
  have : y = z.dilate c := Prod.ext eq t
  subst y
  exact e (send_escape (p.send.dilate hz hc))

lemma Leg.no_end (l : b.Leg z s) : ¬ b.Trapped (b.path z s) q := fun h =>
  h.not_exterior (l.hot l.right).2.1 (l.regular l.right) l.outside

lemma Leg.no_normal (l : b.Leg z s) (p : b.Zones) (ht : t ∈ Icc 0 s) (ne : q ≠ 0)
    (dot : dotDual q (deriv (b.path z) t) = 0) : ¬ b.Trapped (b.path z t) q := by
  rw [l.velocity ht] at dot
  exact fun h => h.dot p (l.sends ht) (l.regular ht).sliced ne dot

lemma Leg.no_edge (l : b.Leg z s) (p : b.Zones) (hz : b.Patch z.1)
    (ht : t ∈ frontier (Icc 0 s)) : ¬ b.Trapped (b.path z t) q := by
  rw [frontier_Icc l.positive] at ht
  rcases ht with rfl | hr
  · simpa [path] using show ¬ b.Trapped z.1 q from fun h => h.not_patch p hz
  · subst_vars
    exact l.no_end

variable [Cal.SiteCore] [Tracks] [Cusp.Engine]

lemma Leg.shoots [Calculus] (l : b.Leg z s) (p : b.Terminal) (hz : b.Patch z.1) (v) :
    Shoots (Icc 0 s) (b.testerB v) (b.path z) := by
  refine ⟨isCompact_Icc, fun _ => l.sm_slice, fun _ _ => (p.rep_B v).weak _, fun t ht ξ ne g => ?_⟩
  obtain ⟨q, rfl⟩ := dotDual.surjective ξ
  have nq := ne_zero_of_map ne
  exact p.wavefront.B v (l.hot ht) nq (g.elim (l.no_normal p.geom ht nq) (l.no_edge p.geom hz))

/-! ### Integration -/

/-- Optical source at a point; its pull along the flow is
the integrand defining the outgoing response. -/
def offer (b : Scope e n) (v : V n) : Sq (Sky → ℝ) :=
  fun z => Sky.src b.g z ⬝ᵥ b.hSend v z.1

def rateCard (b : Scope e n) (z : Sky) : Ten ℝ →L[ℝ] ℝ :=
  (dotDual (Sky.src b.g z)).comp (b.post z.1)

abbrev drift (b : Scope e n) (w : Sky × ℝ) :=
  w.1.advance b.g w.2

abbrev sendRate (b : Scope e n) (v : V n) : Sq (Sky × ℝ → ℝ) :=
  b.offer v ∘ b.drift

abbrev rawSend (b : Scope e n) (v : V n) (s : ℝ) : Sq (Sky → ℝ) :=
  avg (Icc 0 s) (b.sendRate v)

namespace Leg

variable (l : b.Leg z s) (p : b.Terminal) (ht : t ∈ Icc 0 s)
include l p ht

lemma rate_sm : Sm (b.rateCard ∘ b.drift) (z, t) := by
  have g := l.hot ht
  have r := l.sends ht
  have src := Sky.sm_src (z := b.drift (z, t)) g.2.2.1 (l.regular ht).sliced_near r.1
  have post := p.post_sm g
  apply Sm.comp _ (l.advance ht)
  exact (sm_clm_comp (src.clm dotDual.toContinuousLinearMap)
    (post.comp (f := Prod.fst) (.of_forall fun _ => contDiffAt_fst)) :)

variable [Calculus]

lemma transverse (v) : Transverse (b.testerB v) (Function.uncurry b.path) (z, t) :=
  transverse_submersion (l.sm ht) (l.surj ht) ((p.rep_B v).weak _)

lemma weak_rate (v) : Weak (b.sendRate v) (z, t) :=
  ((l.transverse p ht v).pull_weak.clm_apply (l.rate_sm p ht) :)

lemma rate_zero (h : b.path z t ∈ b.exterior) (v) :
    b.sendRate v =ᵈ[(z, t)] 0 := by
  rw [exterior_eq] at h
  have s := (l.transverse p ht v).pull_same
    (transverse_submersion (l.sm ht) (l.surj ht) .zero) ((p.rep_B v).exterior h)
  apply Same.trans (s.clm_apply (l.rate_sm p ht) :)
  exact Same.of_forall fun _ => map_zero _

/-- To have a bad covector it must pull through the path to a trapped covector. -/
lemma rf_rate (v) {ξ : Sky × ℝ →L[ℝ] ℝ} (ne : ξ ≠ 0)
    (free : ∀ q, q ≠ 0 → (∀ w,
      dotDual q (fderiv ℝ (Function.uncurry b.path) (z, t) w) = ξ w) → ¬ b.Trapped (b.path z t) q) :
    RF (b.sendRate v) (z, t) ξ := by
  refine (((l.transverse p ht v).pull_rf ne ?_).clm_apply (l.rate_sm p ht) :)
  intro η hη
  obtain ⟨q, rfl⟩ := dotDual.surjective η
  have nq : q ≠ 0 := fun e => ne (by rw [← hη, e]; simp)
  exact p.wavefront.B v (l.hot ht) nq (free _ nq (DFunLike.congr_fun hη))

lemma vertical_rate (v) (η : ℝ →L[ℝ] ℝ) (ne : η ≠ 0) :
    RF (b.sendRate v) (z, t) ((0 : Sky →L[ℝ] ℝ).coprod η) := by
  apply l.rf_rate p ht
  · exact right_coprod ne
  intro q nq eq
  exfalso
  apply nq
  apply dotDual.injective
  ext x
  obtain ⟨w, rfl⟩ := l.surj_row ht x
  rw [← l.row_d ht, eq]; simp

lemma horizon_rate (v) (ξ : Sky →L[ℝ] ℝ) (ne : ξ ≠ 0) :
    RF (b.sendRate v) (z, t) (ξ.coprod 0) := by
  apply l.rf_rate p ht
  · exact left_coprod ne _
  intro q nq eq
  exact l.no_normal p.geom ht nq (by rw [← l.column_d ht, eq]; simp)

omit ht

lemma average (v) {K : Set ℝ} (c : IsCompact K) (h : K ⊆ Icc 0 s) :
    Averageable (b.sendRate v) K z :=
  ⟨c, fun _ g => l.weak_rate p (h g) v,
    fun _ g => l.vertical_rate p (h (c.isClosed.frontier_subset g)) v⟩

lemma weak_raw (v) : Weak (b.rawSend v s) z :=
  (l.average p v isCompact_Icc Subset.rfl).avg_weak

/-- Averaging leaves only the possible initial-endpoint wavefront. -/
lemma rf_raw (v) (ξ : Sky →L[ℝ] ℝ) (ne : ξ ≠ 0)
    (free : ∀ q, (∀ w, ξ w = q ⬝ᵥ w.1) → ¬ b.Trapped z.1 q) :
    RF (b.rawSend v s) z ξ := by
  refine (l.average p v isCompact_Icc Subset.rfl).avg_rf ne
    (fun _ h => l.horizon_rate p h v ξ ne) (fun t h η => ?_)
  apply l.rf_rate p (isClosed_Icc.frontier_subset h)
  · exact left_coprod ne _
  rw [frontier_Icc l.positive] at h
  intro q _ eq
  rcases h with rfl | rfl
  · simp only [path, add_zero, Sky.atTime_self]
    apply free
    intro w
    have d := eq (w, 0)
    rw [l.start_d] at d
    simpa using! d.symm
  · exact l.no_end

/-! ### Gluing -/

lemma avg_zero {K : Set ℝ} (c : IsCompact K) (h : K ⊆ Icc 0 s)
    (out : ∀ t ∈ K, b.path z t ∈ b.exterior) (v) :
    avg K (b.sendRate v) =ᵈ[z] 0 := by
  refine ((l.average p v c h).avg_same (v := 0)
    ⟨c, fun _ _ => .zero, fun _ _ η ne => RF.zero ?_⟩
    (fun t ht => l.rate_zero p (h ht) (out t ht) v)).trans ?_
  · exact right_coprod ne
  · exact Same.of_forall fun _ => integral_zero ..

lemma after (hr : r ∈ Icc 0 s) (h : b.path z r ∈ b.exterior) (v) :
    avg (Icc r s) (b.sendRate v) =ᵈ[z] 0 :=
  l.avg_zero p isCompact_Icc (Icc_subset_Icc_left hr.1) (fun _ ht =>
    p.hut.once (l.lives hr) (l.lives (Icc_subset_Icc_left hr.1 ht)) h
      (add_le_add (le_refl _) ht.1)) v

lemma all_out (h : z.1 ∈ b.exterior) (v) :
    b.rawSend v s =ᵈ[z] 0 :=
  l.after p l.left (by simpa [path]) v

lemma cont_rate (v) (t : ℝ) (ht : t ∈ Icc 0 s) [RIdx] :
    ContinuousAt (fun u => b.sendRate v (z, u)) t :=
  (l.weak_rate p ht v).reps.cd.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

lemma split (hr : r ∈ Icc 0 s) (v) [RIdx] :
    b.rawSend v s z = b.rawSend v r z + avg (Icc r s) (b.sendRate v) z := by
  have int {a d} (le : a ≤ d) (h : Icc a d ⊆ Icc 0 s) :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) le
      (fun t ht => (l.cont_rate p v t (h ht)).continuousWithinAt)
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (int hr.1 (Icc_subset_Icc_right hr.2))
    (int hr.2 (Icc_subset_Icc_left hr.1))
  rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.2,
    intervalIntegral.integral_of_le l.positive] at eq
  simpa only [← integral_Icc_eq_integral_Ioc] using! eq.symm

lemma trim (lr : b.Leg z r) (le : r ≤ s) (v) :
    b.rawSend v s =ᵈ[z] b.rawSend v r := by
  have hr := (show r ∈ Icc 0 s from ⟨lr.positive, le⟩)
  apply Same.trans (.of_eq ((l.stays p.geom).mono fun _ k => k.split p hr v))
  exact (Same.rfl.add (l.after p hr lr.outside v)).trans (.of_forall fun _ => add_zero _)

lemma coherent (lr : b.Leg z r) (v) : b.rawSend v s =ᵈ[z] b.rawSend v r :=
  (le_total r s).elim (fun le => l.trim p lr le v) (fun le => (lr.trim p l le v).symm)

end Leg

variable [Calculus]

namespace Terminal

variable (p : b.Terminal)
include p

def LocalRaw (b : Scope e n) (v : V n) (z : Sky) (f : Sq (Sky → ℝ)) : Prop :=
  (∀ s, b.Leg z s → f =ᵈ[z] b.rawSend v s) ∧ (z.1 ∈ b.exterior → f =ᵈ[z] 0)

lemma paste (hz : z ∈ b.send) (v) :
    ∃ f : Sq (Sky → ℝ), Weak f z ∧ ∀ᶠ w in 𝓝 z, LocalRaw b v w f := by
  rcases p.geom.leg_cases hz with ⟨s, l⟩ | out
  · exact ⟨_, l.weak_raw p v, (l.stays p.geom).mono fun _ k =>
      ⟨fun _ d => k.coherent p d v, fun h => k.all_out p h v⟩⟩
  exact ⟨_, Weak.zero,
    (continuousAt_fst.eventually (p.hut.exterior_open.eventually_mem out)).mono fun _ h =>
      ⟨fun _ k => (k.all_out p h v).symm, fun _ => Same.rfl⟩⟩

lemma may_send (v) : ∃ f : Sq (Sky → ℝ), b.Sends (b.hSend v) f := by
  let F : Sky → Sq (Sky → ℝ) := fun z =>
    Classical.epsilon (α := Sq (Sky → ℝ)) fun f => Weak f z ∧ ∀ᶠ w in 𝓝 z, LocalRaw b v w f
  have g {z} (hz : z ∈ b.send) : Weak (F z) z ∧ ∀ᶠ w in 𝓝 z, LocalRaw b v w (F z) :=
    Classical.epsilon_spec (p.paste hz v)
  obtain ⟨f, u⟩ := Calculus.glue p.geom.send.isOpen F (fun _ h => (g h).1) (fun z h => by
    filter_upwards [(g h).2, p.geom.send.isOpen.eventually_mem h] with w k hw
    have kw := (g hw).2.self_of_nhds
    rcases p.geom.leg_cases hw with ⟨_, l⟩ | out
    · exact (k.1 _ l).trans (kw.1 _ l).symm
    · exact (k.2 out).trans (kw.2 out).symm)
  refine ⟨f, fun z hz => ?_⟩
  obtain ⟨h, d⟩ := (g hz).2.self_of_nhds
  exact ⟨fun s k => (u _ hz).trans (h s k), fun q => (u _ hz).trans (d (by rwa [exterior_eq]))⟩

end Terminal

/-- Reading, before choosing representatives that are clean wherever possible. -/
def glued (b : Scope e n) (v : V n) : Sq (Sky → ℝ) :=
  Classical.epsilon (α := Sq (Sky → ℝ)) (b.Sends (b.hSend v))

lemma Terminal.glued_spec (p : b.Terminal) (v) : b.Sends (b.hSend v) (b.glued v) :=
  Classical.epsilon_spec (p.may_send v)

lemma Terminal.y_zero (p : b.Terminal) (hz : z ∈ b.send) (out : z.1 ∉ b.closedInside) (v) :
    b.ySend v =ᵈ[z] 0 := by
  have h := (p.glued_spec v _ hz).2 out
  exact (Calculus.reg_same h.weak_zero).trans h

namespace Leg

variable (l : b.Leg z s) (p : b.Terminal)
include l p

lemma glued_raw (v) : b.glued v =ᵈ[z] b.rawSend v s :=
  (p.glued_spec v _ l.send).1 s l

/-- Along a leg we can thus work with the convenient representatives `rawSend`. -/
lemma y_raw (v) : b.ySend v =ᵈ[z] b.rawSend v s :=
  have h := l.glued_raw p v
  (Calculus.reg_same (h.weak (l.weak_raw p v))).trans h

lemma y_weak (v) : Weak (b.ySend v) z :=
  (l.y_raw p v).weak (l.weak_raw p v)

lemma y_clear (v) (ξ : Sky →L[ℝ] ℝ) (ne : ξ ≠ 0)
    (free : ¬ ∃ q : V 4, bil (b.g z.1)⁻¹ q q = 0 ∧ ∀ w, ξ w = q ⬝ᵥ w.1) :
    RF (b.ySend v) z ξ :=
  Calculus.reg_rf ((l.glued_raw p v).clean
    (l.rf_raw p v ξ ne (fun _ g h =>
      free ⟨_, h.null l.warm.livesTo.start.1.sliced, g⟩)).clean)

variable (hz : b.Patch z.1)
include hz

lemma raw_patch (v) (ξ : Sky →L[ℝ] ℝ) (ne : ξ ≠ 0) :
    RF (b.rawSend v s) z ξ :=
  l.rf_raw p v ξ ne (fun _ _ h => h.not_patch p.geom hz)

lemma smooth_raw (v) : Smooth (b.rawSend v s) z :=
  Calculus.smooth_of_clean (l.weak_raw p v) (fun _ g => (l.raw_patch p hz v _ g).clean)

lemma y_smooth (v) : Smooth (b.ySend v) z :=
  (l.y_raw p v).smooth (l.smooth_raw p hz v)

lemma conv (v) : Conv (b.rawSend v s z) (value (b.ySend v) z) := by
  rw [(l.y_raw p v).value_congr (l.smooth_raw p hz v)]
  exact (Calculus.tends_of_rf (l.weak_raw p v) (l.raw_patch p hz v)).tendsto_apply tendsto_const_nhds

end Leg

end Response

/-!
## Emission identities

* Transport and Euler equations for the outgoing reading.
* At the patch, conversion into the tester line integral,
  leading to smoothness, covariance and homogeneity for the S map.
-/

section Emission

/-! ### Along rays -/

lemma slide_fee {f : ℝ → ℝ}
    (g : ∀ t ∈ uIcc 0 s, Sm f t) :
    HasDerivAt (fun r => ∫ t in r..(r+s), f t) (f s - f 0) (0 : ℝ) := by
  have c t ht := (g t ht).cd.continuousAt
  have m t (ht : t ∈ uIcc 0 s) : StronglyMeasurableAtFilter f (𝓝 t) MeasureTheory.volume := by
    obtain ⟨_, h, o, n⟩ := mem_nhds_iff.mp (g t ht).eventually
    exact ContinuousAt.stronglyMeasurableAtFilter o (fun _ e => (Sm.cd (h e)).continuousAt) _ n
  have d := intervalIntegral.integral_hasFDerivAt
    (ContinuousOn.intervalIntegrable (fun t h => (c t h).continuousWithinAt))
    (m _ left_mem_uIcc) (m _ right_mem_uIcc)
    (c _ left_mem_uIcc) (c _ right_mem_uIcc)
  rw [show (0, s) = (fun r : ℝ => (r, r+s)) 0 by simp] at d
  rw [← one_smul ℝ (f s), ← one_smul ℝ (f 0)]
  exact (d.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).add_const s)) :)

lemma read_direction {f : Sky → ℝ} {curve : ℝ → Sky} {w : Sky} {t d : ℝ}
    (path : HasDerivAt curve w t) (hit : curve t = z)
    (c : Sm f z) (der : HasDerivAt (f ∘ curve) d t) :
    fderiv ℝ f z w = d := by
  subst z
  exact (c.diff.hasFDerivAt.comp_hasDerivAt t path).unique der

lemma homogeneous_euler {f : Sky → ℝ} (g : Sm f z)
    (h : ∀ r : ℝ, 0 < r → f (z.dilate r) = r * f z) :
    Beat.euler f z = f z := by
  have d : HasDerivAt (fun r => z.dilate r) (0, z.2) (1:ℝ) :=
    (hasDerivAt_const _ z.1).prodMk (by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const z.2)
  have e : HasDerivAt (fun r => r * f z) (f z) (1 : ℝ) := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (f z)
  exact read_direction d (Prod.ext rfl (one_smul ℝ _)) g
    (e.congr_of_eventuallyEq (by filter_upwards [eventually_gt_nhds zero_lt_one] using h))

lemma same_direction {f g : Sq (Sky → ℝ)} {w : Sky → Sky}
    (h : f =ᵈ[z] g) (c : Reps g z) (v : Sm w z) :
    (fun x => fderiv ℝ f x (w x)) =ᵈ[z] (fun x => fderiv ℝ g x (w x)) :=
  ((h.fderiv c).clm_apply (v.clm (ContinuousLinearMap.apply ℝ ℝ)) :)

lemma Leg.dilate (l : b.Leg z s) (hr : 0 < r) : b.Leg (z.dilate r) s :=
  segment_iff.mpr ⟨l.pos, (Sky.throughTo_dilate hr).mpr l.warm, by
    rw [Sky.t_dilate, Sky.atTime_dilate hr]; exact l.outside⟩

lemma raw_dilate [Tracks] (b : Scope e n) (z : Sky) (v s) (hr : 0 < r) [RIdx] :
    b.rawSend v s (z.dilate r) = r * b.rawSend v s z := by
  unfold rawSend avg
  rw [← integral_const_mul]
  congr 1
  ext t
  simp only [sendRate, Function.comp_apply, drift, Sky.advance, Sky.t_dilate, Sky.atTime_dilate hr,
    offer, Sky.src_dilate hr, smul_dotProduct]
  rfl

lemma Leg.edge (l : b.Leg z s) : s ∈ frontier (Icc 0 s) := by
  rw [frontier_Icc l.positive]; simp

section

variable [Cal.SiteCore] [Tracks] [Cusp.Engine] [Calculus]

namespace Leg

variable (l : b.Leg z s) (p : b.Terminal)
include l p

lemma euler (v) : Beat.euler (b.ySend v) =ᵈ[z] b.ySend v := by
  apply (same_direction (w := fun x => (0, x.2)) (l.y_raw p v) (l.weak_raw p v).reps
    (.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_snd)).trans
  apply Same.trans _ (l.y_raw p v).symm
  refine Same.of_eq ((l.stays p.geom).mono fun y k _ => ?_)
  exact homogeneous_euler (k.weak_raw p v).reps.sm (fun _ h => b.raw_dilate _ _ _ h)

/-- Transport identity, at first including the far-end term (which will vanish). -/
lemma raw_transport (v) [RIdx] :
    Beat.along b.g (b.rawSend v s) z = b.sendRate v (z, s) - b.offer v z := by
  let curve := z.advance b.g
  have d : HasDerivAt curve (z.rayGen b.g) (0:ℝ) := by simpa using (l.lives l.left).deriv
  apply read_direction d Sky.advance_zero (l.weak_raw p v).reps.sm
  let f t := b.sendRate v (z, t)
  rw [show b.offer v z = f 0 by change _ = b.offer v (z.advance b.g 0); rw [Sky.advance_zero]]
  have smooth (t) (h : t ∈ uIcc 0 s) : Sm f t :=
    Sm.comp (f := fun u => (z, u))
      (l.weak_rate p (by rwa [uIcc_of_le l.positive] at h) v).reps.sm
      (.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id)
  apply (slide_fee smooth).congr_of_eventuallyEq
  have stays : ∀ᶠ r in 𝓝 (0:ℝ), b.Leg (curve r) s :=
    d.continuousAt.eventually (by simpa [curve] using l.stays p.geom)
  have lives : ∀ᶠ r in 𝓝 (0:ℝ), z.LivesFor b.g r :=
    (continuousAt_const.prodMk continuousAt_id).eventually (l.lives l.left).eventually
  filter_upwards [stays, lives] with r k h
  have turn := intervalIntegral.integral_comp_add_left (a := 0) (b := s) f r
  rw [add_zero, intervalIntegral.integral_of_le l.positive, ← integral_Icc_eq_integral_Ioc] at turn
  refine Eq.trans ?_ turn
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    congrArg (b.offer v) (h.comp (h.iff.mp (k.lives ht)))

lemma end_free (v) :
    (fun y => b.sendRate v (y, s)) =ᵈ[z] 0 := by
  have sm : Sm (fun y => (y, s)) z :=
    .of_forall fun _ => contDiffAt_id.prodMk contDiffAt_const
  apply Calculus.pull_same (f := fun y => (y, s)) (u := b.sendRate v) (v := 0)
  · refine ⟨sm, l.weak_rate p l.right v, ?_⟩
    rw [fderiv_slice]
    exact (l.average p v isCompact_Icc Subset.rfl).slice s l.edge
  · exact ⟨sm, .zero, fun _ h _ => RF.zero h⟩
  · exact l.rate_zero p l.right l.outside v

lemma transport (v) : Beat.along b.g (b.ySend v) =ᵈ[z] -b.offer v := by
  have g := Sky.sm_rayGen (z := z) l.warm.start.2.2.1 l.warm.livesTo.start.1.sliced_near l.ne
  apply (same_direction (l.y_raw p v) (l.weak_raw p v).reps g).trans
  refine Same.trans (Same.of_eq ((l.stays p.geom).mono fun _ k => k.raw_transport p v)) ?_
  exact ((l.end_free p v).sub Same.rfl).trans (.of_forall fun _ => zero_sub _)

lemma value_dilate (hz : b.Patch z.1) (v) (hr : 0 < r) :
    value (b.ySend v) (z.dilate r) = r * value (b.ySend v) z :=
  tendsto_nhds_unique ((l.dilate hr).conv p hz v)
    (((l.conv p hz v).tendsto.const_mul r).congr fun _ => (b.raw_dilate z v s hr).symm)

end Leg
end

/-! ### Emission formula -/

/-- Weight converting outgoing reading to emission. -/
def tax (z : Sky) := 2 * Real.exp (-2 * z.t)

lemma tax_sm : Sm tax z :=
  .of_forall fun _ => contDiffAt_const.mul (contDiffAt_const.mul Sky.cd_t.contDiffAt).exp

lemma tax_pos (z : Sky) : 0 < tax z := by unfold tax; positivity

open scoped Matrix

lemma weight_eq (b : Scope e n) (z t) :
    b.weight z t = tax z • b.rateCard (b.drift (z, t)) := by
  let x := b.drift (z, t)
  ext a
  change ((2*Real.exp (2 * (z.t+t) - 2*z.t)) • (b.transmit x.1 *ᵥ x.src b.g)) ⬝ᵥ a =
    tax z • (x.src b.g ⬝ᵥ (Real.exp (2*x.t) • ((b.transmit x.1)ᵀ *ᵥ a)))
  rw [smul_dotProduct, dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, smul_smul,
    tax, mul_assoc 2, ← Real.exp_add, show x.t = _ from Sky.t_advance]
  rw [sub_eq_neg_add, neg_mul]

variable [Cal.SiteCore] [Tracks] [Cusp.Engine]

lemma Leg.weight_sm (l : b.Leg z s) (p : b.Terminal) (ht : t ∈ Icc 0 s) :
    Sm (Function.uncurry b.weight) (z, t) := by
  rw [show Function.uncurry b.weight = _ from funext fun _ => b.weight_eq _ _]
  exact (tax_sm.comp (f := Prod.fst) (.of_forall fun _ => contDiffAt_fst)).smul (l.rate_sm p ht)

lemma Leg.weight_slice (l : b.Leg z s) (p : b.Terminal) (t) (ht : t ∈ Icc 0 s) :
    Sm (b.weight z) t :=
  (l.weight_sm p ht).comp (f := fun u => (z, u))
    (.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id)

def echoValue (b : Scope e n) (z : Sky) (v : V n) :=
  tax z * value (b.ySend v) z

variable [Calculus]

namespace Leg

variable (l : b.Leg z s) (p : b.Terminal) (hz : b.Patch z.1)
include l p hz

/-- The convenient representatives are in fact convergent even pointwise
here, by the representative-level wavefront bounds on them. This gives
the line identity for `echoValue`. Then the line calculus gives its linearity. -/
lemma emission (v) :
    Distr.line (Icc 0 s) (b.testerB v) (b.path z) (b.weight z) = b.echoValue z v :=
  Conv.sqlim_eq (((l.conv p hz v).tendsto.const_mul (tax z)).congr fun _ => by
    simp only [weight_eq, smul_apply, smul_eq_mul, integral_const_mul]
    rfl)

lemma echo_smul (c : ℝ) (v) :
    b.echoValue z (c • v) = c • b.echoValue z v := by
  have g := l.shoots p hz
  rw [← l.emission p hz, ← l.emission p hz, ← (g v).line_smul (l.weight_slice p)]
  exact (g _).line_same_aux ((g v).smulR _) (l.weight_slice p)
    (fun _ _ => p.B_smul _ _ _)

lemma echo_add (u v) :
    b.echoValue z (u + v) = b.echoValue z u + b.echoValue z v := by
  have g := l.shoots p hz
  apply sub_eq_iff_eq_add.mp
  rw [← l.emission p hz, ← l.emission p hz, ← l.emission p hz,
      ← (g _).line_sub (g _) (l.weight_slice p)]
  apply ((g _).sub (g _)).line_same_aux (g u) (l.weight_slice p)
  intro t _
  exact ((p.B_add u v _).sub Same.rfl).trans (.of_forall fun _ => add_sub_cancel_right ..)

lemma echo (v) : b.echoValue z v = b.S z ⬝ᵥ v := by
  let L : V n →ₗ[ℝ] ℝ := {
    toFun := b.echoValue z
    map_add' := l.echo_add p hz
    map_smul' := l.echo_smul p hz
  }
  obtain ⟨w, hw⟩ := dotDual.surjective L.toContinuousLinearMap
  have dot u : b.echoValue z u = w ⬝ᵥ u := DFunLike.congr_fun hw.symm u
  rw [dot, show b.S z = w from funext fun i => by simpa using! dot (Pi.single i 1)]

lemma S_sm : Sm b.S z :=
  .pi fun _ => tax_sm.smul (l.y_smooth p hz _).sm_value

lemma S_dilate (hr : 0 < r) : b.S (z.dilate r) = r • b.S z :=
  funext fun _ => by simp only [S, l.value_dilate p hz _ hr, Sky.t_dilate]; exact mul_left_comm ..

lemma line (v) :
    Distr.line (Icc 0 s) (b.testerB v) (b.path z) (b.weight z) = b.S z ⬝ᵥ v :=
  (l.emission p hz v).trans (l.echo p hz v)

end Leg

/-! ### Shift -/

section
omit [Cal.SiteCore] [Tracks] [Cusp.Engine]

/-- Move a constant displacement from path to tester. -/
lemma shoots_slide {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (MeasureTheory.volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s : Set ℝ} {r : ℝ → E} {a : E} {u : Sq (E → F)}
    (h : Shoots s u (fun t => r t + a)) (c : ∀ t ∈ s, Sm r t) :
    Shoots s (u ∘ (· + a)) r := by
  have d (x : E) : fderiv ℝ (· + a) x = .id ℝ _ :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const _).fderiv
  have trans t ht : Transverse u (· + a) (r t) :=
    transverse_submersion (.of_forall fun _ => contDiffAt_id.add contDiffAt_const)
      (by rw [d]; exact fun x => ⟨x, rfl⟩) (h.weak t ht)
  refine ⟨h.compact, c, fun _ g => (trans _ g).pull_weak, fun t g ξ ne cond =>
    (trans _ g).pull_rf ne (fun η e => ?_)⟩
  simp only [d, ContinuousLinearMap.comp_id] at e
  rw [e]
  exact h.rf t g _ ne (by simpa using cond)

omit [Calculus]

lemma Leg.strict (l : b.Leg z s) : 0 < s := by simpa using l.pos

lemma Leg.cut (l : b.Leg z s) (pos : 0 < t) (le : t ≤ s)
    (out : 0 < b.sheet.gap (b.path z t)) : b.Leg z t :=
  segment_iff.mpr ⟨by simpa, l.passes ⟨pos.le, le⟩, out⟩

end

namespace Terminal

variable (p : b.Terminal) (k : ℤ)
include p

section
omit [Calculus]

lemma shift_path (z : Sky) :
    b.path (z.shift (k*b.P)) = fun t => b.path z t + tx (k*b.P) 0 := by
  funext t
  rw [path, Sky.t_shift, add_right_comm, p.hut.shift_atTime]
  rfl

lemma shift_weight (z : Sky) :
    b.weight (z.shift (k*b.P)) = b.weight z := by
  have field (y : Sky) : b.τ.u.uncurry (y.shift (k*b.P)).1 = b.τ.u.uncurry y.1 :=
    p.per_uu k _
  funext t
  simp only [weight, emitCoef, Sky.t_shift, add_right_comm z.t (k*b.P) t, p.hut.shift_atTime,
    field, Sky.src_shift, p.hut.shift_g]
  rw [show 2 * (z.t+t+k*b.P) - 2 * (z.t+k*b.P) = 2 * (z.t+t) - 2 * z.t by ring]

/-- To compare shifts, cut both outgoing paths at the earlier stopping distance. -/
lemma common (hz : z ∈ b.O) : ∃ s, b.Leg z s ∧ b.Leg (z.shift (k*b.P)) s := by
  obtain ⟨s, l⟩ := p.geom.leg_O hz
  obtain ⟨t, r⟩ := p.geom.leg_O (p.geom.O.shift hz k)
  rcases le_total s t with le | le
  · refine ⟨s, l, r.cut l.strict le ?_⟩
    rw [p.shift_path, p.hut.shift_gap]
    exact l.outside
  · refine ⟨t, l.cut r.strict le ?_, r⟩
    have h : 0 < b.sheet.gap (b.path (z.shift (k*b.P)) t) := r.outside
    rwa [p.shift_path, p.hut.shift_gap] at h

end

lemma slide_line (hz : z ∈ b.O) {u v} (dual : ∀ a, (b.A ^ k) a ⬝ᵥ u = a ⬝ᵥ v) :
    b.S (z.shift (k*b.P)) ⬝ᵥ v = b.S z ⬝ᵥ u := by
  obtain ⟨s, l, r⟩ := p.common k hz
  have out := (p.geom.O.shift hz k).1
  rw [← r.line p out, p.shift_path, p.shift_weight, ← l.line p hz.1]
  have shot := r.shoots p out v
  rw [p.shift_path] at shot
  exact (shoots_slide shot (fun _ => l.sm_slice)).line_same_aux
    (l.shoots p hz.1 u) (l.weight_slice p) (fun _ _ => p.B_shift k dual _)

lemma S_shift (hz : z ∈ b.O) : b.S (z.shift (k*b.P)) = (b.A ^ (-k)) (b.S z) := by
  apply (b.A ^ k).injective
  rw [zpow_neg, ← LinearEquiv.mul_apply, mul_inv_cancel]
  apply dotDual.injective
  refine DFunLike.ext _ _ fun u => ?_
  let A := (b.A ^ k).toLinearMap.toContinuousLinearMap
  obtain ⟨v, h⟩ := dotDual.surjective ((dotDual u).comp A)
  have dual a : (b.A ^ k) a ⬝ᵥ u = a ⬝ᵥ v := by
    rw [dotProduct_comm, dotProduct_comm a]
    exact DFunLike.congr_fun h.symm a
  exact (dual _).trans (p.slide_line k hz dual)

end Terminal

end Emission

/-!
## Port responses: sky laws and linear testing

On the receive side C is smooth; on the send side S is smooth
on the patch. Thus on ordinary ports both are smooth. They have the
expected shift laws by mode covariance and the line formula, and
scale linearly along dilations.

A consequence: we have *subspaces* of darkness, invariant under the
appropriate return actions.
-/

section Darkness

/-! ### Linear tests -/

def Cam := Fin 3 × Fin 3 × Fin 3 × Fin 3

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def scan (c : Cam) (g : Met) (f : Sky → E) :=
  testSky g c.1 c.2.1 c.2.2.1 c.2.2.2 f

def skyRoot (g : Met) (z : Sky) := z.cov g 0

lemma dark_iff_scan {g : Met} {f : Sky → ℝ} :
    DarkAt g f z ↔ ∀ c, scan c g f z = 0 :=
  ⟨fun h _ => h .., fun h i j k l => h (i, j, k, l)⟩

variable {f f' : Sky → E}

lemma vert_congr (e : f =ᶠ[𝓝 z] f') (i) :
    vertical i f =ᶠ[𝓝 z] vertical i f' :=
  e.fderiv (𝕜 := ℝ) |>.mono fun _ h => DFunLike.congr_fun h _

lemma vh_congr (e : f =ᶠ[𝓝 z] f') (i j) :
    vh i j f z = vh i j f' z :=
  (vert_congr (vert_congr e _) _).eq_of_nhds

lemma scan_congr (e : f =ᶠ[𝓝 z] f') (c g) :
    scan c g f z = scan c g f' z := by
  simp only [scan, testSky, vh_congr e]

lemma vert_sm (h : Sm f z) (i) : Sm (vertical i f) z :=
  h.fderiv.clm_apply (.const _)

lemma vh_sm (h : Sm f z) (i j) : Sm (vh i j f) z :=
  vert_sm (vert_sm h _) _

lemma scan_sm {g} (q : Sm (skyRoot g) z) (h : Sm f z) (c) :
    Sm (scan c g f) z :=
  ((vh_sm q _ _).smul (vh_sm h _ _)).sub ((vh_sm q _ _).smul (vh_sm h _ _))

lemma vert_clm (h : Sm f z) (L : E →L[ℝ] F) (i) :
    vertical i (L ∘ f) =ᶠ[𝓝 z] L ∘ (vertical i f) :=
  h.eventually.mono fun _ a =>
    DFunLike.congr_fun (L.hasFDerivAt.comp _ a.diff.hasFDerivAt).fderiv _

lemma vh_clm (h : Sm f z) (L : E →L[ℝ] F) (i j) :
    vh i j (L ∘ f) z = L (vh i j f z) :=
  ((vert_congr (vert_clm h L _) _).trans (vert_clm (vert_sm h _) L _)).eq_of_nhds

lemma scan_clm (h : Sm f z) (L : E →L[ℝ] F) (c g) :
    scan c g (L ∘ f) z = L (scan c g f z) := by
  simp only [scan, testSky, vh_clm h, map_smul, map_sub]

lemma vert_shift (f : Sky → E) (s : ℝ) (i) :
    vertical i (f ∘ Sky.shift s) = vertical i f ∘ Sky.shift s := by
  rw [show Sky.shift s = (· + ((tx s 0), 0)) from funext fun _ => Prod.ext rfl (add_zero _).symm]
  exact funext fun _ => DFunLike.congr_fun (fderiv_comp_add_right _) _

lemma vh_shift (f : Sky → E) (s : ℝ) (i j) :
    vh i j (f ∘ Sky.shift s) z = vh i j f (z.shift s) := by
  rw [vh, vert_shift, vert_shift]; rfl

lemma scan_shift {g : Met} {s : ℝ} (gper : Bichar.shift s g = g) (f : Sky → E) (c) :
    scan c g (f ∘ Sky.shift s) z = scan c g f (z.shift s) := by
  have q (i j) : vh i j (skyRoot g) (z.shift s) = vh i j (skyRoot g) z := by
    rw [← vh_shift, show skyRoot g ∘ Sky.shift s = skyRoot g from funext fun _ => by
      simp only [Function.comp_apply, skyRoot, Sky.cov_shift, gper]]
  unfold skyRoot at q
  simp only [scan, testSky, vh_shift, q]

end

variable [Tracks]

/-- In either case evaluated with a dot product against the `v` in `Dark`. -/
def panel (b : Scope e n) : Side → Sky → V n
  | .receive => b.C
  | .send => b.S

def testTone (b : Scope e n) (side : Side) (v : V n) (z : Sky) : ℝ :=
  b.panel side z ⬝ᵥ v

def sweepRow (b : Scope e n) (side : Side) (c : Cam) :=
  scan c b.g (b.panel side)

variable {side : Side}

lemma dark_tone :
    b.Dark side v ↔ ∀ z ∈ b.O, DarkAt b.g (b.testTone side v) z := by
  cases side <;> rfl

lemma tone_scan (h : Sm (b.panel side) z) (c : Cam) (v) :
    scan c b.g (b.testTone side v) z = b.sweepRow side c z ⬝ᵥ v := by
  rw [show b.testTone side v = (dotDual v) ∘ b.panel side from funext fun _ => dotProduct_comm ..,
    scan_clm h, dotProduct_comm]
  rfl

lemma dark_shift_tone (d : b.Dark side v) {w} (gper : Bichar.shift s b.g = b.g)
    (g : ∀ z ∈ b.O, z.shift s ∈ b.O)
    (e : ∀ z ∈ b.O, b.testTone side w =ᶠ[𝓝 z] b.testTone side v ∘ Sky.shift s) :
    b.Dark side w := by
  refine dark_tone.mpr fun z hz => dark_iff_scan.mpr fun c => ?_
  rw [scan_congr (e z hz), scan_shift gper]
  exact dark_iff_scan.mp (dark_tone.mp d _ (g z hz)) _

namespace Terminal

variable [Cal.SiteCore] [Cusp.Engine] [Calculus]
variable (p : b.Terminal)
include p

lemma S_O (hz : z ∈ b.O) : Sm b.S z :=
  (p.geom.leg_O hz).choose_spec.S_sm p hz.1

lemma panel_sm (side : Side) (hz : z ∈ b.O) : Sm (b.panel side) z := by
  cases side
  · exact p.macros.C_sm (p.geom.O_recv hz)
  · exact p.S_O hz

lemma dark_rows :
    b.Dark side v ↔ ∀ z ∈ b.O, ∀ c, b.sweepRow side c z ⬝ᵥ v = 0 := by
  rw [dark_tone]
  refine forall₂_congr fun z hz => dark_iff_scan.trans (forall_congr' fun c => ?_)
  rw [tone_scan (p.panel_sm side hz)]

lemma dark_space :
    b.Dark side v ↔ v ∈ b.darkSpace side := by
  refine ⟨fun h => Submodule.subset_span h, fun h => p.dark_rows.mpr fun z hz c => ?_⟩
  let L := dotDual (b.sweepRow side c z)
  have sub : b.darkSpace side ≤ LinearMap.ker L.toLinearMap :=
    Submodule.span_le.mpr fun _ d => p.dark_rows.mp d z hz c
  exact sub h

omit [Calculus] in
lemma dark_translate (d : b.Dark side v) {w} (k : ℤ)
    (e : ∀ z ∈ b.O, b.testTone side w z = b.testTone side v (z.shift (k*b.P))) :
    b.Dark side w :=
  dark_shift_tone d (p.hut.shift_g k) (fun _ g => p.geom.O.shift g k)
    (fun _ g => (p.geom.O.isOpen.eventually_mem g).mono e)

lemma reply : b.Reply where
  C_sm := p.macros.C_sm
  C_shift := p.macros.C_shift
  C_dilate hz _ hr := funext fun _ => (p.macros.mode _).read_dilate hz hr
  S_sm := p.S_O
  S_shift hz k := p.S_shift k hz
  S_dilate hz _ hr := (p.geom.leg_O hz).choose_spec.S_dilate p hz.1 hr
  segment_sm h _ ht := ⟨Leg.sm h ht, Leg.weight_sm h p ht⟩
  B_line hz h v := ⟨Leg.shoots h p hz.1 v, Leg.line h p hz.1 v⟩
  dark_iff _ _ := p.dark_space
  dark_receive_shift d k :=
    p.dark_translate d k (fun _ hz => (p.macros.C_shift (p.geom.O_recv hz) _ _).symm)
  dark_send_shift d dual :=
    p.dark_translate d (-1) (fun z hz => by
      simp only [testTone, panel, p.S_shift _ hz, neg_neg, zpow_one, dual])

end Terminal

variable [Cal.SiteCore] [Cusp.Engine] [Stage] [Cal.SiteData] [StoryAPI] [LatchAPI] [PaletteAPI]
  [GeometryAPI] [HutAPI] [MacroAPI] [Sky.ReadAPI] [Life.LifeAPI] [LawAPI] [StateAPI]
  [Green.Cold] [Green.Dichotomy] [Cal.HeaderFace] [Geometry.Sheet.BasinAPI] [WavefrontAPI]

lemma OK.terminal (h : b.OK) : b.Terminal :=
  ⟨h.stand, h.wavefront⟩

theorem reply [Calculus] : ReplyAPI where
  reply h := h.terminal.reply

end Darkness

/-!
## First identities on dark fields

Equations (*without yet varying the field*) on either side. This
includes the assertions on the send side even for points just outside.

And we continue the darkness criterion by density, still in the
regions where readings are smooth.
-/

section Shade

open SmoothBranching.Stab.Port.Beat

variable {side : Side}

/-- Field ranges. For senders we want a little continuation beyond. -/
def reachOn (b : Scope e n) : Side → Set (V 4)
  | .receive => b.inside
  | .send => b.warm

def reachSky (b : Scope e n) : Side → Set Sky
  | .receive => b.recv
  | .send => {z | z ∈ b.send ∧ z.1 ∈ b.warm}

lemma sky_on (h : z ∈ b.reachSky side) : z.1 ∈ b.reachOn side := by
  cases side
  · exact h.1
  · exact h.2

lemma sky_ne (h : z ∈ b.reachSky side) : z.2 ≠ 0 := by
  cases side
  · exact h.2.1
  · exact h.1.1

namespace Zones

variable (g : b.Zones)
include g

lemma reach_warm : b.reachOn side ⊆ b.warm := by
  cases side
  · exact g.inside_heart.trans g.heart_warm
  · exact Subset.rfl

lemma reach_open : IsOpen (b.reachOn side) := by
  cases side
  · exact g.inside_open
  · exact g.warm_open

lemma sky_open : IsOpen (b.reachSky side) := by
  cases side
  · exact g.recv.isOpen
  · exact g.send.isOpen.inter (g.warm_open.preimage continuous_fst)

lemma area_reach : b.area side ⊆ b.reachOn side := by
  cases side
  · exact Subset.rfl
  · exact g.heart_warm

lemma region_sky : b.region side ⊆ b.reachSky side := by
  cases side
  · exact Subset.rfl
  · exact fun _ h => ⟨h.1, g.heart_warm h.2⟩

lemma O_sky (side : Side) : b.O ⊆ b.reachSky side := by
  cases side
  · exact g.O_recv
  · exact fun _ h => ⟨g.O_send h, g.reach_warm (side := .receive) (g.O_recv h).1⟩

end Zones

section
variable [Cal.SiteCore] [Tracks] [Cusp.Engine]

/-- Use some leg even at exterior points (possibly a very short one). -/
lemma Terminal.leg (p : b.Terminal) (hz : z ∈ b.reachSky .send) :
    ∃ s, b.Leg z s := by
  rcases p.geom.leg_cases hz.1 with h|out
  · exact h
  have h := Sky.throughTo_self (p.hut.warm_reg hz.2) hz.1.1 hz.2
  have pass : ∀ᶠ t in 𝓝 z.t, z.ThroughTo b.g b.warm t :=
    (continuousAt_const.prodMk continuousAt_id).eventually (h.eventually p.geom.warm_open)
  obtain ⟨t, r, pos⟩ := ((pass.filter_mono (nhdsWithin_le_nhds (s := Ioi z.t))).and
    self_mem_nhdsWithin).exists
  refine ⟨t-z.t, ?_⟩
  rw [Leg, add_sub_cancel, segment_iff]
  exact ⟨pos, r, p.hut.once h.livesTo r.livesTo (by simpa using out) (le_of_lt pos)⟩

end

/-! ### Visibility range and sky darkness -/

def tint : Side → Sky → ℝ
  | .receive => fun _ => 1
  | .send => tax

lemma tint_pos (side : Side) (z) : 0 < tint side z := by
  cases side
  · exact one_pos
  · exact tax_pos _

lemma tint_sm (side : Side) : Sm (tint side) z := by
  cases side
  · exact .const _
  · exact tax_sm

lemma vert_tint_zero (side : Side) (u : V 3) :
    fderiv ℝ (tint side) z (0, u) = 0 := by
  refine (DFunLike.congr_fun (fderiv_slice2 (tint_sm (z := z) side).diff).symm u).trans ?_
  cases side <;> simp [tint, tax, Sky.t]

lemma vert_tint {f : Sky → ℝ} (side : Side) (h : Sm f z) (i) :
    vertical i (tint side * f) =ᶠ[𝓝 z] tint side * vertical i f :=
  h.eventually.mono fun _ a => by
    rw [vertical, fderiv_mul (tint_sm side).diff a.diff]
    simp [vert_tint_zero, vertical]

lemma scan_tint {f : Sky → ℝ} (side : Side) (h : Sm f z) (g c) :
    scan c g (tint side * f) z = tint side z * scan c g f z := by
  have eq (i j) : vh i j (tint side * f) z = tint side z * vh i j f z :=
    ((vert_congr (vert_tint side h _) _).trans (vert_tint side (vert_sm h _) _)).eq_of_nhds
  simp only [scan, testSky, eq, smul_eq_mul]
  ring

section
variable [Cal.SiteCore] [Tracks] [Cusp.Engine]

omit [Cal.SiteCore] [Cusp.Engine] in
lemma shade_g (b : Scope e n) (side : Side) (v) : (b.shade side v).g = b.g := by
  cases side <;> rfl

namespace Terminal

variable (p : b.Terminal)
include p

lemma root_sm (hz : z ∈ b.reachSky side) : Sm (skyRoot b.g) z := by
  have m := p.geom.reach_warm (sky_on hz)
  have c := Sky.sm_cov m.2.2.1 (p.hut.warm_reg m).sliced_near (sky_ne hz)
  exact c.clm (ContinuousLinearMap.proj (0 : Fin 4) : V 4 →L[ℝ] ℝ)

lemma recv_sm (hz : z ∈ b.recv) (v) : Sm (b.yRecv v) z :=
  (p.macros.mode v).sky hz

variable [Calculus]

lemma sweep_sm (hz : z ∈ b.O) (side : Side) (c) :
    Sm (b.sweepRow side c) z :=
  scan_sm (p.root_sm (p.geom.O_sky side hz)) (p.panel_sm side hz) _

lemma smooth (hz : z ∈ b.reachSky side) (m : b.Patch z.1) (v) :
    Smooth (b.shade side v).y z := by
  cases side
  · exact (p.recv_sm hz v).smooth
  · exact (p.leg hz).choose_spec.y_smooth p m v

lemma smooth_O (hz : z ∈ b.O) (side : Side) (v) :
    Smooth (b.shade side v).y z :=
  p.smooth (p.geom.O_sky side hz) hz.1 v

lemma tone_value (hz : z ∈ b.O) (side : Side) (v) :
    b.testTone side v =ᶠ[𝓝 z] tint side * value (b.shade side v).y :=
  (p.geom.O.isOpen.eventually_mem hz).mono fun w m => by
    cases side
    · change b.C w ⬝ᵥ v = 1 * value (b.yRecv v) w
      rw [C_dot, one_mul, (p.recv_sm (p.geom.O_recv m) v).value_eq]
      rfl
    · exact ((p.geom.leg_O m).choose_spec.echo p m.1 v).symm

lemma dark_O (d : b.Dark side v) (hz : z ∈ b.O) :
    DarkAt b.g (value (b.shade side v).y) z := by
  apply dark_iff_scan.mpr
  intro c
  have k := dark_iff_scan.mp (dark_tone.mp d _ hz) c
  rw [scan_congr (p.tone_value hz side v),
    scan_tint side (p.smooth_O hz side v).sm_value] at k
  exact (mul_eq_zero.mp k).resolve_left (tint_pos side _).ne'

/-- Continue darkness from `O` by density. -/
lemma dark_shade (d : b.Dark side v) (hz : z ∈ b.reachSky side) (m : z ∈ b.eligible) :
    (b.shade side v).Dark z := by
  refine ⟨p.smooth hz m.1 v, ?_⟩
  filter_upwards [p.geom.sky_open.eventually_mem hz, p.geom.eligible.isOpen.eventually_mem m]
    with w g k
  rw [shade_g, dark_iff_scan]
  intro c
  have sm := scan_sm (p.root_sm g) (p.smooth g k.1 v).sm_value c
  by_contra ne
  obtain ⟨_, r, h⟩ := ((mem_closure_iff_frequently.mp (p.geom.O_dense k)).and_eventually
    (sm.cd.continuousAt.eventually_ne ne)).exists
  exact h (dark_iff_scan.mp (p.dark_O d r) c)

lemma clear (hz : z ∈ b.reachSky side) (v) : (b.shade side v).Clear z := by
  filter_upwards [p.geom.sky_open.eventually_mem hz] with y m ξ ne g
  cases side
  · exact (p.recv_sm m v).rf ne
  · exact (p.leg m).choose_spec.y_clear p v ξ ne g

end Terminal
end

/-! ### Transport for receivers -/

lemma past_derivative {f y : ℝ → ℝ} {s d : ℝ} (g : Sm f s)
    (h : ∀ r ≤ s, y r = y s - ∫ t in r..s, f t) (hd : HasDerivAt y d s) :
    d = f s := by
  obtain ⟨_, k, o, m⟩ := mem_nhds_iff.mp g.eventually
  have der := (intervalIntegral.integral_hasDerivAt_left (a := s) (b := s)
    (by simp) (ContinuousAt.stronglyMeasurableAtFilter o
      (fun _ x => (Sm.cd (k x)).continuousAt) s m) g.cd.continuousAt).const_sub (y s)
  rw [neg_neg] at der
  have dy : HasDerivWithinAt y (f s) (Iic s) s :=
    der.hasDerivWithinAt.congr h (h _ le_rfl)
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
    (dy.derivWithin (uniqueDiffWithinAt_Iic _))

section
variable [Cal.SiteCore] [Tracks] [Cusp.Engine]

lemma Terminal.transport_recv [Sky.ReadAPI] (p : b.Terminal) (hz : z ∈ b.recv)
    (w : Sm (b.hRecv v) z.1) :
    Beat.along b.g (b.yRecv v) z = Sky.rhs b.g (b.hRecv v) z := by
  let f := Sky.rhs b.g (b.hRecv v)
  let a := z.atTime b.g
  have hit : a z.t = z := Sky.atTime_self ..
  have l := recv_lives hz (le_refl _)
  have hot := p.geom.reach_warm (side := .receive) hz.1
  have g : Sm f z :=
    (((Sky.sm_src hot.2.2.1 l.start.1.sliced_near hz.2.1).clm dotDual.toContinuousLinearMap).clm_apply
      (w.comp (f := Prod.fst) (.of_forall fun _ => contDiffAt_fst))).neg
  have c : Sm a z.t := (l.sm (by simpa using hot.2.2.1)).comp (f := fun u => (z, u))
    (.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id)
  have sm : Sm (f ∘ a) z.t := Sm.comp (by rwa [hit]) c
  have vy : Sm (b.yRecv v) (a z.t) := by rw [hit]; exact p.recv_sm hz v
  have d := vy.diff.hasFDerivAt.comp_hasDerivAt z.t (show HasDerivAt a _ z.t from l.deriv)
  have eq := past_derivative sm (fun r hr => by
    simp only [Function.comp_apply, hit]
    exact Sky.ReadAPI.read_eq (Sky.ReadAPI.past ((p.macros.mode v).reads hz) hr)) d
  simpa only [Function.comp_apply, hit, Sky.atTime_self] using! eq

lemma Terminal.good [Calculus] [Sky.ReadAPI] (p : b.Terminal) (hz : z ∈ b.reachSky side)
    (vac : (b.shade side v).Vacuum z.1) : (b.shade side v).Good z := by
  cases side
  · have w : Sm (b.hRecv v) z.1 := @Reps.sm _ _ _ _ _ _ _ _ vac.weak_w.reps default
    refine ⟨vac, sky_ne hz, (p.recv_sm hz v).weak, .of_eq ?_, .of_eq ?_⟩
    · exact (p.geom.recv.isOpen.eventually_mem hz).mono fun _ m _ =>
        homogeneous_euler (p.recv_sm m v) (fun _ r => (p.macros.mode v).read_dilate m r)
    · filter_upwards [p.geom.recv.isOpen.eventually_mem hz,
        continuousAt_fst.eventually w.eventually] with _ m g using p.transport_recv m g
  · obtain ⟨_, l⟩ := p.leg hz
    exact ⟨vac, sky_ne hz, l.y_weak p v, l.euler p v, l.transport p v⟩
end

/-! ### Vacuum through the outside -/

open scoped ContDiff

lemma sm_exp : Sm Beat.scale x :=
  .of_forall fun _ => (contDiffAt_const.mul (contDiff_apply ℝ ℝ _).contDiffAt).exp

lemma sm_ein_der {g : Met} (m : Sm g x) (h : ∀ᶠ t in 𝓝 x, Sliced (g t)) :
    Sm (fun t => fderiv ℝ (ein 0) (WJ.j2 (phys g) t)) x := by
  have p : Sm (phys g) x := sm_exp.smul (m.clm ten)
  filter_upwards [h, p.j2] with t s c
  have d : (mat (phys g t)).det ≠ 0 := by
    rw [phys, scaled, map_smul, mat_ten_of_isSymm s.isSymm, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') s.det_ne
  have k : ContDiffAt ℝ ∞ (ein 0) (WJ.j2 (phys g) t) :=
    ein_cd contDiffAt_const contDiffAt_id d
  exact (k.fderiv_right (by simp)).comp t c

lemma vacuum_zero {a : Shade} (m : Sm a.g x) (h : ∀ᶠ t in 𝓝 x, Sliced (a.g t))
    (g : ∀ᶠ t in 𝓝 x, ein 0 (WJ.j2 (phys a.g) t) = 0) (e : a.w =ᵈ[x] 0) :
    a.Vacuum x := by
  refine ⟨m, h, g, e.weak_zero, ?_⟩
  have k : scaled a.w =ᵈ[x] 0 :=
    (e.clm_apply (sm_exp.clm (ContinuousLinearMap.lsmul ℝ ℝ))).trans
      (.of_forall fun _ => smul_zero _)
  apply Same.trans ((k.j2 .zero).clm_apply (sm_ein_der m h))
  refine Same.of_forall fun _ => ?_
  rw [Laser.j2_zero, map_zero]; rfl

variable [Cal.SiteCore] [Tracks] [Cusp.Engine] [Stage]

lemma Terminal.vacuum [Calculus] [WardReceiveAPI] [WardSendAPI] [VacuumAPI]
    (p : b.Terminal) (ok : b.OK) (listen : side = .send → b.Listen)
    (hx : x ∈ b.reachOn side) (v) :
    (b.shade side v).Vacuum x := by
  cases side
  · exact WardReceiveAPI.vacuum ok v x hx
  change x ∈ b.warm at hx
  by_cases inside : x ∈ b.closedInside
  · exact WardSendAPI.vacuum ok (listen rfl) v _ ⟨inside, hx.1⟩
  exact vacuum_zero hx.2.2.1 (p.hut.warm_reg hx).sliced_near
    ((room_open.eventually_mem hx.2.1).mono ok.ein_zero)
    (p.testing.h_exterior hx inside v)

/-- Basic scope consequences used below on all the fields
and their deformations. -/
class DawnAPI : Prop where
  signal {e : Cal.Env} {n : ℕ} {b : Scope e n} : b.OK → b.Terminal
  vacuum {e : Cal.Env} {n : ℕ} {b : Scope e n} {side : Side} :
    b.OK → (side = .send → b.Listen) → ∀ {x}, x ∈ b.reachOn side →
      ∀ v, (b.shade side v).Vacuum x
  good {e : Cal.Env} {n : ℕ} {b : Scope e n} {side : Side} :
    b.OK → (side = .send → b.Listen) → ∀ {z}, z ∈ b.reachSky side →
      ∀ v, (b.shade side v).Good z

namespace OK

export DawnAPI (signal vacuum good)
end OK

theorem dawn [Cal.SiteData] [StoryAPI] [LatchAPI] [PaletteAPI]
    [GeometryAPI] [HutAPI] [MacroAPI] [Sky.ReadAPI] [Life.LifeAPI] [LawAPI] [StateAPI]
    [Green.Cold] [Green.Dichotomy] [Cal.HeaderFace] [Geometry.Sheet.BasinAPI] [WavefrontAPI]
    [Calculus] [WardReceiveAPI] [WardSendAPI] [VacuumAPI] :
    DawnAPI where
  signal ok := ok.terminal
  vacuum ok listen _ m := ok.terminal.vacuum ok listen m
  good ok listen _ m v := ok.terminal.good m (ok.terminal.vacuum ok listen (sky_on m) v)

end Shade

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Scope.reply
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Scope.dawn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
