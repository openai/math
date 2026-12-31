module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Polar
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Measurements on the physical slice (§CI.1–3)

We derive the two fundamental analytic estimates for decoding,
`Calibration` and `PolarEstimate`.

* Restrict germs to physical coupling or to zero coupling.
  This also gives the comparison terms for calibration.
* Specialize the cutoff filtering theorem. After dividing out
  the small powers of the coupling we get a moment-times-coefficient
  plus power-small error.

All estimates are in local analytic sense (in particular also for
derivatives). Dependence on L is budgeted for in `Slow`.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CI
open Filter Asymptotics Cal AGerm NC
open scoped FastNormed FastBox FastBoxCLM FastCore
set_option maxSynthPendingDepth 3

variable {D : Dim} {ι : Type} {l : Filter ι}

/-! ## Straight propagation -/

private def path (p : D.NB) (t : ℝ) : D.NB :=
  ((p.q, p.alpha, p.beta, p.X + t • p.T, p.T), p.spin)

private theorem path_zero (p : D.NB) : path p 0 = p := by
  rw [path, zero_smul, add_zero]

private theorem path_deriv (p : D.NB) (t : ℝ) :
    HasDerivAt (path p) (path p t).straight t := by
  apply HasDerivAt.prodMk _ (hasDerivAt_const ..)
  iterate 3 apply (hasDerivAt_const ..).prodMk
  apply HasDerivAt.prodMk _ (hasDerivAt_const ..)
  have h := (hasDerivAt_id' t).smul_const p.T
  rw [one_smul] at h
  exact h.const_add _

private theorem straight_rep (ℓ : ℕ) {a : NGerm D l ℂ} {f} (hf : a.Rep f) :
    (Experiment.straight^[ℓ] a).Rep (fun i p => iteratedDeriv ℓ (f i ∘ path p) 0) := by
  induction ℓ generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply]
    simp only [iteratedDeriv_zero, Function.comp_apply, path_zero]
    exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply (ih (hf.dir NB.straight_rep)).congr
    filter_upwards [(ADom.local l D.nbDom).thick hf.analytic] with z hz
    have h : Tendsto (path z.2) (nhds 0) (nhds z.2) :=
      by simpa only [path_zero] using (path_deriv z.2 0).continuousAt.tendsto
    rw [iteratedDeriv_succ']
    apply EventuallyEq.iteratedDeriv_eq
    filter_upwards [h.eventually hz] with t ht
    exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (path_deriv z.2 t)).deriv.symm

private theorem readout_rep (m ℓ : ℕ) :
    (Experiment.straight^[ℓ] (NB.moment m) : NGerm D l ℂ).Rep
      (fun _ p => p.data.scene.readout m ℓ) :=
  straight_rep ℓ (NB.moment_rep m)

/-! ## Unmixing the measurements -/

section
variable (k : Knobs) (C : Ctx ι)
variable (M : Model D C.l) (H : NGerm D C.l ℝ) (f : Axis D.d → NGerm D C.l ℝ)

private def readings (i : ι) (p : D.NB) : Readings D :=
  fun b => ((problem k C M H f).obs b).rep i p

private theorem reading_obs (b) :
    (observations M H f b).Rep (fun i p => readings k C M H f i p b) :=
  rep_ok _

private theorem reading_first :
    (f D.firstAxis).Rep (fun i p => readings k C M H f i p (.inl D.firstAxis)) := by
  have e := reading_obs k C M H f (.inl D.firstAxis)
  rwa [observations, Dim.measure, ite_eq_left rfl] at e

private theorem reading_vector (a) :
    (f a).Rep (fun i p => vector (readings k C M H f i p) a) := by
  have h := reading_first k C M H f
  simp only [vector, ContinuousLinearMap.pi_apply]
  by_cases ha : a = D.firstAxis
  · subst a
    simp only [ite_true]
    exact h
  simp only [ite_eq_right ha]
  have e := (reading_obs k C M H f (.inl a)).sub h
  rwa [observations, Dim.measure, ite_eq_right ha, add_sub_cancel_left] at e

private theorem reading_signal (s : Experiment M H f) {r} (hr : r < D.rmax) :
    (s.signalGerm r).Rep (fun i p => signal (readings k C M H f i p) r) := by
  have e := (reading_obs k C M H f (.inr ⟨r, hr⟩)).ofReal.sub
    (reading_first k C M H f).ofReal
  rw [observations, Dim.measure, ← map_sub, add_sub_cancel_left] at e
  simp only [signal, dite_eq_left hr]
  exact e

end

/-! ## Restriction to zero coupling and fixed dummy data -/

public theorem canonical_ne (D : Dim) : Spinor.one D.d ≠ 0 := by
  have := Spinor.re_one D.hd
  exact fun h => zero_ne_one (by rwa [h, map_zero] at this)

public theorem at_mem {v} (hv : v ∈ D.dataDom) : atData 0 v ∈ D.nbDom :=
  ⟨rfl, hv, canonical_ne D⟩

section

private def zeroPt (y : Dummy D) (a : Alpha) : D.NB :=
  atData 0 (a, y)

private def incl (D : Dim) : Alpha →L[ℝ] D.NB :=
  (ContinuousLinearMap.prod 0 ((ContinuousLinearMap.id ℝ Alpha).prod 0)).prod 0

private theorem zeroPt_deriv (y : Dummy D) (a) :
    HasFDerivAt (zeroPt y) (incl D) a :=
  ((hasFDerivAt_const ..).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..))).prodMk
    (hasFDerivAt_const ..)

variable {y : Dummy D} (hy : y.Mem)
include hy

private theorem tendsto_zeroPt (l : Filter ι) :
    Tendsto (fun z => (z.1, zeroPt y z.2))
      (ADom.local l Set.univ).filter (ADom.local l D.nbDom).filter :=
  ADom.tendsto_local_map (ρ := id) (g := zeroPt y) tendsto_id
    (fun a _ => (zeroPt_deriv y a).continuousAt)
    (fun _ _ => at_mem hy)

/-- Any Cal info gives exactly its stored comparison on this slice. -/
private theorem cmp_rep {M : Model D l} {p d c φ g b}
    (hi : M.Info p d c φ g b) {r} (hr : φ.Rep r) :
    g.Rep (fun i a => r i (zeroPt y a)) := by
  obtain ⟨t, -, e⟩ := hi.diff
  have h := hr.sub (g.rep_ok.lift D)
  rw [e] at h
  refine g.rep_ok.congr ?_
  filter_upwards [(tendsto_zeroPt hy l).eventually
    (h.eventually ((NB.q_rep.pow 3).mul t.rep_ok))] with z hz
  change r z.1 (zeroPt y z.2) - g.rep z.1 z.2 = (0 : ℝ) ^ 3 * _ at hz
  rw [zero_pow (by decide), zero_mul, sub_eq_zero] at hz
  exact hz.symm

variable (k : Knobs) {C : Ctx ι}
variable {M : Model D C.l} {H : NGerm D C.l ℝ} {f : Axis D.d → NGerm D C.l ℝ}

private theorem vector₀_rep (s : Experiment M H f) (a) :
    (s.gf a).Rep (fun i x => (problem k C M H f).vector₀ y i x a) :=
  cmp_rep hy (s.coeff a) (reading_vector k C M H f a)

private theorem delta_rep (s : Experiment M H f) :
    (M.valid.delta s.g).Rep ((problem k C M H f).delta y) := by
  let P := problem k C M H f
  refine (M.valid.delta_rep (cmp_rep hy s.base P.aux.rep_ok)).congr ?_
  filter_upwards [(tendsto_zeroPt hy C.l).eventually P.aux.analytic_rep] with z hz
  let r := (M.nb z.1).ell
  change fderiv ℝ (P.aux.rep z.1 ∘ zeroPt y) z.2 (r⁻¹, 0) =
    fderiv ℝ (P.aux.rep z.1) (zeroPt y z.2) (incl D (1, 0)) / r
  have he : r⁻¹ • ((1, 0) : Alpha) = (r⁻¹, 0) := Prod.ext (mul_one _) (smul_zero _)
  rw [(hz.differentiableAt.hasFDerivAt.comp _ (zeroPt_deriv y _)).fderiv,
    ← he, map_smul, smul_eq_mul, ← div_eq_inv_mul]
  rfl

end

/-! ## Budgets -/

/-- Choose A small in terms of rmax (coefficient costs) and
maxMoment (cutoff error loss). -/
public structure Slow (D : Dim) (k : Knobs) : Prop where
  small : k.A ≤ 0.001
  cost : k.A * (2 + (D.rmax : ℝ)) ≤ 0.01
  loss : k.A * ((D.maxMoment : ℝ) + 3) ≤ 0.01

public theorem eventually_slow (D : Dim) : ∀ᶠ k in hierarchy, Slow D k := by
  have h : ∀ᶠ k in hierarchy,
      k.A ≤ 0.001 ∧ k.A * (2 + (D.rmax : ℝ)) ≤ 0.01 ∧ k.A * ((D.maxMoment : ℝ) + 3) ≤ 0.01 := by
    knobs
  exact h.mono fun _ hh => ⟨hh.1, hh.2.1, hh.2.2⟩

public structure Fit (k : Knobs) (C : Ctx ι) (M : Model D C.l) : Prop
    extends Slow D k where
  large : Tendsto C.n C.l atTop
  scale (i) : M.X i = k.X (C.n i)
  coupling : ∀ᶠ i in C.l, (M.nb i).dq * k.qPhys (C.n i) = (scaleL (C.n i))⁻¹

namespace Fit
variable {k : Knobs} {C : Ctx ι}
variable {M : Model D C.l} {H : NGerm D C.l ℝ} {f : Axis D.d → NGerm D C.l ℝ}
variable (h : Fit k C M)

private def L : Scale C.l :=
  ⟨scaleL ∘ C.n, fun _ => scaleL.pos _, scaleL.tendsto.comp h.large⟩

private theorem convert_w (p : ℝ) : M.w p = h.L.w (k.A * p) :=
  funext fun i => by
    change M.X i ^ p = scaleL (C.n i) ^ _
    rw [h.scale, Real.rpow_mul (scaleL.pos _).le]

private abbrev qdeg (k : Knobs) := -1 + 10 * k.A

private abbrev Q : ι → ℝ := h.L.w (qdeg k)

include h in
private theorem neg : qdeg k < 0 := by unfold qdeg; est [h.small]

private theorem tiny : Tendsto h.Q C.l (nhds 0) := h.L.tendsto_w_neg h.neg

include h in
public theorem q_tiny : Tendsto (fun i => k.qPhys (C.n i)) C.l (nhds 0) :=
  h.tiny

/-! ## Pullback to physical coupling

The decoded problem uses fixed spinor one. Use input variable v on
CF or (v,z) with an extra parameter z for the approximate yaw.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {v : E →L[ℝ] D.CF} (mem : Set.MapsTo v S D.dataDom)

private def point (v : E →L[ℝ] D.CF) : LGerm C.l S D.NB :=
  ((const h.Q).pair ((ident _).map v)).pair (const (fun _ => Spinor.one D.d))

private theorem point_rep :
    (h.point (S := S) v).Rep (fun i x => atData (h.Q i) (v x)) :=
  ((const_rep _).pair (ident_rep.map v)).pair (const_rep _)

include mem in
private theorem into : (h.point (S := S) v).Into id (ADom.local C.l D.nbDom) := by
  apply h.point_rep.into_iff.mpr
  refine tendsto_iSup.mpr fun x => tendsto_iSup.mpr fun hx => ?_
  have hp : Tendsto (fun z => atData (h.Q z.1) (v z.2))
      (C.l ×ˢ nhds x) (nhds (atData 0 (v x))) :=
    ((h.tiny.comp tendsto_fst).prodMk_nhds
      (v.continuous.continuousAt.tendsto.comp tendsto_snd)).prodMk_nhds tendsto_const_nhds
  exact (tendsto_fst.prodMk hp).mono_right (ADom.prod_le_local (at_mem (mem hx)))

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]

private def eval : NGerm D C.l R →+* LGerm C.l S R :=
  (pullAlg (h.into mem)).toRingHom

private theorem rep {a : NGerm D C.l R} {r} (hr : a.Rep r) :
    (h.eval mem a).Rep (fun i x => r i (atData (h.Q i) (v x))) :=
  hr.pull h.point_rep (h.into mem)

private theorem bounded {a : NGerm D C.l R} (ha : GEst 1 a) :
    GEst 1 (h.eval mem a) :=
  ha.pull (((GEst.const (h.tiny.isBigO_one ℝ)).pair
    (GEst.ident.map v)).pair (.const_fixed _)) h.point_rep
    (fun _ hx => .of_tendsto
      ((h.tiny.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds) (at_mem (mem hx)))
    (h.into mem)

private theorem eval_q :
    Est h.L (qdeg k) (h.eval mem NB.q) := by
  have e : h.eval mem NB.q = const h.Q :=
    (h.rep mem NB.q_rep).eq' (const_rep h.Q)
  rw [e]
  exact .const (isBigO_refl ..)

private theorem eval_q_complex :
    Est h.L (qdeg k) (h.eval mem (ofReal NB.q)) := by
  have e : h.eval mem (ofReal NB.q) = ofReal (h.eval mem NB.q) :=
    (h.rep mem NB.q_rep.ofReal).eq' (h.rep mem NB.q_rep).ofReal
  rw [e]
  exact (h.eval_q mem).ofReal

end

/-! ## Comparison calibration -/

include h in
/-- Linearization by the target map V times the count.
The actual vector and its zero-coupling comparison are very close
because even after factoring out q³, the residual is bounded. -/
private theorem calibration (s : Experiment M H f) {y : Dummy D} (hy : y.Mem) :
    ∃ W, (problem k C M H f).Calibration y W := by
  let W i := s.n i • M.V i
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · have hb : W =O[C.l] M.w (0.00001 + -0.001) := by
      rw [M.w_add]
      exact s.count.2.smul M.V_upper
    have ho : W =o[C.l] (1 : ι → ℝ) :=
      M.w_zero ▸ hb.trans_isLittleO (M.little (by est))
    simpa only [Pi.one_apply, norm_one] using ho.eventuallyLE
  · filter_upwards [s.count.1, M.V_lower] with i hi hv a
    have he : M.w 0.00102 i ≤ k.X (C.n i) ^ (0.00103 : ℝ) := by
      unfold Scale.w
      rw [h.scale]
      exact Real.rpow_le_rpow_of_exponent_le (k.one_le_X _) (by est)
    have hg : ‖M.V i a‖ ≤ ‖W i a‖ := by
      change _ ≤ ‖s.n i • M.V i a‖
      rw [norm_smul]
      exact le_mul_of_one_le_left (norm_nonneg _) (hi.trans (le_abs_self _))
    exact (hv a).trans (mul_le_mul he hg (norm_nonneg _) ((M.w_pos _ i).le.trans he))
  · intro x hx
    rw [show (fun i => k.X (C.n i) ^ (-0.00128 : ℝ)) = M.w (-0.00128) from
      funext fun i => congrArg (fun t : ℝ => t ^ (-0.00128 : ℝ)) (h.scale i).symm]
    exact AEst.pi (.of_forall fun _ => zero_lt_one) fun a =>
      (s.response a).gest.aest
        ((vector₀_rep hy k s a).sub ((const_rep s.n).mul (M.probe_rep a))) hx
  · intro x hx
    refine AEst.pi (.of_forall fun _ => zero_lt_one) fun a => ?_
    have m : Set.MapsTo (ContinuousLinearMap.id ℝ D.CF) D.dataDom D.dataDom :=
      fun _ => id
    have ht : Est h.L (-2.9) (h.eval m (f a - NB.lift D (s.gf a))) := by
      obtain ⟨t, hb, e⟩ := (s.coeff a).diff
      have he := (h.bounded m (hb.bdd (by est))).est h.L
      rw [e, map_mul, map_pow]
      exact (((h.eval_q m).pow 3).mul he).mono (by unfold qdeg; est [h.small])
    exact ht.gest.aest (h.rep m
      ((reading_vector k C M H f a).sub ((vector₀_rep hy k s a).lift D))) hx
  · exact (delta_rep hy k s).gest_iff.mp (s.base.delta.bdd (by est))

/-! ## Polar estimates -/

private abbrev dom (D : Dim) : Set (D.CF × ℝ) := D.dataDom ×ˢ Set.univ

private theorem fst_mem :
    Set.MapsTo (ContinuousLinearMap.fst ℝ D.CF ℝ) (dom D) D.dataDom :=
  fun _ hx => hx.1

private abbrev Slice (D : Dim) (l : Filter ι) := LGerm l (dom D) ℂ
private abbrev E : NGerm D C.l ℂ →+* Slice D C.l := h.eval fst_mem

private def errors (p : ℝ) : AddSubgroup (Slice D C.l) where
  carrier := {g | Est h.L p g}
  add_mem' := Est.add
  zero_mem' := Est.zero
  neg_mem' := Est.neg

-- Projection modulo the target error.
private def cut (T : ℕ) :=
  QuotientAddGroup.mk' (h.errors (qdeg k * T))

private theorem cut_iff {T : ℕ} (g) :
    h.cut T g = 0 ↔ Est h.L (qdeg k * T) g :=
  QuotientAddGroup.eq_zero_iff _

variable (s : Experiment M H f)

private def invTwo : ι → ℝ := fun i => ((h.L.X i) ^ 2)⁻¹

private def tweak : Slice D C.l :=
  ofReal (const h.invTwo * (ident _).map (ContinuousLinearMap.snd ..))

private def hat : Slice D C.l := h.E (NB.lift D s.Δ) + h.tweak

private theorem hat_err :
    Est h.L (qdeg k * 2) (h.E (NB.lift D s.Δ) - h.hat s) := by
  have hi : h.invTwo = h.L.w (-2) :=
    funext fun i => by
      change ((h.L.X i) ^ 2)⁻¹ = (h.L.X i) ^ (-2 : ℝ)
      rw [Real.rpow_neg (h.L.pos i).le, Real.rpow_two]
  rw [hat, sub_add_eq_sub_sub, sub_self, zero_sub, tweak, hi]
  exact (((Est.const (isBigO_refl ..)).mul (Est.ident.map _)).ofReal.neg).mono (by
    unfold qdeg
    est [show 0 < k.A from k.lo_pos _])

private theorem discard {g n j T} (hg : GEst 1 g) (hw : T ≤ n + 2 * j) :
    h.cut T ((h.E (NB.lift D s.Δ) - h.hat s) ^ j * h.E (ofReal NB.q ^ n * g)) = 0 := by
  rw [h.cut_iff, map_mul, map_pow]
  refine (((h.hat_err s).pow j).mul
    (((h.eval_q_complex fst_mem).pow n).mul ((h.bounded fst_mem hg).est h.L))).mono ?_
  rw [add_zero, add_comm, mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonpos_left _ h.neg.le
  exact_mod_cast hw

private theorem project_rep {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ADom ι X} (roots : List ℤ) {w : ℤ → AGerm d ℂ} {w' : ι → X → ℤ → ℂ}
    (hw : ∀ a, (w a).Rep (fun i x => w' i x a))
    {b : ℕ → AGerm d ℂ} {b' : ι → X → ℕ → ℂ}
    (hb : ∀ n ≤ roots.length, (b n).Rep (fun i x => b' i x n)) :
    (project w roots b 0).Rep (fun i x => project (w' i x) roots (b' i x) 0) := by
  induction roots generalizing b b' with
  | nil => exact hb _ (Nat.zero_le _)
  | cons a roots ih =>
    exact ih (b := shift (w a) b) (b' := fun i x => shift (w' i x a) (b' i x))
      (fun n hn => (hb _ (Nat.add_le_add_right hn 1)).sub
        ((hw a).mul (hb _ (Nat.le_succ_of_le hn))))

private def projection (m ℓ : ℕ) : Slice D C.l :=
  project (fun a => h.E (const (fun _ => Complex.I * a)) * h.hat s)
    (polar m ℓ) (fun r => h.E (s.signalGerm r)) 0

private def yawFn (_s : Experiment M H f) (y : Dummy D) (i : ι) (x : D.CF × ℝ) :=
  (problem k C M H f).delta y i x.1.1 + h.invTwo i * x.2

variable {m ℓ : ℕ} {y : Dummy D}

private theorem hat_rep (hy : y.Mem) :
    (h.hat s).Rep (fun i x => h.yawFn s y i x) :=
  ((h.rep fst_mem ((delta_rep hy k s).ofReal.lift D)).add
    (((const_rep _).mul (ident_rep.map _)).ofReal)).congr
    (.of_forall fun _ => (Complex.ofReal_add ..).symm)

/-- Here we use only the available readings: at most rmax
derivatives, including the first already present in the signal. -/
private theorem projection_rep (hy : y.Mem)
    (hlen : (polar m ℓ).length < D.rmax) :
    (h.projection s m ℓ).Rep (fun i x =>
      filtered m ℓ (h.yawFn s y i x) ((problem k C M H f).Y i x.1)) :=
  project_rep _ (w' := fun i x a => Complex.I * a * h.yawFn s y i x)
    (b' := fun i x => signal ((problem k C M H f).Y i x.1))
    (fun _ => (h.rep fst_mem (const_rep _)).mul (h.hat_rep s hy))
    (fun _ hn => h.rep fst_mem (reading_signal k C M H f s (hn.trans_lt hlen)))

private def boost : Slice D C.l :=
  ofReal (const h.L.X)

private theorem boost_est : Est h.L 1 h.boost :=
  (Est.const (by rw [Scale.w_one]; exact isBigO_refl ..)).ofReal

private theorem boost_eq : h.boost * h.E (ofReal M.valid.lam) = 1 := by
  apply ((const_rep _).ofReal.mul (h.rep fst_mem M.valid.lam_rep.ofReal)).eq one_rep
  filter_upwards [ADom.tendsto_local_fst.eventually h.coupling] with z hz
  change (scaleL (C.n z.1) : ℂ) *
    (((M.nb z.1).dq * k.qPhys (C.n z.1) : ℝ) : ℂ) = 1
  rw [hz, ← Complex.ofReal_mul, mul_inv_cancel₀ (scaleL.pos _).ne', Complex.ofReal_one]

include h in
private theorem final_budget (hd : m + ℓ ≤ D.maxMoment + 1) :
    1 * ↑(m + 1 + ℓ) + qdeg k * target m ℓ ≤ -0.9 := by
  have hn : (target m ℓ : ℝ) ≤ D.maxMoment + 3 := by
    exact_mod_cast show target m ℓ ≤ D.maxMoment + 3 from by unfold target; omega
  have e : ((m + 1 + ℓ : ℕ) : ℝ) + 1 = target m ℓ := by
    exact_mod_cast show m + 1 + ℓ + 1 = target m ℓ from by unfold target; omega
  have ha : k.A * target m ℓ ≤ 0.01 :=
    (mul_le_mul_of_nonneg_left hn (k.lo_pos _).le).trans h.loss
  unfold qdeg
  est [ha, e]

/-- Apply filtering up to cutoff and rescale. -/
private theorem isolation_estimate (hm : D.Required m) (hℓ : ℓ ≤ 2)
    (hd : m + ℓ ≤ D.maxMoment + 1) :
    ∃ c, Solid M.scale (2 + (D.rmax : ℝ)) c ∧
      Est h.L (-0.9)
        (h.boost ^ (m + 1 + ℓ) * h.projection s m ℓ -
          h.E (NB.lift D c * Experiment.straight^[ℓ] (NB.moment m))) := by
  obtain ⟨c, hc, hπ⟩ := s.filtering hm hℓ (by unfold target; omega)
    h.E (h.hat s) (h.cut (target m ℓ)) (fun hg hw => h.discard s hg hw)
  refine ⟨c, hc.mono (add_le_add le_rfl (Nat.cast_le.mpr (polar_length hm.1 hd).le)), ?_⟩
  have err := (h.cut_iff _).mp ((map_sub ..).trans (sub_eq_zero.mpr hπ))
  have est := (h.boost_est.pow (m + 1 + ℓ)).mul err
  rw [mul_sub, map_mul, map_pow, ← mul_assoc, ← mul_pow, h.boost_eq, one_pow,
    one_mul (h.E _)] at est
  exact est.mono (h.final_budget hd)

include h s in
private theorem polarEstimate (hy : y.Mem)
    (hm : D.Required m) (hℓ : ℓ ≤ 2) (hd : m + ℓ ≤ D.maxMoment + 1) :
    ∃ c, (problem k C M H f).PolarEstimate y m ℓ c := by
  obtain ⟨c, hc, he⟩ := h.isolation_estimate s hm hℓ hd
  have budget : M.w (2 + (D.rmax : ℝ)) =O[C.l] h.L.w 0.01 := by
    rw [h.convert_w]
    exact h.L.big h.cost
  refine ⟨c.rep, hc.upper.gest.mono budget, hc.lower.nz, fun x _ => ?_, ?_⟩
  · have hi := hc.lower.inv x
    rw [neg_neg] at hi
    exact hi.mono budget
  · have hr : (h.boost ^ (m + 1 + ℓ)).Rep (fun i _ => (↑(scaleL (C.n i) ^ (m + 1 + ℓ) : ℝ) : ℂ)) :=
      ((const_rep _).ofReal.pow _).congr (.of_forall fun _ => (Complex.ofReal_pow ..).symm)
    exact (((hr.mul (h.projection_rep s hy (polar_length hm.1 hd))).sub
      (h.rep fst_mem ((c.rep_ok.lift D).mul (readout_rep m ℓ)))).congr
        (.of_forall fun _ => congrArg₂ _ (Complex.real_smul ..).symm rfl)).gest_iff.mp he.gest

/-! ## Raw problem -/

include h s in
/-- Both the vector-calibration and polar estimates of the raw
decoding problem hold. -/
public theorem raw : (problem k C M H f).Raw where
  big := h.large
  valid := M.valid
  ell := by
    have hcost : M.w 1.001 =o[C.l] h.L.X := by
      rw [h.convert_w, ← h.L.w_one]
      exact h.L.little (by est [h.small])
    filter_upwards [(M.ell_inv_upper.trans_isLittleO hcost).eventuallyLE] with i hi
    rw [Real.norm_of_nonneg (h.L.pos i).le] at hi
    exact (le_abs_self _).trans hi
  obs a := (s.unitless a).est.bdd (by est)
  aux := by
    have hcost : M.w 0.001 =O[C.l] h.L.X := by
      rw [h.convert_w, ← h.L.w_one]
      exact h.L.big (by est [h.small])
    exact (s.base.est (by est)).gest.mono hcost
  calibration _ := h.calibration s
  polar _ hy _ _ hlo hhi := h.polarEstimate s hy ⟨hlo, hhi⟩

end Fit
end OAI.MathematicalPhysics.NewtonianGravity.Three.CI
