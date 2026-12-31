module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Endpoint.Diagonal
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
public import OAI.Analysis.ODE.CompleteFlow.Definition
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.ODE.CompleteFlow.Basic
import OAI.Analysis.AsymptoticField.VectorIdentities


open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.ODE.CompleteFlow OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Endpoint
open Analysis.AsymptoticField Function Set Filter Topology
open scoped ContDiff

/-! ## Ordinary projection via Newton potential -/

section
open scoped FastVector

namespace Data

variable (d : Data)

/-- Newton potential of `div W`. Replaces `φ`. -/
def θ (t : ℝ) : R3 → ℝ := newtonDiv 0 (d.W t)
def b (t : ℝ) (x : R3) := d.U + d.W t x + grad (d.θ t) x
def P (t : ℝ) (x : R3) :=
  d.q t x - dot (d.b t x) (d.b t x) / 2 - deriv (d.θ · x) t
def f := d.residual d.b

structure Sound (D : ℝ) : Prop where
  W : ContDiff ℝ ∞ (uncurry d.W)
  q : ContDiff ℝ ∞ (uncurry d.q)
  one : 1 ≤ D
  suppW (t) : support (d.W t) ⊆ Metric.closedBall 0 D
  compact : HasCompactSupport (uncurry d.W)

/-- Impulse/Bernoulli spacetime support. -/
def front := tsupport (uncurry d.W) ∪ tsupport (uncurry d.q)

namespace Sound
variable {d} {D : ℝ}

private theorem dt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → R3 → F}
    (hu : ContDiff ℝ ∞ (uncurry u)) : ContDiff ℝ ∞ (uncurry (fun t x => deriv (u · x) t)) :=
  ContDiff.fderiv_apply (f := fun p : ℝ × R3 => (u · p.2))
    (hu.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst contDiff_const (by simp)

private theorem slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → R3 → F}
    (hu : ContDiff ℝ ∞ (uncurry u)) (t : ℝ) : ContDiff ℝ ∞ (u t) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

variable [KernelTheory]

theorem smooth_θ (h : d.Sound D) : ContDiff ℝ ∞ (uncurry d.θ) :=
  newtonDivKernel_bound.smooth_joint zero_lt_one h.W (L := 0)
    (.inr ⟨_, isCompact_closedBall _ _, h.suppW⟩)

omit [KernelTheory] in
private theorem smooth_grad {u : ℝ → R3 → ℝ} (hu : ContDiff ℝ ∞ (uncurry u)) :
    ContDiff ℝ ∞ (uncurry (fun t => grad (u t))) :=
  contDiff_iff_contDiffAt.mpr fun _ => grad_op.uncurry hu.contDiffAt (by simp)

theorem smooth (h : d.Sound D) : ContDiff ℝ ∞ (uncurry d.b) :=
  (contDiff_const.add h.W).add (smooth_grad h.smooth_θ)

private theorem energy (h : d.Sound D) :
    ContDiff ℝ ∞ (uncurry (fun t x => dot (d.b t x) (d.b t x) / 2)) :=
  (contDiff_dot h.smooth h.smooth).div_const _

private theorem smooth_f (h : d.Sound D) : ContDiff ℝ ∞ (uncurry d.f) := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × R3 => curl (d.W p.1) p.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => curl_op.uncurry h.W.contDiffAt (by simp)
  exact ((dt h.W).add (contDiff_cross hc h.smooth)).add (smooth_grad h.q)

private theorem smooth_bs (h : d.Sound D) :
    ContDiff ℝ ∞ (uncurry (fun t => biotSavart 0 (d.W t))) :=
  bsKernel_bound.smooth_joint zero_lt_one h.W (L := 0)
    (.inr ⟨_, isCompact_closedBall _ _, h.suppW⟩)

private theorem by_curl (h : d.Sound D) (t) :
    d.b t = fun x => d.U + curl (biotSavart 0 (d.W t)) x := by
  have hw := slice h.W t
  have hw₁ := hw.of_le (show 1 ≤ (∞ : ℕ∞ω) from by simp)
  have hc : HasCompactSupport (d.W t) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) (h.suppW t)
  rw [curl_biotSavart_zero_radius hw₁ hc, newtonianPotential_coordDivergence hw₁
    (.inr hc), coordDivergence_newtonianPotential hw.continuous (.inr hc)]
  exact funext fun _ => add_assoc ..

theorem div (h : d.Sound D) (t x) : coordDivergence (d.b t) x = 0 := by
  have hs := slice h.smooth_bs t
  rw [h.by_curl, coordDivergence_op.add (differentiableAt_const _)
    ((contDiff_curl hs (k := 1) (nat_le_infty 2)).differentiable (by simp) x),
    coordDivergence_op.const, zero_add, coordDivergence_curl ((hs.of_le (nat_le_infty 2)).contDiffAt)]

theorem vort (h : d.Sound D) (t x) : curl (d.b t) x = curl (d.W t) x := by
  have hw := (slice h.W t).differentiable (by simp) x
  have hg := (slice (smooth_grad h.smooth_θ) t).differentiable (by simp) x
  have hk : DifferentiableAt ℝ (fun _ => d.U) x := differentiableAt_const _
  unfold b
  rw [curl_op.add (hk.fun_add hw) hg, curl_op.add hk hw, curl_op.const, zero_add,
      curl_grad (((slice h.smooth_θ t).of_le (nat_le_infty 2)).contDiffAt), add_zero]

omit [KernelTheory] in
private theorem dt_at {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → R3 → F}
    (hu : ContDiff ℝ ∞ (uncurry u)) (t x) : HasDerivAt (u · x) (deriv (u · x) t) t :=
  ((hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt

private theorem db (h : d.Sound D) (t x) :
    deriv (d.b · x) t = deriv (d.W · x) t + grad (fun y => deriv (d.θ · y) t) x := by
  have hb := (sharpCLM 3).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_fderiv (x := x) (h.smooth_θ.of_le (nat_le_infty 2)).contDiffAt
      (Eventually.of_forall (dt_at h.smooth_θ t)))
  exact (((dt_at h.W t x).const_add d.U).add hb).deriv

theorem solution (h : d.Sound D) (I) : SmoothFlow d.b d.P d.f I where
  u_smooth _ _ _ := h.smooth.contDiffAt
  p_smooth _ _ _ := ((h.q.sub h.energy).sub (dt h.smooth_θ)).contDiffAt
  f_smooth _ _ _ := h.smooth_f.contDiffAt
  div _ _ _ := h.div _ _
  momentum t _ x := by
    have hq := (slice h.q t).differentiable (by simp) x
    have he := (slice h.energy t).differentiable (by simp) x
    have ht := (slice (dt h.smooth_θ) t).differentiable (by simp) x
    unfold P f Data.residual
    rw [h.db, advect_self ((slice h.smooth t).differentiable (by simp) x), h.vort,
      grad_op.sub (hq.fun_sub he) ht, grad_op.sub hq he]
    abel

theorem off_front (h : d.Sound D) {t x} (hx : (t, x) ∉ d.front) :
    d.f t x = 0 ∧ curl (d.b t) x = 0 := by
  obtain ⟨w, q⟩ := not_or.mp hx
  have hw := notMem_tsupport_iff_eventuallyEq.mp w
  have hq := notMem_tsupport_iff_eventuallyEq.mp q
  have cx : Tendsto (Prod.mk t) (𝓝 x) (𝓝 (t, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hw' : d.W t =ᶠ[𝓝 x] 0 := hw.comp_tendsto cx
  have hq' : d.q t =ᶠ[𝓝 x] 0 := hq.comp_tendsto cx
  have ht : (d.W · x) =ᶠ[𝓝 t] 0 :=
    hw.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)
  unfold f Data.residual
  rw [h.vort, curl_op.congr hw', curl_op.zero, ht.deriv_eq, grad_op.congr hq', grad_op.zero]
  simp

/-!
### Decay and cost

Using compact impulse support, kernel estimates give inverse-square
decay of fixed-order spacetime jets for both potentials (`θ` and Biot–
Savart). Pay one derivative for taking curl. We track polynomial
costs, so this will also work after passing to sequences.
-/

private def cθ := shellC 3 * newtonC * 3 ^ 3

private theorem jet_kernel {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℝ → R3 → R3 →L[ℝ] F} (hK : RieszBound 1 newtonC K)
    (h : d.Sound D) {k : ℕ} {t A : ℝ}
    (hw : ∀ x, JetBoundAt k 1 1 (uncurry d.W) (t, x) A) (x) :
    JetBoundAt k 1 1 (uncurry (fun t => kconv (K 0) (d.W t))) (t, x)
      (cθ * D ^ 3 * A / (1 + ‖x‖) ^ 2) := by
  have hD := zero_lt_one.trans_le h.one
  have est := hK.jetNorm_joint_decay zero_lt_one (by norm_num)
    (h.W.of_le (nat_le_infty k)) hD h.suppW hw 0 x
  rw [show ((3 : ℕ) : ℝ) - 1 = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast] at est
  refine est.weaken ?_
  rw [mul_pow, div_one, ← mul_assoc (shellC 3 * _)]
  apply div_le_div_of_nonneg_left _ (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_left h.one _) _)
  have : 0 < shellC 3 := shellC_pos
  have : 0 ≤ A := (hw x).nonneg
  have := newtonC_pos
  positivity

private def spatial := diffCLMRight ℝ (curlCoeff (𝕜 := ℝ))

private def cb (k : ℕ) := ‖spatial‖ * (k + 1) * cθ

private theorem jet_decay (h : d.Sound D) {k : ℕ} {t A : ℝ}
    (hw : ∀ x, JetBoundAt (k + 1) 1 1 (uncurry d.W) (t, x) A) (x) :
    JetBoundAt k 1 1 (uncurry (fun t x => d.b t x - d.U)) (t, x)
      (cb k * D ^ 3 * A / (1 + ‖x‖) ^ 2) := by
  have j : JetBoundAt (k + 1) 1 1 (uncurry (fun t => biotSavart 0 (d.W t))) (t, x) _ :=
    h.jet_kernel bsKernel_bound hw x
  have hg := (j.fderiv zero_lt_one).map spatial
  simp only [max_self, Real.rpow_one, div_one] at hg
  refine (hg.weaken ?_).congr (Eventually.of_forall ?_)
  · simp only [cb, mul_div_assoc, mul_assoc, le_refl]
  · intro p
    rw [uncurry_apply_pair, h.by_curl, add_sub_cancel_left]
    exact curl_op.clm_right (f := fun t => biotSavart 0 (d.W t))
      (h.smooth_bs.differentiable (by simp) p)

omit [KernelTheory] in
private theorem drop_weight {x : R3} {A : ℝ} (h : 0 ≤ A / (1 + ‖x‖) ^ 2) :
    A / (1 + ‖x‖) ^ 2 ≤ A :=
  div_le_self (by simpa using (le_div_iff₀ (by positivity)).mp h)
    (one_le_pow₀ (by simp))

private theorem jet_b (h : d.Sound D) {k : ℕ} {t A : ℝ}
    (hw : ∀ x, JetBoundAt (k + 1) 1 1 (uncurry d.W) (t, x) A) (x) :
    JetBoundAt k 1 1 (uncurry d.b) (t, x) (cb k * D ^ 3 * A + ‖d.U‖) := by
  have hj := h.jet_decay hw x
  exact ((hj.weaken (drop_weight hj.nonneg)).add (JetBoundAt.const d.U)).congr
    (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

private theorem unweighted_θ (h : d.Sound D) {k : ℕ} {t A : ℝ}
    (hw : ∀ x, JetBoundAt k 1 1 (uncurry d.W) (t, x) A) (x) :
    JetBoundAt k 1 1 (uncurry d.θ) (t, x) (cθ * D ^ 3 * A) := by
  have j := h.jet_kernel newtonDivKernel_bound hw x
  exact j.weaken (drop_weight j.nonneg)

omit [KernelTheory] in
private theorem bc (h : d.Sound D) (k) : BoundedContDiff k (uncurry d.W) :=
  contDiff_bc (h.W.of_le (nat_le_infty _)) h.compact

theorem decays (h : d.Sound D) (I) : Decays (fun t x => d.b t x - d.U) I := by
  intro k
  obtain ⟨A, hw⟩ := h.bc (k + 1)
  refine ⟨cb k * D ^ 3 * A * k.factorial, fun t _ x => ?_⟩
  refine ((h.jet_decay (t := t) (fun y => hw (t, y) trivial) x).iter_le zero_lt_one le_rfl).trans
    (le_of_eq ?_)
  rw [max_self, Real.rpow_one, one_pow, div_one, div_mul_eq_mul_div]

theorem vc (h : d.Sound D) : CompleteVelocity ∞ d.b univ := by
  obtain ⟨A, hw⟩ := h.bc (0 + 1)
  exact CompleteVelocity.of_bounded (by simp) le_rfl ordConnected_univ
    (cxOn_of_contDiffOn h.smooth.contDiffOn isOpen_univ)
    (fun t _ x => (h.jet_b (k := 0) (t := t) (fun y => hw (t, y) trivial) x).norm_le)

end Sound
end Data

end

/-!
## Projection after the diagonal

`θ` is a second bounded potential in Col. As both choices give solenoidal fields,
Liouville makes their gradients identical. This identifies the projected Col
velocity (and yields all the Rapid force bounds).
-/

section
open scoped FastCol

variable [Scale]

abbrev strip (τ : 𝓡) := slab τ ×ˢ (univ : Set E)

variable {T : RepresentativeSequence ℝ} {τ : 𝓡} {C : ℝ}
  {d : RepresentativeSequence Data} {t : RepresentativeSequence ℝ}

theorem open_strip : IsOpen (strip τ) := isOpen_Ioo.prod isOpen_univ

namespace Global
variable (h : Global T τ C d)
include h

theorem time_pos : Ev i, 0 < T i := Represents.zero.lt h.time h.duration

theorem capture {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ Icc 0 (T i)) :
    ∃ s ∈ slab τ, Represents t s := by
  obtain ⟨s, hs, rt⟩ := Represents.zero.capture_Icc h.time ht
  exact ⟨s, slab_contains _ hs, rt⟩

theorem near {p : RepresentativeSequence (ℝ × R3)} (hf : Ev i, p i ∈ (d i).front) :
    ∃ q : RepresentativeSequence (ℝ × R3), ∃ a : RepresentativeSequence R3,
      (Ev i, (q i).1 ∈ wide (T i)) ∧
      (Ev i, a i ∈ bulk (d i).X (scalePower (-C) i)) ∧
      (Ev i, (d i).Y (q i).1 (a i) = (q i).2) ∧ Rapid (p - q) := by
  obtain ⟨q, hq, hr⟩ := (holds_or.mp hf).elim h.W.tsupport h.q.tsupport
  obtain ⟨hq₁, hq₂⟩ := holds_and.mp hq
  obtain ⟨a, ha⟩ := holds_exists.mp hq₂
  exact ⟨q, a, hq₁, (holds_and.mp ha).1, (holds_and.mp ha).2, hr⟩

/-- The support enclosure pays also for polynomial spatial tails
(at the level of ordinary representatives). -/
private theorem front {p : RepresentativeSequence (ℝ × R3)} (hf : Ev i, p i ∈ (d i).front) :
    (Ev i, (p i).1 ∈ Icc (-1) (T i + 1)) ∧ (fun i => (p i).2) ≼ scalePower C := by
  obtain ⟨q, a, ht, ha, eqn, err⟩ := h.near hf
  have hb : OnDeck C d a := by
    filter_upwards [ha, h.proper] with i hai hi
    have he := scalePower_pos (-C) i
    exact ⟨hai.1.trans (by linarith [hi.length]), Icc_subset_Icc (by linarith) (by linarith) hai.2⟩
  have gy := (h.Y _ a ht hb).value.congr eqn
  obtain ⟨z, rz⟩ := (poly_iff_represents (X := E)).mp gy.polyGrowth
  obtain ⟨s, hs, rs⟩ := wider.capture h.time ht
  have rp : Represents p (s, z) := (rs.prod rz).congr_rapid err
  exact ⟨((Represents.one.neg.lt rp.fst hs.1).and (rp.fst.lt (h.time.add Represents.one) hs.2)).mono
      (fun _ hi => ⟨hi.1.le, hi.2.le⟩),
    rp.snd.norm_le_exp_iff.mp (rz.norm_le_exp_iff.mpr gy)⟩

theorem sound : Ev i, (d i).Sound (scalePower (2 * C) i) := by
  have hf : Ev i, ∀ p ∈ tsupport (uncurry (d i).W),
      p ∈ Icc (-1) (T i + 1) ×ˢ Metric.closedBall 0 (scalePower (2 * C) i) := by
    refine holds_all.mpr fun p => holds_imp.mpr fun hp => ?_
    obtain ⟨ht, hg⟩ := h.front (p := p) (hp.mono fun _ hi => Or.inl hi)
    exact (ht.and (hg.lt_scalePower (by linarith [h.pos] : C < 2 * C))).mono
      fun _ hi => ⟨hi.1, mem_closedBall_zero_iff.mpr hi.2.le⟩
  filter_upwards [h.proper, hf] with i hi hs
  exact ⟨hi.W, hi.q, one_le_scalePower (by linarith [h.pos]) _,
    (fun t x hx => (hs (t, x) (subset_tsupport _ hx)).2),
    (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset
      (isClosed_tsupport _) (fun p => hs p)⟩

private theorem impulse_jet (ht : Ev i, t i ∈ lane (T i)) (k : ℕ) :
    Ev i, ∀ x, JetBoundAt k 1 1 (uncurry (d i).W) (t i, x) (scalePower ((k + 2) * C) i) := by
  refine holds_all.mpr fun x => ?_
  by_cases hf : Ev i, (t i, x i) ∈ tsupport (uncurry (d i).W)
  case neg =>
    exact (holds_not.mpr hf).mono fun _ hi =>
      (JetBoundAt.zero.congr (notMem_tsupport_iff_eventuallyEq.mp hi)).weaken (scalePower_pos ..).le
  have hx := (h.front (p := fun i => (t i, x i)) (hf.mono fun _ hi => Or.inl hi)).2.polyGrowth
  have j : Ev i, JetBoundAt k 1 (scalePower 0 i) (uncurry (d i).W)
    (t i, x i) (scalePower ((k + 2) * C) i) := by
    refine ev_jetAt_of_growth 1 (a := C - -C * k) (by linarith [h.pos]) ?_ ?_
    · exact h.proper.mono fun _ hs =>
        (hs.W.of_le (nat_le_infty _)).contDiffAt
    · intro j hj
      exact ((h.law t x ht hx).W j).mono_scalePower
        (by nlinarith [h.pos, show (j : ℝ) ≤ k by exact_mod_cast hj])
  simpa using j

omit h in
private theorem constant (r : ℝ) : (fun _ => r) ≼ scalePower 0 := by simpa using Growth.const r

private theorem coef (k : ℕ) (r : ℝ) :
    (fun i => r * scalePower (2 * C) i ^ 3 * scalePower ((((k + 1 : ℕ) : ℝ) + 2) * C) i) ≼
      scalePower (10 * C - -(10 * C) * k) := by
  refine (((constant r).mul_scalePower ((Growth.refl (scalePower _)).pow_scalePower 3)).mul_scalePower
    (Growth.refl (scalePower _))).mono_scalePower ?_
  push_cast
  nlinarith [h.pos]

omit h in
private theorem growth_of_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℕ → ℝ × R3 → F} {p : RepresentativeSequence (ℝ × R3)}
      {k : ℕ} {r : ℝ} {A : RepresentativeSequence ℝ}
    (ha : A ≼ scalePower r) (hj : Ev i, JetBoundAt k 1 1 (g i) (p i) (A i)) :
    (fun i => iteratedFDeriv ℝ k (g i) (p i)) ≼ scalePower r := by
  rw [show r = r - 0 * k from by simp]
  exact growth_deriv_budget (R := 1) (by simp only [inv_one, neg_zero]; exact constant 1) ha
    (hj.mono fun _ hi => ⟨one_pos, hi⟩)

variable [KernelTheory]

open Data.Sound

theorem cost (ht : Ev i, t i ∈ lane (T i)) (x : RepresentativeSequence R3) :
    GrowthAt (10 * C) (fun i => (d i).b) t x := by
  intro k
  refine growth_of_jet ((h.coef k (cb k)).add (h.U.mag.mono_scalePower (by nlinarith [h.pos]))) ?_
  filter_upwards [h.impulse_jet ht (k + 1), h.sound] with i hw hs
  exact hs.jet_b hw _

private theorem θ (ht : Ev i, t i ∈ lane (T i)) (x : RepresentativeSequence R3) :
    GrowthAt (10 * C) (fun i => (d i).θ) t x := by
  intro k
  refine growth_of_jet (h.coef k cθ) ?_
  filter_upwards [h.impulse_jet ht (k + 1), h.sound] with i hw hs
  exact (hs.unweighted_θ hw _).order (Nat.le_succ k)

end Global

private theorem liouville [NearlyInternal.ColKernelTheory]
    {P : AsymptoticVector3 → AsymptoticVector3} {f g : AsymptoticVector3 → 𝓡} {A B : ℝ}
    (hp : Regular P) (hf : Regular f) (hg : Regular g)
    (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖g x‖ ≤ B)
    (df : ∀ x, cdiv univ (fun y => P y + cgrad univ f y) x = 0)
    (dg : ∀ x, cdiv univ (fun y => P y + cgrad univ g y) x = 0)
    (x : AsymptoticVector3) : cgrad univ f x = cgrad univ g x := by
  let w y := f y - g y
  have dh y : clap univ w y = 0 := by
    have h := (df y).trans (dg y).symm
    rw [hp.atPoint.cdiv_add hf.atPoint.cgrad, hp.atPoint.cdiv_add hg.atPoint.cgrad,
      hf.atPoint.cdiv_cgrad, hg.atPoint.cdiv_cgrad] at h
    exact (hf.atPoint.clap_sub hg.atPoint).trans (sub_eq_zero.mpr (add_left_cancel h))
  have ht : w = fun _ => w x :=
    funext fun z => NearlyInternal.liouville_harmonic (hf.sub hg) dh
      (fun y => (norm_sub_le ..).trans (add_le_add (hA y) (hB y))) z x
  apply sub_eq_zero.mp
  rw [← hf.atPoint.cgrad_sub hg.atPoint]
  change cgrad univ w x = 0
  rw [ht, cgrad_const]

/-- Projected and tentative velocities have the same Col representative. -/
structure Projected (τ : 𝓡) (d : RepresentativeSequence Data) (u : 𝓡 → E → E) : Prop where
  w : Lift (fun i => (d i).w) u (strip τ)
  b : Lift (fun i => (d i).b) u (strip τ)
  force : Lift (fun i => (d i).f) (fun _ _ => (0 : E)) (strip τ)

namespace Global

variable (h : Global T τ C d)
include h

private theorem desc (Y : Type) {F : Type} [Model Y (fun _ => F)]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ModelNorm Y (fun _ => F)] {g : ℕ → ℝ → R3 → F} {a : ℝ}
    (hs : Ev i, ContDiff ℝ ∞ (uncurry (g i)))
    (hg : ∀ t x, (Ev i, t i ∈ lane (T i)) → PolyGrowth x → GrowthAt a g t x) :
    ∃ f : 𝓡 → E → Y, Lift g f (strip τ) ∧ ∀ s ∈ slab τ, ∀ z, ‖f s z‖ ≤ Real.exp a := by
  have ht : TameOn (fun i => uncurry (g i)) (strip τ) :=
    fun _ _ hp rp => (hg _ _ (narrower.mem h.time rp.fst hp.1) rp.snd.poly).tame hs
  obtain ⟨f, hf⟩ := ht.exists_sMRepOn Y
  refine ⟨curry f, hf, fun s hs z => ?_⟩
  obtain ⟨p, rp⟩ := exists_represents (s, z)
  exact (hf.repOn ⟨hs, trivial⟩ rp).norm_le_exp_iff.mpr
    (hg _ _ (narrower.mem h.time rp.fst hs) rp.snd.poly).value

private theorem vanish {Y F : Type} [Model Y (fun _ => F)]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ModelNorm Y (fun _ => F)] {g : ℕ → ℝ × R3 → F} {f : 𝓡 × E → Y}
    (hf : SMRepOn g f (strip τ))
    (hz : ∀ t x, Law C d t x → Rapid (fun i => g i (t i, x i)))
    {s : 𝓡} (hs : s ∈ slab τ) (z) : f (s, z) = 0 := by
  obtain ⟨p, rp⟩ := exists_represents (s, z)
  exact (hf.repOn ⟨hs, trivial⟩ rp).zero_iff.mpr
    (hz _ _ (h.law _ _ (narrower.mem h.time rp.fst hs) rp.snd.poly))

variable [KernelTheory]

/-- Pass both potentials down to Col, and identify their gradients
via Liouville and the two divergence equations. -/
theorem projected [NearlyInternal.ColKernelTheory] : ∃ u, Projected τ d u := by
  obtain ⟨W, hW, _⟩ := h.desc E (h.proper.mono fun _ hi => hi.W)
    (fun _ _ ht hx => (h.law _ _ ht hx).W)
  obtain ⟨q, hq, _⟩ := h.desc 𝓡 (h.proper.mono fun _ hi => hi.q)
    (fun _ _ ht hx => (h.law _ _ ht hx).q)
  obtain ⟨φ, hφ, bφ⟩ := h.desc 𝓡 (h.proper.mono fun _ hi => hi.φ)
    (fun _ _ ht hx => (h.law _ _ ht hx).φ)
  obtain ⟨θ, hθ, bθ⟩ := h.desc 𝓡 (h.sound.mono fun _ hi => hi.smooth_θ)
    (fun _ _ ht _ => h.θ ht _)
  obtain ⟨U, rU⟩ := (poly_iff_represents (X := E)).mp h.U.polyGrowth
  let velocity (f : 𝓡 → E → 𝓡) s z := U + W s z + CEu.ofVc (cgrad univ (f s) z)
  have hw : Lift (fun i => (d i).w) (velocity φ) (strip τ) :=
    ((SMRepOn.const rU).add hW).add (hφ.grad_snd (slice_open open_strip))
  have hv : Lift (fun i => (d i).b) (velocity θ) (strip τ) :=
    ((SMRepOn.const rU).add hW).add (hθ.grad_snd (slice_open open_strip))
  have hb : Lift (fun i => (d i).b) (velocity φ) (strip τ) := by
    apply hv.congr
    rintro ⟨s, z⟩ ⟨hs, _⟩
    have df := h.vanish (hw.coordDivergence_snd (slice_open open_strip)) (fun _ _ l => l.sol) hs
    have dg := h.vanish (hv.coordDivergence_snd (slice_open open_strip))
      (fun _ _ _ => Rapid.of_zero (h.sound.mono fun _ hi => hi.div _ _)) hs
    let F (y : AsymptoticVector3) := (s, CEu.ofVc y)
    have rF : Regular F := (RegularOn.const s).prod CEu.ofVc_smooth.regOn
    have mF : MapsTo F univ (strip τ) := fun _ _ => ⟨hs, trivial⟩
    have P := CEu.toVc_smooth.regOn.after
      ((RegularOn.const U).add (hW.regOn.comp rF mF))
    exact congrArg (fun v => U + W s z + CEu.ofVc v) (liouville P
      (hφ.regOn.comp rF mF) (hθ.regOn.comp rF mF)
      (bφ s hs) (bθ s hs) df dg z.toVc)
  refine ⟨velocity φ, hw, hb, (residual_lift open_strip hW hq hb).congr fun p hp => ?_⟩
  exact (h.vanish (residual_lift open_strip hW hq hw) (fun _ _ l => l.euler) hp.1 p.2).symm

/-- Force represents zero, with support controlling the tails. -/
theorem force {u : 𝓡 → E → E} (hu : Projected τ d u) (k : ℕ) (x : RepresentativeSequence R3)
    (ht : Ev i, t i ∈ Icc 0 (T i)) :
    Rapid (fun i => iteratedFDeriv ℝ k (uncurry (d i).f) (t i, x i)) := by
  by_cases hf : Ev i, (t i, x i) ∈ (d i).front
  · obtain ⟨s, hs, rt⟩ := h.capture ht
    obtain ⟨z, rz⟩ := (poly_iff_represents (X := E)).mp
      (h.front (p := fun i => (t i, x i)) hf).2.polyGrowth
    exact SMRepOn.iteratedFDeriv_rapid hu.force open_strip.uniqueDiffOn ⟨hs, trivial⟩ (rt.prod rz) k
  · apply Rapid.of_zero
    filter_upwards [holds_not.mpr hf, h.sound] with i hi hs
    have hc : IsClosed (d i).front := (isClosed_tsupport _).union (isClosed_tsupport _)
    have hz : uncurry (d i).f =ᶠ[𝓝 (t i, x i)] 0 :=
      (eventually_mem_set.mpr (hc.isOpen_compl.mem_nhds hi)).mono fun p hp => (hs.off_front hp).1
    rw [(hz.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

end Global

end

end HarmonicTransfer.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes
