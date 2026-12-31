module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Input
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Tests
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Rim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel

/-!
# Readback and Laplacian shift

A reader (`Reads`) measures the singular part of the seam data,
in terms of physical tests. We prove: vanishing of the reader gives
the desired regularity (Fourier duality); the property persists
under errors bounded in L²; and the incoming-pulse flux condition
gives a family of tests against which the reader asymptotically
vanishes (after a positive even-order shift).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Est
open Set Filter Topology Cyl ER Wave Wave.HF
open scoped Matrix.Norms.Elementwise Accelerate

open MeasureTheory Torus

/-! ## Duality from real tests -/

private lemma test_of_fast {u : FVec} (h : HH.Fast u) (he : HH.bar u = u) :
    ∃ ψ, TorTest ψ ∧ coeff ψ = u := by
  have hu (i) : (tor 3).Fast (u i) := fun s => (h s).eval i
  refine ⟨fun x i => synr (u i) x, ⟨fun x _ => contDiffAt_pi.mpr fun i => ?_,
    fun x k => funext fun i => congrArg Complex.re (per_syn _ x k)⟩, ?_⟩
  · exact (Complex.reCLM.contDiff.comp (hu i).torus.test.2).contDiffAt.of_le (by decide)
  · funext i
    change fc (fun x => (synr (u i) x : ℂ)) = _
    rw [show (fun x => (synr (u i) x : ℂ)) = syn (u i) from
      funext (ofReal_synr (congrFun he i))]
    exact fc_syn ((hu i 2).tor_summable (by norm_num))

set_option backward.isDefEq.respectTransparency.types false in
private lemma regular_of_test {f : FVec} {s k C : ℝ} (hf : HH.Has k f) (hC : 0 ≤ C)
    (h : ∀ ψ, TorTest ψ → ‖HH.pair f (coeff ψ)‖ ≤ C * HH.norm (-s) (coeff ψ)) :
    HH.Has s f := by
  refine ⟨2*C, HH.solid_bd.mpr (HScale.sq_of_dual HH.one_le (by positivity)
    (fun {b q} hb hq => ?_))⟩
  let u := HH.write b
  have hu : HH.Fast u := by
    intro j
    obtain ⟨B, hB⟩ := HH.model_fast_finite hb j
    exact ⟨B, HH.solid_write hB.toSq⟩
  have hu' : HH.Bd (-s) u q := HH.solid_write hq
  have he : HScale.seqPair b (HH.read f) = HH.pair u f := by
    change _ = HScale.seqPair (HH.read (HH.write b)) _
    rw [HH.read_write]
  rw [he, ← HH.pair_conj, Complex.norm_conj]
  have test (v) (hv : HH.Fast v) (hqv : HH.Bd (-s) v q) :
      ‖HH.pair f v + HH.pair f (HH.bar v)‖ ≤ C * (q+q) := by
    obtain ⟨ψ, hp, hc⟩ := test_of_fast (hv.add hv.bar)
      (by rw [HH.bar_add, HH.bar_bar, add_comm])
    rw [← hf.pair_add_right (hv _) (hv.bar _)]
    exact (hc ▸ h ψ hp).trans (mul_le_mul_of_nonneg_left
      (hqv.add hqv.bar).norm_le hC)
  have h1 := test u hu hu'
  have h2 := test _ (hu.smul Complex.I) (by simpa using hu'.smul Complex.I)
  rw [HH.bar_smul, HH.pair_smul_right, HH.pair_smul_right, Complex.conj_I,
    neg_mul, ← mul_neg, ← mul_add, norm_mul, Complex.norm_I, one_mul] at h2
  have h3 := (norm_add_le ..).trans (add_le_add h1 h2)
  rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_mul, norm_mul,
    Complex.norm_ofNat] at h3
  linarith only [h3]

private lemma tor_zero : TorTest 0 :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => rfl⟩

lemma coeff_zero : coeff 0 = 0 := by
  have h : Continuous (0 : Probe) := continuous_const
  simpa using (coeff_add h h).symm

namespace Lab
variable (m : Lab)

private lemma view_sup (a b) : Function.support (m.view a b) ⊆ Collar := by
  intro x hx
  by_contra hn
  exact hx (by simp [view, m.vec_zero _ hn, m.u_zero _ hn])

lemma view_test {a b} (ha : COn 60 a univ) (hb : COn 60 b univ) :
    FineTest (m.view a b) where
  reg x _ := by
    unfold view
    est
  compact := .of_support_subset_isCompact collar_compact (m.view_sup ..)
  off := fun hx => collar_ne (closure_minimal (m.view_sup ..) collar_closed hx) rfl

lemma view_support (a b) :
    tsupport (m.view a b) ⊆ tsupport a ∪ tsupport b := by
  refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_contra hn
  have ha := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport a from fun h => hn (.inl h))
  have hb := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport b from fun h => hn (.inr h))
  exact hx (by simp [view, ha.fderiv_eq, hb.eq_of_nhds])

/-- A vanishing obstruction reader gives the gain across the radial level. -/
theorem regular {W : Probe → ℂ} {f h : FVec}
    (hr : m.Reads f h W)
    (hv : ∀ ψ, Test ψ → W ψ = 0) :
    HH.Has (-1) f ∧ HH.Has 0 h := by
  obtain ⟨hf, hh, C, hC⟩ := hr
  have estm {a b} (ha : TorTest a) (hb : TorTest b) :
      ‖HH.pair f (coeff a) + HH.pair h (coeff b)‖ ≤
        |C| * (HH.norm 1 (coeff a) + HH.norm 0 (coeff b)) := by
    have hi := hC _ _ ha hb
    rw [hv _ (m.view_test ha.reg hb.reg).test, sub_zero] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (add_nonneg (HH.norm_nonneg ..) (HH.norm_nonneg ..)))
  constructor
  · refine regular_of_test hf (abs_nonneg C) (fun ψ hp => ?_)
    simpa [coeff_zero, HH.pair_zero_right, HH.norm_zero] using estm hp tor_zero
  · refine regular_of_test hh (abs_nonneg C) (fun ψ hp => ?_)
    simpa [coeff_zero, HH.pair_zero_right, HH.norm_zero] using estm tor_zero hp

end Lab

/-! ## Transfer between obstruction and seam reader -/

private lemma coeff_pd {f : Probe} (h : Cl 1 f) (j i) :
    coeff (pd j f) i = dp j (coeff f i) := by
  simpa only [show pd j (fun x => f x i) = fun x => pd j f x i from
    funext fun x => pd_apply j (h.diff x) i] using! (h.eval i).fcr_pd j

private lemma coeff0 {f : Probe} (h : Cl 0 f) : HH.Has 0 (coeff f) := by
  simpa using Cl.has_coeff (m := 0) h

private lemma energy_le {f : Probe} (h : Cl 0 f) :
    ∫ x, ‖f x‖ ^ 2 ∂μ 3 ≤ HH.norm 0 (coeff f)^2 := by
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun x => f x i ^ 2) (μ 3) :=
    integrable_μ ((h.eval i).cont.pow 2)
  refine (integral_mono (integrable_μ (h.cont.norm.pow 2)) (integrable_finsetSum _ hi)
    (fun x => len_sq (f x) ▸ pow_le_pow_left₀ (norm_nonneg _) (norm_le_len _) 2)).trans ?_
  rw [integral_finsetSum _ hi, (coeff0 h).pi_norm_sq, tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coeff, norm_fcr (memLp_μ (h.eval i).cont _), Real.sq_sqrt (by positivity)]

private lemma energy1 {f : Probe} (h : Cl 1 f) :
    HH.norm 1 (coeff f)^2 =
      HH.norm 0 (coeff f)^2 + ∑ j : Fin 3, HH.norm 0 (coeff (pd j f))^2 := by
  have h1 : HH.Has (0+1) (coeff f) := by simpa using h.coeff₁
  have h0 := coeff0 (h.lower zero_le_one)
  rw [← zero_add (1 : ℝ), h1.pi_norm_sq, h0.pi_norm_sq]
  simp only [fun i => norm_sq_dp (h1.eval i),
    fun j => (coeff0 (h.pd j)).pi_norm_sq, coeff_pd h,
    tsum_fintype, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

private lemma testCl {ψ} (h : TorTest ψ) : Cl 1 ψ :=
  h.cl.lower (by decide)

namespace Lab

/-- Cauchy–Schwarz in the number of fields and integrate. -/
private lemma energy_sum {ι : Type} [Fintype ι] {c : X 3 → ι → ℝ} {B : ℝ}
    (hc : ∀ x, len (c x) ≤ B)
    {f : ι → Probe} (hf : ∀ i, Cl 0 (f i)) :
    ∫ x, ‖∑ i, c x i • f i x‖ ^ 2 ∂μ 3 ≤ B^2 * ∑ i, HH.norm 0 (coeff (f i))^2 := by
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun x => ‖f i x‖ ^ 2) (μ 3) :=
    integrable_μ ((hf i).cont.norm.pow 2)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ hi).const_mul (B^2)) (.of_forall fun x => ?_)).trans ?_
  · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
    simp only [norm_smul]
    refine (Finset.sum_mul_sq_le_sq_mul_sq ..).trans ?_
    simp only [Real.norm_eq_abs, sq_abs, ← len_sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (len_nonneg _) (hc x) _) (by positivity)
  · rw [integral_const_mul, integral_finsetSum _ hi]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => energy_le (hf i)) (sq_nonneg _)

variable (m : Lab)

lemma size_view : ∃ C, ∀ a b, TorTest a → TorTest b →
    size (m.view a b) ≤ C * (HH.norm 1 (coeff a) + HH.norm 0 (coeff b)) := by
  let c x := X.cons (m.u m.L x) (m.vec m.L x)
  have cc : Continuous fun x => len (c x) := continuous_len.comp
    (continuous_iff_continuousAt.mpr fun x =>
      (show CAt 1 c x by unfold c; est).continuousAt)
  have cs : HasCompactSupport fun x => len (c x) :=
    .of_support_subset_isCompact collar_compact fun x hx => by
      by_contra hn
      exact hx (by simp [c, m.u_zero _ hn, m.vec_zero _ hn])
  obtain ⟨B, hB⟩ := cs.exists_bound_of_continuous cc
  refine ⟨Real.sqrt (B^2 / cvol 3), fun a b ha hb => ?_⟩
  let f : Fin 4 → Probe := Fin.cons b (fun j => pd j a)
  have e (x) : m.view a b x = ∑ i, c x i • f i x := by
    rw [Fin.sum_univ_succ, view, fderiv_eq_sum, add_comm]
    simp [c, f]
  have hf : ∀ i, Cl 0 (f i) :=
    Fin.cases ((testCl hb).lower zero_le_one) (fun i => (testCl ha).pd i)
  have h := energy_sum (c := c) (fun x => (le_abs_self _).trans (hB x)) hf
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity)
    (add_nonneg (HH.norm_nonneg ..) (HH.norm_nonneg ..)))
  rw [mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg _) (cvol_pos 3).le),
    div_mul_eq_mul_div, le_div_iff₀ (cvol_pos 3), mul_comm _ (cvol 3), size_sq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube 3)]
  · rw [← smul_eq_mul, ← integral_μ]
    simp_rw [← e] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    simp only [Fin.sum_univ_succ (n := 3), f, Fin.cons_zero, Fin.cons_succ]
    linarith only [energy1 (testCl ha), sq_nonneg (HH.norm 0 (coeff a)),
      mul_nonneg (HH.norm_nonneg 1 (coeff a)) (HH.norm_nonneg 0 (coeff b))]
  · intro x hx
    have hz : m.view a b x = 0 :=
      by_contra fun hn => hx (into_cube (collar_ball (m.view_sup _ _ hn)))
    simp [hz]

lemma transfer {f h} {W F : Probe → ℂ}
    (hr : m.Reads f h W) {C : ℝ} (hC : ∀ ψ, FineTest ψ → ‖F ψ - W ψ‖ ≤ C * size ψ) :
    m.Reads f h F := by
  obtain ⟨hf, hh, A, hA⟩ := hr
  obtain ⟨B, hB⟩ := m.size_view
  refine ⟨hf, hh, A + |C| * B, fun a b ha hb => ?_⟩
  rw [add_mul, mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hA _ _ ha hb) ?_)
  rw [norm_sub_rev]
  exact (hC _ (m.view_test ha.reg hb.reg)).trans
    (mul_le_mul (le_abs_self _) (hB _ _ ha hb) (size_nonneg _) (abs_nonneg _))

end Lab

/-! ## Laplacian shift for pulses -/

private lemma supp_pd (i) (f : Probe) : tsupport (pd i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

/-- (1−Δ)^j, componentwise in space. -/
def lap : ℕ → Probe → Probe
  | 0, f => f
  | j+1, f =>
      let u := lap j f
      fun x => u x - ∑ i : Fin 3, pd i (pd i u) x

lemma lap_reg (j) {f} (h : COn ⊤ f univ) : COn ⊤ (lap j f) univ := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro x _
    have := ih x trivial
    simp only [lap]
    est

lemma lap_support (j f) : tsupport (lap j f) ⊆ tsupport f := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have van {g : Probe} (hg : tsupport g ⊆ tsupport f) : g x = 0 := by
      by_contra h; exact hn (hg (subset_closure h))
    have hi (i) : pd i (pd i (lap j f)) x = 0 :=
      van ((supp_pd ..).trans ((supp_pd ..).trans ih))
    exact hx (by simp [lap, van ih, hi])

/-- Calculate the leading part assuming convergence of normalized derivatives.
`d` spatial scale, `s` normalizer, `v` leading covector. -/
lemma lap_lead {f : ℋ Probe} (hf : Ev (COn ⊤ f univ))
    {d : ℋ ℝ} (hd : Cv d 0)
    (x : ℋ (X 3)) (s : ℋ ℝ) (v : X 3) (g : ℕ → Ten ℝ)
    (h : ∀ w : List (Fin 3), Cv ((d ^ w.length * s) • pds w f x)
      ((w.map v).prod • g w.length))
    (j : ℕ) (w : List (Fin 3)) :
    Cv ((d ^ (w.length + 2*j) * s) • pds w (lap j f) x)
      (((-(v ⬝ᵥ v))^j * (w.map v).prod) • g (w.length + 2*j)) := by
  induction j generalizing w with
  | zero => simpa [lap] using h w
  | succ j ih =>
    let n := w.length + 2*(j+1)
    let c := (-(v ⬝ᵥ v)) ^ j * (w.map v).prod
    have hi (i) : Cv ((d^n*s) • pds w (pd i (pd i (lap j f))) x)
        ((v i * v i * c) • g n) := by
      have h' := ih (w ++ [i, i])
      rw [show v i * v i * c =
        (-(v ⬝ᵥ v)) ^ j * ((w.map v).prod * (v i * v i)) by unfold c; ring,
        show n = w.length + 2 + 2*j by unfold n; omega]
      simpa [pds_append, pds] using h'
    have hsum : Cv (∑ i, (d^n*s) • pds w (pd i (pd i (lap j f))) x)
        (∑ i, (v i * v i * c) • g n) :=
      tendsto_finsetSum _ (fun i _ => hi i)
    have hlow : Cv ((d^n*s) • pds w (lap j f) x) 0 := by
      rw [show n = 2 + (w.length + 2*j) by unfold n; omega]
      simpa [pow_add, smul_smul, ← mul_assoc] using! (hd.pow 2).smul (ih w)
    rw [← Finset.sum_smul, ← Finset.sum_mul] at hsum
    rw [show (-(v ⬝ᵥ v)) ^ (j+1) * (w.map v).prod = -((v ⬝ᵥ v) * c) by unfold c; ring,
      neg_smul, ← zero_sub]
    refine Cv.congr_ev (hlow.sub hsum) ?_
    evt [hf]
    have := lap_reg j hf x trivial
    simp only [lap]
    rw [pds_sub, pds_sum, smul_sub, Finset.smul_sum]
    · intro i _; est
    · exact this.lower le_top
    · est

private def Patch (f : Probe) := COn ⊤ f univ ∧ tsupport f ⊆ ball 1

namespace Patch
variable {f : Probe}

private lemma lap_ok (h : Patch f) (j) : Patch (lap j f) :=
  ⟨lap_reg j h.1, (lap_support ..).trans h.2⟩

private lemma pd_ok (h : Patch f) (i) : Patch (pd i f) :=
  ⟨fun x _ => (h.1 x trivial).pd i le_top, (supp_pd ..).trans h.2⟩

private lemma compact (h : Patch f) : HasCompactSupport f :=
  .of_support_subset_isCompact (ball_compact _) (subset_closure.trans h.2)

private lemma cd (h : Patch f) : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
  contDiff_iff_contDiffAt.mpr fun x => h.1 x trivial

private lemma tor (h : Patch f) : TorTest (roll f) :=
  ⟨fun _ _ => (contDiff_roll h.compact h.cd).contDiffAt.of_le (by decide), per_roll _⟩

private lemma cl (h : Patch f) : Cl 1 (roll f) := testCl h.tor

private lemma on_cube (h : Patch f) : EqOn (roll f) f (cube 3) :=
  roll_eqOn_cube (subset_closure.trans (h.2.trans into_cube))

private lemma bd (h : Patch f) :
    HH.Bd 0 (coeff (roll f)) (capCost * size f) :=
  cap_bd h.cd.continuous h.compact h.cl.cont fun _ hx => (congrArg norm (h.on_cube hx)).le

private lemma coeff_roll_pd (h : Patch f) (j i) :
    coeff (roll (pd j f)) i = dp j (coeff (roll f) i) := by
  rw [← pd_roll h.compact (h.cd.differentiable (by decide)), coeff_pd h.cl]

private lemma step (h : Patch f) (j i k) :
    coeff (roll (lap (j+1) f)) i k =
      coeff (roll (lap j f)) i k -
        ∑ a, dp a (dp a (coeff (roll (lap j f)) i)) k := by
  let g a := pd a (pd a (lap j f))
  have hj := h.lap_ok j
  have hs := h.lap_ok (j+1)
  have hg (a) : Patch (g a) := (hj.pd_ok a).pd_ok a
  have e : roll (lap j f) =
      roll (lap (j+1) f) + fun x => ∑ a, roll (g a) x := by
    refine per_ext (per_roll _) (fun x k => ?_) (fun x hx => ?_)
    · simp [fun g => per_roll g x k]
    · rw [hj.on_cube hx, Pi.add_apply, hs.on_cube hx]
      simp_rw [fun a => (hg a).on_cube hx]
      simp [lap, g]
  rw [eq_sub_iff_add_eq]
  conv => rhs; rw [e]
  rw [coeff_add hs.cl.cont (continuous_finsetSum _ (fun a _ => (hg a).cl.cont)),
    Pi.add_apply, Pi.add_apply]
  congr 1
  unfold coeff
  simp_rw [Finset.sum_apply]
  rw [fcr_sum (fun a => (continuous_pi_iff.mp (hg a).cl.cont i)), Finset.sum_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  change _ = coeff (roll (pd a (pd a (lap j f)))) i k
  rw [(hj.pd_ok a).coeff_roll_pd, hj.coeff_roll_pd]
  rfl

private lemma lambda (u : Torus.D 3) (k : Z 3) :
    u k - (∑ a, dp a (dp a u) k) = (brR 1 (lat k))^2 • u k := by
  have e (a) : dp a (dp a u) k = -(k a * k a : ℂ) * u k := by
    unfold dp
    linear_combination (((k a:ℂ) ^ 2) * u k) * Complex.I_sq
  have hn : 0 ≤ lat k ⬝ᵥ lat k := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [brR, Real.sq_sqrt (add_nonneg (sq_nonneg _) hn)]
  simp [dotProduct, lat, Complex.real_smul, e, add_mul, Finset.sum_mul]

private lemma shift (h : Patch f) (j : ℕ) :
    coeff (roll (lap j f)) = up ((2*j : ℕ):ℝ) (coeff (roll f)) := by
  funext i k
  unfold up liftR
  rw [Real.rpow_natCast]
  induction j with
  | zero => simp [lap]
  | succ j ih =>
    rw [h.step, lambda, ih, smul_smul, Nat.mul_succ, pow_add, mul_comm]

private lemma cv_H0 {p : ℋ Probe} (hp : Ev (Patch p))
    (h : Cv (size p) 0) : Cv (HH.norm 0 (coeff (roll p))) 0 :=
  squeeze_zero' (.of_forall fun _ => HH.norm_nonneg ..)
    (hp.mono fun h => h.bd.norm_le) (by simpa using h.const_mul capCost)

private lemma cv_H1 {p : ℋ Probe} (hp : Ev (Patch p))
    (h : Cv (size p) 0) (hd : ∀ i, Cv (size (pd i p)) 0) :
    Cv (HH.norm 1 (coeff (roll p))) 0 := by
  have c := ((cv_H0 hp h).pow 2).add (tendsto_finsetSum Finset.univ fun i _ =>
    (cv_H0 (hp.mono fun h => h.pd_ok i) (hd i)).pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero] at c
  have c := c.sqrt
  rw [Real.sqrt_zero] at c
  refine Cv.congr_ev c ?_
  evt [hp]
  simp_rw [← pd_roll hp.compact (hp.cd.differentiable (by decide))]
  rw [← energy1 hp.cl, Real.sqrt_sq (HH.norm_nonneg ..)]

end Patch

namespace Lab

variable (m : Lab)

private lemma view_roll {a b} (ha : Patch a) (hb : Patch b) :
    m.view (roll a) (roll b) = m.view a b := by
  funext x
  by_cases hx : x ∈ Collar
  · have hcube := into_cube (collar_ball hx)
    simp [view, hb.on_cube hcube,
      (ha.on_cube.eventuallyEq_of_mem (into_cube_nhds (collar_ball hx))).fderiv_eq]
  · simp [view, m.u_zero _ hx, m.vec_zero _ hx]

/-- Flux testing after Laplacian shift; small physical test sizes dispose of the
one-order errors hidden in `Reads`. -/
lemma reads_flux {W f h} (hr : m.Reads f h W) (hf : Flux m.T f h)
    {φ} (hp : Source.Valid φ)
    {n : ℋ ℕ} (hn : Follows n atTop)
    {a b : ℋ Probe}
    (hab : Ev (a = slice (m.T.pulse φ n) 0 ∧ b = slice (pd 0 (m.T.pulse φ n)) 0))
    (ha : Ev (COn ⊤ a univ ∧ tsupport a ⊆ ball 1))
    (hb : Ev (COn ⊤ b univ ∧ tsupport b ⊆ ball 1))
    {j : ℕ} (hj : m.c.r = 2*j+1)
    (h₁ : Cv (size (lap j a)) 0)
    (h₂ : ∀ i, Cv (size (pd i (lap j a))) 0)
    (h₃ : Cv (size (lap j b)) 0) :
    Cv (W (m.view (lap j a) (lap j b))) 0 := by
  have he : (m.c.r:ℝ)-1 = ↑(2*j : ℕ) := by rw [hj]; push_cast; ring
  have hv := (hf _ hp).comp hn
  have ha' : Ev (Patch a) := ha
  have hb' : Ev (Patch b) := hb
  have haL := ha'.mono fun h => h.lap_ok j
  have hbL := hb'.mono fun h => h.lap_ok j
  let z : ℋ ℂ := HH.pair f (coeff (roll (lap j a))) + HH.pair h (coeff (roll (lap j b)))
  have hz : Cv z 0 := by
    refine Cv.congr_ev hv ?_
    evt [ha', hb', hab]
    unfold z
    rw [ha'.shift, hb'.shift, hab.1, hab.2]
    dsimp only [Function.comp_apply]
    rw [he]; rfl
  obtain ⟨_, _, C, hC⟩ := hr
  have herr := ((Patch.cv_H1 haL h₁ h₂).add (Patch.cv_H0 hbL h₃)).const_mul C
  rw [add_zero, mul_zero] at herr
  have he' : Cv (z - W (m.view (lap j a) (lap j b))) 0 := by
    refine squeeze_zero_norm' ?_ herr
    change Ev _
    evt [haL, hbL]
    rw [← m.view_roll haL hbL]
    exact hC _ _ haL.tor hbL.tor
  simpa using hz.sub he'

end Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
