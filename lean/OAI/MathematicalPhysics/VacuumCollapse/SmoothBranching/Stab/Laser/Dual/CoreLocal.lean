module

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.CoreOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Localization and propagation for fronts

We extract a tiny window in which an expensive test stays expensive, then
isolate a Fourier component in the window by a trigonometric approximate
identity. We can work with finitely many derivatives of the field; the
price itself can be arbitrary linear subject to a polynomial bound at
one fewer derivative.

In this way we detect matched wave fronts (unless there was a low probe)
and can use nonstationary phase to read off a price front from a curved
packet as well. The shards of the parametrix have this structure at clean
ends; thus a front propagates, for a price or for a field.

For Hm3 following V.M's use of dual fronts. Here in place of semiclassical
microlocal analysis we work directly with probes supported in halos and
the shard equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual

set_option autoImplicit false

noncomputable section
open Ultra.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Cross WJ Ultra Filter Topology MeasureTheory Metric Set
open scoped ContDiff FastInstances FastInstances.Normed

local notation "X" => V 4

variable {o : Scale} {ι : Type}

/-! ## Localization -/

section
open SmoothBranching.Extensions

variable {v : Hy (Price ι)} {f : Hy (Signal ι)} {S : Set X}

-- One point resists all standard scales of localization, or we could
-- paste a global cheap multiplier that leaves the test unchanged.

theorem pinpoint (hs : Fits f S) (alive : 0 ≺ ‖v f‖) :
    ∃ x ∈ S, ∀ r : ℝ, 0 < r → ∃ χ : X → ℝ,
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall x r ∧
      ‖v f‖ ≲ ‖v (fun y => χ y • f y)‖ := by
  by_contra! h
  let p (s : Set X) :=
    ∃ a : X → ℝ, ContDiff ℝ ∞ a ∧ (∀ x ∈ s, ∀ᶠ y in 𝓝 x, a y = 1) ∧
      ∀ g : X → ℝ, ContDiff ℝ ∞ g → ‖v (fun y => (a y * g y) • f y)‖ ≺ ‖v f‖
  have full : p {x | Shades f x} := by
    refine hs.compact.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨fun _ => 0, contDiff_const, fun _ e => e.elim, fun _ _ => by
        simpa only [zero_mul, zero_smul, Pi.zero_def.symm, map_zero, norm_zero] using alive⟩
    · rintro s t st ⟨_, c, e, w⟩
      exact ⟨_, c, fun _ hx => e _ (st hx), w⟩
    · rintro s t ⟨a, ca, ea, wa⟩ ⟨b, cb, eb, wb⟩
      refine ⟨fun y => a y + b y * (1 - a y),
        ca.add (cb.mul (contDiff_const.sub ca)), ?_, fun g cg => ?_⟩
      · rintro x (hx | hx)
        · filter_upwards [ea x hx] with _ h using by rw [h]; ring
        · filter_upwards [eb x hx] with _ h using by rw [h]; ring

      · let G y := (1 - a y) * g y
        have ge : Ev (‖v (fun y => ((a y + b y * (1-a y)) * g y) • f y)‖ ≤
            ‖v (fun y => (a y * g y) • f y)‖ + ‖v (fun y => (b y * G y) • f y)‖) :=
          .of_forall (by
            intro
            simp only [G, add_mul, mul_assoc, add_smul, ← Pi.add_def, map_add]
            exact norm_add_le ..)
        ugrow [ge, wa g cg, wb G ((contDiff_const.sub ca).mul cg)]
    · intro x hx
      obtain ⟨r, hr, w⟩ := h _ (hs.shades_subset hx)
      let a : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
      refine ⟨ball x a.rIn, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x a.rIn_pos),
        a, a.contDiff, fun z hz => ?_, fun g cg => ?_⟩
      · exact (isOpen_ball.eventually_mem hz).mono fun _ m =>
          a.one_of_mem_closedBall (ball_subset_closedBall m)
      · exact w _ (a.contDiff.mul cg) (tsupport_mul_subset_left.trans (le_of_eq a.tsupport_eq))
  obtain ⟨a, _, e, w⟩ := full
  have eq : Ev (∀ y, (a y * 1) • f y = f y) := by
    refine ev_forall.mpr fun y => ?_
    by_cases hy : Ev (y ∈ tsupport f)
    · obtain ⟨_, hx, hn⟩ := hs.shades y hy
      filter_upwards [hn.ev (e _ hx)] with i h
      rw [h, mul_one, one_smul]
    · filter_upwards [ev_not.mpr hy] with i h
      simp [image_eq_zero_of_notMem_tsupport h]

  exact w (fun _ => 1) contDiff_const (.of_abs_le <| eq.mono fun h => by rw [funext h])

def pane (x : X) (C : ℝ) (n : ℕ) (a : X → ℝ) :=
  ContDiff ℝ ∞ a ∧ tsupport a ⊆ closedBall x (1 / (n+1 : ℝ)) ∧
  ∀ y ∈ closedBall x 1, jnorm n a y ≤ C

lemma std_pane (x : X) (n : ℕ) {a : X → ℝ} (ca : ContDiff ℝ ∞ a)
    (ha : tsupport a ⊆ closedBall x (1 / (n+1 : ℝ))) :
    Ev (pane x o.L n a) := by
  have ct : Continuous (jnorm n a) :=
    (ca.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)).continuous_jnorm
  obtain ⟨R, h⟩ := (isCompact_closedBall x 1).bddAbove_image ct.continuousOn
  exact (o.L_huge _ (.const R)).mono fun e => ⟨ca, ha, fun _ hy => (h ⟨_, hy, rfl⟩).trans e.le⟩

lemma hy_pane {x : X} {n : Hy ℕ} {a : Hy (X → ℝ)} (hn : Near atTop n)
    (h : Ev (pane x o.L n a)) :
    Fits a {x} ∧ Slow o a {x} ∧ Ev (ContDiff ℝ ∞ a) := by
  refine ⟨fun y hy => here_pt ?_, fun y hy m => ⟨?_, ?_⟩, h.mono (·.1)⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε p
    have e : Ev (1 / (n+1 : ℝ) < ε) :=
      hn.ev (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds p))
    filter_upwards [h, hy, e] with i h hy e
    exact (mem_closedBall.mp (h.2.1 hy)).trans_lt e
  · exact h.mono fun h =>
      (h.1.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
  · have e : Ev (jnorm m a y ≤ o.L) := by
      filter_upwards [hn.ev (eventually_ge_atTop m), h,
        hy.near.mem (closedBall_mem_nhds x one_pos)] with i le h hy
      exact (jnorm_mono le).trans (h.2.2 _ hy)
    exact Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) e) o.L_sub.1

theorem window (hs : Fits f S) (hf : ¬Cheap o v f) :
    ∃ x ∈ S, ∃ χ ψ : Hy (X → ℝ),
      (Fits χ {x} ∧ Slow o χ {x} ∧ Ev (ContDiff ℝ ∞ χ)) ∧
      (Fits ψ {x} ∧ Slow o ψ {x} ∧ Ev (ContDiff ℝ ∞ ψ)) ∧
      Ev (∀ y ∈ tsupport χ, ψ y = 1) ∧ ¬Cheap o v (fun y => χ y • f y) := by
  have hv : 1 ≲[o.poly] ‖v f‖ := not_not.mp hf
  obtain ⟨x, hx, h⟩ := pinpoint hs (v := v) (by ugrow [hv])
  obtain ⟨n, hn, ha⟩ := overspill (fun n => ∃ a b : X → ℝ,
      pane x o.L n a ∧ pane x o.L n b ∧
      (∀ y ∈ tsupport a, b y = 1) ∧ ‖v f‖ ≤ o.L * ‖v (fun y => a y • f y)‖)
    (fun n => by
      let d := 1 / (n+1 : ℝ)
      have p : 0 < d := by unfold d; positivity
      obtain ⟨a, ca, sa, C, _, hC⟩ := h _ (half_pos p)
      let b : ContDiffBump x := ⟨d/2, d, half_pos p, half_lt_self p⟩
      simp only [abs_norm] at hC

      filter_upwards [std_pane (o := o) x n ca (sa.trans (closedBall_subset_closedBall
        (half_lt_self p).le)), std_pane (o := o) x n b.contDiff (le_of_eq b.tsupport_eq),
        hC, o.L_huge _ (.const C)] with i pa pb hC lt
      exact ⟨a, b, pa, pb, fun _ hy => b.one_of_mem_closedBall (sa hy),
        hC.trans (mul_le_mul_of_nonneg_right lt.le (norm_nonneg _))⟩)
  obtain ⟨a, ha⟩ := ev_exists.mp ha
  obtain ⟨b, hab⟩ := ev_exists.mp ha
  rw [ev_and, ev_and, ev_and] at hab
  refine ⟨_, hx, _, _, hy_pane hn hab.1, hy_pane hn hab.2.1, hab.2.2.1, not_not.mpr ?_⟩
  ugrow [hv, hab.2.2.2, o.L_poly]

end

/-! ## A trigonometric approximate identity

For recovering plane probes we use powers of an average cosine. We only
need that the inverse normalizing mass is polynomial and that the relative
first moment decays polynomially.
-/

abbrev Q := closedBall (0 : X) 1

def meanCos (t : X) := (∑ i, Real.cos (t i)) / 4

def grain (n : ℕ) (t : X) := (meanCos t) ^ n
def mass (n : ℕ) := ∫ t in Q, grain n t
def moment (n : ℕ) := ∫ t in Q, grain n t * ‖t‖

lemma grain_cd (n : ℕ) {k : ℕ∞ω} : ContDiff ℝ k (grain n) := by
  unfold grain meanCos
  fun_prop

lemma grain_cont (n : ℕ) : Continuous (grain n) :=
  (grain_cd (k := 0) n).continuous

lemma single {x : ℝ} (h : |x| ≤ 1) :
    x ^ 2 / 3 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ |x| := by
  obtain ⟨a, b⟩ := abs_le.mp (Real.cos_bound h)
  have h1 : |x| ^ 4 ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) h (by decide)
  have h2 : |x| ^ 2 ≤ |x| := by simpa [pow_two] using mul_le_mul_of_nonneg_left h (abs_nonneg x)
  constructor <;> linarith only [a, b, h1, h2, sq_abs x, sq_nonneg x]

lemma meanCos_bound {t : X} (h : ‖t‖ ≤ 1) :
    ‖t‖ ^ 2 / 12 ≤ 1 - meanCos t ∧ 1 - meanCos t ≤ ‖t‖ := by
  have le i : |t i| ≤ ‖t‖ := norm_le_pi_norm t i
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (fun i => ‖t i‖₊)
  have e : ‖t‖ = |t i| := by rw [Pi.norm_def, hi]; rfl
  have l : 1 - Real.cos (t i) ≤ ∑ j, (1 - Real.cos (t j)) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (Real.cos_le_one _)) (Finset.mem_univ i)
  have r : (∑ j, (1 - Real.cos (t j))) ≤ ∑ _ : Fin 4, ‖t‖ :=
    Finset.sum_le_sum fun j _ => (single ((le j).trans h)).2.trans (le j)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at l r
  unfold meanCos
  constructor
  · rw [e, sq_abs]
    linarith only [l, (single ((le i).trans h)).1]
  · linarith only [r]

lemma compQ : IsCompact Q := isCompact_closedBall _ _
lemma measQ : MeasurableSet Q := compQ.measurableSet

lemma normQ {t} (h : t ∈ Q) : ‖t‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp h

lemma meanCos_nonneg {t} (h : t ∈ Q) : 0 ≤ meanCos t :=
  sub_le_self_iff _ |>.mp ((meanCos_bound (normQ h)).2.trans (normQ h))

lemma grain_nonneg (n) {t} (h : t ∈ Q) : 0 ≤ grain n t :=
  pow_nonneg (meanCos_nonneg h) _

lemma grain_int (n) : IntegrableOn (grain n) Q :=
  (grain_cont n).continuousOn.integrableOn_compact compQ

lemma mass_lower (n : ℕ) (pn : 0 < n) :
    (n : ℝ)⁻¹ ^ 4 * (1/2) ≤ mass n := by
  let r := (n : ℝ)⁻¹ / 2
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from pn)
  have p : (0:ℝ) < n := zero_lt_one.trans_le hn
  have pr : 0 ≤ r := by unfold r; positivity
  have le : closedBall (0 : X) r ⊆ Q :=
    closedBall_subset_closedBall (by unfold r; linarith only [inv_le_one_of_one_le₀ hn])
  calc
    _ = ∫ _ in closedBall (0 : X) r, (1/2 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_pi_closedBall _ pr,
        ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]
      unfold r; ring
    _ ≤ ∫ t in closedBall 0 r, grain n t := by
      apply setIntegral_mono_on
        (continuousOn_const.integrableOn_compact (isCompact_closedBall ..))
        ((grain_int n).mono_set le) measurableSet_closedBall

      intro t h
      have b := one_add_mul_le_pow (a := meanCos t - 1)
        (by linarith only [meanCos_nonneg (le h)]) n
      rw [add_sub_cancel] at b
      apply le_trans _ b
      have lo := (meanCos_bound (normQ (le h))).2.trans
        (show ‖t‖ ≤ (n : ℝ)⁻¹ / 2 from mem_closedBall_zero_iff.mp h)
      linarith only [mul_le_mul_of_nonneg_left lo p.le, mul_inv_cancel₀ p.ne']
    _ ≤ mass n := setIntegral_mono_set (grain_int n)
      ((ae_restrict_mem measQ).mono fun _ h => grain_nonneg _ h) (.of_forall fun _ h => le h)

lemma mass_pos {n} (h : 0 < n) : 0 < mass n :=
  lt_of_lt_of_le (by positivity) (mass_lower n h)

lemma grain_tail (n) {t} (h : t ∈ Q) :
    (n * (‖t‖ ^ 2 / 12)) ^ 5 / (Nat.factorial 5) * grain n t ≤ (1 : ℝ) := by
  let a := (n : ℝ) * (‖t‖ ^ 2 / 12)
  have m : meanCos t ≤ Real.exp (-(‖t‖ ^ 2 / 12)) :=
    le_trans (by linarith only [(meanCos_bound (normQ h)).1]) (Real.add_one_le_exp _)
  have g : grain n t ≤ Real.exp (-a) := by
    rw [show -a = (n : ℝ) * -(‖t‖ ^ 2 / 12) by rw [mul_neg], Real.exp_nat_mul]
    exact pow_le_pow_left₀ (meanCos_nonneg h) m n
  exact (mul_le_mul (Real.pow_div_factorial_le_exp a (by unfold a; positivity) 5)
    g (grain_nonneg _ h) (Real.exp_pos _).le).trans (by rw [← Real.exp_add]; simp)

lemma moment_nn (n) : 0 ≤ moment n :=
  setIntegral_nonneg measQ fun _ h => mul_nonneg (grain_nonneg _ h) (norm_nonneg _)

lemma moment_int (n) : IntegrableOn (fun t => grain n t * ‖t‖) Q :=
  ((grain_cont n).mul continuous_norm).continuousOn.integrableOn_compact compQ

-- Extract a point using the probability weight proportional to grain+mass.
-- If ‖t‖ isn't already very small, we're in the far tail (even after
-- dividing by the mass).

lemma moment_est (n) (pn : 0 < n) :
    ∃ t ∈ Q, moment n / mass n ≤
      (grain n t * ‖t‖ / (grain n t + mass n)) * (1 + volume.real Q) := by
  have p := mass_pos pn
  let f t := grain n t * ‖t‖ / (grain n t + mass n)
  have pos {t} (h : t ∈ Q) := add_pos_of_nonneg_of_pos (grain_nonneg n h) p
  have fc : ContinuousOn f Q :=
    ((grain_cont n).mul continuous_norm).continuousOn.div
      ((grain_cont n).add continuous_const).continuousOn (fun _ h => (pos h).ne')
  obtain ⟨t, ht, h⟩ := compQ.exists_isMaxOn ⟨0, by simp [Q]⟩ fc
  have c : IntegrableOn (fun _ : X => mass n) Q :=
    continuousOn_const.integrableOn_compact compQ
  refine ⟨t, ht, (div_le_iff₀ p).mpr ?_⟩
  calc
    _ ≤ ∫ x in Q, f t * (grain n x + mass n) :=
      setIntegral_mono_on (moment_int n) (((grain_int n).add c).const_mul _) measQ
        fun _ hx => (div_le_iff₀ (pos hx)).mp (h hx)
    _ = f t * (1 + volume.real Q) * mass n := by
      rw [integral_const_mul, integral_add (grain_int n) c, setIntegral_const, smul_eq_mul]
      unfold mass; ring

lemma moment_small {n : Hy ℕ} (pn : Ev (0 < n)) (h : 1 ≺[o.poly] Nat.cast n) :
    moment n / mass n ≺[o.poly] 1 := by
  obtain ⟨t, ht⟩ := ev_exists.mp (pn.mono fun hn => moment_est n hn)
  rw [ev_and] at ht
  have g : Ev (0 ≤ grain n t) := ht.1.mono (grain_nonneg n)
  have l := pn.mono (mass_lower n)
  have p := pn.mono mass_pos
  have p' : Ev ((0:ℝ) < n) := pn.mono (by intro _; exact_mod_cast id)
  have tail := ht.1.mono (grain_tail n)
  have nn : Ev (0 ≤ moment n) := .of_forall (moment_nn n)
  have lo1 : Ev (grain n t ≤ grain n t + mass n) := p.mono fun h => le_add_of_nonneg_right h.le
  have lo2 : Ev (mass n ≤ grain n t + mass n) := g.mono fun h => le_add_of_nonneg_left h
  have c : 0 < 1 + volume.real Q := by positivity
  have d : 0 < ((5 : ℕ).factorial : ℝ) := by norm_num
  ugrow [ht.2, h, g, l, p, p', tail, nn, lo1, lo2, c, d]

/-! ## Smoothing error -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ}

def residue (n : ℕ) (f : X → E) (x : X) :=
  ∫ t in Q, grain n t • (f (x + t) - f x)

theorem residue_est (n : ℕ) {f : X → E} {A : ℝ}
    (hc : ContDiff ℝ ↑(m+1) f) (h : ∀ x, jnorm (m+1) f x ≤ A) (x : X) :
    ContDiffAt ℝ m (residue n f) x ∧ jnorm m (residue n f) x ≤ A * moment n := by
  let k x t := grain n t • (f (x+t) - f x)
  have hk : ContDiff ℝ m (Function.uncurry k) :=
    (((grain_cd n).comp contDiff_snd).smul ((hc.comp (contDiff_fst.add contDiff_snd)).sub
      (hc.comp contDiff_fst))).of_le (by simp)
  refine ⟨contDiffAt_setIntegral_compact compQ (fun _ _ => hk.contDiffAt) (by simp),
    jnorm_le_iff.mpr fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (fun x => ∫ t in Q, k x t) x‖ ≤ _
  rw [iteratedFDeriv_setIntegral_compact compQ
      (fun _ _ => (hk.of_le (by exact_mod_cast hj)).contDiffAt),
    moment, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((moment_int n).const_mul _)
  filter_upwards [ae_restrict_mem measQ] with t ht
  change ‖iteratedFDeriv ℝ j (grain n t • ((fun z => f (z+t)) - f)) x‖ ≤ _

  have jl : (j : ℕ∞ω) < ↑(m+1) := by exact_mod_cast Nat.lt_succ_of_le hj
  have c := hc.of_le jl.le
  have d : ContDiff ℝ j (fun z => f (z+t)) := c.comp (contDiff_id.add contDiff_const)
  rw [iteratedFDeriv_const_smul_apply (f := (fun z => f (z+t)) - f) (d.sub c).contDiffAt, norm_smul,
    iteratedFDeriv_sub_apply d.contDiffAt c.contDiffAt, iteratedFDeriv_comp_add_right,
    Real.norm_eq_abs, abs_of_nonneg (grain_nonneg _ ht), mul_left_comm A]
  apply mul_le_mul_of_nonneg_left _ (grain_nonneg _ ht)
  simpa only [add_sub_cancel_left] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => hc.differentiable_iteratedFDeriv jl _)
    (fun z _ => (le_of_eq norm_fderiv_iteratedFDeriv).trans
      ((iteratedFDeriv_le_jnorm (Nat.succ_le_succ hj)).trans (h z)))
    (mem_univ x) (mem_univ (x+t))

lemma residue_jet {f : Hy (X → E)}
    (h : ∀ y : Hy X, JetAt o.poly (m+1) 1 f y) (n : Hy ℕ) (x : Hy X) :
    JetAt o.poly m (moment n) (residue n f) x := by
  obtain ⟨C, hc, _, ha⟩ := jetAt_uniform o.poly (fun _ => True) (fun _ => m+1)
    (fun _ => 1) (fun _ => f) (fun y => y) (fun y _ => h y)
  simp only [true_implies, abs_one, mul_one] at ha
  apply JetAt.of_bound (B := C * moment n) (by ugrow [hc])
  exact ha.mono fun h => residue_est _ (contDiff_iff_contDiffAt.mpr (fun _ => (h _).1))
    (fun _ => (h _).2) _

end

lemma finite_witness (b : Budget) (p : Hy (ℕ → Prop))
    (h : ∀ n : Hy ℕ, Ev (0 < n) → (1 ≺[b] Nat.cast n) → Ev (p n)) :
    ∃ n : Hy ℕ, Nat.cast n ≲[b] 1 ∧ Ev (0 < n) ∧ Ev (p n) := by
  obtain ⟨C, hc, cp, ha⟩ := b.uniform (fun k => 0 < k ∧ ¬ p k)
    Nat.cast (fun _ => 1) (fun k hk => not_not.mp (fun s =>
      (ev_not.mp (ev_and.mp hk).2) (h k (ev_and.mp hk).1 s)))
  rw [← b.bound_one] at hc
  simp only [abs_one, mul_one, Nat.abs_cast] at ha
  refine ⟨⌊C⌋₊ + 1, ?_, .of_forall (Nat.zero_lt_succ _), ha.mono fun e => ?_⟩
  · simp only [Nat.cast_add, Nat.cast_one]
    ugrow [hc, show Ev (0 ≤ (⌊C⌋₊ : ℝ)) from .of_forall (Nat.cast_nonneg _),
      cp.mono (fun h => Nat.floor_le h.le)]
  · exact of_not_not (fun k => not_le_of_gt (Nat.lt_floor_add_one C)
      (by exact_mod_cast e _ ⟨Nat.zero_lt_succ _, k⟩))

/-! ## Filtering -/

def tone (q x : X) := Complex.exp (Complex.I * (q ⬝ᵥ x : ℝ))

lemma tone_zero (x : X) : tone 0 x = 1 := by simp [tone]

lemma norm_tone (q x : X) : ‖tone q x‖ = 1 := by simp [tone, Complex.norm_exp]

lemma tone_cd (q) {k : ℕ∞ω} : ContDiff ℝ k (tone q) := by
  change ContDiff ℝ k (fun x : X => Complex.exp (Complex.I * Complex.ofRealCLM (∑ i, q i * x i)))
  fun_prop

variable [Fintype ι]

def kernel (n : ℕ) (q t : X) := (grain n t : ℂ) * tone (-q) t

def extract (ψ : X → ℝ) (u : Signal ι) (n : ℕ) (q : X) : Signal ι :=
  fun x => ψ x • ∫ t in Q, kernel n q t • u (x+t)

lemma extract_zero {ψ : X → ℝ} {u : Signal ι} (hu : Continuous u)
    (hold : (fun x => ψ x • u x) = u) (n : ℕ) :
    extract ψ u n 0 - mass n • u = fun x => ψ x • residue n u x := by
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, extract, kernel, neg_zero, tone_zero, mul_one,
    Complex.coe_smul]
  have h₁ : IntegrableOn (fun t => grain n t • u (x+t)) Q :=
    ((grain_cont n).smul (hu.comp (continuous_const.add continuous_id))).continuousOn.integrableOn_compact
      compQ
  simp only [residue, smul_sub]
  rw [integral_sub h₁ ((grain_int n).smul_const _), integral_smul_const, smul_sub,
    smul_comm (ψ x) (∫ t in Q, grain n t) (u x),
    show ψ x • u x = u x from congrFun hold x]

  rfl

section

variable {S : Set X} {v : Hy (Price ι)} {m : ℕ} {u : Hy (Signal ι)} {ψ : Hy (X → ℝ)}

-- At superpolynomial n we have smoothed the local test modulo negligible
-- errors (after normalization). Descend to polynomial n while still
-- seeing it.

lemma affordable_n (h : Sound o v m S) (sup : Fits ψ S) (c : Reg o m ψ S)
    (hold : Ev ((fun x => ψ x • u x) = u))
    (hu : ∀ y : Hy X, JetAt o.poly (m+1) 1 u y) (alive : ¬Cheap o v u) :
    ∃ n : Hy ℕ, Nat.cast n ≲[o.poly] 1 ∧ ¬Cheap o v (extract ψ u n 0) := by
  have ct : Ev (Continuous u) := by
    have e : Ev (∀ x, ContinuousAt u x) :=
      ev_forall.mpr fun y => (hu y).cd.mono fun e => e.continuousAt
    exact e.mono continuous_iff_continuousAt.mpr
  have alive' : 1 ≲[o.poly] ‖v u‖ := not_not.mp alive
  obtain ⟨n, nc, pn, cmp⟩ := finite_witness o.poly
    (fun n => mass n * ‖v u‖ ≤ 2 * ‖v (extract ψ u n 0)‖)
    (fun n pn big => by
      have pos := pn.mono mass_pos
      let err : Hy (Signal ι) := (mass n)⁻¹ • (fun x => ψ x • residue n u x)
      have mist : Mist o m err S := by
        intro y hy
        refine tiny_jet ?_ (((c y hy).smul (residue_jet hu n y) (.const _)).const_smul .rfl)
        simpa [div_eq_inv_mul] using moment_small pn big
      have cheap : Cheap o v err := h.mist
        ((sup.smul_right (residue n u)).smul_left (fun _ => (mass n)⁻¹)) mist

      unfold Cheap at cheap
      have half : Ev (‖v err‖ ≤ ‖v u‖ / 2) := by ugrow [cheap, alive']
      filter_upwards [half, ct, hold, pos] with i half ct hold pos
      dsimp only [err] at half
      rw [← extract_zero ct hold, LinearMap.map_smul_of_tower, map_sub,
        LinearMap.map_smul_of_tower, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos pos] at half
      have le := (inv_mul_le_iff₀ pos).mp half
      have le' := norm_sub_norm_le (mass n • v u) (v (extract ψ u n 0))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos pos, norm_sub_rev] at le'
      linarith only [le, le'])
  refine ⟨n, nc, not_not.mpr ?_⟩
  have pos : Ev ((0:ℝ) < n) := pn.mono (by intro _; exact_mod_cast id)
  ugrow [nc, alive', pos, cmp, pn.mono (mass_lower n)]

end

/-! ## Isolating one frequency -/

lemma tone_add (p q t : X) : tone (p + q) t = tone p t * tone q t := by
  simp only [tone, add_dotProduct, Complex.ofReal_add, mul_add, Complex.exp_add]

def jump (i : Fin 4 × Bool) : X :=
  Pi.single i.1 (if i.2 then -1 else 1)

lemma sum_jump (t : X) :
    ∑ i, tone (-jump i) t = 8 * (meanCos t : ℂ) := by
  have h (i : Fin 4) :
      tone (-jump (i, true)) t + tone (-jump (i, false)) t =
        2 * (Real.cos (t i) : ℂ) := by
    simp [tone, jump, Complex.cos, mul_comm Complex.I]
    ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, h, ← Finset.mul_sum, meanCos]
  push_cast
  ring

lemma kernel_step (n) (q t) :
    ∑ i, kernel n (q + jump i) t = 8 * kernel (n+1) q t := by
  simp only [kernel, neg_add, tone_add, ← Finset.mul_sum, sum_jump, grain, pow_succ,
    Complex.ofReal_mul]
  ring

-- One power at a time: the price is an average over unit frequency steps,
-- so there's a path to one term with price at least as high.

lemma wander {u : Signal ι} (hu : Continuous u)
    (ψ : X → ℝ) (v : Price ι) (n : ℕ) (q : X) :
    ∃ p, ‖p‖ ≤ ‖q‖ + (n : ℝ) ∧ ‖v (extract ψ u n q)‖ ≤ ‖v (extract ψ u 0 p)‖ := by
  induction n generalizing q with
  | zero => exact ⟨q, by simp, le_rfl⟩
  | succ n ih =>
    have e : ∑ i, extract ψ u n (q + jump i) = (8 : ℂ) • extract ψ u (n+1) q := by
      funext x
      simp only [Pi.smul_apply, Finset.sum_apply, extract, ← Finset.smul_sum]
      rw [← integral_finsetSum]
      · simp only [← Finset.sum_smul, kernel_step, mul_smul, integral_smul]
        rw [smul_comm]
      · intro i _
        have k : Continuous (kernel n (q + jump i)) :=
          (Complex.continuous_ofReal.comp (grain_cont _)).mul (tone_cd (k := 0) _).continuous
        exact (k.smul (hu.comp (continuous_const.add continuous_id))).continuousOn.integrableOn_compact
          compQ
    have le : (∑ _ : Fin 4 × Bool, ‖v (extract ψ u (n+1) q)‖) ≤
        ∑ i, ‖v (extract ψ u n (q + jump i))‖ := by
      apply le_trans _ (norm_sum_le ..)
      rw [← map_sum, e, map_smul, norm_smul]
      norm_num
    obtain ⟨i, _, h⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty le
    obtain ⟨p, a, b⟩ := ih (q + jump i)
    have j : ‖jump i‖ = 1 := by cases h' : i.2 <;> simp [jump, Pi.norm_single, h']
    exact ⟨p, by push_cast; linarith [norm_add_le q (jump i)], h.trans b⟩

/-- A probe at frequency `q` in window `χ`. -/
def toneProbe (q : X) (χ : X → ℝ) (c : ι → ℂ) : Signal ι :=
  fun x => tone q x • (χ x • c)

lemma expand [DecidableEq ι] {χ ψ : X → ℝ} {a : X} {f u : Signal ι}
    (hu : Continuous u) (e : u = fun x => χ x • f x)
    (h₁ : tsupport u ⊆ ball a (1/2)) (h₂ : tsupport ψ ⊆ ball a (1/2))
    (q : X) :
    extract ψ u 0 q =
      ∑ i, duality f (toneProbe (-q) χ (Pi.single i 1)) • toneProbe q ψ (Pi.single i 1) := by
  let g x := tone (-q) x • u x
  have cg : Continuous g := (tone_cd (k := 0) _).continuous.smul hu
  have ig : Integrable g := cg.integrable_of_hasCompactSupport <|
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) <|
      (tsupport_smul_subset_right _ _).trans (h₁.trans ball_subset_closedBall)
  have eq (i) : duality f (toneProbe (-q) χ (Pi.single i 1)) = (∫ x, g x) i := by
    change _ = ContinuousLinearMap.proj (R := ℝ) i (∫ x, g x)
    rw [← ContinuousLinearMap.integral_comp_comm _ ig]
    simp [duality, toneProbe, g, e]
  funext x i
  simp only [Finset.sum_apply, toneProbe, Pi.smul_apply, Pi.single_apply]

  simp only [eq, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hx : ψ x = 0
  · simp [extract, hx]
  have eg (t : X) : kernel 0 q t • u (x+t) = tone q x • g (x+t) := by
    simp only [kernel, grain, pow_zero, Complex.ofReal_one, one_mul, g, ← mul_smul,
      tone, dotProduct_add, neg_dotProduct, Complex.ofReal_add, Complex.ofReal_neg,
      ← Complex.exp_add]
    ring_nf
  have gone (t) (h : t ∉ Q) : kernel 0 q t • u (x+t) = 0 := by
    suffices u (x+t) = 0 by rw [this, smul_zero]
    by_contra ne
    have ha : dist (x+t) a < 1/2 := h₁ (subset_tsupport _ ne)
    have hb : dist x a < 1/2 := h₂ (subset_tsupport _ hx)
    apply h
    rw [mem_closedBall_zero_iff, ← dist_self_add_right t x, dist_comm]
    linarith only [ha, hb, dist_triangle_right (x+t) x a]
  rw [extract, setIntegral_eq_integral_of_forall_compl_eq_zero gone]
  simp only [eg, integral_smul, integral_add_left_eq_self g, Pi.smul_apply]
  simp [Complex.real_smul]
  ring

lemma cheap_sum {v : Hy (Price ι)} {g : Hy (ι → Signal ι)}
    (h : ∀ i : ι, Cheap o v (g i)) (s : Finset ι) :
    Cheap o v (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Cheap.zero («ω» := o) (v := v))
  | insert i _ ne ih =>
      simp only [Finset.sum_insert ne]
      exact (h i).add ih

/-- If a test isn't cheap, we can find a matched pair of plane probes in
a point halo: the price on one, times the opposite coefficient of the
test, isn't negligible. -/
theorem extract_plane {v : Hy (Price ι)} {f : Hy (Signal ι)} {S : Set X} {m : ℕ}
    (h : Sound o v m S) (hs : Fits f S)
    (hf : Reg o (m+1) f S) (alive : ¬Cheap o v f) :
    ∃ x ∈ S, ∃ χ ψ : Hy (X → ℝ),
      (Fits χ {x} ∧ Slow o χ {x} ∧ Ev (ContDiff ℝ ∞ χ)) ∧
      (Fits ψ {x} ∧ Slow o ψ {x} ∧ Ev (ContDiff ℝ ∞ ψ)) ∧
      ∃ (q : Hy X) (c : ι → ℂ), (‖q‖ ≲[o.poly] 1) ∧
        ¬Cheap o v (duality f (toneProbe (-q) χ c) • toneProbe q ψ c) := by
  classical
  obtain ⟨x, hx, χ, ψ, a, b, e, hne⟩ := window hs alive
  refine ⟨_, hx, _, _, a, b, ?_⟩
  have i : {x} ⊆ S := singleton_subset_iff.mpr hx
  let u : Hy (Signal ι) := fun y => χ y • f y
  have su : Fits u {x} := a.1.smul_right _
  have ju := ((a.2.1.reg (m+1)).smul (hf.mono i)).all su
  have hold : Ev ((fun y => ψ y • u y) = u) := by
    filter_upwards [e] with _ e
    funext y
    by_cases hy : χ y = 0
    · simp [u, hy]
    · rw [e y (subset_tsupport _ hy), one_smul]

  obtain ⟨n, hn, ne⟩ := affordable_n (h.mono i) b.1 (b.2.1.reg m) hold ju hne
  have ct : Ev (Continuous u) := by
    have e : Ev (∀ y, ContinuousAt u y) :=
      ev_forall.mpr fun y => (ju y).cd.mono fun h => h.continuousAt
    exact e.mono continuous_iff_continuousAt.mpr
  obtain ⟨q, hq⟩ := ev_exists.mp (ct.mono fun c => wander c ψ v n 0)
  simp only [norm_zero, zero_add, ev_and] at hq
  have nq : ¬ Cheap o v (extract ψ u 0 q) :=
    fun k => ne (fun a => k (a.trans (.of_le (.of_forall (norm_nonneg _)) hq.2)))
  have pq : ‖q‖ ≲[o.poly] 1 :=
    Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) hq.1) hn
  by_contra! fail
  let g : Hy (ι → Signal ι) := fun i =>
    duality f (toneProbe (-q) χ (Pi.single i 1)) • toneProbe q ψ (Pi.single i 1)
  apply nq
  apply (cheap_sum (g := g) (fun _ => fail q _ pq) Finset.univ).congr
  have mem := ball_mem_nhds x (half_pos one_pos)
  filter_upwards [ct, su.pt mem, b.1.pt mem] with _ c supp supp'
  exact (expand c rfl supp supp' q).symm

/-! ## Nonstationary phase for two carriers -/

variable {p q x : X} {f g : Hy (Signal ι)} {b d : Hy ℝ} {S : Set X}

/-- Proof tool for packets. Full symbol bounds in a compact set, phase jet bounds
on the amplitude support; covector `p`. The slow case is included (`p = 0`). -/
def Carrier (o : Scale) (p : X) (b : Hy ℝ) (f : Hy (Signal ι)) : Prop :=
  ∃ (a : Hy (Signal ι)) (φ : Hy (X → ℝ)), Ev (f = start b φ a) ∧ Fits a univ ∧
    ∀ y : Hy X, Ev (y ∈ tsupport a) →
      AllJetAt o.sub 1 a y ∧ AllJetAt o.sub 1 φ y ∧ Near (𝓝 p) (grad φ y)

lemma carrier_zero (s : Fits f S) (h : Slow o f S) (b : Hy ℝ) :
    Carrier o 0 b f := by
  have zero (y : X) : grad (0 : X → ℝ) y = 0 := funext fun _ => pd_zero
  refine ⟨f, 0, .of_forall ?_, s.mono (subset_univ _), fun y _ =>
    ⟨h.all s y, .zero, by simp only [zero]; exact .const _⟩⟩
  intro
  funext y
  simp [start]

lemma carrier_beamlet (h : Beamlet o x p f) :
    ∃ b : Hy ℝ, Mid o b ∧ Carrier o p b f := by
  obtain ⟨b, q, c, hb, hq, hc, e⟩ := h
  have s := (kick_iff.mp hc).1
  refine ⟨b, hb, _, _, e, s.mono (subset_univ _), fun y hy => ⟨hc.jets y, ?_, ?_⟩⟩
  · simpa only [one_mul] using! (AllJetAt.const (near_budget hq)).bilinear dotX
      (.id (s y hy).budget)
  · exact hq.congr (.of_forall (by
      intro
      funext i
      change q i = fderiv ℝ (dotX q) y (Pi.single i 1)
      rw [(dotX q).fderiv]
      exact (by rw [dotProduct_single, mul_one] : q i = q ⬝ᵥ Pi.single i 1)))

lemma grad_cost {φ : Hy (X → ℝ)} {y : Hy X}
    (h : Near (𝓝 p) (grad φ y)) (hp : p ≠ 0) {α : Budget} :
    1 ≲[α] ‖fderiv ℝ φ y‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  have pos : 0 < ‖p i‖ / 2 := half_pos (norm_pos_iff.mpr hi)
  have le : Ev (‖p i‖ / 2 ≤ ‖fderiv ℝ φ y‖) := by
    filter_upwards [(Near.const _).ev_lt (h.apply i).norm (half_lt_self
      (norm_pos_iff.mpr hi))] with _ h
    exact h.le.trans (by simpa [Pi.norm_single] using!
      (fderiv ℝ φ y).le_opNorm (Pi.single i 1))
  ugrow [pos, le]

lemma grad_mix {φ ψ : Hy (X → ℝ)} {y : Hy X} {r : Hy ℝ} {c : ℝ}
    (hφ : AllJetAt o.sub 1 φ y) (hψ : AllJetAt o.sub 1 ψ y)
    (h : Near (𝓝 p) (grad φ y)) (k : Near (𝓝 q) (grad ψ y))
    (hr : Near (𝓝 c) r) :
    AllJetAt o.sub 1 (φ + r • ψ) y ∧
      Near (𝓝 (p + c • q)) (grad (φ + r • ψ) y) := by
  have j : AllJetAt o.sub 1 (r • ψ) y := by
    have r1 : r ≲[o.sub] 1 := by ugrow [(near_budget (α := o.sub) hr)]
    simpa only [one_mul] using! hψ.const_smul r1
  refine ⟨hφ.add j, (h.add (hr.smul k)).congr ?_⟩
  filter_upwards [(hφ 1).cd, (j 1).cd] with _ h j
  funext i
  change pd i φ y + r • pd i ψ y = pd i (φ + r • ψ) y
  rw [pd_add (h.differentiableAt (by decide)) (j.differentiableAt (by decide)), pd_const_smul]

lemma dot_support (a c : Signal ι) :
    tsupport (fun y => a y ⬝ᵥ c y) ⊆ tsupport a ∩ tsupport c := by
  apply subset_inter
  · exact closure_mono (fun y h e => h (by dsimp only; rw [e, zero_dotProduct]))
  · exact closure_mono (fun y h e => h (by dsimp only; rw [e, dotProduct_zero]))

lemma osc_factor {b : ℝ} (hb : b ≠ 0) (d : ℝ)
    (a c : Signal ι) (φ ψ : X → ℝ) :
    duality (start b φ a) (start d ψ c) =
      ∫ y, Complex.exp (Complex.I * ↑(b⁻¹ : ℝ) * ((φ + (b/d) • ψ) y : ℂ)) • (a y ⬝ᵥ c y) := by
  unfold duality
  refine integral_congr_ae (.of_forall (fun y => ?_))
  dsimp only [start]
  rw [smul_dotProduct, dotProduct_smul, ←mul_smul, ←Complex.exp_add,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul (b/d)]
  congr 2
  push_cast
  have h : (b : ℂ)⁻¹ * b = 1 := inv_mul_cancel₀ (by exact_mod_cast hb)
  rw [mul_add, div_eq_mul_inv (b : ℂ), ← mul_assoc (Complex.I * (b:ℂ)⁻¹),
    mul_assoc Complex.I _ ((b : ℂ) * (d : ℂ)⁻¹), ← mul_assoc (b : ℂ)⁻¹, h, one_mul]

lemma carrier_collision (hf : Carrier o p b f) (hg : Carrier o q d g)
    (hb : Mid o b) (h : Ev (b ≤ d))
    (ne : ¬(‖duality f g‖ ≺[o.poly] 1)) :
    ∃ c : ℝ, 0 ≤ c ∧ p + c • q = 0 := by
  have unit : Ev (b/d ∈ Icc (0:ℝ) 1) :=
    (hb.pos.and h).mono fun t => ⟨div_nonneg t.1.le (t.1.le.trans t.2),
      (div_le_one (t.1.trans_le t.2)).mpr t.2⟩
  obtain ⟨c, hc, n⟩ := isCompact_Icc.exists_near unit
  refine ⟨c, hc.1, ?_⟩
  by_contra bad
  obtain ⟨a, φ, ef, s, hf⟩ := hf
  obtain ⟨z, ψ, eg, _, hg⟩ := hg
  let w : Hy (X → ℝ) := φ + (b/d) • ψ
  let A : Hy (X → ℂ) := fun y => a y ⬝ᵥ z y
  obtain ⟨K, k, sk⟩ := s.enclose'
  have sup : Ev (Function.support A ⊆ K) :=
    sk.mono fun j _ h => j (dot_support _ _ (subset_tsupport _ h)).1
  apply ne
  refine hb.negl (.of_forall one_ne_zero) (fun N => ?_)
  have osc := nonstationary (b := o.sub) (A := 1) (φ := w) volume b⁻¹ N k sup (fun y hy => by
    obtain ⟨j1, jφ, hφ⟩ := hf y (hy.mono fun h => (dot_support _ _ h).1)
    obtain ⟨j2, jψ, hψ⟩ := hg y (hy.mono fun h => (dot_support _ _ h).2)
    obtain ⟨j, nh⟩ := grad_mix jφ jψ hφ hψ n
    exact ⟨j, grad_cost nh bad, by simpa only [one_mul] using! j1.bilinear dotL j2⟩)
  have eq : Ev (‖duality f g‖ =
      ‖∫ y, Complex.exp (Complex.I * ↑(b⁻¹ : ℝ) * (w y : ℂ)) • A y‖) := by
    filter_upwards [ef, eg, hb.pos] with _ ef eg bp
    rw [ef, eg, osc_factor bp.ne']
  simp only [← abs_pow, inv_pow] at osc
  ugrow [osc, eq, hb.pos.mono (fun h => pow_pos h N)]

lemma flip_ne
    (ne : ¬(‖duality f g‖ ≺[o.poly] 1)) :
    ¬(‖duality g f‖ ≺[o.poly] 1) := by
  have e (f g : Signal ι) : duality g f = duality f g :=
    integral_congr_ae (.of_forall (fun _ => dotProduct_comm _ _))
  rw [show (‖duality g f‖ : Hy ℝ) = (‖duality f g‖ : Hy ℝ) from funext fun _ => congrArg norm (e _ _)]
  exact ne

lemma carrier_low (hf : Carrier o p b f) (hp : p ≠ 0) (hb : Mid o b)
    (sg : Fits g S) (hg : Slow o g S) :
    ‖duality f g‖ ≺[o.poly] 1 := by
  by_contra ne
  obtain ⟨_, _, e⟩ := carrier_collision hf (carrier_zero sg hg b) hb (.of_forall le_rfl) ne
  exact hp (by simpa using e)

lemma carrier_front (hf : Carrier o p b f) (hb : Mid o b) (hp : p ≠ 0)
    (h : FrontOf o f x q) : ∃ c : ℝ, 0 < c ∧ q = c • p := by
  obtain ⟨hq, g, hg, ne⟩ := h
  obtain ⟨d, hd, k⟩ := carrier_beamlet hg
  by_cases le : Ev (b ≤ d)
  · obtain ⟨c, pc, e⟩ := carrier_collision hf k hb le ne
    rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero] at e
    have n : c ≠ 0 := fun z => hp (by rw [e, z, zero_smul])
    exact ⟨c⁻¹, inv_pos.mpr (pc.lt_of_ne (Ne.symm n)), by rw [e, inv_smul_smul₀ n]⟩
  · obtain ⟨c, pc, e⟩ := carrier_collision k hf hd
      ((ev_not.mpr le).mono fun h => (lt_of_not_ge h).le) (flip_ne ne)
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at e
    exact ⟨c, pc.lt_of_ne (fun z => hq (by rw [←e, ←z, zero_smul])), e.symm⟩

theorem impl_at_beamlet {y : X} (h : FrontOf o f x p) (hf : Beamlet o y q f)
    (hq : q ≠ 0) : x = y ∧ ∃ c : ℝ, 0 < c ∧ p = c • q := by
  obtain ⟨_, hb, k⟩ := carrier_beamlet hf
  exact ⟨hf.fits.shades_subset h.shades, carrier_front k hb hq h⟩

/-! ## Detection

Apply plane extraction. If the frequency is high, get matched fronts; if low,
the price is not quiet and the test sees some low probe.
-/

variable {v : Hy (Price ι)} {m : ℕ}

lemma costly_pair {a : Hy (Signal ι)}
    (hv : Sound o v m S) (hf : Reg o 0 f S)
    (sg : Fits g S) (hg : Reg o 0 g S)
    (sa : Fits a S) (ha : Reg o m a S)
    (ne : ¬ Cheap o v (duality f g • a)) :
    ¬ Cheap o v a ∧ ¬(‖duality f g‖ ≺[o.poly] 1) := by
  have h₁ : ‖duality f g‖ ≲[o.poly] 1 := (hf.dot hg).integral (sg.dot f)
  have h₂ := hv _ sa ha
  have h₃ : 1 ≲[o.poly] ‖v (duality f g • a)‖ := not_not.mp ne
  simp only [map_smul, norm_smul] at h₃
  constructor <;> refine not_not.mpr ?_ <;> ugrow [h₁, h₂, h₃]

lemma probe_slow {q : Hy X} (hq : ‖q‖ ≲[o.sub] 1)
    {χ : Hy (X → ℝ)} (s : Fits χ S) (h : Slow o χ S) (c : ι → ℂ) :
    Fits (toneProbe q χ c) S ∧ Slow o (toneProbe q χ c) S := by
  refine ⟨(s.smul_right (fun _ => c)).smul_left (tone q), fun y hy => ?_⟩
  have j := plane_jet (n := 1) .rfl hq hy.budget
  simp only [one_mul] at j
  have k : Slow o (fun _ => c) S := Slow.of_std (fun _ _ => contDiffAt_const)
  simpa only [one_mul] using! j.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) (h.smul k y hy)

lemma probe_beam {q : Hy X} (hb : Mid o b) (hq : Near (𝓝 p) (b • q))
    {χ : Hy (X → ℝ)} (s : Fits χ {x}) (h : Slow o χ {x}) (c : ι → ℂ) :
    Beamlet o x p (toneProbe q χ c) := by
  have k : Slow o (fun _ => c) {x} := Slow.of_std (fun _ _ => contDiffAt_const)
  refine ⟨_, _, _, hb, hq, kick_iff.mpr ⟨s.smul_right _, h.smul k⟩, ?_⟩
  filter_upwards [hb.pos] with _ bp
  rw [start_cis]
  simp only [smul_dotProduct, smul_eq_mul, inv_mul_cancel_left₀ bp.ne']
  rfl

lemma normalize {q : Hy X} (lo : 1 ≺[o.sub] ‖q‖) (hi : ‖q‖ ≲[o.poly] 1) :
    ∃ (b : Hy ℝ) (p : X), Mid o b ∧ p ≠ 0 ∧ Near (𝓝 p) (b • q) := by
  have nz : Ev (0 < ‖q‖) := by ugrow [lo]
  have mem : Ev (‖q‖⁻¹ • q ∈ sphere (0 : X) 1) := by
    filter_upwards [nz] with _ n
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne']
  obtain ⟨p, hp, h⟩ := (isCompact_sphere ..).exists_near mem
  have pn : p ≠ 0 := fun e => by simp [e] at hp
  refine ⟨_, _, ⟨?_, ?_, ?_⟩, pn, h⟩
  · exact nz.mono fun h => inv_pos.mpr h
  · ugrow [lo]
  · ugrow [nz, hi]

theorem split (hv : Sound o v m S)
    (s : Fits f S) (h : Reg o (m+1) f S) (ne : ¬Cheap o v f) :
    (∃ x ∈ S, ∃ p, Front o v x p ∧ FrontOf o f x p) ∨
      (∃ a : Hy (Signal ι), Fits a S ∧ Slow o a S ∧ Ev (ContDiff ℝ ∞ a) ∧ ¬Cheap o v a) ∧
      (∃ g : Hy (Signal ι), Fits g S ∧ Slow o g S ∧ ¬(‖duality f g‖ ≺[o.poly] 1)) := by
  obtain ⟨x, hx, χ, ψ, ⟨sχ, hχ, _⟩, ⟨sψ, hψ, smooth⟩, q, c, k, l⟩ := extract_plane hv s h ne
  have i := singleton_subset_iff.mpr hx
  have hf := h.le (Nat.zero_le _)
  by_cases lo : ‖q‖ ≲[o.sub] 1
  · right
    obtain ⟨sa, ha⟩ := probe_slow lo (sψ.mono i) (hψ.extend sψ S) c
    have lo' : ‖-q‖ ≲[o.sub] 1 := by simpa only [norm_neg] using lo
    obtain ⟨sg, hg⟩ := probe_slow lo' (sχ.mono i) (hχ.extend sχ S) c
    obtain ⟨nea, neg⟩ := costly_pair hv hf sg (hg.reg _) sa (ha.reg _) l
    exact ⟨⟨_, sa, ha, smooth.mono (fun h => (tone_cd q).smul (h.smul contDiff_const)), nea⟩,
      ⟨_, sg, hg, neg⟩⟩
  · left
    obtain ⟨b, p, hb, hp, n⟩ := normalize lo k
    have n' : Near (𝓝 (-p)) (b • -q) := by simpa only [smul_neg] using n.neg
    have ha := probe_beam hb n sψ hψ c
    have hg := probe_beam hb n' sχ hχ c
    obtain ⟨nea, neg⟩ := costly_pair hv hf (hg.fits.mono i) (hg.reg _ _)
      (ha.fits.mono i) (ha.reg _ _) l
    exact ⟨_, hx, p, ⟨hp, _, ha, nea⟩, hp, _, hg, neg⟩

theorem impl_detect (hv : Sound o v m S) (hq : Quiet o v S)
    (s : Fits f S) (h : Reg o (m+1) f S) (ne : ¬Cheap o v f) :
    ∃ x ∈ S, ∃ p, Front o v x p ∧ FrontOf o f x p := by
  refine (split hv s h ne).resolve_right ?_
  rintro ⟨⟨_, sa, ha, _, k⟩, _⟩
  exact k (hq _ sa ha)

/-- For proving quiet, it is enough to test on smooth slow probes. -/
public theorem quiet_of_smooth (hv : Sound o v m S)
    (h : ∀ a : Hy (Signal ι), Fits a S → Slow o a S → Ev (ContDiff ℝ ∞ a) → Cheap o v a) :
    Quiet o v S := by
  intro f s hf
  by_contra ne
  rcases split hv s (hf.reg _) ne with ⟨_, _, _, _, hp, g, hg, k⟩ | ⟨⟨_, sa, ha, ca, k⟩, _⟩
  · obtain ⟨_, hb, c⟩ := carrier_beamlet hg
    exact (flip_ne k) (carrier_low c (neg_ne_zero.mpr hp) hb s hf)
  · exact k (h _ sa ha ca)

theorem Carrier.detect (hf : Carrier o p b f) (hp : p ≠ 0) (hb : Mid o b)
    (hv : Sound o v m {x}) (s : Fits f {x}) (h : Reg o (m+1) f {x})
    (ne : ¬Cheap o v f) :
    Front o v x p := by
  rcases split hv s h ne with ⟨_, rfl, q, hq, hf'⟩ | ⟨_, _, sg, hg, k⟩
  · obtain ⟨c, pc, rfl⟩ := carrier_front hf hb hp hf'
    simpa only [inv_smul_smul₀ pc.ne'] using hq.scale (inv_pos.mpr pc)
  · exact (k (carrier_low hf hp hb sg hg)).elim

/-! ## Shards -/

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

namespace Step

/-- A shard along a passage, clean at least at the end. -/
structure Ride (o : Scale) (P : Passage) (S : Set X) (τ : Bool) (m : ℕ)
    (e : Hy (Eqn ι)) (all : Prop) where
  b : Hy ℝ
  w : Hy (Wavelet ι)
  ξ : Hy (X → ℝ)
  c : Hy (Signal ι)
  tr : Traverses P S
  mid : Mid o b
  sh : Shard o P τ {m} univ e b ξ c w
  clean (z : Hy (V 5)) : P.Here z → (Ev (z 0 = P.H) ∨ all) → Clean o w z

variable {P : Passage} {e : Hy (Eqn ι)} {τ : Bool} {all : Prop}
variable {s : Hy ℝ} {t : ℝ} {y : Hy X}

local notation "I" => Icc 0 P.H

theorem close {x : X} {a : Hy X} (h : Near (𝓝 x) a) (d : ‖y-a‖ ≺ 1) :
    Near (𝓝 x) y := by
  have n : Near (𝓝 0) (y-a) := near_iff.mpr (by simpa only [sub_zero] using d)
  simpa only [sub_add_cancel, zero_add] using n.add h

structure Moment (P : Passage) (s : Hy ℝ) (t : ℝ) : Prop where
  here : Ev (s ∈ Icc 0 P.H)
  mem : t ∈ Icc 0 P.H
  near : Near (𝓝 t) s

theorem moment (h : Ev (s ∈ I)) : ∃ t, Moment P s t := by
  obtain ⟨t, k, n⟩ := isCompact_Icc.exists_near h
  exact ⟨_, h, k, n⟩

theorem Moment.const (h : t ∈ I) : Moment P t t := ⟨.of_forall h, h, .const _⟩

theorem launch (tr : Traverses P S) : Moment P 0 0 :=
  .const (left_mem_Icc.mpr tr.good.pos.le)

theorem terminal (tr : Traverses P S) : Moment P P.H P.H :=
  .const (right_mem_Icc.mpr tr.good.pos.le)

theorem Moment.sub (h : Moment P s t) (tr : Traverses P S) : {P.x t} ⊆ S :=
  singleton_subset_iff.mpr (tr.mem _ h.mem)

theorem Moment.tx_here (h : Moment P s t) (y : Hy X) : P.Here (tx s y) := h.here

theorem Moment.pos (h : Moment P s t) (tr : Traverses P S) (hy : P.Halo (tx s y)) :
    Near (𝓝 (P.x t)) y :=
  close (h.near.map (tr.good.cont t h.mem)) (by
    simpa only [Passage.dist, sp_tx, tx_zero] using hy.2)

theorem Moment.tx_jet (h : Moment P s t) {α : Budget} (hy : Here S y) :
    AllJetAt α 1 (tx s) y :=
  ((AllJetAt.const (near_budget h.near)).prodMk (.id hy.budget)).map
    (txCLE 4).toContinuousLinearMap

theorem contTX (t : ℝ) : Continuous (tx (n := 4) t) :=
  (txCLE 4).continuous.comp (continuous_const.prodMk continuous_id)

namespace Ride

variable (r : Ride o P S τ m e all)

abbrev probe (s : Hy ℝ) : Hy (Signal ι) := fun y => r.w.q r.b (tx s y)
abbrev a (s : Hy ℝ) : Hy (Signal ι) := fun y => r.w.r (tx s y)
abbrev u : Hy (Signal ι) := r.w.u P r.b

theorem amp_mem {s : Hy ℝ} (h : Ev (y ∈ tsupport (r.a s))) :
    Ev (tx s y ∈ tsupport r.w.r) :=
  h.mono fun h => tsupport_comp_subset_preimage _ (contTX _) h

theorem amp_fit (h : Moment P s t) : Fits (r.a s) {P.x t} :=
  fun y hy => here_pt (h.pos r.tr (r.sh.supp _ (h.tx_here y) (r.amp_mem hy)))

theorem probe_fit (h : Moment P s t) : Fits (r.probe s) {P.x t} := by
  unfold probe Wavelet.q
  exact (r.amp_fit h).smul_left _

theorem probe_reg (h : Moment P s t) : Reg o (m+2) (r.probe s) S :=
  fun y hy => (h.tx_jet hy _).comp_left (r.sh.jet_q m rfl _ (h.tx_here y)) (.const _)

theorem probe_carrier (h : Moment P s t) (clean : Ev (s = P.H) ∨ all) :
    Carrier o (P.p t) r.b (r.probe s) := by
  refine ⟨r.a s, fun y => r.w.φ (tx s y), .of_forall rfl,
    (r.amp_fit h).mono (subset_univ _), fun y hy => ?_⟩
  have here := h.tx_here y
  have k := r.clean _ here clean
  have mem := r.amp_mem hy
  have j := h.tx_jet (α := o.sub) (r.amp_fit h y hy)
  refine ⟨j.comp_left k.r, j.comp_left (k.φ mem), ?_⟩
  have n : Near (𝓝 (P.p t)) (cov r.w.φ (tx s y)) :=
    close ((h.near.within h.here).map (r.tr.cont _ h.mem)) (r.sh.tracks _ here mem)
  exact n.congr ((k.φ mem 1).cd.mono fun h =>
    funext fun i => (pd_tx_right (h.differentiableAt (by decide)) i).symm)

theorem detect (hv : Sound o v m S) (h : Moment P s t) (clean : Ev (s = P.H) ∨ all)
    (ne : ¬Cheap o v (r.probe s)) : Front o v (P.x t) (P.p t) :=
  (r.probe_carrier h clean).detect (r.tr.nz t h.mem) r.mid (hv.mono (h.sub r.tr))
    (r.probe_fit h) (((r.probe_reg h).le (Nat.le_succ _)).mono (h.sub r.tr)) ne

theorem probe_fits (h : Moment P s t) : Fits (r.probe s) S :=
  (r.probe_fit h).mono (h.sub r.tr)

theorem u_fit : Fits r.u S := by
  intro y hy
  obtain ⟨s, k⟩ := r.sh.supp_u y hy
  obtain ⟨t, h⟩ := moment (P := P) (s := s) k.1
  exact ⟨_, r.tr.mem t h.mem, h.pos r.tr k⟩

theorem u_reg : Reg o (m+2) r.u S := fun y _ => r.sh.jet_u m rfl y

theorem tsupport_crossOp (τ : Bool) (e : Eqn ι) (f : Signal ι) :
    tsupport (crossOp τ e f) ⊆ tsupport f := by
  cases τ
  · change tsupport (-wave e f) ⊆ _
    rw [tsupport_neg]
    exact tsupport_wave ..
  refine closure_minimal (fun x h => ?_) (isClosed_tsupport _)
  by_contra k
  apply h
  have dp {g : Signal ι} (j : Fin 4) (n : x ∉ tsupport g) :
      x ∉ tsupport (pd j g) :=
    fun h => n (tsupport_fderiv_apply_subset ℝ _ h)
  have a (i j : Fin 4) :
      pd j (pd i (fun y => (e y).a i j • f y)) x = 0 :=
    image_eq_zero_of_notMem_tsupport (dp _ (dp _ (fun h =>
      k (tsupport_smul_subset_right _ _ h))))
  have b (i : Fin 4) :
      pd i (fun y => ((e y).b i)ᵀ *ᵥ f y) x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    apply dp
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp k] with _ h
    rw [h, Pi.zero_apply, Matrix.mulVec_zero]
  simp only [crossOp, a, b, image_eq_zero_of_notMem_tsupport k, Matrix.mulVec_zero,
    Finset.sum_const_zero, sub_zero, add_zero]

abbrev op : Hy (Signal ι) := crossOp τ e r.u

theorem op_fit : Fits r.op S :=
  r.u_fit.of_subset (.of_forall fun h => tsupport_crossOp _ _ _ h)

theorem error : Mist o m (r.op - r.probe 0 + r.probe P.H) S :=
  fun y _ => r.sh.error m rfl y (.of_forall (mem_univ _))

theorem op_reg : Reg o m r.op S := by
  have j := ((r.probe_reg (terminal r.tr)).le (Nat.le_add_right _ _))
  have k := ((r.probe_reg (launch r.tr)).le (Nat.le_add_right _ _))
  simpa only [add_sub_cancel_right, sub_add_cancel] using (r.error.reg.sub j).add k

-- The shard identity exchanges launch probe for terminal probe plus
-- applied operator, modulo an error cheap by soundness.

theorem next (hv : Sound o v m S) (cheap : Cheap o v r.op)
    (ne : ¬Cheap o v (r.probe 0)) :
    Front o v (P.x P.H) (P.p P.H) := by
  refine r.detect hv (terminal r.tr) (.inl (.of_forall rfl)) (fun k => ne ?_)
  have err := hv.mist (((r.op_fit.sub (r.probe_fits (launch r.tr))).add
    (r.probe_fits (terminal r.tr)))) r.error
  simpa only [add_sub_cancel_right, sub_sub_cancel] using cheap.sub (err.sub k)

end Ride

theorem next (h : Front o v (P.x 0) (P.p 0))
    (tr : Traverses P S) (hp : Passes o P τ m e all) (hv : Sound o v m S)
    (cheap : ∀ r : Ride o P S τ m e all, Cheap o v r.op) :
    Front o v (P.x P.H) (P.p P.H) := by
  obtain ⟨_, f, ⟨b, q, c, hb, hq, hc, ef⟩, ne⟩ := h
  obtain ⟨w, sh, k⟩ := hp _ _ _ hb hq hc
  let r : Ride o P S τ m e all := ⟨_, _, _, _, tr, hb, sh, k⟩
  refine r.next hv (cheap r) (fun j => ne (j.congr ?_))
  exact (sh.launch.and ef).mono fun t => (funext t.1).trans t.2.symm

theorem step (h : Front o v (P.x 0) (P.p 0)) (tr : Traverses P S)
    (hp : Passes o P false m e all) (hv : Sound o v m S) (hs : Solves o v e m S) :
    Front o v (P.x P.H) (P.p P.H) :=
  next h tr hp hv (fun r => (hs _ r.u_fit r.u_reg).neg)

namespace Ride

variable (r : Ride o P S true 0 e all)

-- For field fronts the price on that operator term reduces to pairing
-- the wave equation against the shard inverse (transpose IBP).

theorem dual_pull (hf : Reg o 2 f S) (he : Reg o 2 e S)
    (h : Cheap o (pair (wave e f)) r.u) :
    Cheap o (pair f) r.op := by
  have cd : Ev (∀ y ∈ tsupport r.u, ContDiffAt ℝ 2 e y ∧
      ContDiffAt ℝ 2 f y ∧ ContDiffAt ℝ 2 r.u y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      let hx := r.u_fit y hy
      (he y hx).cd.and ((hf y hx).cd.and (r.u_reg y hx).cd)

  have eq : Ev (‖duality f r.op‖ = ‖duality (wave e f) r.u‖) := by
    filter_upwards [cd, r.u_fit.hasCompactSupport] with _ k s
    unfold duality op
    rw [← integral_crossOp s (fun y h => (k y h).1) (fun y h => (k y h).2.1)
      (fun y h => (k y h).2.2)]
    simp only [crossOp, neg_dotProduct, integral_neg, norm_neg]
    rfl
  have z := Nat.zero_le 2
  rw [pair_cheap_iff (hf.wave (he.le z)) r.u_fit (r.u_reg.le z)] at h
  rw [pair_cheap_iff (hf.le z) r.op_fit r.op_reg]
  ugrow [h, eq]

end Ride

end Step

/-- Uniformity on a halo. -/
public theorem halo_uniform {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] [LocallyCompactSpace A]
    {K : Set A} (k : IsCompact K) (J : Hy (A → Prop))
    (h : ∀ a ∈ K, ∀ y : Hy A, Near (𝓝 a) y → Ev (J y)) :
    ∃ B : Set A, IsCompact B ∧ K ⊆ interior B ∧ Ev (∀ x ∈ B, J x) := by
  let p (T : Set A) := ∃ B : Set A, IsCompact B ∧ T ⊆ interior B ∧ Ev (∀ x ∈ B, J x)
  refine k.induction_on (p := p)
    ⟨_, isCompact_empty, empty_subset _, .of_forall (fun _ e => e.elim)⟩ ?_ ?_ ?_
  · rintro _ _ i ⟨_, b, s, t⟩
    exact ⟨_, b, i.trans s, t⟩
  · rintro _ _ ⟨_, b, s, t⟩ ⟨_, b', s', t'⟩
    exact ⟨_, b.union b', union_subset (s.trans (interior_mono subset_union_left))
      (s'.trans (interior_mono subset_union_right)),
      (t.and t').mono fun j x hx => hx.elim (j.1 x) (j.2 x)⟩
  · intro a ha
    obtain ⟨R, n, j⟩ := exists_set_of_near J (h a ha)
    obtain ⟨B, b, n', s⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr n)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds n'), _, b,
      .rfl, j.mono fun j x hx => j x (interior_subset (s hx))⟩

namespace Step

theorem trade {J : Set ℝ} {B : Set X} (hJ : IsCompact J) (hB : IsCompact B)
    {f : Signal ι} (hf : ContinuousOn f B)
    {F : ℝ → Signal ι} (hF : ContinuousOn (Function.uncurry F) (J ×ˢ B))
    (hs : ∀ s ∈ J, tsupport (F s) ⊆ B) (z : ℂ) :
    duality f (fun x => z • ∫ s in J, F s x) =
      z * ∫ s in J, duality f (F s) := by
  have vanish (x) (hx : x ∉ B) (s) (h : s ∈ J) : F s x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun k => hx (hs s h k))
  have section_eq : (∫ s in J, duality f (F s)) = ∫ s in J, ∫ x in B, f x ⬝ᵥ F s x :=
    setIntegral_congr_fun hJ.measurableSet (fun s h =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => f x ⬝ᵥ F s x)
        (fun x hx => by rw [vanish x hx s h, dotProduct_zero])).symm)
  have joint : Integrable (fun a : ℝ × X => f a.2 ⬝ᵥ F a.1 a.2)
      ((volume.restrict J).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    have k := hf.comp (continuous_snd.continuousOn (s := J ×ˢ B)) (fun _ h => h.2)
    exact ((dotL.continuous.comp_continuousOn k).clm_apply hF).integrableOn_compact (hJ.prod hB)
  rw [section_eq, integral_integral_swap joint, ← integral_const_mul, duality,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)]
  · refine setIntegral_congr_fun hB.measurableSet (fun x hx => ?_)
    have c : ContinuousOn (fun s => F s x) J :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h, hx⟩)
    rw [dotProduct_smul]
    exact congrArg (z * ·) ((dotL (f x)).integral_comp_comm (c.integrableOn_compact hJ)).symm
  · intro x hx
    have h := setIntegral_congr_fun (μ := volume) hJ.measurableSet (vanish x hx)
    rw [h, integral_zero, smul_zero, dotProduct_zero]

variable {P : Passage} {e : Hy (Eqn ι)} {all : Prop}
local notation "I" => Icc 0 P.H

namespace Ride
variable (r : Ride o P S true 0 e all)

-- Probe as an ordinary family as well as per slice.

abbrev family : Hy (ℝ → Signal ι) := fun s y => r.w.q r.b (tx s y)
abbrev factor : Hy ℂ := -Complex.I * (P.σ : ℂ) * (r.b : ℂ)

theorem u_duality (hf : Reg o 0 f S) :
    Ev (duality f r.u = r.factor * ∫ s in I, duality f (r.family s)) := by
  have k : IsCompact (P.x '' I) :=
    isCompact_Icc.image_of_continuousOn (fun t ht => (r.tr.good.cont t ht).continuousWithinAt)
  obtain ⟨B, hB, on, cf⟩ := halo_uniform k (ContinuousAt f) (by
    rintro _ ⟨t, ht, rfl⟩ y n
    exact (hf y ⟨_, r.tr.mem t ht, n⟩).cd.mono fun h => h.continuousAt)
  have cF : Ev (∀ u ∈ I ×ˢ B, ContinuousAt (Function.uncurry r.family) u) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have hz : P.Here (txCLE 4 u) := hu.mono (·.1)
    exact (r.sh.jet_q _ rfl _ hz).cd.mono fun h =>
      h.continuousAt.comp (txCLE 4).continuous.continuousAt
  have hs : Ev (∀ s ∈ I, tsupport (r.family s) ⊆ B) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    obtain ⟨_, h⟩ := moment hs
    exact (r.probe_fit h).pt (mem_interior_iff_mem_nhds.mp (on ⟨_, h.mem, rfl⟩))
  filter_upwards [cf, cF, hs] with _ cf cF hs
  exact trade isCompact_Icc hB
    (fun _ h => (cf _ h).continuousWithinAt)
    (fun _ h => (cF _ h).continuousWithinAt) hs _

-- The inverse is itself an integral of probes. Exchange integrals.
-- If forced but away from the front of the forcing, detect would
-- contradict any expensive slice.

theorem u_cheap (hf : Reg o 0 f S)
    (h : Mist o 0 f S ∨ all ∧ ∀ t ∈ I, ¬ FrontOf o f (P.x t) (-P.p t)) :
    Cheap o (pair f) r.u := by
  have low := Nat.zero_le 2
  rcases h with m | ⟨a, h⟩
  · exact m.safe _ r.u_fit (r.u_reg.le low)
  obtain ⟨C, tiny, _, k⟩ := o.poly.uniform_little (fun s => s ∈ I)
    (fun s => ‖duality f (r.family s)‖) (fun _ => 1) (fun s hs => by
      obtain ⟨t, m⟩ := moment hs
      have cheap : Cheap o (pair f) (r.probe s) := by
        by_contra ne
        have l := r.detect (pair_sound hf) m (.inr a) ne
        apply h t m.mem
        rw [frontOf_iff (hf.mono (m.sub r.tr)), neg_neg]
        exact l
      exact ((pair_cheap_iff hf (r.probe_fits m) ((r.probe_reg m).le low)).mp cheap).little)
  simp only [abs_norm, abs_one, mul_one] at k
  have est : Ev (‖duality f r.u‖ ≤ ‖r.factor‖ * (C * volume.real I)) := by
    filter_upwards [r.u_duality hf, k] with _ e k
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top k) (norm_nonneg _)
  rw [pair_cheap_iff hf r.u_fit (r.u_reg.le low)]
  simp only [factor, norm_mul, Complex.norm_real] at est
  ugrow [est, tiny, r.mid.poly]

end Ride

theorem stepOf (h : FrontOf o f (P.x 0) (-P.p 0)) (tr : Traverses P S)
    (hp : Passes o P true 0 e all) (hf : Reg o 2 f S) (he : Reg o 2 e S)
    (k : Mist o 0 (wave e f) S ∨
      all ∧ ∀ s ∈ I, ¬FrontOf o (wave e f) (P.x s) (-P.p s)) :
    FrontOf o f (P.x P.H) (-P.p P.H) := by
  have z := Nat.zero_le 2
  have low := hf.le z
  rw [frontOf_iff (low.mono ((launch tr).sub tr)), neg_neg] at h
  rw [frontOf_iff (low.mono ((terminal tr).sub tr)), neg_neg]
  exact next h tr hp (pair_sound low) (fun r =>
    r.dual_pull hf he (r.u_cheap (hf.wave (he.le z)) k))

end Step

public theorem makeFrontAPI : FrontAPI where
  localize hs ne := by
    obtain ⟨_, hx, _, _, ⟨s, h, _⟩, _, _, k⟩ := window hs ne
    exact ⟨_, hx, _, s, h, k⟩
  detect := impl_detect
  at_beamlet := impl_at_beamlet
  of_wave := impl_of_wave
  characteristic := impl_characteristic
  step := Step.step
  stepOf := Step.stepOf

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Dual.makeFrontAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual
