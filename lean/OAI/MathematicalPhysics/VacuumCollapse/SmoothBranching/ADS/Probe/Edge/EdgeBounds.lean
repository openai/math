module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe.Edge.EdgeTempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Symbol estimates for localization

Elementary real-variable bookkeeping. `Bound` says all derivatives
are controlled pointwise at a family of centers, with costs to be
chosen, paying also the scale per derivative. We include the
integration estimates needed for the localized metric representatives.

Then we prove `Probe.EdgeTheory`, the existence of localized metric
representatives. Key steps:

* On the temporal primitive `a` from `EdgeTempo`, the integrand's
  contraction against the compact ambient position `N` gains a factor
  of `t-1`, by horizontality of the curvature flux. So `a *ᵥ N`
  has the desired sharp order (one inverse frequency from integration,
  one from the extra factor).
* The gauge correction has the same gain in the contraction, since
  the patching path only moves by an inverse frequency on its support.
* `Scene.wave_bound`: pointwise symbol estimates with rapid decay
  on a period slab.
* `packet_bound`: global estimates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe.Edge

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions

open Asymptotics

open WCart Matrix _root_.Filter Asymptotics.Filter MeasureTheory
open Collar (z tail put)
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

local notation "I" => Complex.I
local notation "φ" => algebraMap ℝ ℂ

structure Scale (α : Type) where
  l : Filter α
  n : α → ℝ
  one : ∀ᶠ i in l, 1 ≤ n i

variable {α : Type}
variable {E G J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup J] [NormedSpace ℝ J]

structure Bound (s : Scale α) (x : α → V 4) (w : α → ℝ) (f : α → V 4 → E) : Prop where
  cd (i) : ContDiff ℝ ∞ (f i)
  est (k) : (fun i => jnorm k (f i) (x i)) =O[s.l] (fun i => w i * s.n i ^ k)

namespace Bound

variable {s : Scale α} {x : α → V 4} {w u : α → ℝ} {f : α → V 4 → E}

theorem infk (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

theorem cdk (h : Bound s x w f) (k : ℕ) (i y) : ContDiffAt ℝ k (f i) y :=
  (h.cd i).contDiffAt.of_le (infk k)

theorem mono (h : Bound s x w f) (hu : w =O[s.l] u) : Bound s x u f :=
  ⟨h.cd, fun k => (h.est k).trans (hu.mul (isBigO_refl ..))⟩

theorem change (h : Bound s x w f) (hu : w =ᶠ[s.l] u) : Bound s x u f :=
  h.mono ((isBigO_refl ..).congr' .rfl hu)

theorem cong {g : α → V 4 → E} (h : Bound s x w f)
    (e : ∀ i y, f i y = g i y) : Bound s x w g :=
  (funext fun i => funext (e i)) ▸ h

private theorem via {a b : α → ℝ} {l : Filter α} (h : b =O[l] w)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ b i) : a =O[l] w :=
  (isBigO_of_le l fun i => by rw [Real.norm_of_nonneg (ha i)]; exact (hb i).trans (le_abs_self _)).trans h

theorem add {g : α → V 4 → E} (h : Bound s x w f) (p : Bound s x w g) :
    Bound s x w (fun i y => f i y + g i y) :=
  ⟨fun i => (h.cd i).add (p.cd i),
    fun k => via ((h.est k).add (p.est k)) (fun _ => jnorm_nonneg ..)
      (fun i => jnorm_add (h.cdk k i _) (p.cdk k i _))⟩

theorem neg (h : Bound s x w f) : Bound s x w (fun i y => -f i y) :=
  ⟨fun i => (h.cd i).neg,
    fun k => (h.est k).congr' (Eventually.of_forall fun _ => jnorm_neg.symm) .rfl⟩

theorem sub {g : α → V 4 → E} (h : Bound s x w f) (p : Bound s x w g) :
    Bound s x w (fun i y => f i y - g i y) :=
  (h.add p.neg).cong (by simp [sub_eq_add_neg])

theorem clm (h : Bound s x w f) (L : Linear E G) :
    Bound s x w (fun i y => L (f i y)) :=
  ⟨fun i => L.contDiff.comp (h.cd i),
    fun k => via ((h.est k).const_mul_left ‖L‖) (fun _ => jnorm_nonneg ..)
      (fun i => jnorm_clm_comp L (h.cdk k i _))⟩

theorem raise (s : Scale α) (w : α → ℝ) {k m : ℕ} (h : k ≤ m) :
    (fun i => w i * s.n i ^ k) =O[s.l] (fun i => w i * s.n i ^ m) := by
  refine IsBigO.of_bound' (s.one.mono ?_)
  intro i hi
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have p := hi.trans (le_abs_self _)
  gcongr

theorem flat (s : Scale α) (w : α → ℝ) (k : ℕ) :
    w =O[s.l] (fun i => w i * s.n i ^ k) := by
  simpa using raise s w (Nat.zero_le k)

theorem const {v : α → E} (h : v =O[s.l] w) : Bound s x w (fun i _ => v i) :=
  ⟨fun _ => contDiff_const,
    fun k => by simpa [jnorm_const] using h.norm_left.trans (flat _ w k)⟩

theorem iter (h : Bound s x w f) (k) :
    (fun i => ‖iteratedFDeriv ℝ k (f i) (x i)‖) =O[s.l] (fun i => w i * s.n i ^ k) :=
  via (h.est k) (fun _ => norm_nonneg _) (fun _ => iteratedFDeriv_le_jnorm le_rfl)

theorem of_iter (cd : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ k, (fun i => ‖iteratedFDeriv ℝ k (f i) (x i)‖) =O[s.l] (fun i => w i * s.n i ^ k)) :
    Bound s x w f := by
  refine ⟨cd, fun k => ?_⟩
  induction k with
  | zero => simpa only [jnorm_zero, norm_iteratedFDeriv_zero] using h 0
  | succ k ih =>
    apply via ((ih.trans (raise _ _ (Nat.le_succ _))).add (h (k+1))) (fun _ => jnorm_nonneg ..)
    intro i
    rw [jnorm_succ]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (jnorm_nonneg ..))

theorem bilin {g : α → V 4 → G} (h : Bound s x w f) (p : Bound s x u g)
    (L : Linear E (Linear G J)) :
    Bound s x (fun i => w i * u i) (fun i y => L (f i y) (g i y)) := by
  refine of_iter (fun i => (L.contDiff.comp (h.cd i)).clm_apply (p.cd i)) fun k => ?_
  refine via ?_ (fun _ => norm_nonneg _) (fun i =>
    norm_iteratedFDeriv_bilinear_le L (h.cdk k i _) (p.cdk k i _))
  refine IsBigO.const_mul_left (IsBigO.fun_sum fun j hj => ?_) ‖L‖
  refine (((h.iter j).const_mul_left _).mul (p.iter (k-j))).congr' .rfl ?_
  refine Eventually.of_forall fun i => ?_
  have hh : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  dsimp only
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hh]

theorem sum {ι : Type} [Fintype ι] {a : ι → α → V 4 → E} (h : ∀ j, Bound s x w (a j)) :
    Bound s x w (fun i y => ∑ j, a j i y) :=
  ⟨fun i => ContDiff.sum (fun j _ => (h j).cd i),
    fun k => via (IsBigO.fun_sum (s := Finset.univ) fun j _ => (h j).est k) (fun _ => jnorm_nonneg ..)
      (fun i => by
        rw [show (fun y => ∑ j, a j i y) = ∑ j, a j i by ext; rw [Finset.sum_apply]]
        exact jnorm_sum fun j _ => (h j).cdk k i _)⟩

theorem smul {c : α → V 4 → ℝ} (hc : Bound s x u c) (h : Bound s x w f) :
    Bound s x (fun i => u i * w i) (fun i y => c i y • f i y) :=
  hc.bilin h (ContinuousLinearMap.lsmul ℝ ℝ)

theorem part (h : Bound s x w f) (j : Fin 4) :
    Bound s x (fun i => w i * s.n i) (fun i => pd j (f i)) := by
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact (h.cd i).pd j (by simp)
  · refine via ?_ (fun _ => jnorm_nonneg ..)
      (fun i => jnorm_pd ((h.cd i).contDiffAt.of_le (by exact_mod_cast infk (k+1))) j)
    simpa only [pow_succ', ← mul_assoc] using h.est (k+1)

theorem of_uniform (cd : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ k, (fun i => jnorm k (f i) (x i)) =O[s.l] (fun _ => (1:ℝ))) :
    Bound s x (fun _ => 1) f :=
  ⟨cd, fun k => (h k).trans (flat ..)⟩

theorem small (cd : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ k, (fun i => jnorm k (f i) (x i)) =O[s.l] (fun _ => (1:ℝ)))
    (hv : (fun i => f i (x i)) =O[s.l] (fun i => (s.n i)⁻¹)) :
    Bound s x (fun i => (s.n i)⁻¹) f := by
  refine ⟨cd, fun k => ?_⟩
  cases k with
  | zero => simpa [jnorm_zero] using hv.norm_left
  | succ k =>
    refine ((h _).trans (flat _ _ k)).congr' .rfl ?_
    filter_upwards [s.one] with i hi
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ (by linarith)]

private theorem composite {g : α → V 4 → G} {f : α → G → E} {k : ℕ}
    (cf : ∀ i, ContDiff ℝ ∞ (f i)) (cg : ∀ i, ContDiff ℝ ∞ (g i))
    (hf : (fun i => jnorm k (f i) (g i (x i))) =O[s.l] w)
    (hg : (fun i => jnorm k (g i) (x i)) =O[s.l] u)
    (hu : (fun _ => (1:ℝ)) =O[s.l] u) :
    (fun i => jnorm k (f i ∘ g i) (x i)) =O[s.l] (fun i => w i * u i ^ k) := by
  have hm : (fun i => max 1 (jnorm k (g i) (x i))) =O[s.l] u :=
    via (hu.add hg) (fun _ => le_sup_of_le_left zero_le_one)
      fun _ => max_le (le_add_of_nonneg_right (jnorm_nonneg ..))
        (le_add_of_nonneg_left zero_le_one)
  exact via ((hf.const_mul_left _).mul (hm.pow _)) (fun _ => jnorm_nonneg ..)
    fun i => jnorm_comp ((cf i).contDiffAt.of_le (infk k)) ((cg i).contDiffAt.of_le (infk k))

theorem comp {g : α → V 4 → V 4} (h : Bound s (fun i => g i (x i)) w f)
    (cd : ∀ i, ContDiff ℝ ∞ (g i))
    (uni : ∀ k, (fun i => jnorm k (g i) (x i)) =O[s.l] (fun _ => (1:ℝ))) :
    Bound s x w (fun i y => f i (g i y)) := by
  refine ⟨fun i => (h.cd i).comp (cd i), fun k => ?_⟩
  simpa using! composite h.cd cd (h.est k) (uni k) (isBigO_refl ..)

end Bound

/-! ### Smooth functions on compact sets -/

variable {s : Scale α} {x : α → V 4} {w : α → ℝ}

omit [NormedSpace ℝ E] in
theorem compact_O {l : Filter α} {Y : Type} [TopologicalSpace Y] {y : α → Y}
    {K : Set Y} (hc : IsCompact K) (hy : ∀ᶠ i in l, y i ∈ K) {f : Y → E} (h : Continuous f) :
    (fun i => f (y i)) =O[l] (fun _ => (1:ℝ)) := by
  obtain ⟨C, c⟩ := hc.exists_bound_of_continuousOn h.continuousOn
  exact IsBigO.of_bound C (hy.mono fun i hi => by simpa using c _ hi)

theorem compact_jet {l : Filter α} {y : α → G} {K : Set G}
    (hc : IsCompact K) (hy : ∀ᶠ i in l, y i ∈ K)
    {f : G → E} (cd : ContDiff ℝ ∞ f) (k) :
    (fun i => jnorm k f (y i)) =O[l] (fun _ => (1:ℝ)) :=
  compact_O hc hy (cd.of_le (Bound.infk k)).continuous_jnorm

theorem Bound.compact {K : Set (V 4)} (hc : IsCompact K) (hx : ∀ᶠ i in s.l, x i ∈ K)
    {f : V 4 → E} (cd : ContDiff ℝ ∞ f) :
    Bound s x (fun _ => 1) (fun _ => f) :=
  Bound.of_uniform (fun _ => cd) (compact_jet hc hx cd)

theorem partial_jet {l : Filter α} {t : α → ℝ}
    {K : Set (V 4)} (hc : IsCompact K) (hx : ∀ᶠ i in l, x i ∈ K)
    (ht : ∀ᶠ i in l, t i ∈ box)
    {f : V 4 → ℝ → E} (cd : ContDiff ℝ ∞ (Function.uncurry f)) (k) :
    (fun i => jnorm k (fun y => f y (t i)) (x i)) =O[l] (fun _ => (1:ℝ)) := by
  have h : ∀ᶠ i in l, (x i, t i) ∈ K ×ˢ box := hx.and ht
  exact Bound.via (compact_jet (hc.prod isCompact_Icc) h cd k) (fun _ => jnorm_nonneg ..)
    fun i => (congrArg (fun g => jnorm k g (x i)) (show (fun y => f y (t i)) =
      fun y => Function.uncurry f (y, t i) from rfl)).le.trans
      (jnorm_partial_left (cd.contDiffAt.of_le (Bound.infk k)))

theorem Bound.fast {K : Set (V 4)} (hc : IsCompact K) (hx : ∀ᶠ i in s.l, x i ∈ K)
    {f : V 4 → ℝ} (cd : ContDiff ℝ ∞ f) (hf : ∀ᶠ i in s.l, |s.n i * f (x i)| ≤ 1)
    {p : ℝ → E} (hp : ContDiff ℝ ∞ p) :
    Bound s x (fun _ => 1) (fun i y => p (s.n i * f y)) := by
  have cg (i) : ContDiff ℝ ∞ (fun y => s.n i * f y) := contDiff_const.mul cd
  refine ⟨fun i => hp.fun_comp (cg i), fun k => ?_⟩
  have K : ∀ᶠ i in s.l, s.n i * f (x i) ∈ Set.Icc (-1) 1 :=
    hf.mono fun _ h => abs_le.mp h
  have kg : (fun i => jnorm k (fun y => s.n i * f y) (x i)) =O[s.l] s.n :=
    ((isBigO_refl s.n s.l).norm_left.mul (compact_jet hc hx cd k)).congr'
      (Eventually.of_forall fun _ => (jnorm_const_smul _ (cd.contDiffAt.of_le (infk k))).symm)
      (Eventually.of_forall fun _ => mul_one _)
  exact composite (fun _ => hp) cg (compact_jet isCompact_Icc K hp k) kg
    (IsBigO.of_bound' (s.one.mono fun i h => by simpa using h.trans (le_abs_self _)))

/-! ### Restricted parameter sets -/

def Scale.on (s : Scale α) (P : α → Prop) : Scale α where
  l := s.l ⊓ 𝓟 {i | P i}
  n := s.n
  one := s.one.filter_mono inf_le_left

theorem Bound.support {P : α → Prop} {f : α → V 4 → E}
    (h : Bound (s.on P) x w f)
    (out : ∀ i, ¬P i → f i =ᶠ[𝓝 (x i)] 0) : Bound s x w f := by
  refine ⟨h.cd, fun k => ?_⟩
  obtain ⟨c, cpos, p⟩ := isBigO_iff'.mp (h.est k)
  refine IsBigO.of_bound c ?_
  filter_upwards [eventually_inf_principal.mp p] with i pi
  by_cases e : P i
  · exact pi e
  · rw [jnorm_congr (out i e), jnorm_zero_fun, norm_zero]
    positivity

/-! ### Integrating sharp costs -/

def Scale.lift (s : Scale α) : Scale (α × ℝ) where
  l := s.l ×ˢ 𝓟 box
  n i := s.n i.1
  one := tendsto_fst.eventually s.one

theorem Scale.snd (s : Scale α) : ∀ᶠ i in s.lift.l, i.2 ∈ box :=
  tendsto_snd.eventually (eventually_principal.mpr fun _ h => h)

structure Kernel (d : ℝ → ℝ) : Prop where
  nonneg : ∀ t ∈ box, 0 ≤ d t
  int : IntegrableOn d box
  bound : ∫ t in box, d t ≤ 1

private theorem kernel_est {f : V 4 → ℝ → E}
    (cd : ContDiff ℝ ∞ (Function.uncurry f)) {d} (ker : Kernel d) {x : V 4}
    {c : ℝ} (hc : 0 ≤ c) {k}
    (h : ∀ t ∈ box, jnorm k (fun y => f y t) x ≤ c * d t) :
    jnorm k (fun y => ∫ t in box, f y t) x ≤ c := by
  refine jnorm_le_iff.mpr fun j hj => ?_
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun _ _ => cd.contDiffAt.of_le (Bound.infk j))]
  refine (norm_integral_le_of_norm_le (ker.int.const_mul c) ?_).trans ?_
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      (iteratedFDeriv_le_jnorm hj).trans (h t ht)
  · rw [integral_const_mul]
    exact mul_le_of_le_one_right hc ker.bound

theorem Bound.integrate {f : α → V 4 → ℝ → E} (cd : ∀ i, ContDiff ℝ ∞ (Function.uncurry (f i)))
    {d : α → ℝ → ℝ} (ker : ∀ᶠ i in s.l, Kernel (d i))
    (h : Bound s.lift (fun i => x i.1) (fun i => w i.1 * d i.1 i.2) (fun i y => f i.1 y i.2)) :
    Bound s x w (fun i y => ∫ t in box, f i y t) := by
  refine ⟨fun i => cd_box (cd i), fun k => ?_⟩
  obtain ⟨c, cpos, he⟩ := isBigO_iff'.mp (h.est k)
  refine IsBigO.of_bound c ?_
  filter_upwards [ker, eventually_prod_principal_iff.mp he] with i ki hi
  rw [Real.norm_of_nonneg (jnorm_nonneg ..)]
  apply kernel_est (cd i) ki (by positivity)
  intro t ht
  have a : jnorm k (fun y => f i y t) (x i) ≤ c * ‖w i * d i t * s.n i ^ k‖ :=
    (le_abs_self _).trans (hi t ht)
  rw [mul_right_comm (w i), norm_mul, Real.norm_of_nonneg (ki.nonneg t ht), ← mul_assoc] at a
  exact a

theorem kernel_one : Kernel (fun _ => 1) :=
  ⟨fun _ _ => zero_le_one, integrate_box continuous_const, by rw [box_interval]; simp⟩

theorem Bound.average {f : α → V 4 → ℝ → E} (cd : ∀ i, ContDiff ℝ ∞ (Function.uncurry (f i)))
    (h : Bound s.lift (fun i => x i.1) (fun i => w i.1) (fun i y => f i.1 y i.2)) :
    Bound s x w (fun i y => ∫ t in box, f i y t) :=
  Bound.integrate cd (Eventually.of_forall fun _ => kernel_one)
    (h.change (Eventually.of_forall fun _ => (mul_one _).symm))

def base (n t : ℝ) := 1 + n * (1-t)
def pulse (n t : ℝ) := n / base n t ^ 2

theorem base_one {n t} (hn : 1 ≤ n) (ht : t ∈ box) : 1 ≤ base n t := by
  unfold base
  nlinarith [ht.2]

theorem kernel_pulse {n} (hn : 1 ≤ n) : Kernel (pulse n) := by
  have p (t) (ht : t ∈ box) : 0 < base n t := zero_lt_one.trans_le (base_one hn ht)
  have ct : Continuous (base n) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  have u : ContinuousOn (pulse n) box :=
    continuousOn_const.div (ct.continuousOn.pow 2) fun t ht => pow_ne_zero _ (p _ ht).ne'
  constructor
  · intro t ht; unfold pulse; positivity
  · exact u.integrableOn_compact isCompact_Icc
  · have d (t) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s => (base n s)⁻¹) (pulse n t) t := by
      have ne := (p _ (by simpa [box] using ht)).ne'
      simpa [pulse, base] using! (((((hasDerivAt_id' t).const_sub 1).const_mul n).const_add 1).inv ne)
    rw [box_interval, intervalIntegral.integral_eq_sub_of_hasDerivAt d]
    · simp [base]; positivity
    · exact ContinuousOn.intervalIntegrable (by simpa [box] using u)

/-! ### Bilinear operations -/

theorem Bound.left {f : α → V 4 → E} {g : α → V 4 → G}
    (h : Bound s x w f) (p : Bound s x (fun _ => 1) g) (L : Linear E (Linear G J)) :
    Bound s x w (fun i y => L (f i y) (g i y)) :=
  (h.bilin p L).change (Eventually.of_forall fun _ => mul_one _)

theorem Bound.right {f : α → V 4 → E} {g : α → V 4 → G}
    (h : Bound s x (fun _ => 1) f) (p : Bound s x w g) (L : Linear E (Linear G J)) :
    Bound s x w (fun i y => L (f i y) (g i y)) :=
  (h.bilin p L).change (Eventually.of_forall fun _ => one_mul _)

theorem Bound.apply {L : α → V 4 → Linear E G} {f : α → V 4 → E}
    (h : Bound s x (fun _ => 1) L) (p : Bound s x w f) :
    Bound s x w (fun i y => L i y (f i y)) :=
  h.right p (.id ℝ _)

def mv {m n : ℕ} : Linear (Matrix (Fin m) (Fin n) ℂ) (Linear (CV n) (CV m)) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (mulVecBilin ℝ ℝ)).toContinuousLinearMap

theorem mv_box {f : ℝ → M} (h : BoxInt f) (v : CV 5) :
    (∫ t in box, f t) *ᵥ v = ∫ t in box, f t *ᵥ v :=
  ((mv.flip v).integral_comp_comm h).symm

theorem cd_mv_box {f : V 4 → ℝ → M} (cd : ContDiff ℝ ∞ (Function.uncurry f))
    {v : V 4 → CV 5} (h : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (Function.uncurry fun y t => f y t *ᵥ v y) :=
  (mv.contDiff.comp cd).clm_apply (h.comp contDiff_fst)

theorem Bound.entry {n : ℕ} {v : α → V 4 → Fin n → E} (h : Bound s x w v) (j : Fin n) :
    Bound s x w (fun i y => v i y j) :=
  h.clm (ContinuousLinearMap.proj j)

theorem Bound.mat {f : α → V 4 → CM 4}
    (h : ∀ a b, Bound s x w (fun i y => f i y a b)) : Bound s x w f := by
  have g (a b) : Bound s x w (fun i y => single a b (f i y a b)) :=
    (h a b).clm (singleLinearMap ℝ a b).toContinuousLinearMap
  exact (Bound.sum fun a => Bound.sum fun b => g a b).cong fun _ _ =>
    (matrix_eq_sum_single _).symm

/-! ## Applying the estimates to the beam -/

def N (y : V 4) : CV 5 := φ ∘ Hyp.n y
def dNT (y : V 4) := ((Hyp.dn y).map φ)ᵀ

theorem cdN [Hyp.API] : ContDiff ℝ ∞ N :=
  contDiff_pi.mpr fun i => Complex.ofRealCLM.contDiff.comp
    (contDiff_iff_contDiffAt.mpr fun y => (Cal.nice_real.mp (Hyp.nice_n y i)).contDiffAt)

theorem cd_dNT [Hyp.API] : ContDiff ℝ ∞ dNT := by
  change ContDiff ℝ ∞ (fun y i j => φ (Hyp.dn y j i))
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => Complex.ofRealCLM.contDiff.comp
    (contDiff_iff_contDiffAt.mpr fun y => (Cal.nice_real.mp (Hyp.nice_dn y j i)).contDiffAt)

def slab : Set (V 4) := {y | y ∈ tube ∧ y 0 ∈ Set.Icc 0 (2*π)}
def ball : Set (V 4) := Metric.closedBall 0 (2*π+1)

theorem compact_ball : IsCompact ball := isCompact_closedBall ..

theorem slab_ball : slab ⊆ ball := by
  intro y hy
  obtain ⟨h, lo, hi⟩ := hy
  change tail y ⬝ᵥ tail y ≤ 1 at h
  have r : ‖tail y‖ ≤ 1 := (norm_le_rad _).trans (by nlinarith [rad_sq (tail y)])
  rw [ball, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  cases i using Fin.cases with
  | zero => rw [Real.norm_of_nonneg lo]; linarith
  | succ i => exact (norm_le_pi_norm (tail y) i).trans (r.trans (by linarith))

def Near (n : ℝ) (y : V 4) := |n * σ y| ≤ 1/4

section

variable {n : ℝ} {y : V 4}

theorem Near.small (hn : 1 ≤ n) (h : Near n y) : |σ y| ≤ n⁻¹ := by
  rw [Near, abs_mul, abs_of_pos (by linarith)] at h
  rw [← one_div, le_div_iff₀' (by linarith)]; linarith

theorem Near.lo (hn : 1 ≤ n) (h : Near n y) : -(1/4) ≤ σ y := by
  rw [Near, abs_le] at h
  nlinarith

theorem Near.v_le (hn : 1 ≤ n) (h : Near n y) : ‖v y‖ ≤ 1 := by
  obtain ⟨t, w, r, hw, hr, rfl⟩ := polar (h.lo hn)
  have b : ‖put 0 w‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact (norm_le_pi_norm w i).trans ((norm_le_rad _).trans (by nlinarith [rad_sq w]))
  rw [v_line hw hr (h.lo hn), norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans b

theorem Near.move (hn : 1 ≤ n) (h : Near n y) {t} (ht : t ∈ box) :
    ‖path y t - y‖ ≤ n⁻¹ := by
  rw [path, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ 1 * n⁻¹ * 1 := by
      gcongr
      · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      · exact h.small hn
      · exact h.v_le hn
    _ = _ := by ring

theorem Near.path_slab (hn : 1 ≤ n) (h : Near n y) (hy : y ∈ slab) {t} (ht : t ∈ box) :
    path y t ∈ slab :=
  ⟨path_tube hy.1 (h.lo hn) ht, by simpa using hy.2⟩

end

open Diamond (weight)

def amp (Z : Delay.Tw) (k : ℕ) (n : ℝ) (y : V 4) :=
  n ^ (0.25 : ℝ) / weight Z n 1 y ^ k

section

variable {n : ℝ} {y : V 4}

theorem base_weight (hn : 1 ≤ n) (ξ t y) : base n t ≤ weight ξ n t y :=
  le_add_of_nonneg_right (by positivity)

theorem w_one (hn : 1 ≤ n) (ξ y) : 1 ≤ weight ξ n 1 y :=
  (base_one hn (Set.right_mem_Icc.mpr zero_le_one)).trans (base_weight hn ξ _ y)

theorem w_le (hn : 1 ≤ n) (ξ y) {t} (ht : t ∈ box) : weight ξ n 1 y ≤ weight ξ n t y := by
  simp [weight]
  nlinarith [ht.2]

theorem amp_nn (hn : 1 ≤ n) (ξ k y) : 0 ≤ amp ξ k n y := by
  have := w_one hn ξ y
  unfold amp
  positivity

theorem weight_path (hn : 1 ≤ n) (h : Near n y) (ξ) {t} (ht : t ∈ box) :
    weight ξ n 1 y ≤ 2 * weight ξ n 1 (path y t) := by
  have m : ‖sp y - sp (path y t)‖ ≤ n⁻¹ := by
    rw [norm_sub_rev]
    refine le_trans ?_ (h.move hn ht)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm (path y t - y) j.succ
  let b := n ^ (0.49995 : ℝ)
  have b0 : 0 ≤ b := by unfold b; positivity
  have bn : b ≤ n := by
    simpa [b] using Real.rpow_le_rpow_of_exponent_le hn (show (0.49995:ℝ) ≤ 1 by norm_num)
  have le : b * ‖sp y - sp (path y t)‖ ≤ 1 := by
    calc
      _ ≤ n * n⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by linarith)
  let q := Diamond.path ξ (y 0)
  have tri := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub
    (sp y) (sp (path y t)) q) b0
  rw [mul_add] at tri
  simp only [weight, path_time, sub_self, mul_zero, add_zero]
  change 1 + b * ‖sp y - q‖ ≤ 2 * (1 + b * ‖sp (path y t) - q‖)
  linarith only [tri, le, mul_nonneg b0 (norm_nonneg (sp (path y t) - q))]

theorem amp_path (hn : 1 ≤ n) (h : Near n y) (ξ k) {t} (ht : t ∈ box) :
    amp ξ k n (path y t) ≤ 2^k * amp ξ k n y := by
  have w := w_one hn ξ y
  have v := w_one hn ξ (path y t)
  rw [amp, amp, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((2:ℝ)^k), mul_assoc, ← mul_pow]
  gcongr
  exact weight_path hn h ξ ht

def curve (ξ : Delay.Tw) (k : ℕ) (n : ℝ) (y : V 4) (t : ℝ) :=
  amp ξ k n y * n * pulse n t / base n t

theorem curve_nn (hn : 1 ≤ n) (ξ k y) {t} (ht : t ∈ box) :
    0 ≤ curve ξ k n y t := by
  have := amp_nn hn ξ k y
  have := base_one hn ht
  unfold curve pulse
  positivity

theorem curve_le (hn : 1 ≤ n) (ξ k y) {t} (ht : t ∈ box) :
    curve ξ k n y t ≤ amp ξ k n y * n * pulse n t := by
  have := amp_nn hn ξ k y
  have p : 0 ≤ pulse n t := by unfold pulse; positivity
  exact div_le_self (by positivity) (base_one hn ht)

theorem curve_gain (hn : 1 ≤ n) (ξ k y) {t} (ht : t ∈ box) :
    curve ξ k n y t * |t-1| ≤ amp ξ k n y * pulse n t := by
  have a := amp_nn hn ξ k y
  have p : 0 ≤ pulse n t := by unfold pulse; positivity
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, curve, div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_one.trans_le (base_one hn ht)), base]
  nlinarith [mul_nonneg a p]

theorem curve_input (hn : 1 ≤ n) (ξ k y j) {t} (ht : t ∈ box) :
    n ^ ((j : ℕ) + 2.25 : ℝ) / weight ξ n t y ^ (k+3)
      ≤ curve ξ k n y t * n ^ j := by
  have w := w_one hn ξ y
  have b := base_one hn ht
  have hn' : 0 < n := by linarith
  calc
    _ ≤ n ^ ((j : ℕ) + 2.25 : ℝ) / (weight ξ n 1 y ^ k * base n t ^ 3) := by
      have := w.trans (w_le hn ξ y ht)
      rw [pow_add]
      gcongr
      · exact w_le hn ξ y ht
      · exact base_weight hn ξ t y
    _ = _ := by
      rw [Real.rpow_add hn', Real.rpow_natCast, show (2.25:ℝ) = 0.25 + 2 by norm_num,
        Real.rpow_add hn', Real.rpow_two, curve, amp, pulse]
      field_simp

end

structure Packet where
  b : ℕ → Input
  ξ : Delay.Tw
  n : ℕ → ℝ
  one : ∀ᶠ m in atTop, 1 ≤ n m
  est (j k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ m in atTop, ∀ t ∈ box, ∀ x ∈ tube,
      jnorm j (pair (b m) t) x * weight ξ (n m) t x ^ k ≤ C * n m ^ ((j:ℝ) + 2.25)

variable {p : Packet} {m : α → ℕ}

/-- Estimates will be uniform in the sense that we can substitute any
family of points in the slab along any filter on which the packet
index tends to infinity. -/
structure Scene (p : Packet) (s : Scale α) (m : α → ℕ) (x : α → V 4) : Prop where
  scale (i) : p.n (m i) = s.n i
  tendsto : Tendsto m s.l atTop
  region : ∀ᶠ i in s.l, x i ∈ slab

namespace Scene

theorem ball_mem (h : Scene p s m x) : ∀ᶠ i in s.l, x i ∈ ball :=
  h.region.mono fun _ => @slab_ball _

theorem lift (h : Scene p s m x) :
    Scene p s.lift (fun i => m i.1) (fun i => x i.1) :=
  ⟨fun i => h.scale i.1, h.tendsto.comp tendsto_fst, tendsto_fst.eventually h.region⟩

theorem restrict (h : Scene p s m x) (P : α → Prop) :
    Scene p (s.on P) m x :=
  ⟨h.scale, h.tendsto.mono_left inf_le_left, h.region.filter_mono inf_le_left⟩

theorem fixed (h : Scene p s m x) {f : V 4 → E} (cd : ContDiff ℝ ∞ f) :
    Bound s x (fun _ => 1) (fun _ => f) :=
  Bound.compact compact_ball h.ball_mem cd

variable {t : α → ℝ}

theorem pair_bound (h : Scene p s m x) (k)
    (ht : ∀ᶠ i in s.l, t i ∈ box) :
    Bound s x (fun i => curve p.ξ k (s.n i) (x i) (t i))
      (fun i => pair (p.b (m i)) (t i)) := by
  refine ⟨fun i => cd_pair _ _, fun j => ?_⟩
  obtain ⟨C, c, est⟩ := p.est j (k+3)
  apply IsBigO.of_bound C
  filter_upwards [s.one, ht, h.region, h.tendsto.eventually est] with i n ti xi hi
  rw [Real.norm_of_nonneg (jnorm_nonneg ..)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((curve_input n p.ξ k _ _ ti).trans (le_abs_self _)) c.le)
  have := (base_one n ti).trans (base_weight n p.ξ _ (x i))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), ← h.scale]
  exact hi _ ti _ xi.1

section

variable [Hyp.API] [Collar.Theory]

theorem F_bound (h : Scene p s m x) (k)
    (ht : ∀ᶠ i in s.l, t i ∈ box) (j) :
    Bound s x (fun i => curve p.ξ k (s.n i) (x i) (t i))
      (fun i => F (p.b (m i)) (t i) 0 j) :=
  (h.fixed (cd_warp 0 j)).apply (h.pair_bound k ht)

theorem H_bound (h : Scene p s m x) (k)
    (ht : ∀ᶠ i in s.l, t i ∈ box) (j) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i) * s.n i * pulse (s.n i) (t i))
      (fun i y => H (p.b (m i)) j y (t i)) := by
  have b : Bound s x (fun _ => 1) (fun i _ => Z (t i)) :=
    Bound.const (compact_O isCompact_Icc ht cdZ.continuous)
  refine (b.apply (h.F_bound k ht j)).mono (IsBigO.of_bound' ?_)
  filter_upwards [s.one, ht] with i n ti
  rw [Real.norm_of_nonneg (curve_nn n _ _ _ ti)]
  exact (curve_le n _ _ _ ti).trans (le_abs_self _)

theorem a_bound (h : Scene p s m x) (k j) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i) * s.n i)
      (fun i y => a (p.b (m i)) y j) :=
  Bound.integrate (f := fun i => H (p.b (m i)) j) (fun _ => cdH _ _)
    (d := fun i => pulse (s.n i)) (s.one.mono fun _ => kernel_pulse)
    (h.lift.H_bound k s.snd j)

end

private theorem compact_lip {l : Filter α} {y z : α → E} {K : Set E} (hc : IsCompact K)
    (cv : Convex ℝ K) (hy : ∀ᶠ i in l, y i ∈ K) (hz : ∀ᶠ i in l, z i ∈ K)
    {f : E → G} (cd : ContDiff ℝ ∞ f) :
    (fun i => f (y i) - f (z i)) =O[l] (fun i => y i - z i) := by
  obtain ⟨c, b⟩ := hc.exists_bound_of_continuousOn (cd.continuous_fderiv (by simp)).continuousOn
  exact IsBigO.of_bound c ((hy.and hz).mono fun i hi =>
    cv.norm_image_sub_le_of_norm_fderiv_le (fun a _ => cd.differentiable (by simp) a) b hi.2 hi.1)

/-! ### Extra gain in the horizontal contraction -/

theorem Z_diff (ht : ∀ᶠ i in s.l, t i ∈ box) :
    Bound s x (fun i => t i - 1) (fun i _ => Z (t i) - Z 1) :=
  Bound.const (compact_lip isCompact_Icc (convex_Icc ..) ht
    (Eventually.of_forall fun _ => Set.right_mem_Icc.mpr zero_le_one) cdZ)

section

variable [TT.Theory] [DiracTheory] [FluxTheory]

private theorem gain (b : Input) (j y t) :
    ((Z t - Z 1) (F b t 0 j y)) *ᵥ N y = H b j y t *ᵥ N y := by
  change (H b j y t - I • (Q 1 * F b t 0 j y * (Q 1)ᵀ)) *ᵥ _ = _
  rw [oneQ, transpose_one, one_mul, mul_one, sub_mulVec, smul_mulVec, N, horF, smul_zero, sub_zero]

variable [Hyp.API] [Collar.Theory]

theorem HN_bound (h : Scene p s m x) (k)
    (ht : ∀ᶠ i in s.l, t i ∈ box) (j) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i) * pulse (s.n i) (t i))
      (fun i y => H (p.b (m i)) j y (t i) *ᵥ N y) := by
  have e := (h.F_bound k ht j).bilin (Z_diff ht) (ContinuousLinearMap.apply ℝ M)
  have d := e.left (h.fixed cdN) mv
  refine (d.cong (fun i y => gain ..)).mono (IsBigO.of_bound' ?_)
  filter_upwards [s.one, ht] with i n ti
  rw [norm_mul, Real.norm_of_nonneg (curve_nn n _ _ _ ti)]
  exact (curve_gain n _ _ _ ti).trans (le_abs_self _)

theorem aN_bound (h : Scene p s m x) (k j) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i))
      (fun i y => a (p.b (m i)) y j *ᵥ N y) := by
  refine (Bound.integrate (f := fun i y t => H (p.b (m i)) j y t *ᵥ N y)
    (fun i => cd_mv_box (cdH _ _) cdN)
    (d := fun i => pulse (s.n i)) (s.one.mono fun _ => kernel_pulse)
    (h.lift.HN_bound k s.snd j)).cong fun i y => ?_
  exact (mv_box (intH _ _ _) _).symm

end

/-! ### Patching estimates -/

variable (h : Scene p s m x) (near : ∀ᶠ i in s.l, Near (s.n i) (x i))

include h near

theorem σ_bound : Bound s x (fun i => (s.n i)⁻¹) (fun _ => σ) := by
  apply Bound.small (fun _ => cdσ) (compact_jet compact_ball h.ball_mem cdσ)
  apply IsBigO.of_bound'
  filter_upwards [s.one, near] with i n z
  exact (z.small n).trans (le_abs_self _)

theorem χ_bound : Bound s x (fun _ => 1) (fun i y => χ (s.n i * σ y)) :=
  Bound.fast compact_ball h.ball_mem cdσ
    (near.mono fun _ z => le_trans z (by norm_num)) cdχ

section

variable (ht : ∀ᶠ i in s.l, t i ∈ box)
include ht

theorem shift : Scene p s m (fun i => path (x i) (t i)) := by
  refine ⟨h.scale, h.tendsto, ?_⟩
  filter_upwards [s.one, near, ht, h.region] with i n z ti xi
  exact z.path_slab n xi ti

omit h in
theorem amp_shift (ξ k) :
    (fun i => amp ξ k (s.n i) (path (x i) (t i))) =O[s.l] (fun i => amp ξ k (s.n i) (x i)) := by
  apply IsBigO.of_bound (2^k)
  filter_upwards [s.one, near, ht] with i n z ti
  rw [Real.norm_of_nonneg (amp_nn n ..), Real.norm_of_nonneg (amp_nn n ..)]
  exact amp_path n z _ _ ti

omit h ht near in
private theorem cd_path_partial (t) : ContDiff ℝ ∞ (fun y => path y t) :=
  cd_path.comp (contDiff_id.prodMk (contDiff_const (c := t)))

omit near in
theorem on_path {f : α → V 4 → E}
    (b : Bound s (fun i => path (x i) (t i)) w f) :
    Bound s x w (fun i y => f i (path y (t i))) :=
  Bound.comp (g := fun i y => path y (t i)) b (fun _ => cd_path_partial _)
    (partial_jet (f := path) compact_ball h.ball_mem ht cd_path)

variable [Hyp.API] [Collar.Theory]

theorem along_a (k j) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i) * s.n i)
      (fun i y => a (p.b (m i)) (path y (t i)) j) :=
  (h.on_path ht ((h.shift near ht).a_bound k j)).mono
    ((amp_shift near ht p.ξ k).mul (isBigO_refl ..))

theorem integrand_bound (k) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i) * s.n i)
      (fun i y => integrand (p.b (m i)) y (t i)) := by
  unfold integrand eval1
  apply Bound.sum
  exact fun j => ((h.fixed cdv).entry j).right (h.along_a near ht k j)
    (ContinuousLinearMap.lsmul ℝ ℝ)

omit [Collar.Theory] in
theorem N_diff : Bound s x (fun i => (s.n i)⁻¹)
    (fun i y => N y - N (path y (t i))) := by
  have cd : ContDiff ℝ ∞ (Function.uncurry fun y t => N y - N (path y t)) :=
    (cdN.comp contDiff_fst).sub (cdN.comp cd_path)
  refine Bound.small (fun i => cdN.sub (cdN.comp (cd_path_partial (t i))))
    (partial_jet (f := fun y t => N y - N (path y t)) compact_ball h.ball_mem ht cd)
    ((compact_lip compact_ball (convex_closedBall ..) h.ball_mem
      (h.shift near ht).ball_mem cdN).trans (IsBigO.of_bound' ?_))
  filter_upwards [s.one, near, ht] with i n z ti
  rw [norm_sub_rev]
  exact (z.move n ti).trans (le_abs_self _)

variable [TT.Theory] [DiracTheory] [FluxTheory]

theorem along_aN (k j) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i))
      (fun i y => a (p.b (m i)) (path y (t i)) j *ᵥ N y) := by
  have pth := (h.on_path ht ((h.shift near ht).aN_bound k j)).mono (amp_shift near ht p.ξ k)
  have d : Bound s x (fun i => amp p.ξ k (s.n i) (x i))
      (fun i y => a (p.b (m i)) (path y (t i)) j *ᵥ (N y - N (path y (t i)))) := by
    refine ((h.along_a near ht k j).bilin (h.N_diff near ht) mv).change ?_
    filter_upwards [s.one] with i n
    exact mul_inv_cancel_right₀ (by linarith) _
  exact (d.add pth).cong fun _ _ => by rw [mulVec_sub, sub_add_cancel]

theorem integrandN_bound (k) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i))
      (fun i y => integrand (p.b (m i)) y (t i) *ᵥ N y) := by
  simp only [integrand, eval1, sum_mulVec, smul_mulVec]
  apply Bound.sum
  exact fun j => ((h.fixed cdv).entry j).right (h.along_aN near ht k j)
    (ContinuousLinearMap.lsmul ℝ ℝ)

end

variable [Hyp.API] [Collar.Theory]

theorem gauge_near (k) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i))
      (fun i => gauge (p.b (m i)) (s.n i)) := by
  have av : Bound s x (fun i => amp p.ξ k (s.n i) (x i) * s.n i)
      (fun i => avg (p.b (m i))) :=
    Bound.average (fun i => cdi (p.b (m i)))
      (h.lift.integrand_bound (tendsto_fst.eventually near) s.snd k)
  refine ((h.σ_bound near).smul ((h.χ_bound near).smul av)).change ?_
  filter_upwards [s.one] with i n
  rw [one_mul, mul_comm, mul_inv_cancel_right₀ (by linarith)]

variable [TT.Theory] [DiracTheory] [FluxTheory] in
theorem gaugeN_near (k) :
    Bound s x (fun i => (s.n i)⁻¹ * amp p.ξ k (s.n i) (x i))
      (fun i y => gauge (p.b (m i)) (s.n i) y *ᵥ N y) := by
  have av : Bound s x (fun i => amp p.ξ k (s.n i) (x i))
      (fun i y => avg (p.b (m i)) y *ᵥ N y) := by
    refine (Bound.average (fun i => cd_mv_box (cdi (p.b (m i))) cdN)
      (h.lift.integrandN_bound (tendsto_fst.eventually near) s.snd k)).cong fun i y => ?_
    exact (mv_box (integrate_box (ct_right (cdi _) _)) _).symm
  simp only [gauge, smul_mulVec]
  exact (h.σ_bound near).smul (((h.χ_bound near).smul av).change (by simp))

omit near

omit [Hyp.API] [Collar.Theory] h in
theorem gauge_out (b n) {y} (ho : ¬ Near n y) : gauge b n =ᶠ[𝓝 y] 0 := by
  have e : Continuous (fun z => |n * σ z|) :=
    (continuous_const.mul cdσ.continuous).abs
  filter_upwards [e.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge ho))]
    with z hz
  rw [gauge, χ0 (le_of_lt hz), zero_smul, smul_zero, Pi.zero_apply]

omit [Hyp.API] [Collar.Theory] h in
theorem near_on : ∀ᶠ i in (s.on (fun j => Near (s.n j) (x j))).l, Near (s.n i) (x i) :=
  mem_inf_of_right (mem_principal_self _)

theorem gauge_bound (k) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i))
      (fun i => gauge (p.b (m i)) (s.n i)) :=
  Bound.support (P := fun j => Near (s.n j) (x j))
    ((h.restrict _).gauge_near near_on k) fun _ => gauge_out _ _

variable [TT.Theory] [DiracTheory] [FluxTheory]

theorem gaugeN_bound (k) :
    Bound s x (fun i => (s.n i)⁻¹ * amp p.ξ k (s.n i) (x i))
      (fun i y => gauge (p.b (m i)) (s.n i) y *ᵥ N y) := by
  refine Bound.support (P := fun j => Near (s.n j) (x j))
    ((h.restrict _).gaugeN_near near_on k) fun i hi => ?_
  filter_upwards [gauge_out (p.b (m i)) _ hi] with y hy
  simp [hy]

omit h [TT.Theory] [DiracTheory] [FluxTheory] in
private theorem d_gauge (b n j y) :
    pd j (fun z => gauge b n z *ᵥ N z) y - gauge b n y *ᵥ pd j N y =
      d0 (gauge b n) y j *ᵥ N y := by
  rw [d0_pd (cdg _ _), sub_eq_iff_eq_add]
  exact pd_bilinear mv ((cdg b n).differentiable (by simp) y) (cdN.differentiable (by simp) y)

theorem edgeN_bound (k j) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i))
      (fun i y => edge (p.b (m i)) (s.n i) y j *ᵥ N y) := by
  simp only [edge, Pi.sub_apply, sub_mulVec, ← d_gauge]
  refine (h.aN_bound k j).sub (Bound.sub ?_
    ((h.gauge_bound k).left (h.fixed (cdN.pd j (by simp))) mv))
  refine ((h.gaugeN_bound k).part j).change ?_
  filter_upwards [s.one] with i n
  rw [mul_comm (s.n i)⁻¹, inv_mul_cancel_right₀ (by linarith)]

theorem wave_bound (k) :
    Bound s x (fun i => amp p.ξ k (s.n i) (x i))
      (fun i => wave (p.b (m i)) (s.n i)) := by
  have pitch (j) := (h.fixed cd_dNT).right (h.edgeN_bound k j) mv
  exact Bound.mat fun j l => ((pitch j).entry l).add ((pitch l).entry j)

end Scene

/-! ### From the slab to the full tube -/

def period : V 4 := (2*π) • Pi.single 0 1

theorem per_path (ξ t) : Diamond.path ξ (t + 2*π) = Diamond.path ξ t := by
  have e : Complex.exp (-I * ((t + 2*π : ℝ):ℂ)) = Complex.exp (-I * (t:ℂ)) := by
    rw [show -I * ((t + 2*π : ℝ):ℂ) = -I * (t:ℂ) + -(2 * (π:ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  simp only [Diamond.path, Delay.ray, Delay.posNum, e]

theorem per_weight (ξ n) : Function.Periodic (weight ξ n 1) period := by
  intro y
  have e : sp (y + period) = sp y := by ext; simp [period, sp]
  have t : (y + period) 0 = y 0 + 2*π := by simp [period]
  rw [weight, weight, e, t, per_path]

theorem slab_exists {y} (hy : y ∈ tube) : ∃ k : ℤ, y + k • period ∈ slab := by
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2*π) (y 0) 0).exists
  have e : sp (y + k • period) = sp y := by ext; simp [period, sp]
  refine ⟨k, ?_, Set.Ico_subset_Icc_self ?_⟩
  · change sp (y + k • period) ∈ SmoothBranching.ADS.disk
    rwa [e]
  · simpa [period, mul_comm] using hk

theorem per_cost [TT.Theory] [FluxTheory] [Hyp.RealAPI] [Hyp.API] [Collar.Theory] (b n j) :
    Function.Periodic (jnorm j (wave b n)) period := by
  intro y
  rw [← jnorm_comp_add_right,
    show (fun z => wave b n (z + period)) = wave b n from funext (per_wave _ _)]

variable (p) in
def wholeScale : Scale (ℕ × V 4) where
  l := atTop ×ˢ 𝓟 slab
  n i := p.n i.1
  one := tendsto_fst.eventually p.one

variable (p) in
theorem wholeScene : Scene p (wholeScale p) Prod.fst Prod.snd :=
  ⟨fun _ => rfl, tendsto_fst,
    tendsto_snd.eventually (eventually_principal.mpr fun _ h => h)⟩

variable [TT.Theory] [FluxTheory] [DiracTheory] [Hyp.API] [Collar.Theory] [Hyp.RealAPI]

variable (p) in
theorem packet_bound (j k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ y ∈ tube,
    jnorm j (wave (p.b i) (p.n i)) y * weight p.ξ (p.n i) 1 y ^ k ≤ C * p.n i ^ ((j:ℝ) + 0.25) := by
  obtain ⟨C, c, hc⟩ := isBigO_iff'.mp (((wholeScene p).wave_bound k).est j)
  refine ⟨C, c, ?_⟩
  filter_upwards [eventually_prod_principal_iff.mp hc, p.one] with i h hn y hy
  obtain ⟨q, hq⟩ := slab_exists hy
  rw [← (per_cost _ _ _).zsmul q y, ← (per_weight _ _).zsmul q y]
  let z := y + q • period
  have r : jnorm j (wave (p.b i) (p.n i)) z ≤ C * ‖amp p.ξ k (p.n i) z * p.n i ^ j‖ :=
    (le_abs_self _).trans (h _ hq)
  have := w_one hn p.ξ z
  rw [amp, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    ← mul_div_assoc, le_div_iff₀ (by positivity)] at r
  rw [Real.rpow_add (by positivity), Real.rpow_natCast, mul_comm (_ ^ j)]
  exact r

theorem theory [FG.Theory] : EdgeTheory where
  exists_note {osc ξ q} h := by
    obtain ⟨u, eu, state, cd, evo, est⟩ := h
    have hn : ∀ᶠ i in atTop, 1 ≤ Diamond.n q i :=
      (eventually_ge_atTop 1).mono fun _ hi => one_le_pow₀ (by exact_mod_cast hi)
    let b : ℕ → Input := fun i =>
      ⟨u i, state i, fun t => Diamond.pair (u i t), fun _ => rfl, cd i, evo i⟩
    let pkt : Packet := ⟨b, ξ, Diamond.n q, hn, est⟩
    refine ⟨fun i => wave (b i) (Diamond.n q i), fun i => ?_, packet_bound pkt⟩
    rw [← eu i]
    exact note (b i) _

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Probe.Edge.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe.Edge
