module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve.Expansion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Parametric-to-tame transfer

For the solvers in V K3.3 and K4.2. Suppose a homogeneous relation
on pairs of smooth functions has the ordinary *smooth family*
existence property: for every smooth family of admissible inputs
there is a smooth family of outputs (with the exact relation on
every member). Then for a hyperreal admissible input with all jets
subpower-tame there is an output, satisfying the exact relation,
also with all jets subpower-tame. Further:

* Allows dependence also on a smooth background with limited jets.
* Deterministic selection (ordinary operators), also with the choice
  of a tame chart: one may first optimize degree and **then** seminorms.

No linearity except closure under scaling. In particular we won't
need to formalize a quantitative calculus for the Mellin inverses
or for Borel summation in the preceding files.

We only use **one** extra real parameter. We argue by pasting a
would-be seminorm counterexample sequence into a single smooth
family accumulating at 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter _root_.Set Asymptotics
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

/-! ## Ordinary seminorm argument -/

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E → F} {x : E} {n m : ℕ} {b c : ℝ}

def Test (f : E → F) (n : ℕ) (b : ℝ) :=
  ∀ x, ‖x‖ ≤ n → jnorm n f x ≤ b

lemma nat_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  (WithTop.coe_natCast n).symm.le.trans (WithTop.coe_le_coe.mpr le_top)

lemma Test.mono (h : Test f n b) (hm : m ≤ n) (hc : b ≤ c) :
    Test f m c :=
  fun x hx ↦ (jnorm_mono hm).trans ((h x (hx.trans (by exact_mod_cast hm))).trans hc)

lemma Test.scale (h : Test f n b) (cf : ContDiff ℝ ∞ f) (hc : 0 ≤ c) :
    Test (c • f) n (c * b) := by
  intro x hx
  rw [jnorm_const_smul _ (cf.contDiffAt.of_le (nat_inf _)), Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h x hx) hc

lemma Test.mul {a : E → ℝ} (ha : Test a n c) (hf : Test f n b)
    (ca : ContDiff ℝ ∞ a) (cf : ContDiff ℝ ∞ f) :
    Test (a • f) n (2^n*c*b) := by
  intro x hx
  have hc := (jnorm_nonneg ..).trans (ha x hx)
  exact (jnorm_smul (ca.contDiffAt.of_le (nat_inf _)) (cf.contDiffAt.of_le (nat_inf _))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (ha x hx) (by positivity))
      (hf x hx) (jnorm_nonneg ..) (by positivity))

lemma test_of [FiniteDimensional ℝ E] (cf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ b, 0 < b ∧ Test f n b := by
  have c : Continuous (jnorm n f) := (cf.of_le (nat_inf _)).continuous_jnorm
  obtain ⟨b,hb⟩ := (isCompact_closedBall 0 n).bddAbove_image c.continuousOn
  exact ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), fun x hx ↦
    (hb ⟨x,by simpa using hx,rfl⟩).trans (le_max_left ..)⟩

open ContinuousLinearMap

lemma jet_contract {L : G →L[ℝ] E} (hl : ∀ y, ‖L y‖ ≤ ‖y‖)
    (cf : ContDiff ℝ ∞ f) (n : ℕ) (y : G) :
    jnorm n (fun z ↦ f (L z)) y ≤ jnorm n f (L y) := by
  have h : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun z ↦ (hl z).trans (one_mul _).ge)
  simpa only [max_eq_left h, one_pow, one_mul] using
    jnorm_comp_clm (y := y) L (cf.contDiffAt.of_le (nat_inf n))

lemma Test.snd (h : Test f n b) (cf : ContDiff ℝ ∞ f) :
    Test (fun y : ℝ × E ↦ f y.2) n b :=
  fun y hy ↦ (jet_contract (L := ContinuousLinearMap.snd ℝ ℝ E)
    (fun _ ↦ le_max_right ..) cf _ y).trans (h _ ((le_max_right ..).trans hy))

lemma Test.slice {f : ℝ → E → F} (h : Test (Function.uncurry f) (n+1) b)
    (cf : ContDiff ℝ ∞ (Function.uncurry f)) {p : ℝ} (hp : ‖p‖ ≤ 1) : Test (f p) n b := by
  intro x hx
  let L := inr ℝ ℝ E
  have e (y) : ((p,0) : ℝ × E) + L y = (p,y) := Prod.ext (add_zero _) (zero_add _)
  have hg : ContDiff ℝ ∞ (fun y ↦ Function.uncurry f ((p,0) + y)) :=
    cf.comp (contDiff_const.add contDiff_id)
  have hl : ∀ y, ‖L y‖ ≤ ‖y‖ :=
    fun y ↦ max_le (norm_zero.trans_le (norm_nonneg y)) le_rfl
  have hh := jet_contract hl hg n x
  rw [jnorm_comp_add_left] at hh
  simp only [e] at hh
  exact hh.trans ((jnorm_mono n.le_succ).trans (h _ (max_le
    (hp.trans (by exact_mod_cast Nat.succ_pos n)) (hx.trans (by exact_mod_cast n.le_succ)))))

lemma curtain [FiniteDimensional ℝ E] {s u : Set E}
    (hs : IsClosed s) (hu : IsOpen u) (h : s ⊆ u) :
    ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧
      (∀ x ∈ s, a =ᶠ[𝓝 x] 1) ∧ (∀ x ∉ u, a =ᶠ[𝓝 x] 0) := by
  obtain ⟨v,ev,cv,pv⟩ := hs.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨w,ew,cw,pw⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  have pn x : 0 < v x + w x := by
    by_cases hx : x ∈ s
    · have hw : x ∈ Function.support w := ew.symm ▸ h hx
      exact add_pos_of_nonneg_of_pos (pv (mem_range_self x)).1
        ((pw (mem_range_self x)).1.lt_of_ne (Ne.symm hw))
    · have hv : x ∈ Function.support v := by rw [ev]; exact hx
      exact add_pos_of_pos_of_nonneg ((pv (mem_range_self x)).1.lt_of_ne (Ne.symm hv))
        (pw (mem_range_self x)).1
  let g := fun x ↦ 2*w x / (v x + w x) - (1:ℝ)/2
  have cg : ContDiff ℝ ∞ g := ((contDiff_const.mul cw).div (cv.add cw)
    (fun x ↦ (pn x).ne')).sub contDiff_const
  refine ⟨_,Real.smoothTransition.contDiff.comp cg,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · have hz : v x = 0 := by
      by_contra hz
      have : x ∈ sᶜ := by rw [← ev]; exact hz
      exact this hx
    have ht : 1 < g x := by
      unfold g
      rw [lt_sub_iff_add_lt,lt_div_iff₀ (pn x)]
      linarith only [hz,pn x]
    exact (cg.continuous.continuousAt.eventually (lt_mem_nhds ht)).mono
      fun _ hy ↦ Real.smoothTransition.one_of_one_le hy.le
  · have hz : w x = 0 := by
      by_contra hz
      exact hx (by rw [← ew]; exact hz)
    have ht : g x < 0 := by unfold g; rw [hz,mul_zero,zero_div]; norm_num
    exact (cg.continuous.continuousAt.eventually (gt_mem_nhds ht)).mono
      fun _ hy ↦ Real.smoothTransition.zero_of_nonpos hy.le

lemma cd_sum [FiniteDimensional ℝ E] [CompleteSpace F] {f : ℕ → E → F}
    (cf : ∀ i, ContDiff ℝ ∞ (f i))
    (hf : ∀ i, Test (f i) i ((1/2)^i)) :
    ContDiff ℝ ∞ (fun x ↦ ∑' i, f i x) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
  obtain ⟨a,ca,ha,hz⟩ := curtain (isClosed_singleton (X := E))
    (isOpen_lt continuous_norm continuous_const) (singleton_subset_iff.mpr hm)
  choose b pb hb using test_of ca
  let g := fun i ↦ a • f i
  have cg (i) : ContDiff ℝ ∞ (g i) := ca.smul (cf i)
  have hd : ContDiff ℝ ∞ (fun y ↦ ∑' i, g i y) := by
    refine contDiff_tsum_of_eventually (v := fun k i ↦
      (2^(max m k)*b (max m k))*((1/2)^i)) cg
      (fun _ _ ↦ Seeley.major_sum.summable.mul_left _) (fun k _ ↦ ?_)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (max m k)] with i hi y
    refine (iteratedFDeriv_le_jnorm (le_max_right m k)).trans ?_
    by_cases hy : ‖y‖ < m
    · exact (hb _).mul ((hf i).mono hi le_rfl) ca (cf i) y
        (hy.le.trans (by exact_mod_cast le_max_left m k))
    · have h : g i =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hz y hy] with z (he : a z = 0)
        change a z • f i z = _
        rw [he,zero_smul]
      rw [jnorm_congr h, jnorm_const,norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (pb _).le) (by positivity)
  refine hd.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ha x rfl] with y (he : a y = 1)
  exact tsum_congr fun i ↦ by change _ = a y • f i y; rw [he,one_smul]

lemma islands :
    ∃ (p : ℕ → ℝ) (a : ℕ → ℝ → ℝ), (∀ i, ‖p i‖ ≤ 1) ∧
      (∀ i, ContDiff ℝ ∞ (a i)) ∧ (∀ i, a i (p i) = 1) ∧
      (∀ i s, a i s ≠ 0 → ∀ j, j ≠ i → a j s = 0) := by
  let t := fun i : ℕ ↦ (1/2:ℝ)^i
  have ht : StrictAnti t := pow_right_strictAnti₀ (by norm_num) (by norm_num)
  choose p lp up using fun i ↦ exists_between (ht (Nat.lt_succ_self i))
  choose a ca ha hz using fun i ↦ curtain isClosed_singleton isOpen_Ioo
    (singleton_subset_iff.mpr (show p i ∈ Ioo (t (i+1)) (t i) from ⟨lp i,up i⟩))
  refine ⟨p,a,fun i ↦ ?_,ca,fun i ↦ (ha i _ rfl).eq_of_nhds, fun i s hi j hj ↦ ?_⟩
  · rw [Real.norm_of_nonneg ((show 0 < t (i+1) from Seeley.major_pos _).trans (lp i)).le]
    exact (up i).le.trans ((ht.antitone i.zero_le).trans (pow_zero _).le)
  · have hs : s ∈ Ioo (t (i+1)) (t i) := by
      by_contra hn
      exact hi (hz i _ hn).eq_of_nhds
    refine (hz j s (fun h ↦ ?_)).eq_of_nhds
    rcases lt_or_gt_of_ne hj with hl|hl
    · exact (ht.antitone hl).not_gt (h.1.trans hs.2)
    · exact (ht.antitone hl).not_gt (hs.1.trans h.2)

/-- Smooth curve through a seminorm-controlled sequence. -/
lemma curve [FiniteDimensional ℝ E] [CompleteSpace F]
    {p : ℕ → ℝ} {a : ℕ → ℝ → ℝ}
    (ca : ∀ i, ContDiff ℝ ∞ (a i)) (ha : ∀ i, a i (p i) = 1)
    (hz : ∀ i s, a i s ≠ 0 → ∀ j, j ≠ i → a j s = 0) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ∀ f : ℕ → E → F,
      (∀ i, ContDiff ℝ ∞ (f i)) → (∀ i, Test (f i) i (r i)) →
      ∃ g : ℝ → E → F, ContDiff ℝ ∞ (Function.uncurry g) ∧
        (∀ p, ∃ (i : ℕ) (c : ℝ), g p = c • f i) ∧
        (∀ i, g (p i) = f i) := by
  have ct i : ContDiff ℝ ∞ (fun y : ℝ × E ↦ a i y.1) :=
    (ca i).comp contDiff_fst
  choose b pb hb using fun i ↦ test_of (ct i) i
  let r := fun i ↦ (1/2)^i / (2^i*b i)
  have pd i := mul_pos (pow_pos (show (0:ℝ)<2 by norm_num) i) (pb i)
  have pr i : 0 < r i := div_pos (by positivity) (pd i)
  refine ⟨r,pr,fun f cf hf ↦ ?_⟩
  let w := fun i (y : ℝ × E) ↦ a i y.1 • f i y.2
  have cw i : ContDiff ℝ ∞ (w i) := (ct i).smul ((cf i).comp contDiff_snd)
  let g := fun s x ↦ ∑' i, w i (s,x)
  have e s i (h : ∀ j, j ≠ i → a j s = 0) :
      g s = a i s • f i := by
    funext x
    rw [show g s x = ∑' i, a i s • f i x from rfl,
      tsum_eq_single i]
    · rfl
    · intro j hj
      rw [h j hj, zero_smul]
  refine ⟨g,?_,fun s ↦ ?_,fun i ↦ ?_⟩
  · refine cd_sum cw (fun i ↦ ?_)
    have h := (hb i).mul ((hf i).snd (cf i)) (ct i) ((cf i).comp contDiff_snd)
    have hr : r i * (2^i*b i) = (1/2)^i := div_mul_cancel₀ _ (pd i).ne'
    rw [← hr,mul_comm]
    exact h
  · by_cases h : ∀ i, a i s = 0
    · exact ⟨0,_,e s 0 (fun j _ ↦ h j)⟩
    push Not at h
    obtain ⟨i,h⟩ := h
    exact ⟨i,_,e s i (hz i s h)⟩
  · rw [e _ i (hz i _ ((ha i).trans_ne one_ne_zero)),ha,one_smul]

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

structure Family (A : (E → F) → Prop) (R : (V 4 → J) → (E → F) → (G → H) → Prop) : Prop where
  scale {f : _} : A f → ∀ c : ℝ, A (c • f)
  hom {P : _} {f : _} {g : _} : R P f g → ∀ c : ℝ, c ≠ 0 → R P (c • f) (c • g)
  solve (P : ℝ → V 4 → J) (cP : ContDiff ℝ ∞ (Function.uncurry P))
    (f : ℝ → E → F) : ContDiff ℝ ∞ (Function.uncurry f) → (∀ p, A (f p)) →
    ∃ g, ContDiff ℝ ∞ (Function.uncurry g) ∧ ∀ p, R (P p) (f p) (g p)

variable {A : (E → F) → Prop} {R : (V 4 → J) → (E → F) → (G → H) → Prop}

/-- For each output seminorm a solution exists controlling that seminorm,
locally uniformly in the background P. -/
theorem Family.estimate [FiniteDimensional ℝ E] [CompleteSpace F]
    [FiniteDimensional ℝ G] [CompleteSpace J]
    (h : Family A R) {P} (cp : ContDiff ℝ ∞ P) (n : ℕ) :
    ∃ (m : ℕ) (r s b : ℝ), 0 < r ∧ 0 < s ∧ 0 < b ∧
      ∀ Q, ContDiff ℝ ∞ Q → Test (Q-P) m s →
        ∀ f, ContDiff ℝ ∞ f → A f → Test f m r →
          ∃ g, ContDiff ℝ ∞ g ∧ R Q f g ∧ Test g n b := by
  by_contra! hn
  obtain ⟨p,a,hp,ca,ha,hz⟩ := islands
  obtain ⟨r,pr,hr⟩ := curve (E := E) (F := F) ca ha hz
  obtain ⟨s,ps,hs⟩ := curve (E := V 4) (F := J) ca ha hz
  choose Q cq tq f cf hf tf bad using fun m ↦ hn m _ _ ((m:ℝ)+1) (pr m) (ps m) (by positivity)
  obtain ⟨u,cu,hu,hit⟩ := hr f cf tf
  obtain ⟨w,cw,_,ew⟩ := hs (fun i ↦ Q i - P) (fun i ↦ (cq i).sub cp) tq
  obtain ⟨v,cv,hv⟩ := h.solve (fun t ↦ w t + P)
    (cw.add (cp.comp contDiff_snd)) u cu (fun t ↦ by
      obtain ⟨i,c,e⟩ := hu t
      rw [e]; exact h.scale (hf i) c)
  obtain ⟨b,_,tb⟩ := test_of cv (n+1)
  obtain ⟨i,hi⟩ := exists_nat_gt b
  specialize hv (p i)
  rw [hit, ew, sub_add_cancel] at hv
  exact bad i _ (cv.comp (contDiff_const.prodMk contDiff_id)) hv
    ((tb.slice cv (hp i)).mono le_rfl (hi.le.trans (le_add_of_nonneg_right zero_le_one)))

open Ultra

/-- All standard jets tame at every limited point; additionally, global smoothness. -/
structure Soft (β : Budget) (f : Hy (E → F)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  tame (x : Hy E) : ‖x‖ ≲ 1 → TameAt β f x

lemma Family.scaled [FiniteDimensional ℝ E] [CompleteSpace F]
    [FiniteDimensional ℝ G] [CompleteSpace J]
    (h : Family A R) {P} (cp : ContDiff ℝ ∞ P) (n : ℕ) :
    ∃ (m : ℕ) (b s : ℝ), 0 < b ∧ 0 < s ∧ ∀ Q, ContDiff ℝ ∞ Q → Test (Q-P) m s →
      ∀ c, 0 < c → ∀ f, ContDiff ℝ ∞ f → A f → Test f m (c/b) →
      ∃ g, ContDiff ℝ ∞ g ∧ R Q f g ∧ Test g n c := by
  obtain ⟨m,r,s,b,r',s',p,k⟩ := h.estimate cp n
  refine ⟨m,b/r,s,div_pos p r',s',fun Q cq tq c q f cf af tf ↦ ?_⟩
  have d := div_pos q p
  have t := tf.scale cf (inv_pos.mpr d).le
  rw [div_div_eq_mul_div,mul_div_right_comm,inv_mul_cancel_left₀ d.ne'] at t
  obtain ⟨g,cg,rg,tg⟩ := k Q cq tq ((c/b)⁻¹ • f) (cf.const_smul (c/b)⁻¹) (h.scale af _) t
  have u := h.hom rg (c/b) d.ne'
  have v := tg.scale cg d.le
  rw [smul_inv_smul₀ d.ne'] at u
  rw [div_mul_cancel₀ _ p.ne'] at v
  exact ⟨_,cg.const_smul (c/b),u,v⟩

variable {β : Budget} {K : Hy ℝ}

lemma Soft.test (hk : Huge 0 K) {f : Hy (E → F)}
    (hf : Soft (Budget.subpow 0 K) f) {ε : ℝ} (he : 0 < ε)
    (hb : 0 < b) (m : ℕ) : Ev (Test f m (K^ε/b)) := by
  refine ev_forall.mpr fun x ↦ ev_imp.mpr fun hx ↦ ?_
  have l : ‖x‖ ≲ 1 := bound_one_iff.mpr ⟨m, hx.mono fun h ↦ by rwa [abs_norm]⟩
  have j := ((hf.tame x l).jet m).bound.mul (.const b)
  rw [one_mul] at j
  have e := hk.subpow_ok_iff.mp ((Budget.bound_one _).mp j) ε (.const _) (.of_forall he)
  exact e.mono fun h ↦ (le_div_iff₀ hb).mpr ((le_abs_self _).trans h)

lemma Soft.of_test {f : Hy (E → F)} (cf : Ev (ContDiff ℝ ∞ f))
    {n : Hy ℕ} (hn : Near atTop n) {c : Hy ℝ} (hc : c ≲[β] 1) (h : Ev (Test f n c)) :
    Soft β f := by
  refine ⟨cf,fun x hx ↦ ⟨fun k ↦ JetAt.of_bound hc ?_,
    fun _ ↦ cf.mono fun e ↦ e.contDiffAt⟩⟩
  obtain ⟨M,hM⟩ := bound_one_iff.mp hx
  have e : Ev (M ≤ (n:ℝ)) :=
    (hn.map tendsto_natCast_atTop_atTop).ev (eventually_ge_atTop _)
  filter_upwards [cf,h,hM,e,near_atTop.mp hn k] with i ci hi hM' e' hk
  exact ⟨ci.contDiffAt.of_le (nat_inf _), (jnorm_mono hk).trans
    (hi _ (((le_abs_self _).trans hM').trans e'))⟩

lemma mild (hk : Huge 0 K) {x : Hy ℝ} (hx : Near (𝓝 0) x) :
    K^x ≲[Budget.subpow 0 K] 1 := by
  refine (Budget.bound_one _).mpr (hk.subpow_ok_iff.mpr fun ε he pe ↦ ?_)
  obtain ⟨c,e⟩ := std_zero_iff.mp he
  obtain ⟨_,pc,ec⟩ := (pe.and e).exists_point
  filter_upwards [e,hx.ev (ge_mem_nhds (pc.trans_eq ec)),hk.one_lt,hk.rpow_pos x]
    with i ei hi hk' hp
  rw [ei,abs_of_pos hp]
  exact Real.rpow_le_rpow_of_exponent_le hk'.le hi

lemma Soft.center [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : Hy (E → F)} (hf : Soft Budget.base f) :
    ∃ f₀, ContDiff ℝ ∞ f₀ ∧ ∀ m (s : ℝ), 0 < s → Ev (Test (f-f₀) m s) := by
  let f₀ := fun x ↦ uf.limUnder (fun i ↦ @f i x)
  have h (x : E) (n : ℕ) : TendsCAt n uf @f f₀ x := by
    let d := ‖x‖+1
    obtain ⟨C,hc,_,ht⟩ := jetAt_uniform Budget.base (fun y : E ↦ ‖y‖ ≤ d)
      (fun _ ↦ n+1) (fun _ ↦ 1) (fun _ ↦ f) (fun y ↦ y) (fun y hy ↦
        (hf.tame y (bound_one_iff.mpr ⟨d,hy.mono fun h ↦ by rwa [abs_norm]⟩)).jet _)
    obtain ⟨B,hb⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
    refine TendsCAt.ascoli (B := B) ?_
    filter_upwards [tendsto_fst.eventually (hb.and ht), tendsto_snd.eventually
      (continuous_norm.continuousAt.eventually (ge_mem_nhds (show ‖x‖ < d by unfold d; simp)))]
      with z hz hy
    obtain ⟨c,b⟩ := hz.2 _ hy
    rw [abs_one,mul_one] at b
    exact ⟨by simpa using c,b.trans ((le_abs_self _).trans hz.1)⟩
  refine ⟨f₀,contDiff_infty.mpr fun n ↦ contDiff_iff_contDiffAt.mpr
    (fun x ↦ (h x n).contDiffAt), fun m s p ↦ ?_⟩
  refine ev_forall.mpr fun x ↦ ev_imp.mpr fun hx ↦ ?_
  obtain ⟨x₀,hx₀⟩ := exists_near_of_norm_le hx
  exact hx₀.index_pair.ev (((h x₀ m).tendsto_jnorm_sub le_rfl).eventually (ge_mem_nhds p))

def Tried (k : ℝ) (S : (E → F) → Prop) (n : ℕ) (g : E → F) :=
  ContDiff ℝ ∞ g ∧ S g ∧ Test g n (k ^ (1/((n:ℝ)+1)))

open Classical in
def heightTest (k : ℝ) (S : (E → F) → Prop) :=
  Nat.findGreatest (fun n ↦ ∃ g, Tried k S n g) ⌊k⌋₊

/-- Ordinary selector. Optimize smooth size to some growing order,
subject to any exact relation. -/
def select (k : ℝ) (S : (E → F) → Prop) : E → F :=
  Classical.epsilon (Tried k S (heightTest k S))

theorem selection (hk : Huge 0 K) {S : Hy ((E → F) → Prop)}
    (hs : ∀ n, Ev (∃ g, Tried K S n g)) :
    Soft (Budget.subpow 0 K) (select K S) ∧ Ev (S (select K S)) := by
  classical
  have ht : Near atTop (heightTest K S) := by
    refine near_atTop.mpr fun n ↦ ?_
    filter_upwards [hs n,hk n (.const _)] with i si ki
    exact Nat.le_findGreatest (Nat.le_floor ki.le) si
  have he : Ev (Tried K S (heightTest K S) (select K S)) :=
    (hs 0).mono fun e ↦ Classical.epsilon_spec
      (Nat.findGreatest_spec (P := fun n ↦ ∃ g, Tried K S n g) (Nat.zero_le _) e)
  exact ⟨.of_test he.left ht (mild hk (ht.map tendsto_one_div_add_atTop_nhds_zero_nat))
    he.right.right,he.right.left⟩

theorem Soft.select (hk : Huge 0 K) {S : Hy ((E → F) → Prop)} {f : Hy (E → F)}
    (h : Soft (Budget.subpow 0 K) f) (hs : Ev (S f)) :
    Soft (Budget.subpow 0 K) (Solve.select K S) ∧ Ev (S (Solve.select K S)) := by
  refine selection hk fun n ↦ ?_
  filter_upwards [h.smooth,hs,h.test hk
    (show (0:ℝ) < 1/((n:ℝ)+1) by positivity) zero_lt_one n] with i c s t
  rw [div_one] at t
  exact ⟨_,c,s,t⟩

theorem Family.transfer [FiniteDimensional ℝ E] [CompleteSpace F]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ J]
    (h : Family A R) (hk : Huge 0 K) {Q : Hy (V 4 → J)} (hq : Soft Budget.base Q)
    {f : Hy (E → F)} (hf : Soft (Budget.subpow 0 K) f) (af : Ev (A f)) :
    Soft (Budget.subpow 0 K) (select K (R Q f)) ∧ Ev (R Q f (select K (R Q f))) := by
  obtain ⟨P,cp,hp⟩ := hq.center
  refine selection hk fun n ↦ ?_
  obtain ⟨m,b,s,p,q,t⟩ := h.scaled cp n
  have e : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  filter_upwards [hf.smooth,af,hq.smooth,hp m s q,hf.test hk e p m,
    hk.rpow_pos (1/((n:ℝ)+1))] with i ci ai cq tq hi pi
  exact t _ cq tq _ pi _ ci ai hi

lemma tame_std [FiniteDimensional ℝ E] {f : E → F} (cf : ContDiff ℝ ∞ f)
    {x : Hy E} (hx : ‖x‖ ≲ 1) : TameAt β f x := by
  obtain ⟨b,hb⟩ := bound_one_iff.mp hx
  exact .of_compact (isCompact_closedBall 0 b) (fun _ _ ↦ cf.contDiffAt)
    (hb.mono fun h ↦ by simpa using h)

lemma lim_std [FiniteDimensional ℝ E] {f : E → F} (cf : ContDiff ℝ ∞ f)
    {x : Hy E} (hx : ‖x‖ ≲ 1) : ‖f x‖ ≲ 1 :=
  Budget.bound_base.mp (tame_std cf hx).val

namespace Soft

lemma zero : Soft β (fun _ : E ↦ (0 : F)) :=
  ⟨.of_forall contDiff_const,fun _ _ ↦ JAt.zero⟩

lemma congr {f g : Hy (E → F)} (h : Soft β f) (e : Ev (g = f)) : Soft β g :=
  ⟨(e.and h.smooth).mono (fun ⟨eg,c⟩ ↦ by rwa [eg]),
    fun x hx ↦ (h.tame x hx).congr (e.mono fun eg ↦ by rw [eg])⟩

lemma pull {g : Hy (E → F)} (h : Soft β g)
    [FiniteDimensional ℝ G] {f : G → E} (cf : ContDiff ℝ ∞ f) :
    Soft β (fun x ↦ g (f x)) :=
  ⟨h.smooth.mono (fun hg ↦ hg.comp cf),
    fun _ hx ↦ (tame_std cf hx).comp_left (h.tame _ (lim_std cf hx))⟩

lemma fst {f : Hy (E → F × G)} (h : Soft β f) : Soft β (fun x ↦ (f x).1) :=
  ⟨h.smooth.mono (fun c ↦ c.fst), fun x hx ↦ (h.tame x hx).fst⟩

lemma snd {f : Hy (E → F × G)} (h : Soft β f) : Soft β (fun x ↦ (f x).2) :=
  ⟨h.smooth.mono (fun c ↦ c.snd), fun x hx ↦ (h.tame x hx).snd⟩

lemma chart [FiniteDimensional ℝ E] {a : Hy (E × ℝ → F)} (h : Soft β a)
    (pa : Ev (Poly n a)) {s : Hy (Set E)}
    (hs : ∀ x : Hy E, Ev (x ∈ s) → ‖x‖ ≲ 1) : LogChart β s a :=
  LogChart.of_global ⟨n,pa.mono (fun p ↦ p.poly)⟩ (fun t x hx ↦
    (h.pull (contDiff_id.prodMk (contDiff_const (c := t)))).tame x (hs x hx))

end Soft

/-! ## Transfer to the solvers -/

variable {t : Task E J}

/-- Recover auxiliary output. -/
def extra {E' : Type} (b : CC → E' × E') (z : V 4) : E' := (b ((0,z),0)).2

def Task.pre (t : Task E J) (n : ℕ) (a : CC → E) := Poly n a ∧ t.ready (t.load a)

def Task.post (t : Task E J) (n : ℕ) (P : V 4 → J) (a : CC → E) (b : CC → E × E) :=
  Poly (n+1) (fun y ↦ (b y).1) ∧
  ∃ u, t.rep u (fun y ↦ (b y).1) ∧ t.result P (t.load a) u (extra b)

lemma Adequate.glue (h : Adequate n t) : Family (t.pre n) (t.post n) where
  scale ha c := ⟨ha.1.smul c,h.load _ c ▸ h.ready c ha.2⟩
  hom hb c hc := by
    obtain ⟨p,u,r,s⟩ := hb
    exact ⟨p.smul c,c • u,h.rep c r,h.load _ c ▸ h.result hc s⟩
  solve P cp a ca ha := by
    obtain ⟨b,w,cb,cw,r⟩ := h.family P cp a ca ha
    exact ⟨fun p y ↦ (b p y,w p y.1.2),cb.prodMk
      (cw.comp (contDiff_fst.prodMk contDiff_snd.fst.snd)),r⟩

/-- Deterministic choice. (Doesn't depend on the eligibility predicate.) -/
def Task.answer (t : Task E J) (k : ℝ) (n : ℕ) (P : V 4 → J) (a : CC → E) :
    (V 4 → E) × (V 4 → E) :=
  let b := select k (t.post n P a)
  (Classical.epsilon fun u ↦ t.rep u (fun y ↦ (b y).1) ∧
    t.result P (t.load a) u (extra b), extra b)

theorem Adequate.transfer [CompleteSpace E] [FiniteDimensional ℝ J] (h : Adequate n t)
    (hk : Huge 0 K) {Q : Hy (V 4 → J)} (hq : Soft Budget.base Q)
    {a : Hy (CC → E)} (ha : Soft (Budget.subpow 0 K) a) (pa : Ev (Poly n a))
    (hr : Ev (t.ready (t.load a))) {n' : Hy ℕ} (e : Ev (n' = n)) :
    let uw : Hy ((V 4 → E) × (V 4 → E)) := t.answer K n' Q a
    Soft (Budget.subpow 0 K) uw.2 ∧ Ev (t.result Q (t.load a) uw.1 uw.2) ∧
      ∃ b : Hy (CC → E), Soft (Budget.subpow 0 K) b ∧ Ev (Poly (n+1) b) ∧
        Ev (t.rep uw.1 b) := by
  intro uw
  let g : Hy (CC → E × E) := select K (t.post n Q a)
  obtain ⟨hg,p⟩ := h.glue.transfer hk hq ha (pa.and hr)
  have f : Ev (uw.2 = extra g ∧ t.rep uw.1 (fun y ↦ (g y).1) ∧
      t.result Q (t.load a) uw.1 uw.2) := by
    filter_upwards [e,p] with i ei pi
    dsimp only [uw]
    rw [ei]
    exact ⟨rfl,Classical.epsilon_spec pi.2⟩
  exact ⟨(hg.snd.pull ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).congr f.left,
    f.right.right,_,hg.fst,p.left,f.right.left⟩

/-! ## Making global inputs -/

structure SoftOn (β : Budget) (s : Set E) (f : Hy (E → F)) : Prop where
  smooth : Ev (∀ x ∈ s, ContDiffAt ℝ ∞ f x)
  tame (x : Hy E) : Ev (x ∈ s) → ‖x‖ ≲ 1 → TameAt β f x

lemma SoftOn.pull {s : Set E} {g : Hy (E → F)} (h : SoftOn β s g)
    [FiniteDimensional ℝ G] {f : G → E} (cf : ContDiff ℝ ∞ f)
    {v : Set G} (hf : MapsTo f v s) :
    SoftOn β v (fun x ↦ g (f x)) :=
  ⟨h.smooth.mono (fun c x hx ↦ (c _ (hf hx)).comp x cf.contDiffAt),
    fun _ hx l ↦ (tame_std cf l).comp_left (h.tame _ (hx.mono fun z ↦ hf z) (lim_std cf l))⟩

lemma jnorm_le {f : E → F} {s : Set E} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (cf : ContDiffAt ℝ n f x) :
    jnormWithin n f s x ≤ jnorm n f x :=
  jnormWithin_le_iff.mpr fun i hi ↦ by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (cf.of_le (by exact_mod_cast hi)) hx]
    exact iteratedFDeriv_le_jnorm hi

omit [NormedSpace ℝ E] in
lemma lim_touch {x : Hy (E × ℝ)} (hx : ‖x‖ ≲ 1) {z : Hy ℝ}
    (hz : Ev (z ∈ Seeley.touch x.2)) : ‖(x.1,z)‖ ≲ 1 := by
  obtain ⟨b,hb⟩ := bound_one_iff.mp hx
  refine bound_one_iff.mpr ⟨max b (1/8),?_⟩
  filter_upwards [hz,hb] with i h hi
  rw [abs_norm] at hi ⊢
  by_cases e : 0 ≤ x.2
  · rw [Seeley.touch_nonneg e, mem_singleton_iff] at h
    rw [h]; exact hi.trans (le_max_left ..)
  · refine max_le (((le_max_left ..).trans hi).trans (le_max_left ..)) ?_
    rw [Real.norm_of_nonneg (Seeley.nonneg_of_mem h)]
    exact (Seeley.touch_bounds (lt_of_not_ge e) h).2.1.trans (le_max_right ..)

lemma SoftOn.extend [Seeley.Theory] {f : Hy (E × ℝ → F)}
    (h : SoftOn β {x | 0 ≤ x.2} f) : Soft β (Seeley.extend f) := by
  have hs : Ev (ContDiff ℝ ∞ (Seeley.extend f)) :=
    h.smooth.mono fun c ↦ contDiff_iff_contDiffAt.mpr fun _ ↦
      Seeley.contDiffAt_extend le_rfl fun _ hz ↦
        (c _ (Seeley.nonneg_of_mem hz)).contDiffWithinAt
  refine ⟨hs, fun x hx ↦ ⟨fun k ↦ ?_,fun _ ↦ hs.mono fun c ↦ c.contDiffAt⟩⟩
  obtain ⟨C,hC,p,b⟩ := jetAt_uniform β (fun z ↦ z ∈ Seeley.touch x.2)
    (fun _ ↦ k) (fun _ ↦ 1) (fun _ ↦ f) (fun z ↦ (x.1,z)) (fun z hz ↦
      (h.tame _ (hz.mono fun hh ↦ Seeley.nonneg_of_mem hh) (lim_touch hx hz)).jet k)
  have hb := (Budget.Bound.const (Seeley.cost k)).mul hC
  rw [one_mul] at hb
  refine JetAt.of_bound hb ?_
  filter_upwards [hs,p,b] with i ci pi bi
  refine ⟨ci.contDiffAt.of_le (nat_inf _), Seeley.jnorm_extend_le
    (fun z hz ↦ (bi z hz).1.contDiffWithinAt) pi.le (fun z hz ↦ ?_)⟩
  obtain ⟨cz,bz⟩ := bi z hz
  rw [abs_one,mul_one] at bz
  exact (jnorm_le (x := (x.1,z)) (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _))
    ⟨mem_univ _,Seeley.nonneg_of_mem hz⟩ cz).trans bz

lemma tame_smul {a : Hy (E → ℝ)} {f : Hy (E → F)} {x : Hy E}
    (ha : TameAt β a x) (hf : TameAt β f x) :
    TameAt β (fun y ↦ a y • f y) x := by
  simpa only [one_mul] using ha.smul hf

lemma SoftOn.cut [FiniteDimensional ℝ E] {s u : Set E} {f : Hy (E → F)} (h : SoftOn β s f)
    {a : E → ℝ} (ca : ContDiff ℝ ∞ a) (hz : ∀ x ∈ u, x ∉ s → a =ᶠ[𝓝 x] 0) :
    SoftOn β u (fun x ↦ a x • f x) := by
  have z {x} (hx : x ∈ u) (hs : x ∉ s) (f : E → F) :
      (fun x ↦ a x • f x) =ᶠ[𝓝 x] 0 :=
    (hz x hx hs).mono fun _ he ↦ by simp [he]
  refine ⟨h.smooth.mono (fun c x hx ↦ ?_), fun x hx l ↦ ?_⟩
  · by_cases e : x ∈ s
    · exact ca.contDiffAt.smul (c x e)
    · exact contDiffAt_const.congr_of_eventuallyEq (z hx e _)
  · by_cases e : Ev (x ∈ s)
    · exact tame_smul (tame_std ca l) (h.tame x e l)
    · exact JAt.zero.congr ((hx.and (ev_not.mpr e)).mono fun ⟨hi,ei⟩ ↦ z hi ei _)

lemma soft_chart {s : Set E} {a : Hy (E × ℝ → F)} (h : LogChart β s a) :
    SoftOn β {x | x.1 ∈ s} a := by
  refine ⟨h.smooth.mono (fun c _ hx ↦ c _ hx _), fun x hx l ↦ ?_⟩
  exact h.tame β le_rfl x.1 hx x.2 (β.of_bound
    ((Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_right ..))).trans l))

abbrev Base := ℝ × V 4

def upper : Set CC := {x | 0 ≤ x.1.1}

def upperPoly (n : ℕ) (b : CC → E) :=
  ∀ y, 0 ≤ y.1 → P1 n (fun l ↦ b (y,l))

def through (b : CC → E) (x : CC) :=
  Seeley.line (fun q ↦ b ((q,x.1.2),x.2)) x.1.1

lemma through_eq (b : CC → E) {x} (hx : x ∈ upper) :
    through b x = b x := ite_eq_left hx

lemma through_poly {b : CC → E} (h : upperPoly n b) (y : Base) :
    P1 n (fun l ↦ through b (y,l)) := by
  unfold through Seeley.line
  dsimp only
  by_cases hy : 0 ≤ y.1
  · simp only [ite_eq_left hy]
    exact h y hy
  · simp only [ite_eq_right hy]
    exact P1.sum (fun _ hj ↦
      (h (_,_) (Seeley.nonneg_of_mem (Seeley.sample_mem hj))).const_smul _)

lemma through_soft [Seeley.Theory] {b : Hy (CC → E)}
    (h : SoftOn β upper b) : Soft β (through b) := by
  have cu : ContDiff ℝ ∞ (fun x : (V 4 × ℝ) × ℝ ↦ ((x.2,x.1.1),x.1.2)) :=
    (contDiff_snd.prodMk contDiff_fst.fst).prodMk contDiff_fst.snd
  have cv : ContDiff ℝ ∞ (fun x : CC ↦ ((x.1.2,x.2),x.1.1)) :=
    (contDiff_fst.snd.prodMk contDiff_snd).prodMk contDiff_fst.fst
  exact ((h.pull cu (fun _ hx ↦ hx)).extend).pull cv

/-- Localize and extend a one-log chart at a boundary face.
Allows premultiplication by a fixed smooth factor; `a` is the result
on the entire half-space. -/
theorem globalize [Seeley.Theory] {s : Set Base}
    {f : Hy (CC → E)} (h : LogChart β s f)
    {c : Base → ℝ} (hc : ContDiff ℝ ∞ c)
    (hz : ∀ y : Base, 0 ≤ y.1 → y ∉ s → c =ᶠ[𝓝 y] 0) :
    ∃ (n : ℕ) (a : Hy (CC → E)), Soft β a ∧ Ev (Poly n a) ∧
      Ev (∀ x, 0 ≤ x.1.1 → a x = c x.1 • f x) := by
  let b : Hy (CC → E) := fun x ↦ c x.1 • f x
  have hb : SoftOn β upper b :=
    (soft_chart h).cut (hc.comp contDiff_fst) (fun x hx hn ↦
      continuous_fst.continuousAt.eventually (hz x.1 hx hn))
  obtain ⟨d,p⟩ := h.poly
  have ha := through_soft hb
  refine ⟨d,_,ha,?_, .of_forall (fun _ hx ↦ through_eq b hx)⟩
  filter_upwards [p,ha.smooth] with i pi ci
  refine ⟨ci,through_poly (fun y hy ↦ ?_)⟩
  by_cases e : y ∈ s
  · exact (pi y e).const_smul (c y)
  · change P1 d (fun l ↦ c y • f (y,l))
    simp only [show c y = 0 from (hz y hy e).eq_of_nhds,zero_smul]
    exact P1.zero

/-! ## Reducing degree

If a one-log expression has an ordinary smooth chart of lower degree,
then any tame description can be given that lower degree. Higher log
coefficients are flat on the exceptional face, so one log at a time
can be absorbed smoothly. Again we get tameness by the curve method. -/

lemma cd_power_log (n : ℕ) : ContDiff ℝ n (fun x : ℝ ↦ x^(n+1) * Real.log x) := by
  induction n with
  | zero => simpa using Real.continuous_mul_log
  | succ n ih =>
    have d (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t^(n+1+1) * Real.log t)
        ((n+1+1) * (x^(n+1) * Real.log x) + x^(n+1)) x := by
      by_cases h : x = 0
      · subst x
        rw [hasDerivAt_iff_tendsto_slope]
        simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, add_zero]
        have q := ih.continuous.tendsto 0
        rw [zero_pow (Nat.succ_ne_zero _),zero_mul] at q
        refine (q.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
        rw [slope_def_field,zero_pow (Nat.succ_ne_zero _), zero_mul,sub_zero,sub_zero,
          eq_div_iff hy, pow_succ]; ring
      · convert! (hasDerivAt_pow (n+1+1) x).mul (Real.hasDerivAt_log h) using 1
        rw [Nat.add_sub_cancel,pow_succ _ (n+1), mul_inv_cancel_right₀ h]
        push_cast; ring
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext (fun x ↦ (d x).deriv)]
    exact ⟨fun x ↦ (d x).differentiableAt, by simp,
      (contDiff_const.mul ih).add (contDiff_id.pow _)⟩

lemma flat_factor [CompleteSpace F] {a : ℝ × E → F} (ca : ContDiff ℝ ∞ a)
    (ha : ∀ x j, Rate j (fun s ↦ a (s,x))) (n : ℕ) :
    ∃ b : ℝ × E → F, ContDiff ℝ ∞ b ∧ ∀ y, a y = y.1 ^ n • b y := by
  induction n generalizing a with
  | zero => exact ⟨a,ca,by simp⟩
  | succ n ih =>
    let c := fun y : ℝ × E ↦ chord a (y,(0,y.2)) (1,0)
    have cd : ContDiff ℝ ∞ (chord a) :=
      contDiff_iff_contDiffAt.mpr fun _ ↦
        contDiffAt_chord (fun _ _ ↦ ca.contDiffAt.of_le (by simp)) (by simp)
    have cc : ContDiff ℝ ∞ c :=
      (cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_snd))).clm_apply contDiff_const
    have eq y : a y = y.1 • c y := by
      have hz : a (0,y.2) = 0 :=
        tendsto_nhds_unique ((ca.continuous.tendsto _).comp (rt.prodMk_nhds tendsto_const_nhds))
          ((ha _ 1).limit (by decide))
      unfold c
      rw [← map_smul, show y.1 • (1,0) = y - (0,y.2) by ext <;> simp,
        chord_apply_sub (fun _ _ ↦ ca.contDiffAt.of_le (by decide)),hz,sub_zero]
    obtain ⟨b,cb,eb⟩ := ih cc (fun x j ↦ by
      have h := (ha x (j+1)).shift (-1)
      rw [show -1+(j+1) = j by omega] at h
      exact h.congr fun s hs ↦ by rw [zpow_neg,zpow_one,eq,inv_smul_smul₀ hs.ne'])
    exact ⟨b,cb,fun y ↦ by rw [eq,eb,smul_smul,pow_succ']⟩

lemma cd_flat_log [CompleteSpace F] {a : ℝ × E → F} (ca : ContDiff ℝ ∞ a)
    (ha : ∀ x j, Rate j (fun s ↦ a (s,x))) :
    ContDiff ℝ ∞ (fun y ↦ Real.log y.1 • a y) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  obtain ⟨b,cb,e⟩ := flat_factor ca ha (n+1)
  rw [show (fun y ↦ Real.log y.1 • a y) = (fun y ↦ (y.1^(n+1)*Real.log y.1) • b y) from
    funext fun y ↦ by rw [e,smul_smul,mul_comm]]
  exact ((cd_power_log n).comp contDiff_fst).smul (cb.of_le (nat_inf n))

/-- The shape degree test is raywise and purely ordinary; no seminorm bounds. -/
def Low (n : ℕ) (f : ℝ → F) :=
  ∃ g, Poly n g ∧ ∀ s, 0 < s → g (s, Real.log s) = f s

lemma Low.smul {f : ℝ → F} (h : Low n f) (c : ℝ) : Low n (c • f) := by
  obtain ⟨a,pa,e⟩ := h
  exact ⟨_,pa.smul c,fun s hs ↦ congrArg (c • ·) (e s hs)⟩

lemma coef_zero {f : ℝ → F} (p : P1 n f) : P1.coef (n+1) f (n+1) = 0 := by
  obtain ⟨c,e⟩ := p
  let d := Function.update c (n+1) 0
  have h : f = (fun l ↦ ∑ i ∈ Finset.range (n+1+1), l^i • d i) := funext fun l ↦ by
    rw [Finset.sum_range_succ,e,show d (n+1) = 0 from Function.update_self .., smul_zero,add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [show d i = c i from Function.update_of_ne (Finset.mem_range.mp hi).ne ..]
  rw [h,P1.coef_series,ite_eq_left le_rfl]
  exact Function.update_self ..

lemma top_rate {a : ℝ × ℝ → F} (pa : Poly (n+1) a)
    (hl : Low n (fun s ↦ a (s,Real.log s))) (j : ℤ) :
    Rate j (fun s ↦ P1.coef (n+1) (fun l ↦ a (s,l)) (n+1)) := by
  obtain ⟨b,pb,e⟩ := hl
  have pd : Poly (n+1) (a-b) :=
    ⟨pa.smooth.sub pb.smooth,fun s ↦ (pa.poly s).sub ((pb.poly s).mono n.le_succ)⟩
  have h : RightFlat (fun s ↦ (a-b) (s,Real.log s)) := by
    intro m
    refine IsBigO.of_bound 0 ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Pi.sub_apply,e s hs,sub_self,norm_zero,zero_mul]
  have r : Rate j (fun s ↦ P1.coef (n+1) (fun l ↦ (a-b) (s,l)) (n+1)) :=
    IsBigO.fun_sum fun k _ ↦ (right_rate (pd.unique h k) _).const_smul_left (P1.cw (n+1) k (n+1))
  refine r.congr fun s _ ↦ ?_
  have z := coef_zero (pb.poly s)
  unfold P1.coef at *
  simp only [Pi.sub_apply,smul_sub,Finset.sum_sub_distrib,z,sub_zero]

lemma Poly.lower_step [CompleteSpace F] {a : (ℝ × E) × ℝ → F} (pa : Poly (n+1) a)
    (hl : ∀ x, Low n (fun s ↦ a ((s,x),Real.log s))) :
    ∃ b, Poly n b ∧ ∀ x, b (x,Real.log x.1) = a (x,Real.log x.1) := by
  let c := fun i x ↦ P1.coef (n+1) (fun l ↦ a (x,l)) i
  let r := fun x ↦ Real.log x.1 • c (n+1) x
  have cd : ContDiff ℝ ∞ r := cd_flat_log (pa.cd_coef _) (fun x ↦
    top_rate (pa.comp (contDiff_id.prodMk contDiff_const)) (hl x))
  let b := fun y : (ℝ × E) × ℝ ↦
    (∑ i ∈ Finset.range (n+1), y.2 ^ i • c i y.1) + y.2 ^ n • r y.1
  refine ⟨b,⟨(ContDiff.sum fun i _ ↦ (contDiff_snd.pow i).smul
      ((pa.cd_coef i).comp contDiff_fst)).add ((contDiff_snd.pow n).smul (cd.comp contDiff_fst)),
    fun x ↦ (P1.series (fun i ↦ c i x)).add (.monomial le_rfl (r x))⟩,fun x ↦ ?_⟩
  rw [(pa.poly x).eq_series,Finset.sum_range_succ,pow_succ, mul_smul]

lemma Poly.lower [CompleteSpace F] {a : (ℝ × E) × ℝ → F} (pa : Poly n a)
    (hl : ∀ x, Low m (fun s ↦ a ((s,x),Real.log s))) :
    ∃ b, Poly m b ∧ ∀ x, b (x,Real.log x.1) = a (x,Real.log x.1) := by
  rcases le_total n m with h|h
  · exact ⟨_,pa.mono h, fun _ ↦ rfl⟩
  induction n, h using Nat.le_induction generalizing a with
  | base => exact ⟨_,pa, fun _ ↦ rfl⟩
  | succ n h ih =>
    obtain ⟨b,pb,e⟩ := pa.lower_step (fun x ↦ by
      obtain ⟨c,pc,r⟩ := hl x
      exact ⟨_,pc.mono h,r⟩)
    obtain ⟨c,pc,r⟩ := ih pb (fun x ↦ by simp_rw [e (Prod.mk _ x)]; exact hl x)
    exact ⟨_,pc,fun x ↦ (r x).trans (e x)⟩

lemma lower_family [CompleteSpace F] (m n : ℕ) :
    Family (fun a : (ℝ × E) × ℝ → F ↦ Poly n a ∧
        ∀ x, Low m (fun s ↦ a ((s,x),Real.log s)))
      (fun (_ : V 4 → ℝ) a b ↦ Poly m b ∧
        ∀ x, b (x,Real.log x.1) = a (x,Real.log x.1)) where
  scale ha c := ⟨ha.1.smul c,fun x ↦ (ha.2 x).smul c⟩
  hom hb c _ := ⟨hb.1.smul c, fun x ↦ congrArg (c • ·) (hb.2 x)⟩
  solve _ _ a ca ha := by
    have h : Poly n (fun z : (ℝ × ℝ × E) × ℝ ↦ a z.1.2.1 ((z.1.1,z.1.2.2),z.2)) :=
      ⟨ca.comp (contDiff_fst.snd.fst.prodMk
        ((contDiff_fst.fst.prodMk contDiff_fst.snd.snd).prodMk contDiff_snd)),
        fun x ↦ (ha x.2.1).1.poly (x.1,x.2.2)⟩
    obtain ⟨b,pb,e⟩ := h.lower (fun x ↦ (ha x.1).2 x.2)
    exact ⟨fun p z ↦ b ((z.1.1,(p,z.1.2)),z.2),
      pb.smooth.comp ((contDiff_snd.fst.fst.prodMk
        (contDiff_fst.prodMk contDiff_snd.fst.snd)).prodMk contDiff_snd.snd),
      fun p ↦ ⟨pb.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)),
        fun x ↦ e (x.1,(p,x.2))⟩⟩

/-! ## Selecting tame charts -/

section

variable {f : ℝ × E → F} {a : (ℝ × E) × ℝ → F}

/-- Interpolation of a chart through positive radial values. -/
def Reads (f : ℝ × E → F) (a : (ℝ × E) × ℝ → F) :=
  ∀ x, 0 < x.1 → a (x,Real.log x.1) = f x

def Fits (f : ℝ × E → F) (n : ℕ) (a : (ℝ × E) × ℝ → F) :=
  Poly n a ∧ Reads f a

def rank (f : ℝ × E → F) := sInf {n | ∃ a, Fits f n a}

lemma Fits.le (h : Fits f n a) : rank f ≤ n := Nat.sInf_le ⟨a,h⟩

lemma Fits.low (h : Fits f n a) (x : E) :
    Low (rank f) (fun s ↦ a ((s,x),Real.log s)) := by
  obtain ⟨b,hb⟩ := Nat.sInf_mem (s := {n | ∃ a, Fits f n a}) ⟨n,a,h⟩
  exact ⟨_,hb.1.comp (contDiff_id.prodMk (contDiff_const (c := x))),fun s hs ↦
    (hb.2 (s,x) hs).trans (h.2 (s,x) hs).symm⟩

end

def best (k : ℝ) (f : ℝ × E → F) :=
  select k (Fits f (rank f))

def Feasible (β : Budget) (f : Hy (ℝ × E → F)) :=
  ∃ n, ∃ a : Hy ((ℝ × E) × ℝ → F), Soft β a ∧ Ev (Fits f n a)

/-- Deterministically select a tame chart, whenever one exists. The
degree is chosen first and *then* the seminorm depth; it's essential
that at the minimum degree for shape alone we can still find a tame chart. -/
theorem Feasible.best [FiniteDimensional ℝ E] [CompleteSpace F] (hk : Huge 0 K)
    {f : Hy (ℝ × E → F)} (hf : Feasible (Budget.subpow 0 K) f) :
    ∃ m, Ev (rank f = m) ∧ Soft (Budget.subpow 0 K) (Solve.best K f) ∧
      Ev (Fits f m (Solve.best K f)) := by
  obtain ⟨n,a,ha,h⟩ := hf
  obtain ⟨m,e⟩ := std_zero_iff.mp ((Std.const n).of_le (h.mono fun r ↦ r.le))
  obtain ⟨b,hb,p⟩ : ∃ b : Hy ((ℝ × E) × ℝ → F), Soft (Budget.subpow 0 K) b ∧
      Ev (Poly m b ∧ ∀ x, b (x,Real.log x.1) = a (x,Real.log x.1)) := by
    exact ⟨_, (lower_family m n).transfer hk Soft.zero ha
      ((h.and e).mono fun ⟨r,d⟩ ↦ by rw [← d]; exact ⟨r.1,r.low⟩)⟩
  have r : Ev (Fits f (rank f) b) := by
    filter_upwards [p,h,e] with i pb hi d
    rw [d]
    exact ⟨pb.1,fun x hx ↦ (pb.2 x).trans (hi.2 x hx)⟩
  obtain ⟨c,q⟩ := hb.select hk r
  exact ⟨m,e,c,(q.and e).mono fun ⟨r,d⟩ ↦ d ▸ r⟩

def shade (s u : Set E) : E → ℝ :=
  Classical.epsilon fun a ↦ ContDiff ℝ ∞ a ∧
    (∀ x ∈ s, a =ᶠ[𝓝 x] 1) ∧ (∀ x ∉ u, a =ᶠ[𝓝 x] 0)

lemma shade_spec [FiniteDimensional ℝ E] {s u : Set E}
    (hs : IsClosed s) (hu : IsOpen u) (h : s ⊆ u) :
    ContDiff ℝ ∞ (shade s u) ∧
      (∀ x ∈ s, shade s u x = 1) ∧ (∀ x ∉ u, shade s u =ᶠ[𝓝 x] 0) := by
  obtain ⟨c,i,z⟩ := Classical.epsilon_spec (curtain hs hu h)
  exact ⟨c, fun x hx ↦ (i x hx).eq_of_nhds,z⟩

lemma feasible [Seeley.Theory] {f : Hy (Base → E)} {s : Set Base}
    {b : Hy (CC → E)} (hb : LogChart β s b)
    (h : Ev (∀ y ∈ s, 0 < y.1 → f y = b (y,Real.log y.1)))
    {c : Base → ℝ} (hc : ContDiff ℝ ∞ c)
    (hz : ∀ y : Base, 0 ≤ y.1 → y ∉ s → c =ᶠ[𝓝 y] 0) :
    Feasible β (fun y ↦ c y • f y) := by
  obtain ⟨n,a,ha,pa,ea⟩ := globalize hb hc hz
  refine ⟨n,a,ha,pa.and ?_⟩
  filter_upwards [ea,h] with i e hi y p
  rw [e _ p.le]
  dsimp only
  by_cases m : y ∈ s
  · rw [hi y m p]
  · rw [show c y = 0 from (hz y p.le m).eq_of_nhds,zero_smul,zero_smul]

/-! ## Inner face -/

variable {d d' : ℝ}

def ringCut : Base → ℝ :=
  shade {y | 0 ≤ y.1 ∧ kap y.1 y.2 = 1} {y | ann y.1 y.2}

def timeCut (d' d : ℝ) : ℝ → ℝ :=
  shade {t | |t| ≤ d'} {t | |t| < d}

def innerText (d' d : ℝ) (f : V 4 → E) (y : Base) :=
  let z := sh y.1⁻¹ y.2
  (ringCut y * timeCut d' d (y.2 0)) • (kap 1 z ^ 3 • f z)

/-- Globalize the chart for the inner solver. Off the slightly
smaller slab the change of load is still only an overall factor per
time slice; this matters for spectral eligibility. -/
lemma inner_source [Seeley.Theory] {f : Hy (V 4 → E)}
    (hf : Far β d (fun z ↦ kap 1 z ^ 3 • f z)) (hd : d' < d) :
    Feasible β (innerText d' d f) ∧
      Ev (∀ a, Reads (innerText d' d f) a → ∀ t, let F := vSec (innerLoad a) t
        (|t| < d' → F = vSec f t) ∧
        (F = 0 ∨ |t| < d ∧ ∃ c : ℝ, F = c • vSec f t)) := by
  let r := ringCut
  let v := timeCut d' d
  have cs : IsClosed {y : Base | 0 ≤ y.1 ∧ kap y.1 y.2 = 1} :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq continuous_kap continuous_const)
  obtain ⟨cr,ir,zr⟩ := shade_spec cs isOpen_ann
    (fun _ h ↦ ann_of_kap_one h.1 h.2)
  obtain ⟨cv,iv,zv⟩ := shade_spec (isClosed_le continuous_id.abs continuous_const)
    (isOpen_lt continuous_id.abs continuous_const)
    (show {t | |t| ≤ d'} ⊆ {t | |t| < d} from fun _ h ↦ lt_of_le_of_lt h hd)
  have ct : ContDiff ℝ ∞ (fun y : Base ↦ y.2 0) := contDiff_pi.mp contDiff_snd 0
  have cz : ∀ y : Base, 0 ≤ y.1 → y ∉ farDom d →
      (fun y ↦ r y * v (y.2 0)) =ᶠ[𝓝 y] 0 := by
    intro y hy hn
    by_cases h : ann y.1 y.2
    · filter_upwards [ct.continuous.continuousAt.eventually
        (zv _ (fun hm ↦ hn ⟨hy,h,hm⟩))] with w (hw : v (w.2 0) = 0)
      rw [hw,mul_zero]; rfl
    · filter_upwards [zr y h] with w (hw : r w = 0)
      rw [hw,zero_mul]; rfl
  obtain ⟨b,hb,eb⟩ := hf
  refine ⟨feasible hb (eb.mono fun g y h ↦ g y.1 y.2 h)
      (cr.mul (cv.comp ct)) cz, ?_⟩
  refine .of_forall fun a ei ↦ ?_
  have e (z : V 4) : innerLoad a z = v (z 0) • f z := by
    have hk := kap_one_pos z
    have hq := inv_pos.mpr hk
    have h1 : kap (kap 1 z)⁻¹ (sh (kap 1 z)⁻¹ z) = 1 := by
      simpa only [mul_one, inv_mul_cancel₀ hk.ne'] using kap_sh hq.le 1 z
    have h2 : ringCut ((kap 1 z)⁻¹, sh (kap 1 z)⁻¹ z) = 1 :=
      (ir ((kap 1 z)⁻¹, sh (kap 1 z)⁻¹ z) ⟨hq.le,h1⟩)
    dsimp only [innerLoad]
    rw [ei ((kap 1 z)⁻¹, sh (kap 1 z)⁻¹ z) hq]
    dsimp only [innerText]
    rw [h2, sh_time, one_mul, smul_comm, sh_inv_sh hq.ne',inv_pow,
      inv_smul_smul₀ (pow_ne_zero _ hk.ne')]
  intro t
  have he : vSec (innerLoad a) t = v t • vSec f t :=
    funext fun y ↦ e (tx t y)
  dsimp only
  rw [he]
  refine ⟨fun ht ↦ by rw [show v t = 1 from (iv t ht.le),one_smul],?_⟩
  by_cases ht : |t| < d
  · exact Or.inr ⟨ht,_,rfl⟩
  · exact Or.inl (by rw [show v t = 0 from (zv t ht).eq_of_nhds,zero_smul])

def inner (d' d k : ℝ) (S : FaceGoal E) (f : V 4 → E) :=
  let g := innerText d' d f
  (innerTask (fun _ ↦ True) S).answer k (rank g) 0 (best k g)

lemma inner_apply [Seeley.Theory] [CompleteSpace E] (hk : Huge 0 K)
    {f : Hy (V 4 → E)} (hf : Far (Budget.subpow 0 K) d (fun z ↦ kap 1 z ^ 3 • f z)) (hd : d' < d)
    {S : FaceGoal E}
    (h : ∀ n, ∃ R, Adequate n (innerTask R S) ∧ R 0 ∧
      (∀ g, R g → ∀ c : ℝ, R (c • g)) ∧
      Ev (∀ t, |t| < d → R (vSec f t))) :
    let u : Hy (V 4 → E) := (inner d' d K S f).1
    let w : Hy (V 4 → E) := (inner d' d K S f).2
    Far (Budget.subpow 0 K) d' (fun z ↦ kap 1 z • u z) ∧ Soft (Budget.subpow 0 K) w ∧
      Ev (∀ t, |t| < d' → S (vSec f t) (vSec u t) (vSec w t)) := by
  obtain ⟨g,ea⟩ := inner_source hf hd
  let a : Hy (CC → E) := best K (innerText d' d f)
  obtain ⟨n,en,ha,p⟩ := g.best hk
  obtain ⟨R,hr,h0,m,r⟩ := h n
  have e : Ev (∀ t, R (vSec (innerLoad a) t)) := by
    filter_upwards [ea,r,p] with i ei ri pi t
    rcases (ei _ pi.2 t).2 with z|⟨ht,c,z⟩
    · rw [z]; exact h0
    · rw [z]; exact m _ (ri t ht) _
  obtain ⟨hw,result,b,hb,pb,rep⟩ := hr.transfer hk Soft.zero ha p.left e en
  refine ⟨⟨b,hb.chart pb (fun _ hx ↦ Budget.bound_base.mp (far_bound hx)),?_⟩,hw,?_⟩
  · exact rep.mono fun h s z hz hs ↦ h s hs z hz.2.1.1
  · filter_upwards [result,ea,p] with i ri ei pi t ht
    rw [← (ei _ pi.2 t).1 ht]
    exact ri t

/-! ## Outer face -/

def spanTime (z : V 4) : ℝ := |z 0| + 2 * rz z

lemma cont_spanTime : Continuous spanTime :=
  (continuous_apply 0).abs.add (continuous_const.mul continuous_rz)

def outerCut (d' d : ℝ) : Base → ℝ :=
  shade {x | rz x.2 = 1 ∧ spanTime (sh x.1 x.2) ≤ d'}
    {x | ann 0 x.2 ∧ diamond d (sh x.1 x.2)}

def outerText (d' d : ℝ) (f : V 4 → E) (y : Base) :=
  let z := sh y.1 y.2
  outerCut d' d y • (rz z ^ 2 • f z)

lemma outer_source [Seeley.Theory] {f : Hy (V 4 → E)}
    (hf : Axis β d (fun z ↦ rz z ^ 2 • f z)) (hd : d' < d) :
    Feasible β (outerText d' d f) ∧
      Ev (∀ a, Reads (outerText d' d f) a → ∀ z, punct d' z → outerLoad a z = f z) := by
  let s : Set Base := {x | rz x.2 = 1 ∧ spanTime (sh x.1 x.2) ≤ d'}
  let u : Set Base := {x | ann 0 x.2 ∧ diamond d (sh x.1 x.2)}
  have cs : IsClosed s := (isClosed_eq (continuous_rz.comp continuous_snd) continuous_const).inter
    (isClosed_le (cont_spanTime.comp continuous_sh) continuous_const)
  have ou : IsOpen u := (isOpen_ann.preimage (continuous_const.prodMk continuous_snd)).inter
    ((isOpen_diamond d).preimage continuous_sh)
  obtain ⟨hc,ic,zc⟩ := shade_spec cs ou
    (fun _ h ↦ ⟨ann_zero_iff.mpr (by rw [h.1]; norm_num),lt_of_le_of_lt h.2 hd⟩)
  obtain ⟨g,hg,eg⟩ := hf
  refine ⟨feasible hg (eg.mono fun e y h ↦ e y.1 y.2 h) hc
    (fun y hy hn ↦ zc y (fun h ↦ hn ⟨hy,h⟩)), .of_forall fun a ei z hz ↦ ?_⟩
  have hr := hz.2
  have hs : (rz z,sh (rz z)⁻¹ z) ∈ s :=
    ⟨by dsimp; rw [rz_sh (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'],
     by dsimp; rw [sh_sh_inv hr.ne']; exact le_of_lt hz.1⟩
  have hi : outerCut d' d (rz z, sh (rz z)⁻¹ z) = 1 := (ic _ hs)
  rw [outerLoad, ei _ hr, outerText, hi]
  dsimp only
  rw [one_smul, sh_sh_inv hr.ne', inv_smul_smul₀ (pow_ne_zero _ hr.ne')]

/-- Vanishing of the punctured germ immediately to the past. -/
def Past (d : ℝ) (f : V 4 → E) (z : V 4) :=
  ∀ᶠ q in 𝓝 (tx (z 0) 0), punct d q → q 0 < z 0 → f q = 0

variable {z : V 4}

omit [NormedSpace ℝ E] in
lemma past_quiet {f g : V 4 → E} (hd : d' < d)
    (e : ∀ z, punct d' z → g z = f z)
    (hz : diamond d' z) (h : Past d f z) :
    ∀ᶠ t in 𝓝[<] (z 0), Quiet g t := by
  have hz' : diamond d' (tx (z 0) 0) := by
    simpa [diamond] using (show |z 0| < d' from hz.slab)
  have hc : Tendsto (fun t : ℝ ↦ tx t (0 : V 3)) (𝓝[<] (z 0)) (𝓝 (tx (z 0) 0)) :=
    (continuous_id.tx continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hc.eventually (eventually_eventually_nhds.mpr (hz'.eventually.and h))]
    with t (ht : t < z 0) ht'
  have ht'' : ∀ᶠ q : V 4 in 𝓝 (tx t 0), q 0 < z 0 :=
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht)
  filter_upwards [ht',ht''] with q hq hqt ho using
    (e q ⟨hq.1,ho⟩).trans (hq.2 ⟨hq.1.mono hd.le,ho⟩ hqt)

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {I : Type} [Fintype I] {P : Hy (V 4 → WJ.LC I ℝ)}

local notation "Y" => I → ℝ

lemma Repairs.past {P : V 4 → WJ.LC I ℝ} {f g u w : V 4 → (Y)} (h : Repairs P g u w) (hd : d' < d)
    (e : ∀ z, punct d' z → g z = f z) (cu : ∀ z, punct d' z → ContinuousAt u z)
    (hz : diamond d' z) (ht : Past d f z) : u z = 0 := by
  by_cases ho : 0 < rz z
  · have c : Tendsto (fun t ↦ tx t (sp z)) (𝓝[<] (z 0)) (𝓝 z) := by
      have c := (continuous_id.tx (continuous_const (y := sp z))).tendsto (z 0)
      simpa [tx_sp] using c.mono_left (nhdsWithin_le_nhds (s := Iio (z 0)))
    exact tendsto_nhds_unique ((cu z ⟨hz,ho⟩).tendsto.comp c) (tendsto_const_nhds.congr'
      ((past_quiet hd e hz ht).mono fun _ ht ↦ (h.quiet _ ht).symm))
  · exact h.axis z ho

/-- Conclusions before or after localization. -/
structure Fixes (β : Budget) (d d' : ℝ) (P : Hy (V 4 → WJ.LC I ℝ))
    (f u w : Hy (V 4 → (Y))) : Prop where
  axis : Axis β d' u
  tame (z : Hy (V 4)) : Ev (diamond d' z) → TameAt β w z
  eq : Ev (∀ z, punct d' z → (P z).resid (WJ.j2 u z) = f z + w z)
  past : Ev (∀ z, diamond d' z → Past d f z → u z = 0)

def outerCore (d' d k : ℝ) (P : V 4 → WJ.LC I ℝ) (f : V 4 → (Y)) :=
  let g := outerText d' d f
  outerTask.answer k (rank g) P (best k g)

lemma outerCore_fixes [Seeley.Theory] [HelmKernel] (hk : Huge 0 K)
    (hp : Soft Budget.base P) (ax : Ev (∀ t, (P (tx t 0)).a = -eta 4))
    {f : Hy (V 4 → (Y))} (hf : Axis (Budget.subpow 0 K) d (fun z ↦ rz z ^ 2 • f z))
    (hd : d' < d) :
    Fixes (Budget.subpow 0 K) d d' P f (outerCore d' d K P f).1 (outerCore d' d K P f).2 := by
  obtain ⟨g,ea⟩ := outer_source hf hd
  let a : Hy (CC → (Y)) := best K (outerText d' d f)
  obtain ⟨n,en,ha,p⟩ := g.best hk
  obtain ⟨hw,r,b,hb,pb,rep⟩ := adequate_outer.transfer hk hp ha p.left (.of_forall trivial) en
  let u : Hy (V 4 → (Y)) := (outerCore d' d K P f).1
  let w : Hy (V 4 → (Y)) := (outerCore d' d K P f).2
  have e : Ev (∀ z, punct d' z → outerLoad a z = f z) :=
    (ea.and p).mono fun ⟨h,r⟩ ↦ h _ r.2
  have hu : Axis (Budget.subpow 0 K) d' u := ⟨b,hb.chart pb
    (fun _ hx ↦ Budget.bound_base.mp (axis_bound hx)),rep.mono fun h s z hz hs ↦
      h s hs z (ann_zero_iff.mp hz.2.1).1⟩
  change Ev (Repairs (regulate P) (outerLoad a) u w) at r
  have r : Ev (Repairs P (outerLoad a) u w) := by
    filter_upwards [r,ax] with i h j
    rwa [regulate_eq j] at h
  change Fixes _ _ _ _ _ u w
  refine ⟨hu,fun z hz ↦ hw.tame z (Budget.bound_base.mp (diamond_bound hz)),?_,?_⟩
  · filter_upwards [e,r] with i ei ri z hz
    rw [ri.eq z hz.2,ei z hz]
  · filter_upwards [e,r,hu.smooth] with i ei ri ci z hz using
      ri.past hd ei (fun y hy ↦ (ci y hy).continuousAt) hz

/-! ## Spatial localization -/

def hide (ε : ℝ) (z : V 4) := 1 - mask ((rz z)^2 * ε⁻¹^2)

lemma hide_zero {ε : ℝ} (h : 0 < ε) (hz : ε ≤ rz z) : hide ε z = 0 := by
  rw [hide,← mul_pow,mask_large,sub_self]
  exact one_le_pow₀ (by rw [← div_eq_mul_inv]; exact (one_le_div h).mpr hz)

lemma hide_one {ε : ℝ} (h : 0 < ε) (hz : rz z * ε⁻¹ < 1/2) :
    ∀ᶠ y in 𝓝 z, hide ε y = 1 := by
  filter_upwards [(continuous_rz.mul continuous_const).continuousAt.eventually
    (gt_mem_nhds hz)] with y hy
  rw [hide,← mul_pow,mask_small,sub_zero]
  exact (pow_le_pow_left₀ (mul_nonneg (rz_nonneg _) (inv_nonneg.mpr h.le))
    (show rz y * ε⁻¹ < 1/2 from hy).le 2).trans (by norm_num)

lemma tameMask {x : Hy ℝ} (hx : Ev (0 ≤ x)) :
    TameAt β (fun s ↦ 1 - mask s) x := by
  by_cases e : Ev (x ≤ 1)
  · exact JAt.of_compact isCompact_Icc
      (fun _ _ ↦ (contDiff_const.sub cd_mask).contDiffAt) (hx.and e)
  · refine JAt.zero.congr ?_
    filter_upwards [ev_not.mpr e] with i hi
    filter_upwards [le_mem_nhds (lt_of_not_ge hi)] with s hs
    rw [mask_large hs,sub_self]

variable {ε : Hy ℝ}

lemma axisHide (h : ε⁻¹ ≲[β] 1) : Axis β d (hide ε) := by
  refine Axis.of_tame fun z hz ↦ ?_
  have hi : TameAt β (fun _ ↦ ε⁻¹) z := .const h.abs
  exact ((JAt.id (diamond_bound hz)).rz_sq1.mul1 (hi.pow1 2)).comp_left
    (tameMask (.of_forall (mul_nonneg (sq_nonneg _) (sq_nonneg _))))

def pde (P : V 4 → WJ.LC I ℝ) (u : V 4 → (Y)) (z : V 4) :=
  (P z).resid (WJ.j2 u z)

lemma tameJet {u : Hy (V 4 → E)} {z : Hy (V 4)} (hu : TameAt β u z) :
    TameAt β (WJ.j2 u) z :=
  JAt.prodMk (hu.prodMk (.pi (fun i ↦ hu.pd i)))
    (.pi (fun i ↦ .pi (fun j ↦ (hu.pd j).pd i)))

lemma tameWave {u : Hy (V 4 → (Y))} {z : Hy (V 4)}
    (hp : TameAt β P z) (hu : TameAt β u z) : TameAt β (pde P u) z := by
  unfold pde
  simp only [← WJ.LC.residL_apply]
  exact hp.bilinear1 _ (tameJet hu)

lemma tameDelta (cp : ∀ z : Hy (V 4), Ev (diamond d z) → TameAt β P z)
    {u : Hy (V 4 → (Y))} (hu : Axis β d u) (h : Ev (0 < ε)) (hi : ε⁻¹ ≲[β] 1)
    {z : Hy (V 4)} (hz : Ev (diamond d z)) :
    TameAt β (pde P (fun z ↦ hide ε z • u z) - pde P u) z := by
  by_cases e : Ev (rz z * ε⁻¹ < 1/2)
  · refine JAt.zero.congr ?_
    filter_upwards [h,e] with i hp he
    have ee : (fun y ↦ hide ε y • u y) =ᶠ[𝓝 z] u := by
      filter_upwards [hide_one hp he] with y hy
      rw [hy,one_smul]
    filter_upwards [ee.eventuallyEq_nhds] with y hy
    rw [Pi.sub_apply, pde, pde, WJ.j2_congr hy, sub_self]
  · have hp : Ev (punct d z) := by
      filter_upwards [hz,h,ev_not.mpr e] with i hz hp he
      exact ⟨hz, pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/2).trans_le
        (le_of_not_gt he)) (inv_nonneg.mpr hp.le)⟩
    have hr : 1 ≲[β] rz z := by
      have k := ((Budget.Bound.refl (b := β) (rz z)).mul hi).mul (.const 2)
      simp only [mul_one] at k
      refine (Budget.Bound.of_le (.of_forall zero_le_one) ?_).trans k
      filter_upwards [ev_not.mpr e] with i he
      linarith only [he]
    have ct : TameAt β P z := cp z hz
    exact (tameWave ct (((axisHide hi).smul hu).tame hp hr)).sub
      (tameWave ct (hu.tame hp hr))

lemma Fixes.localize {f u w : Hy (V 4 → (Y))} (r : Fixes β d d' P f u w)
    (cp : ∀ z : Hy (V 4), Ev (diamond d' z) → TameAt β P z)
    (h : Ev (0 < ε)) (hi : ε⁻¹ ≲[β] 1) :
    let v : Hy (V 4 → (Y)) := fun z ↦ hide ε z • u z
    Fixes β d d' P f v (w + (pde P v - pde P u)) ∧ Ev (∀ z, ε ≤ rz z → v z = 0) := by
  intro v
  refine ⟨⟨(axisHide hi).smul r.axis,
    fun z hz ↦ (r.tame z hz).add (tameDelta cp r.axis h hi hz),?_,?_⟩,?_⟩
  · filter_upwards [r.eq] with i he z hz
    rw [Pi.add_apply,Pi.sub_apply,pde,pde,← add_assoc,← he z hz,add_sub_cancel]
  · exact r.past.mono fun ht z hz hg ↦ by dsimp only [v]; rw [ht z hz hg,smul_zero]
  · exact h.mono fun hp z hz ↦ by dsimp only [v]; rw [hide_zero hp hz,zero_smul]

/-! ## Normalization and general case -/

def factor (P : V 4 → WJ.LC I ℝ) (z : V 4) := (P (tx (z 0) 0)).a 0 0

def standardOp (d' d : ℝ) (P : V 4 → WJ.LC I ℝ) (z : V 4) :=
  let χ := shade {z | spanTime z ≤ d'} {z | diamond d z}
  let O : WJ.LC I ℝ := (-eta 4,0)
  O + χ z • ((factor P z)⁻¹ • P z - O)

def uncut (d' d k : ℝ) (P : V 4 → WJ.LC I ℝ) (f : V 4 → (Y)) :=
  let a := outerCore d' d k (standardOp d' d P) (fun z ↦ (factor P z)⁻¹ • f z)
  (a.1, fun z ↦ factor P z • a.2 z)

lemma uncut_fixes [Seeley.Theory] [HelmKernel] (hd : d' < d) (hk : Huge 0 K)
    (hp : ∀ z : Hy (V 4), Ev (diamond d z) → TameAt Budget.base P z)
    (ha : ∀ t : Hy ℝ, Ev (|t| < d) →
      ∃ c : Hy ℝ, 1 ≲ c ∧ Ev ((P (tx t 0)).a = c • SmoothBranching.eta 4))
    {f : Hy (V 4 → (Y))} (hf : Axis (Budget.subpow 0 K) d (fun z ↦ rz z ^ 2 • f z)) :
    Fixes (Budget.subpow 0 K) d d' P f (uncut d' d K P f).1 (uncut d' d K P f).2 := by
  let Q : Hy (V 4 → WJ.LC I ℝ) := standardOp d' d P
  let χ := shade {z | spanTime z ≤ d'} {z | diamond d z}
  obtain ⟨cc,ic,zc⟩ := shade_spec (isClosed_le cont_spanTime continuous_const)
    (isOpen_diamond d) (fun _ h ↦ lt_of_le_of_lt h hd)
  have cf (z : Hy (V 4)) (h : Ev (diamond d z)) :
      TameAt Budget.base (factor P) z := by
    let L : Mat 4 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have c : ContDiff ℝ ∞ (fun z : V 4 ↦ tx (z 0) (0 : V 3)) :=
      (contDiff_pi.mp contDiff_id 0).tx contDiff_const
    have ht : Ev (diamond d (tx (z 0) 0)) := h.mono fun hz ↦ by
      simpa [diamond] using (show |z 0| < d from hz.slab)
    exact ((tame_std c (Budget.bound_base.mp (diamond_bound h))).comp_left (hp _ ht)).fst.map L
  have ef (z : Hy (V 4)) (h : Ev (diamond d z)) :
      1 ≲[Budget.base] factor P z ∧ Ev ((P (tx (z 0) 0)).a = factor P z • -eta 4) := by
    obtain ⟨c,nc,e⟩ := ha (z 0) (h.mono fun hz ↦ hz.slab)
    have he : Ev (factor P z = -c) := e.mono fun hi ↦ by simp [factor,hi,eta]
    refine ⟨Budget.bound_base.mpr (nc.trans ((Bound.refl _).neg.congr
      (he.mono fun hi ↦ by rw [hi,neg_neg]) (.of_forall rfl))),?_⟩
    filter_upwards [e,he] with i hi hn
    rw [hi,hn,neg_smul,smul_neg,neg_neg]
  have eq : Ev (∀ z, diamond d z → factor P z ≠ 0 ∧ (P (tx (z 0) 0)).a = factor P z • -eta 4) :=
    ev_forall.mpr fun z ↦ ev_imp.mpr fun h ↦
      ((ef z h).1.nz (.of_forall one_ne_zero)).and (ef z h).2
  have ci (z : Hy (V 4)) (h : Ev (diamond d z)) :
      TameAt Budget.base (fun z ↦ (factor P z)⁻¹) z := (cf z h).inv1 (ef z h).1
  let O : WJ.LC I ℝ := (-eta 4,0)
  have co (z : Hy (V 4)) : TameAt Budget.base (fun _ ↦ O) z := JAt.const (.const _)
  have hq : Soft Budget.base Q := by
    have t (z : Hy (V 4)) : TameAt Budget.base Q z := by
      by_cases h : Ev (diamond d z)
      · exact (co z).add (tame_smul (tame_std cc (Budget.bound_base.mp (diamond_bound h)))
          ((tame_smul (ci z h) (hp z h)).sub (co z)))
      · refine (co z).congr ((ev_not.mpr h).mono fun hi ↦ ?_)
        filter_upwards [zc _ hi] with y hy
        change O + χ y • ((factor P y)⁻¹ • P y - O) = O
        rw [show χ y = 0 from hy,zero_smul,add_zero]
    have s : Ev (∀ z, ContDiffAt ℝ ∞ Q z) := ev_forall.mpr fun z ↦ (t z).sm
    exact ⟨s.mono (fun h ↦ contDiff_iff_contDiffAt.mpr h), fun z _ ↦ t z⟩
  have ax : Ev (∀ t, (Q (tx t 0)).a = -eta 4) := eq.mono fun hi t ↦ by
    let z := tx t (0 : V 3)
    change -eta 4 + χ z • ((factor P z)⁻¹ • (P z).a - -eta 4) = -eta 4
    by_cases h : diamond d z
    · obtain ⟨nn,e⟩ := hi z h
      change (P z).a = _ at e
      rw [e,inv_smul_smul₀ nn,sub_self,smul_zero,add_zero]
    · rw [show χ z = 0 from (zc z h).eq_of_nhds,zero_smul,add_zero]
  let g : Hy (V 4 → (Y)) := fun z ↦ (factor P z)⁻¹ • f z
  have a : Axis (Budget.subpow 0 K) d (fun z ↦ (factor P z)⁻¹) :=
    Axis.of_tame fun z h ↦ (ci z h).mono_budget (Budget.base_le _)
  have hg : Axis (Budget.subpow 0 K) d (fun z ↦ rz z ^ 2 • g z) :=
    (a.smul hf).congr (.of_forall fun _ _ ↦ smul_comm ..)
  let v : Hy (V 4 → (Y)) := (outerCore d' d K Q g).1
  let w : Hy (V 4 → (Y)) := (outerCore d' d K Q g).2
  have r : Fixes _ d d' Q g v w := outerCore_fixes hk hq ax hg hd
  change Fixes _ d d' P f v (fun z ↦ factor P z • w z)
  refine ⟨r.axis,fun z h ↦ tame_smul
    ((cf z (h.mono fun hz ↦ hz.mono hd.le)).mono_budget (Budget.base_le _)) (r.tame z h),?_,?_⟩
  · filter_upwards [eq,r.eq] with i q e z hz
    have nn := (q z (hz.1.mono hd.le)).1
    have pp : P z = factor P z • Q z := by
      dsimp only [Q,standardOp]
      rw [ic z (le_of_lt hz.1),one_smul,add_sub_cancel,smul_inv_smul₀ nn]
    rw [pp,WJ.LC.smul_resid,e z hz,smul_add]
    dsimp only [g]
    rw [smul_inv_smul₀ nn]
  · exact r.past.mono fun p z hz ht ↦ p z hz
      (ht.mono fun y hy h h' ↦ by dsimp only [g]; rw [hy h h',smul_zero])

/-! ## Assembly -/

@[instance_reducible]
def makeJointSolver : JointSolver where
  mean d' d K f := (inner d' d K meanGoal f).1
  helm d' d k φ K := inner d' d K (Corrects φ k)
  sing d' d K P ε f :=
    let u := uncut d' d K P f
    let v := fun z ↦ hide ε z • u.1 z
    (v, u.2 + (pde P v - pde P u.1))

attribute [local instance] makeJointSolver in
theorem makeJointTheory [Seeley.Theory] [HelmKernel] [BandTheory] [LeakagePlus] :
    @JointTheory makeJointSolver where
  solve_mean {d' d} _ hd {K} hK {f} hf := by
    obtain ⟨hu,_,r⟩ := inner_apply hK hf hd (S := meanGoal) (fun _ ↦
      ⟨_, adequate_mean, trivial, fun _ _ _ ↦ trivial, .of_forall fun _ _ ↦ trivial⟩)
    exact ⟨hu,r⟩
  solve {d' d} _ hd {k} hk {φ} hφ {K} hK {w} hw {f} hf hr := by
    obtain ⟨hu,ha,r⟩ := inner_apply hK hf hd (S := Corrects φ k) (fun n ↦ by
      obtain ⟨δ,hδ,h⟩ := adequate_helm (d := n) hφ hk
      refine ⟨_,h,ready_zero hδ.le,fun _ ↦ ready_smul,?_⟩
      filter_upwards [hr δ hδ,hw] with i e wi t ht using
        (e t ht).mono (mul_le_of_le_one_right hδ.le wi.2))
    refine ⟨hu,ha.tame,
      r.mono (fun h t ht ↦ ⟨(h t ht).eq, (h t ht).zero, (h t ht).limit⟩), fun ε he ↦ ?_⟩
    obtain ⟨δ,hδ,h⟩ := trade hφ hk he
    filter_upwards [r,hr δ hδ,hw] with i ri hi wi t ht using
      (ri t ht).width (h _ wi.1 wi.2) (hi t (ht.trans hd))
  solve_sing {I} _ {d' d} _ hd {K} hK {P} hp ha {ε} h hi {f} hf := by
    obtain ⟨r,loc⟩ := (uncut_fixes hd hK hp ha hf).localize (fun z hz ↦
      (hp z (hz.mono fun e ↦ e.mono hd.le)).mono_budget (Budget.base_le _)) h hi
    exact ⟨r.axis,r.tame,r.eq,(loc.and r.past).mono fun ⟨l,p⟩ z hz ↦ ⟨l z,p z hz⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Polar.Solve.makeJointSolver
  SmoothBranching.Stab.Laser.Polar.Solve.makeJointTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve
