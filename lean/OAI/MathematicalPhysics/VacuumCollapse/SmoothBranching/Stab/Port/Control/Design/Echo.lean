module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.Liouville
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Design.Pitch

/-!
# Ideal controller

Continues the macro controller design (Hk).
We build an ideal **wire feedback** controller on the scalar
ports defined by mixed sky tests. This deals with long-term memory
and unstable poles; following this we will implement the wires
by relay-triples with the actual sign and locality constraints.

First complete the transfer matrix. We have a rig with unstable
action; we work at reciprocal twist `q` in a disk (target stability
margin). For transfer between two ports, there is the direct entry
and also positive-delay echoes. For those echoes we use the **remainder**
kernel, i.e., with unstable part subtracted, so the sum converges.
`tail` is for the whole positive-echo kernel prior to testing;
`pass` combines the two parts and applies the mixed tests.

Then, on pilot ports, the ideal controller:
* weighted estimate `spill`, for later absorption; block state
  `start` allows convenient rewriting of memory;
* `rule` and `wire`, the inverse and actual laws for a grouped
  deadbeat design;
* `no_feedback` for this system on the disk, i.e. stability;
* `design_ideal`: pre-positioned triples for realizing the
  wiring, with stability using **replicated endpoints**.

We work in the fixed-base rig before repetition. Even the echoes
are read there. The final period will be the base period repeated P
times. In the deadbeat design it consists of N pilot periods (blocks)
and P = N × pilot length.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Design

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cal Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Ultra

/-! ## Smooth convergence of kernel series -/

lemma hyperNat (n : Hy ℕ) : Near atTop n ∨ ∃ k : ℕ, Ev (n = k) := by
  rw [near_atTop]
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨k,h⟩ := not_forall.mp h
  have lt : Ev (n ∈ Iio k) := (ev_not.mpr h).mono lt_of_not_ge
  obtain ⟨i,_,hi⟩ := (finite_Iio k).isCompact.exists_near lt
  exact ⟨i, hi.ev (p := (· = i)) (by simp [nhds_discrete])⟩

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma jetSeries [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : ℕ → E → F} {u : ℕ → ℝ} {x : E}
    (df : ∀ n, ContDiffAt ℝ ∞ (f n) x) (up : ∀ n, 0 < u n) (us : Summable u)
    (tail : ∀ (n : Hy ℕ), Near atTop n → ∀ (y : Hy E), Near (𝓝 x) y →
      AllJetAt Budget.base (u n) (f n) y) :
    TendsCAt ∞ atTop (fun s y => ∑ i ∈ s, f i y) (fun y => ∑' i, f i y) x := by
  refine TendsCAt.infty (fun k => ?_)
  let j := k+1
  let l := (⊤ : Filter ℕ) ×ˢ 𝓝 x
  have b (p : Hy (ℕ × E)) (hp : Near l p) :
      JetAt Budget.base j (u p.1) (f p.1) p.2 := by
    have near : Near (𝓝 x) p.2 := tendsto_snd.comp hp
    rcases hyperNat p.1 with h | ⟨n, e⟩
    · exact tail _ h _ near j
    · have a : 1 ≲[Budget.base] u p.1 := by
        apply Budget.bound_base.mpr
        refine ⟨_, inv_pos.mpr (up n), ?_⟩
        filter_upwards [e] with _ eq
        rw [eq, abs_of_pos (up n), inv_mul_cancel₀ (up n).ne', abs_one]
      exact ((AllJetAt.of_near (df n) near).mono a j).congr (by
        filter_upwards [e] with _ eq; rw [eq])
  have smooth : ∀ᶠ p in l, ContDiffAt ℝ j (f p.1) p.2 :=
    eventually_iff_near.mpr fun _ hp => (b _ hp).cd
  have big : (fun p : ℕ × E => jnorm j (f p.1) p.2) =O[l] (fun p => u p.1) :=
    isBigO_iff_bound.mpr fun _ hp => Budget.bound_base.mp (b _ hp).bound
  obtain ⟨C,cpos,bd⟩ := Asymptotics.isBigO_iff'.mp big
  obtain ⟨_, hh, v, hv, loc⟩ := mem_prod_iff.mp (smooth.and bd)
  obtain rfl := mem_top.mp hh
  have ok {y} (hy : y ∈ v) (n : ℕ) :
      ContDiffAt ℝ j (f n) y ∧ jnorm j (f n) y ≤ C * u n := by
    obtain ⟨a,b⟩ := loc (a := (n,y)) ⟨trivial, hy⟩
    exact ⟨a, by simpa [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..), abs_of_pos (up n)] using b⟩
  refine TendsCAt.ascoli_of_pointwise (B := ∑' n, C * u n) ?_ ?_
  · filter_upwards [tendsto_snd hv] with ⟨s,y⟩ hy
    refine ⟨?_, (jnorm_fun_sum (fun i _ => (ok hy i).1)).trans ?_⟩
    · rw [← Nat.cast_add_one]
      exact ContDiffAt.sum (fun i _ => (ok hy i).1)
    · exact (Finset.sum_le_sum (fun i _ => (ok hy i).2)).trans
        ((us.mul_left C).sum_le_tsum s (fun i _ => mul_nonneg cpos.le (up i).le))
  · have := FiniteDimensional.complete ℝ F
    filter_upwards [hv] with y hy
    exact ((us.mul_left C).of_norm_bounded
      (fun i => (norm_le_jnorm j (f i) y).trans (ok hy i).2)).hasSum

end

lemma powJet {z : ℂ} {r : ℝ} (h : ‖z‖ < r)
    {w : Hy ℂ} (hw : Near (𝓝 z) w) (k : Hy ℕ) :
    AllJetAt Budget.base (r ^ k) (fun s : ℂ => s ^ k) w := by
  obtain ⟨R,Rp,Rh⟩ := exists_between (sub_pos.mpr h)
  have rp := (norm_nonneg z).trans_lt h
  have ww : Ev (‖w‖ < r - R) := hw.ev (continuous_norm.continuousAt.eventually
    (gt_mem_nhds (lt_sub_comm.mp Rh)))
  intro n
  refine JetAt.of_iter ?_ fun j le => ?_
  · filter_upwards with _; exact contDiffAt_id.pow _
  · rcases hyperNat j with near|⟨i,e⟩
    · exact ((ev_not.mp (near.ev ((eventually_gt_atTop n).mono (fun _ => not_le.mpr)))) le).elim
    refine Budget.bound_base.mpr ⟨(i.factorial:ℝ) / R ^ i, by positivity, ?_⟩
    filter_upwards [ww,e] with _ less eq
    rw [eq, abs_of_nonneg (norm_nonneg _), abs_of_pos (pow_pos rp _), div_mul_eq_mul_div]
    have cd (m : ℕ) : ContDiff ℂ i (fun x : ℂ => x ^ m) := contDiff_id.pow m
    rw [← (cd _).contDiffAt.restrictScalars_iteratedFDeriv, Function.comp_apply,
      ContinuousMultilinearMap.norm_restrictScalars,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i Rp
      ((differentiable_id.pow _).diffContOnCl) ?_
    intro t ht
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have ht : dist t _ = R := ht
    rw [dist_eq_norm] at ht
    exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans_eq ht)).trans (lt_sub_iff_add_lt.mp less).le

section
open SmoothBranching.Extensions

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {I : Type} {l : Filter I}

lemma pre {f : E → F} {g : I → F → G} {g₀ : F → G} {x : E} {y : F}
    (hg : TendsCAt ∞ l g g₀ y) (hf : ContDiffAt ℝ ∞ f x) (eq : f x = y := by rfl) :
    TendsCAt ∞ l (fun i t => g i (f t)) (fun t => g₀ (f t)) x := by
  subst y
  exact hf.tendsCAt.andThen hg

lemma tends_mixed {f : I → E × V 2 → F} {f₀ : E × V 2 → F} {x : E}
    (h : TendsCAt ∞ l f f₀ (x,0)) :
    TendsCAt ∞ l (fun i t => mixed (fun w => f i (t,w)))
      (fun t => mixed (fun w => f₀ (t,w))) x := by
  simp_rw [mixed, iteratedFDeriv_two_apply]
  have le : (∞ + 1 : ℕ∞ω) ≤ ∞ := by decide
  exact ((pre ((h.fderiv2 le).fderiv2 le) (contDiffAt_id.prodMk contDiffAt_const)).clm_apply
    tendsCAt_fixed).clm_apply tendsCAt_fixed

open Rig
variable [Rig] [Node.Theory] {a b : Node}

lemma tends_pair (ha : Admitted shell O a) (hb : Admitted shell O b)
    {f : I → Sky × Sky → E} {f₀ : Sky × Sky → E}
    (hf : TendsCAt ∞ l f f₀ (port a 0, port b 0)) :
    Tendsto (fun i => pairTest a b (f i)) l (𝓝 (pairTest a b f₀)) := by
  have h := pre (x := (((0:ℝ),0),0)) hf ((cdComp (cd_port ha) contDiffAt_snd).prodMk
    (cdComp (cd_port hb) contDiffAt_fst.snd))
  exact (tends_mixed (tends_mixed h)).tendsto_apply tendsto_const_nhds

lemma pair_add (ha : Admitted shell O a) (hb : Admitted shell O b)
    {f g : Sky × Sky → E} (df : ContDiffAt ℝ ∞ f (port a 0, port b 0))
    (dg : ContDiffAt ℝ ∞ g (port a 0, port b 0)) :
    pairTest a b (fun p => f p + g p) = pairTest a b f + pairTest a b g := by
  rw [← sub_eq_iff_eq_add, ← pair_sub ha hb (df.add dg) dg]
  simp

lemma pair_sum (ha : Admitted shell O a) (hb : Admitted shell O b)
    {f : I → Sky × Sky → E}
    (df : ∀ i, ContDiffAt ℝ ∞ (f i) (port a 0, port b 0)) (s : Finset I) :
    pairTest a b (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, pairTest a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (pair_add ha hb (df i) (ContDiffAt.sum (fun j _ => df j))).trans (by rw [ih])

end

/-! ## The series -/

open Rig

section
variable [Rig]

/-- One-period growth factor for rate `s`. -/
def growth (s : ℝ) (N : ℕ) := Real.exp (s * period N)

lemma growth_pos (s : ℝ) (N : ℕ) : 0 < growth s N := Real.exp_pos _

lemma growth_add (s t : ℝ) (N : ℕ) : growth (s+t) N = growth s N * growth t N := by
  rw [growth, add_mul, Real.exp_add]
  rfl

lemma growth_pow (s : ℝ) (N k : ℕ) : growth s (k*N) = growth s N ^ k := by
  unfold growth
  rw [period_mul, mul_left_comm, Real.exp_nat_mul]

lemma growth_lt [OK] {s t : ℝ} {N : ℕ} (h : s < t) (hN : 0 < N) :
    growth s N < growth t N :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (period_pos hN))

def delayed (N k : ℕ) (p : Sky × Sky) : ℝ :=
  remainder K R p.1 (p.2.shift (period (k*N)))

def term (N k : ℕ) (q : ℂ) (p : Sky × Sky) : ℂ :=
  q ^ (k+1) * delayed N (k+1) p

/-- Positive-echo tail. -/
def tail (N : ℕ) (q : ℂ) (p : Sky × Sky) : ℂ := ∑' k, term N k q p

def ringBack (N : ℕ) (q : ℂ) (a b : Node) : ℂ := pairTest a b (tail N q)

/-- Tested transfer matrix entry including direct. -/
def pass (N : ℕ) (q : ℂ) (a b : Node) : ℂ :=
  direct a b + ringBack N q a b

omit [Rig] in
lemma cd_sky_shift (T : ℝ) : ContDiff ℝ ∞ (Sky.shift T) :=
  (contDiff_fst.add contDiff_const).prodMk contDiff_snd

variable {N : ℕ} {p : Sky × Sky} {q : ℂ} {a b : Node} [OK]

omit [OK] in
lemma free_delayed (h : Later shell O N p.1 p.2) {k} (hk : 0 < k) :
    Free shell O p.1 (p.2.shift (period (k*N))) := by
  rw [period_mul]; exact h k hk

lemma cd_delayed (h : Later shell O N p.1 p.2) {k} (hk : 0 < k) :
    ContDiffAt ℝ ∞ (delayed N k) p :=
  cdComp (cd_remainder (free_delayed h hk))
    (contDiffAt_fst.prodMk (cdComp (cd_sky_shift _).contDiffAt contDiffAt_snd))

lemma cd_term (h : Later shell O N p.1 p.2) (q : ℂ) (k : ℕ) :
    ContDiffAt ℝ ∞ (Function.uncurry (term N k)) (q,p) :=
  (contDiffAt_fst.pow _).mul
    (cdComp Complex.ofRealCLM.contDiff.contDiffAt
      (cdComp (cd_delayed h (Nat.succ_pos k)) contDiffAt_snd))

lemma delayedJet (hN : 0 < N) (h : Later shell O N p.1 p.2)
    {k : Hy ℕ} (hk : Near atTop k)
    {w : Hy (Sky × Sky)} (hw : Near (𝓝 p) w) :
    AllJetAt Budget.base (growth (-η) (k*N)) (delayed N k) w := by
  have f := h 1 one_pos
  have dst : p.2 ∈ O := (OK.dance.shift _ N).mp (by simpa using f.dst)
  exact OK.sound.tail f.src dst (k*N)
    ((tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hN) tendsto_id).comp hk) w hw

lemma tailLimit (hN : 0 < N) (h : Later shell O N p.1 p.2)
    (hq : ‖q‖ < growth (4*γ) N) :
    TendsCAt ∞ atTop (fun s v => ∑ k ∈ s, term N k v.1 v.2)
      (Function.uncurry (tail N)) (q,p) := by
  let u := fun k => growth (4*γ) N ^ (k+1) * growth (-η) ((k+1)*N)
  refine jetSeries (cd_term h q) (u := u)
    (fun _ => mul_pos (pow_pos (growth_pos ..) _) (growth_pos ..)) ?_ ?_
  · have lt : growth (4*γ + -η) N < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr OK.rate) (period_pos hN))
    simp only [u, growth_pow, ← mul_pow, ← growth_add]
    exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (growth_pos ..).le lt)
  · intro k hk y hy
    have pk := (AllJetAt.of_near contDiffAt_fst hy).comp_left (powJet hq hy.fst (k+1))
    have dk := delayedJet hN h (k := k+1) ((tendsto_add_atTop_nat 1).comp hk) hy.snd
    exact pk.mul (((AllJetAt.of_near contDiffAt_snd hy).comp_left dk).map Complex.ofRealCLM)

lemma cd_tail (hN : 0 < N) (h : Later shell O N p.1 p.2) (hq : ‖q‖ < growth (4*γ) N) :
    ContDiffAt ℝ ∞ (Function.uncurry (tail N)) (q,p) :=
  (tailLimit hN h hq).contDiffAt

variable [Node.Theory]

lemma cd_ringBack (hN : 0 < N) (ha : Admitted shell O a) (hb : Admitted shell O b)
    (h : Later shell O N a.ray b.ray) (hq : ‖q‖ < growth (4*γ) N) :
    ContDiffAt ℝ ∞ (fun v : ℂ × Node × Node => ringBack N v.1 v.2.1 v.2.2) (q,a,b) :=
  cd_pair (x := (q,a,b)) (a := fun v => v.2.1) (b := fun v => v.2.2)
    (f := fun v => tail N v.1) ha hb contDiffAt_snd.fst contDiffAt_snd.snd
    (cdComp (cd_tail (p := (port a 0, port b 0)) hN (OK.dance.later_origin ha hb h) hq)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd))

lemma pair_delayed (ha : Admitted shell O a) (hb : Admitted shell O b)
    (h : Later shell O N a.ray b.ray) {k} (hk : 0 < k) :
    pairTest a b (delayed N k) = rest a (echo (k*N) b) := by
  rw [← pair_rest ha (admit_echo hb _) (by rw [echo, period_mul]; exact h k hk)]
  simp only [pairTest, delayed, echo, period_int, fixed_shift]
  rfl

lemma pair_term (ha : Admitted shell O a) (hb : Admitted shell O b)
    (h : Later shell O N a.ray b.ray) (k : ℕ) (q : ℂ) :
    pairTest a b (term N k q) = q ^ (k+1) * rest a (echo ((k+1)*N) b) := by
  let L := ((ContinuousLinearMap.mul ℝ ℂ) (q ^ (k+1))).comp Complex.ofRealCLM
  have d := cd_delayed (p := (port a 0, port b 0)) (OK.dance.later_origin ha hb h) (Nat.succ_pos k)
  rw [← pair_delayed ha hb h (Nat.succ_pos k)]
  exact pair_map ha hb d L

lemma ringBack_sum (hN : 0 < N) (ha : Admitted shell O a) (hb : Admitted shell O b)
    (h : Later shell O N a.ray b.ray) (hq : ‖q‖ < growth (4*γ) N) :
    HasSum (fun k => q ^ (k+1) * rest a (echo ((k+1)*N) b)) (ringBack N q a b) := by
  have l : Later shell O N (port a 0) (port b 0) := OK.dance.later_origin ha hb h
  let p := (port a 0, port b 0)
  have d (k) : ContDiffAt ℝ ∞ (term N k q) p :=
    cdComp (f := fun x => (q,x)) (g := Function.uncurry (term N k))
      (cd_term (p := p) l q k) (contDiffAt_const.prodMk contDiffAt_id)
  have t := tends_pair ha hb (pre (tailLimit (p := p) hN l hq)
    (contDiffAt_const.prodMk contDiffAt_id))
  exact t.congr (fun s => (pair_sum ha hb d s).trans (Finset.sum_congr rfl
    (fun k _ => pair_term ha hb h k q)))

omit [Node.Theory] [OK] in
lemma pass_zero (N : ℕ) (a b : Node) : pass N 0 a b = direct a b := by
  have e : tail N 0 = fun _ => 0 := by
    funext p
    simp [tail, term]
  rw [pass, ringBack, e, pair_zero, add_zero]

end

/-! ## Weighted spill estimate

For the ideal deadbeat law in a pilot scheme, we cut off memory at
group boundaries. We bound the corresponding error by an exponentially
small constant in a weighted sup norm. The weight can grow block to
block faster than the target growth dominating the twist powers, so
it can afford a big drop at each group boundary.
-/

lemma spillway {I J : Type} [Fintype I] (s : Set (I × ℕ)) (h : I × ℕ → J)
    (inj : InjOn h s) {t : I × ℕ → ℂ} {d : I → ℂ} {b : J → ℝ} {A W : ℝ}
    (ht : ∀ i, HasSum (fun k => t (i,k)) (d i)) (hb : Summable b) (bp : 0 ≤ b)
    (hA : 0 ≤ A) (hw : 0 ≤ W)
    (hoff : ∀ x ∉ s, t x = 0)
    (hon : ∀ x ∈ s, W * ‖t x‖ ≤ A * b (h x)) :
    W * ‖∑ i, d i‖ ≤ A * ∑' j, b j := by
  classical
  have lim := tendsto_finsetSum Finset.univ (fun i _ => (ht i).tendsto_sum_nat)
  refine le_of_tendsto' (lim.norm.const_mul W) ?_
  intro n
  rw [← Finset.sum_product']
  let u : Finset (I × ℕ) := Finset.univ ×ˢ Finset.range n
  let v := u.filter (· ∈ s)
  have e : ∑ x ∈ v, t x = ∑ x ∈ u, t x :=
    Finset.sum_subset (Finset.filter_subset ..) (fun x hx hv => hoff x
      (fun hs => hv (Finset.mem_filter.mpr ⟨hx,hs⟩)))
  have sub : (v:Set (I × ℕ)) ⊆ s := fun _ hx => (Finset.mem_filter.mp hx).2
  change W * ‖∑ x ∈ u, t x‖ ≤ _
  rw [← e]
  calc
    _ ≤ W * ∑ x ∈ v, ‖t x‖ := mul_le_mul_of_nonneg_left (norm_sum_le ..) hw
    _ ≤ A * ∑ j ∈ v.image h, b j := by
      rw [Finset.sum_image (inj.mono sub), Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun x hx => hon x (sub hx)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb.sum_le_tsum _ (fun j _ => bp j)) hA

variable [Rig]

/-- Target disk of reciprocal twists. -/
def Disk (P : ℕ) (q : ℂ) := ‖q‖ ≤ growth (2*γ) P

lemma Disk.wide [OK] {P : ℕ} {q : ℂ} (hq : Disk P q) (hP : 0 < P) :
    ‖q‖ < growth (4*γ) P :=
  hq.trans_lt (growth_lt (by linarith only [OK.gamma]) hP)

namespace Pilot

variable (p : Pilot) {n N : ℕ}

def rise := growth (3*γ) p.len
def cut := growth (-γ) p.len

/-- Weight in weighted sup norm. -/
def wgt (n i : ℕ) := p.rise ^ i * p.cut ^ (n*(i/n))

lemma rise_pos : 0 < p.rise := growth_pos ..
lemma cut_pos : 0 < p.cut := growth_pos ..

lemma cut_lt [OK] : p.cut < 1 :=
  Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos OK.gamma) (period_pos p.pos))

lemma wgt_pos (n i : ℕ) : 0 < p.wgt n i :=
  mul_pos (pow_pos p.rise_pos _) (pow_pos p.cut_pos _)

lemma wgt_succ [OK] (n i : ℕ) : p.wgt n (i+1) ≤ p.wgt n i * p.rise := by
  rw [wgt, pow_succ, wgt, mul_right_comm _ _ p.rise]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one p.cut_pos.le p.cut_lt.le
      (Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.le_succ _))))
    (mul_nonneg (pow_pos p.rise_pos _).le p.rise_pos.le)

lemma growth_eq (N : ℕ) :
    growth (2*γ) (N*p.len) = p.rise ^ N * p.cut ^ N := by
  rw [rise, cut, ← mul_pow, ← growth_add, show 3*γ + -γ = 2*γ by ring, growth_pow]

lemma wgt_end (hd : n ∣ N) : p.wgt n N = growth (2*γ) (N*p.len) := by
  rw [p.growth_eq, wgt, Nat.mul_div_cancel' hd]

lemma wgt_zero (n : ℕ) : p.wgt n 0 = 1 := by simp [wgt]

/-- A memory contribution we discard. -/
def Toss (n i j k : ℕ) := 0 < k ∨ j/n < i/n

instance (n i j k : ℕ) : Decidable (Toss n i j k) := by unfold Toss; infer_instance

section

variable {i j k : ℕ}

section
omit [Rig]

lemma Toss.before (ht : Toss n i j k) (hj : j < N) : j < i + k*N := by
  rcases ht with h|h
  · exact hj.trans_le ((Nat.le_mul_of_pos_left _ h).trans (Nat.le_add_left _ _))
  · exact (lt_of_not_ge fun le => h.not_ge (Nat.div_le_div_right le)).trans_le
      (Nat.le_add_right _ _)

lemma Toss.margin (ht : Toss n i j k) (hj : j < N) (hd : n ∣ N) :
    n + n*(j/n) ≤ n*(i/n) + k*N := by
  rw [← mul_one_add]
  rcases ht with h|h
  · have e : j/n < N/n :=
      lt_of_not_ge fun le => hj.not_ge
        ((Nat.mul_div_cancel' hd).symm.le.trans
          ((Nat.mul_le_mul_left n le).trans (Nat.mul_div_le j n)))
    have m := Nat.mul_le_mul_left n ((Nat.add_comm 1 _).trans_le e)
    rw [Nat.mul_div_cancel' hd] at m
    exact m.trans ((Nat.le_mul_of_pos_left _ h).trans (Nat.le_add_left _ _))
  · exact (Nat.mul_le_mul_left n ((Nat.add_comm 1 _).trans_le h)).trans (Nat.le_add_right _ _)

end

lemma wgt_gain [OK] {q : ℂ} (hq : Disk (N*p.len) q)
    (hj : j < N) (hd : n ∣ N) (ht : Toss n i j k) :
    p.wgt n i * ‖q‖ ^ k ≤ p.cut ^ n * p.rise ^ (i+k*N-j) * p.wgt n j := by
  calc
    _ ≤ p.wgt n i * growth (2*γ) (N*p.len) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq k) (p.wgt_pos ..).le
    _ = p.rise ^ (i+k*N) * p.cut ^ (n*(i/n) + k*N) := by
      rw [wgt, p.growth_eq, pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm N k]
      exact mul_mul_mul_comm ..
    _ ≤ p.rise ^ (i+k*N) * p.cut ^ (n + n*(j/n)) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one p.cut_pos.le p.cut_lt.le (ht.margin hj hd))
        (pow_pos p.rise_pos _).le
    _ = _ := by
      nth_rw 1 [← Nat.sub_add_cancel (ht.before hj).le]
      rw [wgt, pow_add, pow_add]
      ring

end

/-- Within-period scalar direct, unstable piece to subtract where causally present. -/
def erase (i j : Pin N) : ℝ :=
  if j.1 < i.1 then recv (p.reader i) ⬝ᵥ send (p.sender j) else 0

/-- Same-group memory, denoted L. -/
def memory (n : ℕ) (i j : Pin N) : ℝ :=
  if j.1 < i.1 ∧ j.1.val/n = i.1.val/n then rest (p.sender j) (p.reader i) else 0

def leak (n : ℕ) (q : ℂ) (i j : Pin N) : ℂ :=
  pass (N*p.len) q (p.sender j) (p.reader i) - p.erase i j - p.memory n i j

def scrap (n : ℕ) (q : ℂ) (i j : Pin N) (k : ℕ) : ℂ :=
  if Toss n i.1 j.1 k then
    q ^ k * rest (p.sender j) (echo (k*(N*p.len)) (p.reader i)) else 0

lemma adm_sender (i : Pin N) : Admitted shell O (p.sender i) := p.admitted ..
lemma adm_reader (i : Pin N) : Admitted shell O (p.reader i) := p.admitted ..

variable [OK]

lemma direct_late {i j : Pin N} (h : i.1 ≤ j.1) :
    direct (p.sender j) (p.reader i) = 0 :=
  direct_zero (p.apart (before_send h i.2 j.2)).2.earlier.lt.le

lemma scrap_zero (n : ℕ) (q : ℂ) (i j : Pin N) :
    p.scrap n q i j 0 =
      (direct (p.sender j) (p.reader i) - p.erase i j - p.memory n i j : ℝ) := by
  simp only [scrap, Toss, lt_self_iff_false, false_or, zero_mul, echo_zero, pow_zero, one_mul,
    memory, erase]
  rcases lt_or_ge j.1 i.1 with h|h
  · simp only [h, ↓reduceIte, true_and]
    rcases (Nat.div_le_div_right (c := n) h.le).lt_or_eq with e|e
    · rw [ite_eq_left e, ite_eq_right e.ne, sub_zero]
      rfl
    · rw [ite_eq_right (not_lt_of_ge e.ge), ite_eq_left e, rest, sub_self, Complex.ofReal_zero]
  · simp [h.not_gt, p.direct_late h, (Nat.div_le_div_right (c := n) h).not_gt]

variable [Node.Theory]

lemma scrap_sum {q : ℂ} (hq : Disk (N*p.len) q) (n : ℕ) (i j : Pin N) :
    HasSum (p.scrap n q i j) (p.leak n q i j) := by
  apply (hasSum_nat_add_iff' 1).mp
  have hN := mul_pos (Nat.zero_le _ |>.trans_lt j.1.isLt) p.pos
  rw [Finset.sum_range_one, p.scrap_zero, leak, pass]
  push_cast
  rw [add_comm (direct _ _ : ℂ), add_sub_assoc, add_sub_assoc, add_sub_cancel_right]
  simp only [scrap, Toss, Nat.succ_pos, true_or, ↓reduceIte]
  exact ringBack_sum hN (p.adm_sender _) (p.adm_reader _) (p.later j.1.isLt _ _ _) (hq.wide hN)

def back (x y : Fin d) (k : ℕ) : ℝ := rest (p.node 0 (.inr y)) (p.node k (.inl x))

lemma rest_eq (i j : Pin N) (k : ℕ) (h : j.1.val < i.1.val + k*N) :
    rest (p.sender j) (echo (k*(N*p.len)) (p.reader i)) =
      p.back i.2 j.2 (i.1 + k*N - j.1) := by
  let m := i.1 + k*N - j.1
  have hm : m + j.1 = i.1 + k*N := Nat.sub_add_cancel h.le
  rw [sender, reader, ← mul_assoc, ← p.shift, ← hm, Nat.add_sub_cancel, p.shift, p.echoes j.1,
    echo, echo, period_int]
  exact rest_shift (p.admitted ..) (p.admitted ..)
    (p.apart (.inl (Nat.sub_pos_of_lt h))).2 _

/-- Majorant indexed by the pair of base ports and delay in pilot blocks.
Summable even paying the full rise rate, since the echo series work there. -/
def band (x : (Fin d × Fin d) × ℕ) :=
  p.rise ^ x.2 * |p.back x.1.1 x.1.2 x.2|

omit [OK] [Node.Theory] in
lemma band_nn (x) : 0 ≤ p.band x :=
  mul_nonneg (pow_pos p.rise_pos _).le (abs_nonneg _)

lemma band_summable : Summable p.band := by
  refine (summable_prod_of_nonneg p.band_nn).mpr ⟨?_, (hasSum_fintype _).summable⟩
  rintro ⟨x,y⟩
  have l := p.later Nat.zero_lt_one (.inr y) 0 (.inl x)
  rw [one_mul] at l
  have hq : ‖(p.rise:ℂ)‖ < growth (4*γ) p.len := by
    rw [Complex.norm_real, Real.norm_of_nonneg p.rise_pos.le]
    exact growth_lt (by linarith only [OK.gamma]) p.pos
  apply (summable_nat_add_iff 1).mp
  refine (ringBack_sum p.pos (p.admitted ..) (p.admitted ..) l hq).summable.norm.congr ?_
  intro k
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg p.rise_pos.le, ← p.echoes]
  rfl

def loss (n : ℕ) := p.cut ^ n * ∑' x, p.band x

omit [Node.Theory] in
lemma loss_lim : Tendsto p.loss atTop (𝓝 0) := by
  rw [← zero_mul (∑' x, p.band x)]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one p.cut_pos.le p.cut_lt).mul_const _

omit [OK] [Node.Theory] in
lemma loss_nn (n : ℕ) : 0 ≤ p.loss n :=
  mul_nonneg (pow_pos p.cut_pos _).le (tsum_nonneg p.band_nn)

def bill (i : Pin N) (x : Pin N × ℕ) := ((i.2, x.1.2), i.1 + x.2*N - x.1.1)

omit [OK] [Node.Theory] in
lemma bill_inj (n : ℕ) (i : Pin N) :
    InjOn (bill i) {x | Toss n i.1 x.1.1 x.2} := by
  rintro ⟨j,k⟩ (ht : Toss n i.1 j.1 k) ⟨j',k'⟩ (ht' : Toss n i.1 j'.1 k') e
  have eq : i.1 + k*N - j.1 = i.1 + k'*N - j'.1 := congrArg Prod.snd e
  have h := ht.before j.1.isLt
  have h' := ht'.before j'.1.isLt
  have ek : k = k' := by
    rcases lt_trichotomy k k' with l|e|l
    · have := Nat.mul_le_mul_right N l
      rw [Nat.succ_mul] at this
      omega
    · exact e
    · have := Nat.mul_le_mul_right N l
      rw [Nat.succ_mul] at this
      omega
  subst k'
  have last := congrArg Prod.snd (congrArg Prod.fst e)
  have first : j.1.val = j'.1.val := by omega
  exact Prod.ext (Prod.ext (Fin.ext first) last) rfl

theorem spill {q : ℂ} (hq : Disk (N*p.len) q) (hd : n ∣ N)
    {u : Pin N → ℂ} {M : ℝ}
    (hu : ∀ j, p.wgt n j.1 * ‖u j‖ ≤ M) (i : Pin N) :
    p.wgt n i.1 * ‖∑ j, p.leak n q i j * u j‖ ≤ p.loss n * M := by
  have hm := (mul_nonneg (p.wgt_pos ..).le (norm_nonneg _)).trans (hu i)
  have c := pow_pos p.cut_pos n
  rw [loss, mul_right_comm _ _ M]
  refine spillway _ _ (bill_inj n i)
    (t := fun x => p.scrap n q i x.1 x.2 * u x.1)
    (fun j => (p.scrap_sum hq n i j).mul_right _) p.band_summable p.band_nn
    (mul_nonneg c.le hm) (p.wgt_pos ..).le ?_ ?_
  · rintro x (h : ¬Toss ..)
    rw [scrap, ite_eq_right h, zero_mul]
  · rintro ⟨j,k⟩ (h : Toss n i.1 j.1 k)
    dsimp only [bill, band]
    rw [scrap, ite_eq_left h, p.rest_eq i j k (h.before j.1.isLt), norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← mul_assoc]
    let t := i.1 + k*N - j.1
    calc
      _ ≤ p.cut ^ n * p.rise ^ t * p.wgt n j.1 * |p.back i.2 j.2 t| * ‖u j‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (p.wgt_gain hq j.1.isLt hd h) (abs_nonneg _)) (norm_nonneg _)
      _ = p.cut ^ n * (p.wgt n j.1 * ‖u j‖) * (p.rise ^ t * |p.back i.2 j.2 t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hu j) c.le)
        (mul_nonneg (pow_pos p.rise_pos _).le (abs_nonneg _))

end Pilot

/-! ## Unstable complex state

Use the finite-dimensional complexification with ordinary coordinates.
Our formulas for real probes use the same convention as `Cx`.
-/

section
omit [Rig]

def part (w : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ w)

lemma part_apply (w z : ℂ) : part w z = (w*z).re := rfl

lemma part_mul (w z v : ℂ) : part w (z*v) = part (w*z) v := by
  simp only [part_apply, mul_assoc]

lemma part_real (w : ℂ) (x : ℝ) : part w x = w.re * x := by simp [part_apply]

lemma part_scale (w : ℂ) (x : ℝ) (z : ℂ) : part w (x * z) = x * part w z :=
  map_smul (part w) x z

lemma part_one (z : ℂ) : part 1 z = z.re := by simp [part_apply]

lemma part_I (z : ℂ) : part (-Complex.I) z = z.im := by simp [part_apply]

lemma part_ext {z v : ℂ} (h : ∀ w, part w z = part w v) : z = v :=
  Complex.ext (by rw [← part_one, h, part_one]) (by rw [← part_I, h, part_I])

end

abbrev State := Fin d → ℂ

def dye : V d →L[ℝ] State := ContinuousLinearMap.pi fun i =>
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def view (w : ℂ) : State →L[ℝ] V d := ContinuousLinearMap.pi fun i =>
  (part w).comp (ContinuousLinearMap.proj i)

lemma dye_apply (y : V d) (i : Fin d) : dye y i = y i := rfl

lemma view_apply (w : ℂ) (x : State) (i : Fin d) : view w x i = part w (x i) := rfl

lemma view_ext {x y : State} (h : ∀ w, view w x = view w y) : x = y :=
  funext fun i => part_ext fun w => congrFun (h w) i

lemma view_smul (w z : ℂ) (x : State) : view w (z • x) = view (w*z) x :=
  funext fun _ => part_mul ..

lemma view_dye (w : ℂ) (y : V d) : view w (dye y) = w.re • y :=
  funext fun _ => part_real ..

lemma view_smul_dye (w z : ℂ) (y : V d) : view w (z • dye y) = part w z • y := by
  rw [view_smul, view_dye, part_apply]

def look (y : V d) : State →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => dye y ⬝ᵥ x
    map_add' := fun _ _ => dotProduct_add ..
    map_smul' := fun _ _ => dotProduct_smul ..
  }

lemma look_apply (y : V d) (x : State) : look y x = ∑ i, (y i : ℂ) * x i := rfl

lemma look_dye (y z : V d) : look y (dye z) = (y ⬝ᵥ z : ℝ) := by
  simp [look_apply, dotProduct, dye_apply]

lemma part_look (w : ℂ) (y : V d) (x : State) : part w (look y x) = y ⬝ᵥ view w x := by
  simp only [look_apply, map_sum, part_scale]
  rfl

lemma cd_look :
    ContDiff ℝ ∞ (fun p : V d × State => look p.1 p.2) := by
  change ContDiff ℝ ∞ (fun p : V d × State => ∑ i, (dye ∘ Prod.fst) p i * p.2 i)
  exact ContDiff.sum fun i _ =>
    ((contDiff_pi.mp (dye.contDiff.comp contDiff_fst)) i).mul ((contDiff_pi.mp contDiff_snd) i)

/-- Unstable column. -/
def post (a : Node) : State := dye (send a)

/-- Unstable row. -/
def hear (a : Node) : State →L[ℂ] ℂ := look (recv a)

lemma view_post (w z : ℂ) (a : Node) :
    view w (z • post a) = part w z • send a := view_smul_dye ..

lemma part_hear (w : ℂ) (a : Node) (x : State) :
    part w (hear a x) = recv a ⬝ᵥ view w x := part_look ..

lemma hear_post (a b : Node) : hear b (post a) = (recv b ⬝ᵥ send a : ℝ) := look_dye ..

def columns (v : Fin d → State) : State →L[ℂ] State :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ∑ i, x i • v i
    map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [mul_smul, Finset.smul_sum]
  }

lemma columns_apply (v : Fin d → State) (x : State) :
    columns v x = ∑ i, x i • v i := rfl

/-- Period action with base repetition `N`. -/
def act (N : ℕ) := columns fun i => dye ((R.A ^ N) (Pi.single i 1))

lemma view_act (w : ℂ) (N : ℕ) (x : State) :
    view w (act N x) = (R.A ^ N) (view w x) := by
  simp only [act, columns_apply, map_sum, view_smul_dye]
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply, view_apply]

lemma act_zero (x : State) : act 0 x = x := by
  apply view_ext
  intro w
  rw [view_act, pow_zero]
  rfl

lemma act_add (m n : ℕ) (x : State) : act (m+n) x = act m (act n x) := by
  apply view_ext
  intro w
  rw [view_act, pow_add, view_act, view_act]
  rfl

variable {a : Node}

section

variable [OK] [Node.Theory]

lemma act_post (ha : Admitted shell O a) (n : ℕ) :
    act n (post (echo n a)) = post a := by
  apply view_ext
  intro w
  rw [view_act, post, post, view_dye, view_dye, map_smul, echo, period_int, send_shift ha,
    zpow_neg, zpow_natCast]
  exact congrArg _ ((R.A ^ n).apply_symm_apply _)

lemma hear_act (ha : Admitted shell O a) (n : ℕ) (x : State) :
    hear a (act n x) = hear (echo n a) x := by
  apply part_ext
  intro w
  rw [part_hear, part_hear, view_act, echo, period_int, recv_shift ha, zpow_natCast]

lemma cd_post (ha : Admitted shell O a) : ContDiffAt ℝ ∞ post a :=
  cdComp dye.contDiff.contDiffAt (cd_send ha)

lemma cd_hear (ha : Admitted shell O a) (x : State) :
    ContDiffAt ℝ ∞ (fun p : Node × State => hear p.1 p.2) (a,x) := by
  unfold hear
  exact cdComp (f := fun p : Node × State => (recv p.1,p.2))
    (g := fun p : V d × State => look p.1 p.2)
    cd_look.contDiffAt ((cdComp (cd_recv ha) contDiffAt_fst).prodMk contDiffAt_snd)

end

/-! ## The scalar plant -/

section

variable {I : Type} [Fintype I]

/-- Plant state output; the closed state equation is `x = advance N q a x u`. -/
def advance (N : ℕ) (q : ℂ) (a : I → Node) (x : State) (u : I → ℂ) :=
  q • act N (x + ∑ j, u j • post (a j))

/-- Plant port output. -/
def readout (N : ℕ) (q : ℂ) (a : I → Node) (x : State) (u : I → ℂ) (b : Node) :=
  hear b x + ∑ j, pass N q (a j) b * u j

end

/-! ## Ideal deadbeat law -/

namespace Pilot

variable (p : Pilot) {N : ℕ}

/-- Block input matrix B. -/
def ins := columns (fun i => post (p.node 0 (.inr i)))

/-- Block output matrix C. -/
def outs : State →L[ℂ] State := ContinuousLinearMap.pi fun i => hear (p.node 0 (.inl i))

lemma ins_apply (x : State) : p.ins x = ∑ i, x i • post (p.node 0 (.inr i)) := rfl

lemma outs_apply (x : State) (i : Fin d) :
    p.outs x i = hear (p.node 0 (.inl i)) x := rfl

lemma ins_zero {x : State} (h : p.ins x = 0) : x = 0 := by
  funext i
  change x i = 0
  apply part_ext
  intro w
  rw [map_zero]
  have h := congrArg (view w) h
  simp only [ins_apply, map_sum, view_post, map_zero] at h
  exact Fintype.linearIndependent_iff.mp p.input _ h i

lemma outs_zero {x : State} (h : p.outs x = 0) : x = 0 := by
  apply view_ext
  intro w
  rw [map_zero]
  let f := fun i => p.node 0 (.inl i)
  have t : Total (range f) recv := by rw [Total, ← range_comp]; exact span_li p.output
  refine t.dot _ ?_
  rintro _ ⟨i,rfl⟩
  rw [← part_hear]
  change part w (p.outs x i) = _
  rw [h, Pi.zero_apply, map_zero]

lemma fee (f : State →L[ℂ] State) (h : ∀ x, f x = 0 → x = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖x‖ ≤ c * ‖f x‖ := by
  let e := LinearEquiv.ofInjectiveEndo f.toLinearMap ((injective_iff_map_eq_zero f).mpr h)
  let g := e.symm.toLinearMap.toContinuousLinearMap
  exact ⟨_, norm_nonneg g, fun x =>
    (congrArg _ (e.symm_apply_apply x)).symm.trans_le (g.le_opNorm (f x))⟩

def block (u : Pin N → ℂ) (i : Fin N) : State := fun k => u (i,k)

def coupling (i j : Pin N) : ℝ :=
  if j.1 = i.1 then recv (p.node 0 (.inl i.2)) ⬝ᵥ send (p.node 0 (.inr j.2)) else 0

lemma coupling_sum (u : Pin N → ℂ) (i : Pin N) :
    ∑ j, p.coupling i j * u j = p.outs (p.ins (block u i.1)) i.2 := by
  rw [Fintype.sum_prod_type_right, outs_apply, ins_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coupling, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_smul, hear_post, smul_eq_mul]
  exact mul_comm ..

/-- Inverse feedback: y=(L-CB)u. -/
def rule (n : ℕ) : (Pin N → ℂ) →ₗ[ℂ] (Pin N → ℂ) where
  toFun u i := ∑ j, (p.memory n i j - p.coupling i j : ℝ) * u j
  map_add' := by intros; ext i : 1; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro z u; ext i : 1
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma rule_raw (n : ℕ) (u : Pin N → ℂ) (i : Pin N) :
    p.rule n u i = ∑ j, (p.memory n i j - p.coupling i j : ℝ) * u j := rfl

lemma rule_apply (n : ℕ) (u : Pin N → ℂ) (i : Pin N) :
    p.rule n u i =
      (∑ j, p.memory n i j * u j) - p.outs (p.ins (block u i.1)) i.2 := by
  simp only [rule_raw, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, coupling_sum]

def Allows (n : ℕ) (i j : Pin N) := j.1 ≤ i.1 ∧ j.1.val / n = i.1.val / n

lemma Allows.refl (n : ℕ) (i : Pin N) : Allows n i i := ⟨le_rfl,rfl⟩

lemma Allows.trans {n : ℕ} {i j k : Pin N} (h : Allows n i j) (g : Allows n j k) :
    Allows n i k := ⟨g.1.trans h.1,g.2.trans h.2⟩

lemma triangle (n : ℕ) (u : Pin N → ℂ) (i : Pin N)
    (h : ∀ j, Allows n i j → p.rule n u j = 0) : u i = 0 := by
  induction i using (measure (fun i : Pin N => i.1.val)).wf.induction with
  | h i ih =>
    have hh : p.outs (p.ins (block u i.1)) = 0 := by
      funext k
      have e := h (i.1,k) ⟨le_rfl,rfl⟩
      rw [rule_apply, sub_eq_zero] at e
      refine e.symm.trans (Finset.sum_eq_zero fun j _ => ?_)
      rw [memory]
      split
      next a =>
        have a' : Allows n i j := ⟨a.1.le,a.2⟩
        rw [ih j a.1 (fun _ b => h _ (a'.trans b)), mul_zero]
      next => rw [Complex.ofReal_zero, zero_mul]
    exact congrFun (p.ins_zero (p.outs_zero hh)) i.2

lemma impulse (n : ℕ) (j : Pin N) : ∃ c : Pin N → ℝ,
    p.rule n (fun i => c i) = Pi.single j 1 := by
  have surj : Function.Surjective (p.rule (N := N) n) :=
    LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).mpr fun u h =>
      funext fun i => p.triangle n u i (fun k _ => congrFun h k))
  obtain ⟨u, hu⟩ := surj (Pi.single j 1)
  refine ⟨fun i => (u i).re, ?_⟩
  funext i
  have h := congrArg (fun z : ℂ => (z.re : ℂ)) (congrFun hu i)
  rw [rule_raw]
  simp only [rule_raw, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.ofReal_sum,
    Complex.ofReal_mul] at h
  rw [h, Pi.single_apply]
  split <;> simp

/-- Ideal signed wiring. Matrix indices: send row, read column. -/
def wire (n : ℕ) (i j : Pin N) := (p.impulse n j).choose i

lemma wire_spec (n : ℕ) (j : Pin N) :
    p.rule n (fun i => p.wire n i j) = Pi.single j 1 :=
  (p.impulse n j).choose_spec

lemma wire_zero {n : ℕ} {i j : Pin N} (h : ¬ Allows n i j) : p.wire n i j = 0 :=
  Complex.ofReal_eq_zero.mp (p.triangle n (fun i => p.wire n i j) i (fun k a => by
    rw [p.wire_spec, Pi.single_eq_of_ne (show k ≠ j by rintro rfl; exact h a)]))

lemma wire_rule (n : ℕ) (u y : Pin N → ℂ)
    (feed : ∀ i, u i = ∑ j, p.wire n i j * y j) : p.rule n u = y := by
  have e : u = ∑ j, y j • (fun i => (p.wire n i j : ℂ)) := by
    funext i
    rw [feed, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  simp only [e, map_sum, map_smul, wire_spec]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-! ## Closed-loop cancellation -/

structure Live (n N : ℕ) (q : ℂ) (x : State) (u : Pin N → ℂ) : Prop where
  state : x = advance (N*p.len) q p.sender x u
  rule (i : Pin N) :
    readout (N*p.len) q p.sender x u (p.reader i) = p.rule n u i

/-- Start of block, in local coordinates. -/
def start (x : State) (u : Pin N → ℂ) (i : ℕ) :=
  act (i*p.len) (x + ∑ j, if j.1.val < i then u j • post (p.sender j) else 0)

/-- End of block, before free evolution to next block. -/
def finish (x : State) (u : Pin N → ℂ) (i : Fin N) :=
  p.start x u i + p.ins (block u i)

lemma start_zero (x : State) (u : Pin N → ℂ) : p.start x u 0 = x := by simp [start, act_zero]

variable {n : ℕ} {q : ℂ} {x : State} {u : Pin N → ℂ}

lemma loop (h : p.Live n N q x u) : x = q • p.start x u N := by
  simp only [start, Fin.isLt, ↓reduceIte]
  exact h.state

variable [Node.Theory] [OK]

lemma capture (u : Pin N → ℂ) (i : Fin N) :
    act (i.val*p.len) (∑ j, if j.1 = i then u j • post (p.sender j) else 0) = p.ins (block u i) := by
  rw [Fintype.sum_prod_type_right, ins_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sender]
  rw [p.echoes i, map_smul, act_post (p.admitted ..)]
  rfl

lemma start_step (x : State) (u : Pin N → ℂ) (i : Fin N) :
    p.start x u (i.val+1) = act p.len (p.finish x u i) := by
  rw [start, add_mul, one_mul, add_comm _ p.len, act_add, finish, start,
    ← capture, ← map_add, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (act p.len) (congrArg (act _) (congrArg (x + ·) ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | rw [add_zero] | rw [zero_add]

lemma start_heard (x : State) (u : Pin N → ℂ) (i : Pin N) :
    p.outs (p.start x u i.1) i.2 =
      hear (p.reader i) x + ∑ j, p.erase i j * u j := by
  rw [outs_apply, start, hear_act (p.admitted ..), ← p.echoes, map_add, map_sum]
  refine congrArg (hear (p.reader i) x + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [erase]
  rcases lt_or_ge j.1 i.1 with h | h
  · rw [ite_eq_left (show j.1.val < i.1.val from h), ite_eq_left h, map_smul, hear_post]
    exact mul_comm ..
  · rw [ite_eq_right (show ¬ j.1.val < i.1.val from h.not_gt), ite_eq_right h.not_gt, map_zero,
      Complex.ofReal_zero, zero_mul]

/-- Ideal cancellation. Only discarded memory can survive the block. -/
lemma cancel (h : p.Live n N q x u) (i : Pin N) :
    p.outs (p.finish x u i.1) i.2 = - ∑ j, p.leak n q i j * u j := by
  rw [finish, map_add, Pi.add_apply, start_heard _ _ _ i]
  simp only [leak, sub_mul, Finset.sum_sub_distrib]
  have r := h.rule i
  rw [readout, rule_apply] at r
  linear_combination r

/-! ## Absorption -/

lemma weight_block (hN : 0 < N) (hd : n ∣ N)
    (hq : Disk (N*p.len) q) (h : p.Live n N q x u)
    {H : ℝ} (bound : ∀ j, p.wgt n j.val * ‖p.finish x u j‖ ≤ H)
    (i : Fin N) :
    p.wgt n i * ‖p.start x u i‖ ≤ p.rise * ‖act p.len‖ * H := by
  have step (j : Fin N) :
      p.wgt n (j.val+1) * ‖p.start x u (j.val+1)‖ ≤ p.rise * ‖act p.len‖ * H := by
    rw [start_step]
    calc
      _ ≤ (p.wgt n j * p.rise) * (‖act p.len‖ * ‖p.finish x u j‖) :=
        mul_le_mul (p.wgt_succ ..) ((act p.len).le_opNorm _) (norm_nonneg _)
          (mul_nonneg (p.wgt_pos ..).le p.rise_pos.le)
      _ = (p.rise * ‖act p.len‖) * (p.wgt n j * ‖p.finish x u j‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound j) (mul_nonneg p.rise_pos.le (norm_nonneg _))
  obtain ⟨_|j,hj⟩ := i
  · have e := step ⟨N-1,by omega⟩
    simp only [Nat.sub_add_cancel hN, p.wgt_end hd] at e
    simp only [wgt_zero, start_zero, one_mul]
    rw [p.loop h, norm_smul]
    exact (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans e
  · exact step ⟨j,by omega⟩

theorem no_feedback :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 0 < N → n ∣ N → ∀ q, Disk (N*p.len) q →
      ∀ x u, p.Live n N q x u → x = 0 ∧ u = 0 := by
  obtain ⟨b,bp,hb⟩ := fee p.ins (fun _ => p.ins_zero)
  obtain ⟨c,cp,hc⟩ := fee p.outs (fun _ => p.outs_zero)
  let a := p.rise * ‖act p.len‖
  have ap : 0 ≤ a := mul_nonneg p.rise_pos.le (norm_nonneg _)
  let m := b * (1+a)
  have mp : 0 ≤ m := by unfold m; positivity
  filter_upwards [((p.loss_lim.mul_const m).const_mul c).eventually
    (gt_mem_nhds (show c*(0*m) < 1 by simp))] with n small
  intro N hN hd q hq x u h
  have s : c * (p.loss n * m) < 1 := small
  have ne : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin N => p.wgt n i * ‖p.finish x u i‖) Finset.univ_nonempty
  let H := p.wgt n j * ‖p.finish x u j‖
  have Hp : 0 ≤ H := mul_nonneg (p.wgt_pos ..).le (norm_nonneg _)
  have finish (i) : p.wgt n i.val * ‖p.finish x u i‖ ≤ H := hj i (Finset.mem_univ _)
  have start := p.weight_block hN hd hq h finish
  have hu (i : Pin N) : p.wgt n i.1 * ‖u i‖ ≤ m * H := by
    calc
      _ ≤ p.wgt n i.1 * (b * ‖p.ins (block u i.1)‖) :=
        mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i.2).trans (hb _)) (p.wgt_pos ..).le
      _ ≤ _ := by
        rw [mul_left_comm, show m*H = b*(H+a*H) by dsimp [m]; ring]
        apply mul_le_mul_of_nonneg_left _ bp
        have e : p.ins (block u i.1) = p.finish x u i.1 - p.start x u i.1 := by
          rw [Pilot.finish, add_sub_cancel_left]
        rw [e]
        apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (p.wgt_pos ..).le).trans
        rw [mul_add]
        exact add_le_add (finish _) (start _)
  have y : p.wgt n j * ‖p.outs (p.finish x u j)‖ ≤ p.loss n * (m*H) := by
    rw [← le_div_iff₀' (p.wgt_pos ..)]
    have pos := div_nonneg (mul_nonneg (p.loss_nn n) (mul_nonneg mp Hp)) (p.wgt_pos n j).le
    refine (pi_norm_le_iff_of_nonneg pos).mpr fun i => ?_
    have e : p.outs (p.finish x u j) i = _ := p.cancel h (j,i)
    rw [e, norm_neg, le_div_iff₀' (p.wgt_pos ..)]
    exact p.spill hq hd hu (j,i)
  have zero : H = 0 := by
    refine Hp.eq_or_lt.elim Eq.symm fun hp => False.elim ?_
    apply (lt_irrefl H)
    calc
      H ≤ p.wgt n j * (c * ‖p.outs (p.finish x u j)‖) :=
        mul_le_mul_of_nonneg_left (hc _) (p.wgt_pos ..).le
      _ ≤ c * (p.loss n * (m*H)) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left y cp
      _ < H := by simpa [mul_assoc] using mul_lt_mul_of_pos_right s hp
  rw [zero, mul_zero] at start hu
  constructor
  · simpa [start_zero, wgt_zero] using start ⟨0,hN⟩
  · funext i
    have e : ‖u i‖ ≤ 0 :=
      nonpos_of_mul_nonpos_right (hu i) (p.wgt_pos ..)
    simpa using e

end Pilot

/-! ## Wiring by replicated endpoints -/

open Peg

/-- Stability on the target disk for a configuration of wires (triples):
only the endpoints matter at this stage. -/
def Wired {E : Type} [Fintype E] (P : ℕ) (v : E → Trip) (f : E → ℝ) :=
  ∀ q, Disk P q → ∀ (x : State) (u : E → ℂ),
    x = advance P q (fun e => v e C) x u →
    (∀ e, u e = f e * readout P q (fun j => v j C) x u (v e A)) →
    x = 0 ∧ u = 0

structure Charted {E : Type} [Fintype E] (P : ℕ) (v : E → Trip) (f : E → ℝ) : Prop where
  slate : Slate P v
  apart (i j : E) : Apart shell O P (v i C).ray (v j A).ray
  wired : Wired P v f

namespace Pilot

/-!
We just use all pairs as index type, allocating dummy wires with
coefficient zero for the matrix entries outside the allowed positions.
Their read endpoint can be in the destination block.
-/

variable (p : Pilot) {n N : ℕ}

abbrev Edges (N : ℕ) := Pin N × Pin N

open Classical in
def src (n : ℕ) (e : Edges N) := if Allows n e.1 e.2 then e.2 else e.1

lemma allows_src (n : ℕ) (e : Edges N) : Allows n e.1 (src n e) := by
  rw [src]
  split
  · exact ‹_›
  · exact .refl ..

lemma short_src (hn : 0 < n) (e : Edges N) : e.1.1.val < (src n e).1.val + n :=
  lt_of_not_ge (fun h => by
    have := Nat.div_le_div_right (c := n) h
    rw [Nat.add_div_right _ hn, (allows_src n e).2] at this
    exact (Nat.lt_irrefl _ this))

lemma endpoints (i j : Pin N) :
    Apart shell O (N*p.len) (p.sender i).ray (p.reader j).ray :=
  ⟨p.quiet (by simp), p.later i.1.isLt _ _ _, p.later j.1.isLt _ _ _⟩

def gather (u : Edges N → ℂ) (i : Pin N) := ∑ j, u (i,j)

lemma gather_advance (P : ℕ) (q : ℂ) (x : State) (u : Edges N → ℂ) :
    advance P q (fun e => p.sender e.1) x u =
      advance P q p.sender x (gather u) := by
  simp only [advance, Fintype.sum_prod_type, gather, Finset.sum_smul]

lemma gather_readout (P : ℕ) (q : ℂ) (x : State) (u : Edges N → ℂ) :
    readout P q (fun e => p.sender e.1) x u =
      readout P q p.sender x (gather u) := by
  funext b
  simp only [readout, Fintype.sum_prod_type, gather, Finset.mul_sum]

lemma charted (hn : 0 < n) (hs : p.Short n N)
    (good : ∀ q, Disk (N*p.len) q → ∀ x u, p.Live n N q x u → x = 0 ∧ u = 0) :
    ∃ (v : Edges N → Trip), ∃ f, Charted (N*p.len) v f := by
  obtain ⟨v,sl,a,c⟩ := p.slate hs (src n) Prod.fst (fun e => (allows_src n e).1) (short_src hn)
  refine ⟨v, fun e => p.wire n e.1 e.2, sl, ?_, ?_⟩
  · intro i j; rw [c,a]; exact p.endpoints ..
  intro q hq x u st feed
  simp only [a, c, gather_advance, gather_readout] at st feed
  let y := fun j : Pin N => readout (N*p.len) q p.sender x (gather u) (p.reader j)
  have f (i j) : u (i,j) = p.wire n i j * y j := by
    rw [feed]
    change p.wire n i j * y (src n (i,j)) = _
    rw [src]
    split
    · rfl
    next h =>
      rw [p.wire_zero (show ¬Allows n i j from h)]
      simp
  have r : p.rule n (gather u) = y :=
    p.wire_rule n _ _ (fun i => Finset.sum_congr rfl fun j _ => f i j)
  obtain ⟨hx,hu⟩ := good q hq x (gather u) ⟨st, congrFun r.symm⟩
  have z : y = 0 := by rw [← r, hu, map_zero]
  refine ⟨hx, funext fun ⟨i,j⟩ => ?_⟩
  rw [f, z, Pi.zero_apply, mul_zero, Pi.zero_apply]

end Pilot

/-- Arbitrarily large final repetition, with wire templates implementing
a stabilization by ideal signed, delayed feedback. -/
theorem design_ideal [OK] [Node.Theory] :
    ∃ᶠ P in atTop, ∃ (E : Type) (_ : Fintype E) (v : E → Trip) (f : E → ℝ), Charted P v f := by
  obtain ⟨p⟩ := pilot_exists
  obtain ⟨n,hn,no⟩ := ((eventually_gt_atTop 0).and p.no_feedback).exists
  have lim : Tendsto (fun m => n*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left _ hn) tendsto_id
  have lim' : Tendsto (fun m => n*m*p.len) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right _ p.pos) lim
  refine lim'.frequently ((lim.eventually ((eventually_gt_atTop 0).and
    (p.short n))).frequently.mono ?_)
  rintro m ⟨hm,hs⟩
  exact ⟨_, _, p.charted hn hs (no _ hm (dvd_mul_right ..))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Design
