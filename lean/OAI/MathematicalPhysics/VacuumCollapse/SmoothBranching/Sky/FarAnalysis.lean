module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compactification at the remote end

For exponentially decaying fields, changing `t = r - r⁻¹`
reduces a question at minus infinity to one at zero, without
loss of regularity. This can be used for the angular flow on
the conformal boundary: when the shift and its derivatives decay
exponentially, even after the weight dt/dr the compactified ODE
is regular right through zero.

* `compactify_cd_zero`: regularity at zero.
* `compactify_tends_zero`: corresponding jet convergence for families.

The proof is by induction with an arbitrary polynomial weight.
At zero, exponential decay gives the first derivative directly;
the general derivative formula is arranged to hold there too.
It is a sum of terms of the same form up to fixed linear maps,
so the induction iterates without estimating compositions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky

set_option autoImplicit false

open scoped FastInstances FastInstances.Normed

noncomputable section

open Function Filter
open scoped Topology

open SmoothBranching.Extensions

universe u

@[expose] public def unpackTime (r : ℝ) := r - r⁻¹

public theorem unpackTime_tendsto : Tendsto unpackTime (𝓝[>] 0) atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (1 - b))] with r hr hi
  exact (sub_le_sub_left hi r).trans (by linarith only [hr.2])

@[expose] public section

def packTime (t : ℝ) := (t + √(t ^ 2 + 4)) / 2

theorem packTime_pos (t : ℝ) : 0 < packTime t := by
  have : |t| < √(t ^ 2 + 4) := by
    rw [Real.lt_sqrt (abs_nonneg t), sq_abs]
    linarith
  exact half_pos (by linarith [neg_abs_le t])

theorem unpackTime_packTime (t : ℝ) : unpackTime (packTime t) = t := by
  rw [unpackTime, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← one_div,
    eq_div_iff (packTime_pos t).ne']
  unfold packTime
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + 4)]

theorem strictMonoOn_unpackTime : StrictMonoOn unpackTime (Set.Ioi 0) :=
  fun _ hx _ _ hxy => sub_lt_sub hxy (inv_strictAnti₀ hx hxy)

theorem packTime_unpackTime {r : ℝ} (hr : 0 < r) : packTime (unpackTime r) = r :=
  strictMonoOn_unpackTime.injOn (packTime_pos _) hr (unpackTime_packTime _)

theorem strictMono_packTime : StrictMono packTime := by
  intro x y h
  rw [← strictMonoOn_unpackTime.lt_iff_lt (packTime_pos x) (packTime_pos y),
    unpackTime_packTime, unpackTime_packTime]
  exact h

theorem contDiff_packTime {k} : ContDiff ℝ k packTime :=
  (contDiff_id.add (((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun t => by dsimp; positivity))).div_const 2

theorem contDiffAt_unpackTime {r : ℝ} (hr : 0 < r) {k} : ContDiffAt ℝ k unpackTime r :=
  contDiffAt_id.sub (contDiffAt_id.inv hr.ne')

theorem deriv_unpackTime {r : ℝ} (hr : 0 < r) : HasDerivAt unpackTime (1 + r⁻¹ ^ 2) r := by
  rw [inv_pow, ← sub_neg_eq_add]
  exact (hasDerivAt_id' r).sub (hasDerivAt_inv hr.ne')

theorem deriv_packTime_mul (t : ℝ) : deriv packTime t * (1 + (packTime t)⁻¹ ^ 2) = 1 := by
  have h := (deriv_unpackTime (packTime_pos t)).comp t
    ((contDiff_packTime.differentiable one_ne_zero t).hasDerivAt)
  rw [show unpackTime ∘ packTime = id from funext unpackTime_packTime] at h
  rw [mul_comm]
  exact h.unique (hasDerivAt_id _)

end

/-- Freeze off a compactified remote end, with weight. -/
@[expose] public def compactify {E F : Type*} [Zero F] [SMul ℝ F]
    (a : ℕ) (f : ℝ × E → F) (p : ℝ × E) : F :=
  if 0 < p.1 then p.1⁻¹ ^ a • f (unpackTime p.1, p.2) else 0

variable {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem deriv_weight (a : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => x⁻¹ ^ a) (-(a : ℝ) * r⁻¹ ^ (a + 1)) r := by
  have aux : -(a : ℤ) - 1 = -(↑(a + 1 : ℕ) : ℤ) := by omega
  simpa only [aux, zpow_neg, zpow_natCast, inv_pow, Int.cast_neg, Int.cast_natCast] using
    hasDerivAt_zpow (-(a : ℤ)) r (.inl hr)

open ContinuousLinearMap

private def pr1 : ℝ × E →L[ℝ] ℝ × E := (fst ℝ ℝ E).prod 0

private def back (p : ℝ × E) : ℝ × E := (unpackTime p.1, p.2)

private theorem deriv_back {p : ℝ × E} (hp : p.1 ≠ 0) :
    HasFDerivAt back (p.1⁻¹ ^ 2 • pr1 + ContinuousLinearMap.id ℝ _) p := by
  have h := (hasDerivAt_inv hp).comp_hasFDerivAt (𝕜 := ℝ) (f := Prod.fst) p hasFDerivAt_fst
  refine ((hasFDerivAt_fst.sub h).prodMk hasFDerivAt_snd).congr_fderiv ?_
  apply DFunLike.ext
  intro v
  simp only [neg_smul, sub_neg_eq_add, inv_pow]
  change (v.1 + (p.1 ^ 2)⁻¹ * v.1, v.2) =
    ((p.1 ^ 2)⁻¹ * v.1 + v.1, (p.1 ^ 2)⁻¹ • (0 : E) + v.2)
  rw [add_comm, smul_zero, zero_add]

variable (a : ℕ) {f : ℝ × E → F} {p : ℝ × E}

private def candidate (f : ℝ × E → F) (p : ℝ × E) : ℝ × E →L[ℝ] F :=
  (compactify (a + 2) (fderiv ℝ f) p).comp pr1 +
  compactify a (fderiv ℝ f) p +
  (fst ℝ ℝ E).smulRight (-(a : ℝ) • compactify (a + 1) f p)

private theorem deriv_pos (hp : 0 < p.1) (hf : DifferentiableAt ℝ f (back p)) :
    HasFDerivAt (compactify a f) (candidate a f p) p := by
  have h := (deriv_weight a hp.ne').comp_hasFDerivAt
    (𝕜 := ℝ) (f := Prod.fst) p hasFDerivAt_fst
  have g := h.smul (hf.hasFDerivAt.comp p (deriv_back hp.ne'))
  refine (g.congr_fderiv (g' := candidate a f p) ?_).congr_of_eventuallyEq ?eq
  case eq =>
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with q hq
    exact ite_eq_left hq
  simp only [candidate, compactify, ite_eq_left hp, Function.comp_apply,
    comp_add, comp_smul, smul_comp, pow_add, mul_smul, smul_add, back]
  congr 1
  apply DFunLike.ext
  intro v
  simp only [smulRight_apply, smul_apply, smul_eq_mul, smul_smul]
  rw [mul_comm _ ((fst ℝ ℝ E) v)]

private theorem tiny {b c : ℝ} (hb : 0 < b) (C : ℝ) (hc : 0 < c) :
    ∀ᶠ r : ℝ in 𝓝 0, 0 < r →
      r⁻¹ ^ a * (C * Real.exp (b * (r - r⁻¹))) ≤ c := by
  have he : Tendsto (fun r => Real.exp (b * r)) (𝓝[>] 0) (𝓝 (Real.exp (b * 0))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul b)).rexp
  have h := (he.const_mul C).mul
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb).comp tendsto_inv_nhdsGT_zero)
  simp only [Real.rpow_natCast, mul_zero] at h
  apply (eventually_nhdsWithin_iff (s := Set.Ioi 0)).mp
  refine (h.eventually (ge_mem_nhds hc)).mono fun r hr => ?_
  rw [mul_sub, sub_eq_add_neg, ← neg_mul, Real.exp_add,
    show ∀ u v w : ℝ, u * (C * (v * w)) = C * v * (u * w) from by intros; ring]
  exact hr

variable {b C : ℝ}

private theorem deriv_nonpos (hp : ¬0 < p.1) (hb : 0 < b)
    (hf : ∀ᶠ q in 𝓝 p, 0 < q.1 →
      ‖f (back q)‖ ≤ C * Real.exp (b * (back q).1)) :
    HasFDerivAt (compactify a f) (candidate a f p) p := by
  have : candidate a f p = 0 := by simp [candidate, compactify, hp]
  rw [this]
  rcases (not_lt.mp hp).lt_or_eq with hp' | hp'
  · refine (hasFDerivAt_const 0 p).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hp')] with q hq
    exact ite_eq_right (not_lt_of_ge hq.le)
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  have ht := tiny (a + 1) hb C hc
  -- pull this estimate back by the first projection near p
  have hs : Tendsto Prod.fst (𝓝 p) (𝓝 0) := hp' ▸ continuousAt_fst.tendsto
  filter_upwards [hs.eventually ht, hf] with q htq hfq
  simp only [zero_apply, sub_zero, compactify, ite_eq_right hp]
  split_ifs with hq
  · have hpos : 0 < q.1⁻¹ := inv_pos.mpr hq
    have hnorm : q.1 ≤ ‖q - p‖ := calc
      _ = ‖(q - p).1‖ := by rw [Prod.fst_sub, hp', sub_zero, Real.norm_of_nonneg hq.le]
      _ ≤ _ := le_max_left _ _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hpos.le _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hnorm hc.le)
    rw [← div_le_iff₀ hq, div_eq_inv_mul, ← mul_assoc, ← pow_succ']
    exact (mul_le_mul_of_nonneg_left (hfq hq) (pow_nonneg hpos.le _)).trans (htq hq)
  · exact (norm_zero.le).trans (mul_nonneg hc.le (norm_nonneg _))

variable {ι : Type*} {l : Filter ι}

section Ops

variable {X Y Z : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : X} {g h : ι → X → Y} {n : ℕ}

private theorem zero_add_zero (hg : TendsCAt n l g (fun _ => 0) x)
    (hh : TendsCAt n l h (fun _ => 0) x) :
    TendsCAt n l (fun i y => g i y + h i y) (fun _ => 0) x := by
  rw [show (fun _ : X => (0 : Y)) = fun _ => 0 + 0 by simp only [add_zero]]
  exact (hg.prodMk hh).andThen (contDiffAt_fst.add contDiffAt_snd).tendsCAt

private theorem map_zero_to_zero (k : Y → Z) (hg : TendsCAt n l g (fun _ => 0) x)
    (hk : ContDiffAt ℝ n k 0) (hk0 : k 0 = 0) :
    TendsCAt n l (fun i y => k (g i y)) (fun _ => 0) x := by
  rw [← hk0]
  exact hg.andThen hk.tendsCAt

private theorem precomp {d : ι → X → X →L[ℝ] Y}
    (hd : TendsCAt n l d (fun _ => 0) x) (p : X →L[ℝ] X) :
    TendsCAt n l (fun i y => (d i y).comp p) (fun _ => 0) x :=
  map_zero_to_zero (fun d : X →L[ℝ] Y => d.comp p) hd
    (contDiffAt_id.clm_comp contDiffAt_const) rfl

private theorem pure_test {f f₀ : X → Y}
    (h : TendsCAt n (pure ()) (fun _ => f) f₀ x) :
    ContDiffAt ℝ n f x ∧
      ∀ k : ℕ, (k : WithTop ℕ∞) ≤ n →
        iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f₀ x := by
  have ht : Tendsto (fun _ => ((), x)) (pure ()) (pure () ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine ⟨ht.eventually (h.eventually_contDiffAt le_rfl (by simp)), fun k hk => ?_⟩
  exact tendsto_nhds_unique tendsto_const_nhds ((h.tendsto_jet k hk).comp ht)

end Ops

private theorem cont_pos (hp : 0 < p.1) (hf : ContinuousAt f (back p)) :
    ContinuousAt (compactify a f) p := by
  have h := hf.comp (deriv_back hp.ne').continuousAt
  have g := ((continuousAt_fst (p := p)).inv₀ hp.ne').pow a
  refine (g.smul h).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with q hq
  exact ite_eq_left hq

variable {x : E} {n : ℕ}

/-- Exponential bound on the jets after zooming back. -/
private def Controlled (b C : ℝ) (n : ℕ) (l : Filter ι) (g : ι → ℝ × E → F)
    (x : E) : Prop :=
  ∀ᶠ z in l ×ˢ 𝓝 ((0 : ℝ), x), 0 < z.2.1 →
    ContDiffAt ℝ n (g z.1) (back z.2) ∧
    jnorm n (g z.1) (back z.2) ≤ C * Real.exp (b * (back z.2).1)

variable {g : ι → ℝ × E → F}

private theorem Controlled.bound (h : Controlled b C n l g x) :
    ∀ᶠ z in l ×ˢ 𝓝 ((0 : ℝ), x), 0 < z.2.1 →
      ‖g z.1 (back z.2)‖ ≤ C * Real.exp (b * (back z.2).1) :=
  h.mono fun _ hz hp => (norm_le_jnorm n _ _).trans (hz hp).2

private theorem Controlled.tendsto (hb : 0 < b) (h : Controlled b C n l g x) :
    Tendsto (fun z => compactify a (g z.1) z.2) (l ×ˢ 𝓝 ((0 : ℝ), x)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun c hc => ?_
  have ht := tiny a hb C (half_pos hc)
  have hs : Tendsto (fun z => z.2.1) (l ×ˢ 𝓝 ((0 : ℝ), x)) (𝓝 0) :=
    (continuousAt_fst (p := (0, x))).tendsto.comp tendsto_snd
  filter_upwards [h.bound, hs.eventually ht] with z hz ht
  rw [dist_zero_right, compactify]
  split_ifs with hp
  · have hw := pow_nonneg (inv_pos.mpr hp).le a
    rw [norm_smul, Real.norm_of_nonneg hw]
    exact ((mul_le_mul_of_nonneg_left (hz hp) hw).trans (ht hp)).trans_lt (half_lt_self hc)
  · exact norm_zero.trans_lt hc

private theorem controlled_tends_zero (hb : 0 < b) (h : Controlled b C n l g x) :
    TendsCAt n l (fun i => compactify a (g i)) (fun _ => 0) (0, x) := by
  induction n generalizing F a with
  | zero =>
    rw [Nat.cast_zero]
    refine .zero (h.tendsto a hb) ?_ (.of_forall fun _ => continuousAt_const)
    filter_upwards [h, h.bound.eventually_snd] with z hz h'z
    by_cases hp : 0 < z.2.1
    · exact cont_pos a hp (hz hp).1.continuousAt
    · exact (deriv_nonpos a hp hb h'z).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ]
    refine .succ_of_hasFDerivAt (g := fun i => candidate a (g i)) (g₀ := fun _ => 0)
      (h.tendsto a hb) ?_ (.of_forall fun _ => hasFDerivAt_const _ _) ?_
    · filter_upwards [h, h.bound.eventually_snd] with z hz h'z
      by_cases hp : 0 < z.2.1
      · exact deriv_pos a hp ((hz hp).1.differentiableAt (by simp))
      · exact deriv_nonpos a hp hb h'z
    have hf : Controlled b C n l g x :=
      h.mono fun _ hz hp => ⟨(hz hp).1.of_le (Nat.cast_le.mpr (Nat.le_succ n)),
        (jnorm_mono (Nat.le_succ n)).trans (hz hp).2⟩
    have hd : Controlled b C n l (fun i => fderiv ℝ (g i)) x :=
      h.mono fun _ hz hp => ⟨(hz hp).1.fderiv_right (by rw [Nat.cast_succ]),
        jnorm_fderiv_le.trans (hz hp).2⟩
    unfold candidate
    refine zero_add_zero (zero_add_zero (precomp (ih (a + 2) hd) pr1)
      (ih a hd)) ?_
    exact map_zero_to_zero (fun v : F => (fst ℝ ℝ E).smulRight (-(a : ℝ) • v))
      (ih (a + 1) hf) (contDiffAt_const.smulRight (contDiffAt_const.smul contDiffAt_id)) (by simp)

/-- Under a local exponential bound on the jets, the weighted compactifications
pass the test for Cⁿ convergence to zero at the remote end. (At the test point
the limiting jets vanish; this says nothing about convergence at positive r.) -/
public theorem compactify_tends_flat (hb : 0 < b)
    (h : ∀ᶠ z in l ×ˢ (atBot ×ˢ 𝓝 x),
      ContDiffAt ℝ n (g z.1) z.2 ∧
      jnorm n (g z.1) z.2 ≤ C * Real.exp (b * z.2.1)) :
    TendsCAt n l (fun i => compactify a (g i)) (fun _ => 0) (0, x) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp h
  let s : Set (ℝ × E) := {z | 0 < z.1}
  let w := ((0 : ℝ), x)
  have hr : Tendsto Prod.fst (𝓝[s] w) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_fst (p := w)).continuousWithinAt,
      self_mem_nhdsWithin⟩
  have hg : Tendsto back (𝓝[s] w) (atBot ×ˢ 𝓝 x) := by
    exact (unpackTime_tendsto.comp hr).prodMk (continuousAt_snd (p := w)).continuousWithinAt
  refine controlled_tends_zero (C := C) a hb (eventually_prod_iff.mpr ?_)
  exact ⟨A, hA, _, eventually_nhdsWithin_iff.mp (hg.eventually hB),
    fun {_} hA {_} hB hp => hAB hA (hB hp)⟩

private theorem compactify_flat_fixed (hb : 0 < b)
    (h : ∀ᶠ z in atBot ×ˢ 𝓝 x,
      ContDiffAt ℝ n f z ∧ jnorm n f z ≤ C * Real.exp (b * z.1)) :
    ContDiffAt ℝ n (compactify a f) (0, x) ∧
      ∀ k : ℕ, (k : WithTop ℕ∞) ≤ n →
        iteratedFDeriv ℝ k (compactify a f) (0, x) =
          iteratedFDeriv ℝ k (fun _ => 0) (0, x) := by
  exact pure_test (compactify_tends_flat a hb (tendsto_snd.eventually h))

/-- Regularity at the compactified end, with arbitrary nonnegative integer weight. -/
public theorem compactify_cd_zero (hb : 0 < b)
    (h : ∀ᶠ z in atBot ×ˢ 𝓝 x,
      ContDiffAt ℝ n f z ∧ jnorm n f z ≤ C * Real.exp (b * z.1)) :
    ContDiffAt ℝ n (compactify a f) (0, x) :=
  (compactify_flat_fixed a hb h).1

/-- The convergence test at the compactified end requires no convergence hypothesis,
only uniform exponential bounds. -/
public theorem compactify_tends_zero {C₀ : ℝ} (hb : 0 < b)
    (hf : ∀ᶠ z in atBot ×ˢ 𝓝 x,
      ContDiffAt ℝ n f z ∧ jnorm n f z ≤ C₀ * Real.exp (b * z.1))
    (hg : ∀ᶠ z in l ×ˢ (atBot ×ˢ 𝓝 x),
      ContDiffAt ℝ n (g z.1) z.2 ∧
      jnorm n (g z.1) z.2 ≤ C * Real.exp (b * z.2.1)) :
    TendsCAt n l (fun i => compactify a (g i)) (compactify a f) (0, x) := by
  obtain ⟨h₁, h₂⟩ := compactify_flat_fixed a hb hf
  have h₃ := compactify_tends_flat a hb hg
  refine ⟨h₁, h₃.eventually_contDiffAt, fun k hk => ?_⟩
  rw [h₂ k hk]
  exact h₃.tendsto_jet k hk

public theorem compactify_tends_pos (hp : 0 < p.1)
    (h : TendsCAt n l g f (unpackTime p.1, p.2)) :
    TendsCAt n l (fun i => compactify a (g i)) (compactify a f) p := by
  have hi : ContDiffAt ℝ n (fun p : ℝ × E => p.1⁻¹) p :=
    contDiffAt_fst.inv hp.ne'
  have hb : ContDiffAt ℝ n back p :=
    (contDiffAt_fst.sub hi).prodMk contDiffAt_snd
  have hbg := hb.tendsCAt.andThen h
  have ht := (((hi.pow a).tendsCAt).prodMk hbg).andThen
    (contDiffAt_fst.smul contDiffAt_snd).tendsCAt
  have he := (continuousAt_fst (p := p)).eventually (lt_mem_nhds hp)
  refine ht.congr ((tendsto_snd.eventually he).mono fun _ hz => ?_)
    (he.mono fun _ hz => ?_)
  · exact (ite_eq_left hz).symm
  · exact (ite_eq_left hz).symm

public theorem compactify_cd_pos (hp : 0 < p.1)
    (h : ContDiffAt ℝ n f (unpackTime p.1, p.2)) :
    ContDiffAt ℝ n (compactify a f) p :=
  (compactify_tends_pos (l := pure ()) a hp h.tendsCAt).contDiffAt

end

/-!
# Traces with integrable normal derivative

We use a square-root bound in the normal direction and an ordinary jet bound
in tangential directions. This gives convergence to the trace in tangential
C^k, sacrificing just one tangential derivative.
-/

noncomputable section

open Set Filter Topology

variable {X F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem pair_est {f : ℝ → F} {r C : ℝ}
    (hf : ∀ y ∈ Ioc 0 r, DifferentiableAt ℝ f y ∧ √y * ‖deriv f y‖ ≤ C)
    {x y : ℝ} (hx : x ∈ Ioc 0 r) (hy : y ∈ Ioc 0 r) :
    ‖f y - f x‖ ≤ 2 * C * ‖√y - √x‖ := by
  let g := f ∘ fun t => t ^ 2
  have hr : 0 < r := hx.1.trans_le hx.2
  have hg (t) (ht : t ∈ Ioc 0 √r) :
      DifferentiableAt ℝ g t ∧ ‖deriv g t‖ ≤ 2 * C := by
    have ht2 : t ^ 2 ∈ Ioc 0 r := ⟨pow_pos ht.1 _,
      (pow_le_pow_left₀ ht.1.le ht.2 2).trans_eq (Real.sq_sqrt hr.le)⟩
    obtain ⟨hm, hb⟩ := hf _ ht2
    rw [Real.sqrt_sq ht.1.le] at hb
    have hd : HasDerivAt g ((2 * t) • deriv f (t ^ 2)) t :=
      hm.hasDerivAt.scomp (h := fun t => t ^ 2) t (by simpa using hasDerivAt_pow 2 t)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two ht.1.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left hb zero_le_two
  have mem {z} (hz : z ∈ Ioc 0 r) : √z ∈ Ioc 0 √r :=
    ⟨Real.sqrt_pos.mpr hz.1, Real.sqrt_le_sqrt hz.2⟩
  simpa only [g, Function.comp_apply, Real.sq_sqrt hx.1.le, Real.sq_sqrt hy.1.le] using
    (convex_Ioc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2) (mem hx) (mem hy)

private theorem pair_decay (C : ℝ) :
    Tendsto (fun z => 2 * C * ‖√z.1 - √z.2‖)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (√0)) :=
    Real.continuous_sqrt.continuousAt.continuousWithinAt
  simpa only [Function.comp_apply, sub_self, norm_zero, mul_zero] using
    (((hs.comp tendsto_fst).sub (hs.comp tendsto_snd)).norm.const_mul (2 * C))

private theorem endpoint [CompleteSpace F] {f : ℝ → F} {C : ℝ}
    (hf : ∀ᶠ y in 𝓝[>] 0, DifferentiableAt ℝ f y ∧ √y * ‖deriv f y‖ ≤ C) :
    Tendsto f (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) f)) := by
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hf
  let l := 𝓝[>] (0 : ℝ)
  have he : ∀ᶠ x in l, x ∈ Ioc 0 r := Ioc_mem_nhdsGT hr
  suffices Cauchy (map f l) from this.le_nhds_lim
  refine cauchy_map_iff.mpr ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (pair_decay C)
  filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually he] with z h1 h2
  exact (dist_eq_norm ..).le.trans (pair_est (fun _ hy => h hy) h2 h1)

/-!
## First-derivative bounds through a trace

`HalfAt` packages bounds locally at a hypersurface. Normal derivatives cost
(optionally) an inverse square root; tangential derivatives are bounded.
This is convenient for proving edge estimates after straightening coordinates.
-/

@[expose] public section

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def scale (sing : Bool) (r : ℝ) : ℝ := if sing then √|r| else 1

def cost (sing : Bool) (s : E →L[ℝ] ℝ) (y v : E) : ℝ :=
  ‖v‖ + |s v| / scale sing (s y)

/-- Continuous at a point; locally differentiable off `s = 0`, with derivative
bounded according to `cost`. -/
structure HalfAt (sing : Bool) (s : E →L[ℝ] ℝ) (f : E → F) (x : E) : Prop where
  cont : ContinuousAt f x
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, s y ≠ 0 →
    DifferentiableAt ℝ f y ∧ ∀ v, ‖fderiv ℝ f y v‖ ≤ C * cost sing s y v

namespace HalfAt

variable {sing : Bool} {s : E →L[ℝ] ℝ} {f : E → F} {x : E}

theorem scale_pos {r : ℝ} (hr : r ≠ 0) : 0 < scale sing r := by
  cases sing
  · exact zero_lt_one
  · exact Real.sqrt_pos.mpr (abs_pos.mpr hr)

theorem scale_nonneg (r : ℝ) : 0 ≤ scale sing r := by
  cases sing
  · exact zero_le_one
  · exact Real.sqrt_nonneg _

theorem norm_le_cost (y v) : ‖v‖ ≤ cost sing s y v :=
  le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (scale_nonneg _))

theorem cost_nonneg (y v) : 0 ≤ cost sing s y v :=
  (norm_nonneg _).trans (norm_le_cost y v)

theorem congr {g : E → F} (h : HalfAt sing s f x) (e : g =ᶠ[𝓝 x] f) :
    HalfAt sing s g x := by
  obtain ⟨C, hC, hf⟩ := h.bound
  refine ⟨h.cont.congr_of_eventuallyEq e, C, hC, ?_⟩
  filter_upwards [hf, e.eventuallyEq_nhds] with y hf e hy
  rw [e.fderiv_eq]
  exact ⟨(hf hy).1.congr_of_eventuallyEq e, (hf hy).2⟩

theorem prodMk {g : E → G} (hf : HalfAt sing s f x) (hg : HalfAt sing s g x) :
    HalfAt sing s (fun x => (f x, g x)) x := by
  refine ⟨hf.cont.prodMk_nhds hg.cont, ?_⟩
  obtain ⟨C, hC, hf'⟩ := hf.bound
  obtain ⟨D, _, hg'⟩ := hg.bound
  refine ⟨max C D, hC.trans (le_max_left ..), ?_⟩
  filter_upwards [hf', hg'] with y ha hb hy
  obtain ⟨ha, ha'⟩ := ha hy
  obtain ⟨hb, hb'⟩ := hb hy
  have d := ha.hasFDerivAt.prodMk hb.hasFDerivAt
  refine ⟨d.differentiableAt, fun v => ?_⟩
  rw [d.fderiv, max_mul_of_nonneg _ _ (cost_nonneg y v)]
  exact max_le_max (ha' v) (hb' v)

private theorem cd_bound (h : ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ C := by
  obtain ⟨C, hx⟩ := exists_gt ‖fderiv ℝ f x‖
  exact ⟨C, (norm_nonneg _).trans hx.le,
    ((h.eventually (by simp)).mono fun _ hy => hy.differentiableAt_one).and
      ((h.continuousAt_fderiv one_ne_zero).norm.eventually (ge_mem_nhds hx))⟩

theorem of_cd (h : ContDiffAt ℝ 1 f x) : HalfAt sing s f x := by
  obtain ⟨C, hC, hf⟩ := cd_bound h
  refine ⟨h.continuousAt, C, hC, hf.mono fun y hy _ => ⟨hy.1, fun v => ?_⟩⟩
  exact ((fderiv ℝ f y).le_opNorm v).trans
    (mul_le_mul hy.2 (norm_le_cost y v) (norm_nonneg _) hC)

@[elab_without_expected_type]
theorem post {g : F → G} (hf : HalfAt sing s f x) (hg : ContDiffAt ℝ 1 g (f x)) :
    HalfAt sing s (g ∘ f) x := by
  obtain ⟨C, hC, hf'⟩ := hf.bound
  obtain ⟨D, hD, hg'⟩ := cd_bound hg
  refine ⟨hg.continuousAt.comp hf.cont, D * C, mul_nonneg hD hC, ?_⟩
  filter_upwards [hf', hf.cont.eventually hg'] with y ha hb hy
  obtain ⟨ha, ha'⟩ := ha hy
  refine ⟨hb.1.comp y ha, fun v => ?_⟩
  rw [fderiv_comp _ hb.1 ha, ContinuousLinearMap.comp_apply, mul_assoc]
  exact ((fderiv ℝ g (f y)).le_opNorm _).trans
    (mul_le_mul hb.2 (ha' v) (norm_nonneg _) hD)

theorem scale_le_one {r : ℝ} (hr : |r| ≤ 1) : scale sing r ≤ 1 := by
  cases sing
  · exact le_rfl
  · exact (Real.sqrt_le_sqrt hr).trans_eq Real.sqrt_one

theorem abs_le_scale {r : ℝ} (hr : |r| ≤ 1) : |r| ≤ scale sing r := by
  cases sing
  · exact hr
  · rw [show scale true r = √|r| from rfl]
    exact (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr
      ((sq _).le.trans (mul_le_of_le_one_right (abs_nonneg _) hr))

private theorem cost_normal {r z w d n A : ℝ}
    (hr : r ≠ 0) (hr' : |r| ≤ 1)
    (hz : z ≠ 0) (hz' : |z| ≤ A) (hd : |d| ≤ A * n) :
    |z * w + d * r| / scale sing (z * r) ≤
      (A / scale sing z) * (n + |w| / scale sing r) := by
  have mul : scale sing (z * r) = scale sing z * scale sing r := by
    cases sing
    · exact (one_mul _).symm
    · simp only [scale, ↓reduceIte, abs_mul, Real.sqrt_mul (abs_nonneg z)]
  have sz := scale_pos (sing := sing) hz
  have sr := scale_pos (sing := sing) hr
  rw [mul, div_le_iff₀ (mul_pos sz sr)]
  refine le_trans (b := A * |w| + (A * n) * scale sing r) ?_ (le_of_eq ?_)
  · exact (abs_add_le ..).trans (add_le_add
      ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_right hz' (abs_nonneg _)))
      ((abs_mul ..).le.trans (mul_le_mul hd (abs_le_scale hr') (abs_nonneg _)
        ((abs_nonneg _).trans hd))))
  · field_simp
    ring

variable {t : F →L[ℝ] ℝ} {ρ : E → ℝ}

private theorem pre_cost (hf : ContDiffAt ℝ 1 f x) (hx : s x = 0)
    (hρ : ContDiffAt ℝ 1 ρ x) (hρ0 : ρ x ≠ 0)
    (e : t ∘ f =ᶠ[𝓝 x] fun y => ρ y * s y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 x, s y ≠ 0 →
      t (f y) ≠ 0 ∧ ∀ v,
      cost sing t (f y) (fderiv ℝ f y v) ≤ B * cost sing s y v := by
  obtain ⟨C, hC, hfc⟩ := cd_bound hf
  obtain ⟨D, hD, hρd⟩ := cd_bound hρ
  obtain ⟨A, hA⟩ := exists_gt (max D |ρ x|)
  obtain ⟨hAD, hAx⟩ := max_lt_iff.mp hA
  have cs : ContinuousAt (fun y => A / scale sing (ρ y)) x := by
    refine continuousAt_const.div ?_ (scale_pos hρ0).ne'
    cases sing
    · exact continuousAt_const
    · exact hρ.continuousAt.abs.sqrt
  obtain ⟨B, hB⟩ := exists_gt (A / scale sing (ρ x))
  have hB0 := (div_nonneg (hD.trans hAD.le) (scale_nonneg _)).trans hB.le
  have hx' : |s x| < 1 := by rw [hx, abs_zero]; exact zero_lt_one
  refine ⟨C + B, add_nonneg hC hB0, ?_⟩
  filter_upwards [hfc, hρd, hρ.continuousAt.abs.eventually (ge_mem_nhds hAx),
    hρ.continuousAt.eventually_ne hρ0, cs.eventually (ge_mem_nhds hB),
    s.continuous.continuousAt.abs.eventually (ge_mem_nhds hx'),
    e.eventuallyEq_nhds] with y hf hd hb hz hc hs e hy
  have eq : t (f y) = ρ y * s y := e.eq_of_nhds
  refine ⟨eq.symm ▸ mul_ne_zero hz hy, fun v => ?_⟩
  unfold cost
  rw [add_mul]
  refine add_le_add (((fderiv ℝ f y).le_opNorm v).trans
    (mul_le_mul hf.2 (norm_le_cost y v) (norm_nonneg _) hC)) ?_
  have der : t (fderiv ℝ f y v) = ρ y * s v + fderiv ℝ ρ y v * s y := by
    have he := (t.hasFDerivAt.comp y hf.1.hasFDerivAt).unique
      ((hd.1.hasFDerivAt.mul s.hasFDerivAt).congr_of_eventuallyEq e)
    rw [mul_comm (fderiv ℝ ρ y v)]
    exact DFunLike.congr_fun he v
  rw [eq, der]
  have hdv : |fderiv ℝ ρ y v| ≤ A * ‖v‖ :=
    ((fderiv ℝ ρ y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hd.2.trans hAD.le) (norm_nonneg _))
  exact (cost_normal hy hs hz hb hdv).trans
    (mul_le_mul_of_nonneg_right hc (cost_nonneg y v))

theorem pre {g : F → G} (hg : HalfAt sing t g (f x))
    (hf : ContDiffAt ℝ 1 f x) (hx : s x = 0)
    (hρ : ContDiffAt ℝ 1 ρ x) (hρ0 : ρ x ≠ 0)
    (e : t ∘ f =ᶠ[𝓝 x] fun y => ρ y * s y) :
    HalfAt sing s (g ∘ f) x := by
  obtain ⟨B, hB, hf'⟩ := pre_cost (sing := sing) hf hx hρ hρ0 e
  obtain ⟨C, hC, hg'⟩ := hg.bound
  refine ⟨hg.cont.comp hf.continuousAt, C * B, mul_nonneg hC hB, ?_⟩
  filter_upwards [hf', hf.eventually (by simp), hf.continuousAt.eventually hg']
    with y hb hf hc hy
  obtain ⟨hy', hb⟩ := hb hy
  obtain ⟨hd, hc⟩ := hc hy'
  have ha := hf.differentiableAt_one
  refine ⟨hd.comp y ha, fun v => ?_⟩
  rw [fderiv_comp _ hd ha, ContinuousLinearMap.comp_apply, mul_assoc]
  exact (hc _).trans (mul_le_mul_of_nonneg_left (hb v) hC)

end HalfAt

/-- Bounds at a point for taking a trace. -/
structure TraceBound (sing : Bool) (k : ℕ) (f : ℝ × X → F) (p : ℝ × X) (C : ℝ) : Prop where
  diff : DifferentiableAt ℝ f p
  cd : ContDiffAt ℝ (k + 1) (fun y => f (p.1, y)) p.2
  jet : jnorm (k + 1) (fun y => f (p.1, y)) p.2 ≤ C
  normal : scale sing p.1 * ‖fderiv ℝ f p (1, 0)‖ ≤ C

/-- Bounds for taking a trace from the positive side of a flat face. -/
def TraceData (sing : Bool) (k : ℕ) (f : ℝ × X → F) (x : X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in (𝓝[>] 0) ×ˢ 𝓝 x, TraceBound sing k f p C

/-- Trace from the positive side. -/
def tr (f : ℝ × X → F) (x : X) : F :=
  limUnder (𝓝[>] 0) fun y => f (y, x)

variable {sing : Bool} {k : ℕ} {f : ℝ × X → F} {x : X}

private theorem TraceBound.vertical {C y : ℝ} (h : TraceBound sing k f (y, x) C) (hy : y ≤ 1) :
    DifferentiableAt ℝ (fun y => f (y, x)) y ∧ √y * ‖deriv (fun y => f (y, x)) y‖ ≤ C := by
  have hd := h.diff.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_id' y).prodMk (hasDerivAt_const y x))
  refine ⟨hd.differentiableAt, ?_⟩
  change √y * ‖deriv (f ∘ fun y => (y, x)) y‖ ≤ C
  rw [hd.deriv]
  refine le_trans ?_ h.normal
  change √y * _ ≤ scale sing y * _
  gcongr
  cases sing
  · exact (Real.sqrt_le_sqrt hy).trans_eq Real.sqrt_one
  · exact Real.sqrt_le_sqrt (le_abs_self _)

namespace TraceData

theorem eventually (h : TraceData sing k f x) :
    ∀ᶠ x' in 𝓝 x, TraceData sing k f x' := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨A, hA, B, hB, h⟩ := eventually_prod_iff.mp h
  filter_upwards [eventually_eventually_nhds.mpr hB] with _ hB
  exact ⟨C, hC, eventually_prod_iff.mpr ⟨A, hA, B, hB, h⟩⟩

theorem tendsto [CompleteSpace F] (h : TraceData sing k f x) :
    Tendsto (fun y => f (y, x)) (𝓝[>] 0) (𝓝 (tr f x)) := by
  obtain ⟨C, _, h⟩ := h
  refine endpoint (C := C) ?_
  filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually h,
    Ioc_mem_nhdsGT zero_lt_one] with y hy hy'
  exact hy.vertical hy'.2

theorem tends [FiniteDimensional ℝ X] [FiniteDimensional ℝ F] (h : TraceData sing k f x) :
    TendsCAt k (𝓝[>] 0) (fun y x => f (y, x)) (tr f) x := by
  have he := h.eventually
  obtain ⟨C, _, h⟩ := h
  exact .ascoli_of_pointwise (B := C) (h.mono fun _ hp => ⟨hp.cd, hp.jet⟩)
    (he.mono fun _ hx => hx.tendsto)

local notation "fstL" => ContinuousLinearMap.fst ℝ ℝ X

private theorem cost_pos (h : TraceData sing k f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in (𝓝[>] 0) ×ˢ 𝓝 x,
      DifferentiableAt ℝ f p ∧
      ∀ v, ‖fderiv ℝ f p v‖ ≤ C * cost sing fstL p v := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, tendsto_fst.eventually self_mem_nhdsWithin] with p hp hy
  obtain ⟨hd, _, ht, hn⟩ := hp
  refine ⟨hd, fun v => ?_⟩
  have eq : (0, v.2) + v.1 • ((1 : ℝ), (0 : X)) = v := by simp
  conv_lhs => rw [← eq, map_add, map_smul]
  rw [cost, mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · have hder := (fderiv_le_jnorm (Nat.succ_pos k)).trans ht
    have hv : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
    have hl := ((fderiv ℝ (fun y => f (p.1, y)) p.2).le_opNorm v.2).trans
      (mul_le_mul hder hv (norm_nonneg _) hC)
    rw [fderiv_slice2 hd] at hl
    exact hl
  · have hs := HalfAt.scale_pos (sing := sing) (r := p.1)
      (ne_of_gt (show 0 < p.1 from hy))
    change _ ≤ C * (|v.1| / scale sing p.1)
    rw [norm_smul, ← mul_div_assoc, le_div_iff₀ hs, mul_assoc, mul_comm _ (scale sing p.1),
      mul_comm C]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

omit [NormedSpace ℝ X] in
private theorem right_nhds :
    (𝓝[>] 0) ×ˢ 𝓝 x = 𝓝[{p : ℝ × X | 0 < p.1}] (0, x) := by
  rw [← nhdsWithin_univ x, ← nhdsWithin_prod_eq]
  have : Ioi (0 : ℝ) ×ˢ (univ : Set X) = {p | 0 < p.1} :=
    ext fun _ => and_iff_left (mem_univ _)
  rw [this]

/-- Through-boundary first derivative estimates after adjoining a smooth negative side. -/
theorem half [FiniteDimensional ℝ X] [FiniteDimensional ℝ F]
    (h : TraceData sing k f x) {g kneg : ℝ × X → F}
    (hk : ContDiffAt ℝ 1 kneg (0, x))
    (hg : ∀ᶠ p in 𝓝 (0, x), g p = if 0 < p.1 then f p else kneg p)
    (hc : kneg (0, x) = tr f x) :
    HalfAt sing fstL g (0, x) := by
  let p := ((0 : ℝ), x)
  let s := {p : ℝ × X | 0 < p.1}
  have hp : g p = kneg p := hg.self_of_nhds.trans (ite_eq_right (lt_irrefl _))
  constructor
  · change Tendsto g (𝓝 p) (𝓝 (g p))
    rw [hp, ← nhdsWithin_univ p, ← union_compl_self s, nhdsWithin_union, tendsto_sup]
    constructor
    · have ht := h.tends.tendsto
      rw [right_nhds] at ht
      rw [show kneg p = tr f x from hc]
      refine ht.congr' (eventually_nhdsWithin_iff.mpr (hg.mono fun _ hq hy => ?_))
      exact (hq.trans (ite_eq_left hy)).symm
    · refine hk.continuousAt.continuousWithinAt.tendsto.congr'
        (eventually_nhdsWithin_iff.mpr (hg.mono fun _ hq hy => ?_))
      exact (hq.trans (ite_eq_right hy)).symm
  · obtain ⟨C, hC, hf⟩ := cost_pos h
    rw [right_nhds, eventually_nhdsWithin_iff] at hf
    obtain ⟨D, _, hk'⟩ := (HalfAt.of_cd (sing := sing) (s := fstL) hk).bound
    refine ⟨max C D, hC.trans (le_max_left ..), ?_⟩
    filter_upwards [eventually_eventually_nhds.mpr hg, hf, hk'] with q e hf hk hy
    change q.1 ≠ 0 at hy
    rcases hy.lt_or_gt with hy' | hy'
    · have eq : g =ᶠ[𝓝 q] kneg := by
        filter_upwards [e, continuousAt_fst.eventually (gt_mem_nhds hy')] with _ e hz
        exact e.trans (ite_eq_right hz.not_gt)
      rw [eq.fderiv_eq]
      exact ⟨(hk hy).1.congr_of_eventuallyEq eq, fun v => ((hk hy).2 v).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (HalfAt.cost_nonneg ..))⟩
    · have eq : g =ᶠ[𝓝 q] f := by
        filter_upwards [e, continuousAt_fst.eventually (lt_mem_nhds hy')] with _ e hz
        exact e.trans (ite_eq_left hz)
      rw [eq.fderiv_eq]
      exact ⟨(hf hy').1.congr_of_eventuallyEq eq, fun v => ((hf hy').2 v).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (HalfAt.cost_nonneg ..))⟩

/-! ### Stability in a family -/

variable {ι ρ : Type*} {l : Filter ι} {p : Filter ρ}

/-- A joint test limit and row-wise limits imply convergence of the row-wise limits. -/
private theorem tends_rows {g : ι → ρ → X → F} {gtr : ι → X → F} {g₀ : X → F}
    [p.NeBot] (h : TendsCAt k (l ×ˢ p) (fun z => g z.1 z.2) g₀ x)
    (ht : ∀ᶠ z in l ×ˢ 𝓝 x, TendsCAt k p (g z.1) (gtr z.1) z.2) :
    TendsCAt k l gtr g₀ x := by
  refine ⟨h.contDiffAt, fun hk _ => ht.mono fun _ hi => hi.contDiffAt.of_le hk, fun n hn => ?_⟩
  intro s hs
  obtain ⟨t, ht₀, htcl, hts⟩ := exists_mem_nhds_isClosed_subset hs
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp ((h.tendsto_jet n hn).eventually ht₀)
  obtain ⟨I, hI, R, hR, hIR⟩ := eventually_prod_iff.mp hA
  rw [mem_map]
  filter_upwards [ht, tendsto_fst.eventually hI, tendsto_snd.eventually hB] with z hz hi hx
  have hd := (hz.tendsto_jet n hn).comp (tendsto_id.prodMk tendsto_const_nhds)
  exact hts (htcl.mem_of_tendsto hd (hR.mono fun _ hr => hAB (hIR hi hr) hx))

private theorem pair_tendsto {g : ι → ℝ → F} {g₀ : ℝ → F} {C : ℝ} {v : F}
    (h : ∀ᶠ p in l ×ˢ (𝓝[>] 0), DifferentiableAt ℝ (g p.1) p.2 ∧
      √p.2 * ‖deriv (g p.1) p.2‖ ≤ C)
    (hc : ∀ᶠ y in 𝓝[>] 0, Tendsto (fun i => g i y) l (𝓝 (g₀ y)))
    (h₀ : Tendsto g₀ (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun p => g p.1 p.2) (l ×ˢ (𝓝[>] 0)) (𝓝 v) := by
  obtain ⟨I, hI, B, hB, hIB⟩ := eventually_prod_iff.mp h
  obtain ⟨r, hr, hrB⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hB
  have hmem : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioc 0 r := Ioc_mem_nhdsGT hr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨A, hA, D, hD, hAD⟩ := eventually_prod_iff.mp
    ((pair_decay C).eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨z, hz, hzD, hz₀, hzi⟩ := (hmem.and (hD.and
    ((Metric.tendsto_nhds.mp h₀ _ (half_pos hε)).and hc))).exists
  have hz' := hzi.eventually (Metric.isOpen_ball.mem_nhds hz₀)
  filter_upwards [tendsto_fst.eventually hI, tendsto_snd.eventually hA,
    tendsto_snd.eventually hmem, tendsto_fst.eventually hz'] with ⟨i, y⟩ hi hyA hy hiz
  have hlt : dist (g i y) (g i z) < ε / 2 :=
    (dist_eq_norm ..).trans_lt ((pair_est (fun _ w => hIB hi (hrB w)) hz hy).trans_lt
      (hAD hyA hzD))
  exact (dist_triangle ..).trans_lt ((add_lt_add hlt hiz).trans_eq (add_halves _))

/-- Uniform trace bounds + pointwise convergence inside give convergence of traces
in the *same* order as furnished by `tends`. -/
theorem tends_tr [FiniteDimensional ℝ X] [FiniteDimensional ℝ F]
    {g : ι → ℝ × X → F} {C : ℝ} (hf : TraceData sing k f x) (hC : 0 ≤ C)
    (h : ∀ᶠ p in l ×ˢ ((𝓝[>] 0) ×ˢ 𝓝 x), TraceBound sing k (g p.1) p.2 C)
    (hc : ∀ᶠ p in (𝓝[>] 0) ×ˢ 𝓝 x, Tendsto (fun i => g i p) l (𝓝 (f p))) :
    TendsCAt k l (fun i => tr (g i)) (tr f) x := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨hf.tends.contDiffAt, fun _ _ => by simp, fun _ _ => by simp⟩
  obtain ⟨I, hI, R, hR, hIR⟩ := eventually_prod_iff.mp h
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp (hR.and hc)
  have ht : ∀ᶠ z in l ×ˢ 𝓝 x, TraceData sing k (g z.1) z.2 := by
    refine eventually_prod_iff.mpr
      ⟨I, hI, _, eventually_eventually_nhds.mpr hB, fun {i} hi {w} hw => ?_⟩
    exact ⟨C, hC, eventually_prod_iff.mpr ⟨A, hA, B, hw, fun {_} ha {_} hb =>
      hIR hi (hAB ha hb).1⟩⟩
  let m := 𝓝[>] (0 : ℝ)
  refine tends_rows (p := m) (g := fun i y w => g i (y, w)) ?_
    (ht.mono fun _ hz => hz.tends)
  refine .ascoli_of_pointwise (B := C) ?_ ?_
  · have hassoc : Tendsto (fun p => (p.1.1, p.1.2, p.2)) ((l ×ˢ m) ×ˢ 𝓝 x)
        (l ×ˢ m ×ˢ 𝓝 x) :=
      (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd)
    exact (hassoc.eventually h).mono fun _ hz => ⟨hz.cd, hz.jet⟩
  filter_upwards [hf.eventually, hB] with w hw hwB
  refine pair_tendsto (C := C) (g := fun i y => g i (y, w)) ?_
    (hA.mono fun _ ha => (hAB ha hwB).2) hw.tendsto
  filter_upwards [tendsto_fst.eventually hI, tendsto_snd.eventually hA,
    tendsto_snd.eventually (Ioc_mem_nhdsGT zero_lt_one)] with z hi hy hy'
  exact (hIR hi (hAB hy hwB).1).vertical hy'.2

end TraceData

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky
