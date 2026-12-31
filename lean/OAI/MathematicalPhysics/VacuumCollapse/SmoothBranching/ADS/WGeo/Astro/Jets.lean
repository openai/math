module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Group.EvenFunction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Jet estimates for flows

Auxiliary analysis for finite type of shear (ADS §I, §Y).

* `segment_jets`: bootstrap bounds for jets of finite products
  from first derivative bounds along segments.
* `flow_jet`: continuous-time corollary.
* Scalar latitude flow `Y`. The `Calm` hypothesis protects against
  excessive growth, despite possible largeness of derivatives of the
  velocity. We give jet bounds including time as a parameter.
* Time-averages `J` under this flow. These will describe log radial
  energy gain in the axisymmetric model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open Filter Set
open scoped Topology ContDiff
open scoped Ultra.Grow
open Ultra FastInstances FastInstances.Normed

section Discrete

/-!
If we have a good first-derivative estimate for all segments and the step
increment is small in high derivatives, bound high derivatives of segments.
We bootstrap by differentiating the Hessian transfer formula.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {b : Budget}

public theorem telescope {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {i j k : Hy ℕ} {A : Hy ℝ} {F : Hy (ℕ → E → G)} {x : Hy E}
    (le : Ev (i ≤ j))
    (h : ∀ n : Hy ℕ, Ev (i ≤ n) → Ev (n < j) → JetAt b k A (F (n+1) - F n) x) :
    JetAt b k (((j-i : ℕ) : ℝ) * A) (F j - F i) x := by
  obtain ⟨C, bc, _, hC⟩ := jetAt_uniform b (fun n => i ≤ n ∧ n < j) (fun _ => k)
    (fun _ => A) (fun n => F (n+1) - F n) (fun _ => x) fun n hn =>
      h n (ev_and.mp hn).1 (ev_and.mp hn).2
  apply JetAt.of_bound (B := ((j-i : ℕ) : ℝ) * (C * |A|)) (by ugrow [bc])
  filter_upwards [le, hC] with l le hc
  have d n (hn : n ∈ Finset.Ico i j) := (hc n (Finset.mem_Ico.mp hn)).1
  rw [← Finset.sum_Ico_sub F le]
  refine ⟨?_, (jnorm_sum d).trans ?_⟩
  · simpa only [← Finset.sum_apply] using ContDiffAt.sum d
  · simpa using Finset.sum_le_card_nsmul _ _ _ fun (n : ℕ) (hn : n ∈ Finset.Ico i j) =>
      (hc n (Finset.mem_Ico.mp hn)).2

local notation "D" => fderiv ℝ

private theorem near_diff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp)]
    with y hy using hy.differentiableAt one_ne_zero

private theorem grad_comp {f g r : E → E} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (hr : r =ᶠ[𝓝 x] g ∘ f) :
    D r =ᶠ[𝓝 x] fun y => (D g (f y)).comp (D f y) := by
  refine hr.fderiv.trans ?_
  filter_upwards [near_diff hf, hf.continuousAt.eventually (near_diff hg)]
    with y hy hz using fderiv_comp y hz hy

private theorem hess_comp {f g r : E → E} {x : E} (v w : E)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (hr : r =ᶠ[𝓝 x] g ∘ f) :
    (fun y => D (D r) y v w) =ᶠ[𝓝 x] fun y =>
      D g (f y) (D (D f) y v w) + D (D g) (f y) (D f y v) (D f y w) := by
  filter_upwards [(grad_comp hf hg hr).fderiv (𝕜 := ℝ), near_diff hf, near_diff (hf.fderiv_right (by simp)),
    hf.continuousAt.eventually (near_diff (hg.fderiv_right (by simp)))]
    with y he hy hfy hgy
  have e := fderiv_clm_comp (hgy.comp y hy) hfy
  rw [fderiv_comp y hgy hy] at e
  rw [he]
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] E => L v w) e

-- Given f from the start to an intermediate time, g from
-- there to the end, propagate the Hessian of f linearly by g.
-- Thus the change from moving the intermediate time across
-- one step involves exactly the Hessian of that step.

private def propH (v w : E) (f g : E → E) (y : E) := D g (f y) (D (D f) y v w)

private theorem prop_delta {f g l r s : E → E} {x : E} (v w : E)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (hl : ContDiffAt ℝ ∞ l (r x))
    (hr : r =ᶠ[𝓝 x] g ∘ f) (hs : s =ᶠ[𝓝 (f x)] l ∘ g) :
    (propH v w r l - propH v w f s) =ᶠ[𝓝 x] fun y =>
      D l (r y) (D (D g) (f y) (D f y v) (D f y w)) := by
  rw [hr.eq_of_nhds] at hl
  have gs := grad_comp hg hl hs
  filter_upwards [hf.continuousAt.eventually gs, hess_comp v w hf hg hr, hr]
    with y es eh er
  rw [Pi.sub_apply, propH, propH, es, eh, er, sub_eq_iff_eq_add]
  rw [map_add, add_comm]
  rfl

private theorem prop_ends {f a b : E → E} {x : E} (v w : E)
    (hf : ContDiffAt ℝ ∞ f x) (ha : a =ᶠ[𝓝 x] id) (hb : b =ᶠ[𝓝 (f x)] id) :
    (fun y => D (D f) y v w) =ᶠ[𝓝 x] (propH v w f b - propH v w a f) := by
  filter_upwards [(ha.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ),
    hf.continuousAt.eventually (hb.fderiv (𝕜 := ℝ))]
    with y e d
  rw [Pi.sub_apply, propH, propH, e, d]
  have t : D (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E := funext fun _ => fderiv_id
  simp [t]

private theorem hess_diff {g : E → E} {x : E} (hg : ContDiffAt ℝ ∞ g x) :
    D (D g) =ᶠ[𝓝 x] D (D (g - id)) := by
  have : D (g - id) =ᶠ[𝓝 x] fun y => D g y - ContinuousLinearMap.id ℝ E := by
    filter_upwards [near_diff hg] with y hy
    rw [fderiv_sub hy differentiableAt_id, fderiv_id]
  refine EventuallyEq.trans ?_ this.fderiv.symm
  exact .of_forall fun y => (fderiv_sub_const _).symm

private theorem jet_of_der {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (E → G)} {x : Hy E} {k : ℕ}
    (sm : Ev (ContDiffAt ℝ ∞ f x)) (v : ‖f x‖ ≲[b] 1)
    (df : JetAt b k 1 (D f) x) : JetAt b (k+1) 1 f x :=
  df.of_hasFDerivAt v (sm.mono fun h => (near_diff h).mono fun _ g => g.hasFDerivAt)

variable [FiniteDimensional ℝ E]

public theorem jet_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Hy (X → E →L[ℝ] G)} {k : Hy ℕ} {A : Hy ℝ} {x : Hy X}
    (h : ∀ v : E, JetAt b k A (fun y => f y v) x) :
    JetAt b k A f x := by
  let B := Module.finBasis ℝ E
  let L i := ContinuousLinearMap.smulRightL ℝ E G (B.coord i).toContinuousLinearMap
  refine (JetAt.sum (s := Finset.univ) (f := fun i y => L i (f y (B i)))
    (fun i _ => (h (B i)).map (L i))).congr ?_
  refine .of_forall (.of_forall fun y => ContinuousLinearMap.ext fun v => ?_)
  rw [sum_apply]
  change f y v = ∑ i, B.repr v i • f y (B i)
  rw [show f y v = f y (∑ i, B.repr v i • B i) by rw [B.sum_repr]]
  simp only [map_sum, map_smul]

public theorem segment_jets {N : Hy ℕ} {H : Hy ℝ} (k : ℕ)
    (P : Hy E → Prop) (f : Hy (ℕ → ℕ → E → E))
    (seg : ∀ i j : Hy ℕ, Ev (i ≤ j) → Ev (j ≤ N) → ∀ x : Hy E, P x →
      Ev (ContDiffAt ℝ ∞ (f i j) x) ∧
      ‖f i j x‖ ≲[b] 1 ∧ ‖D (f i j) x‖ ≲[b] 1 ∧ P (f i j x))
    (ident : ∀ i : Hy ℕ, Ev (i ≤ N) → ∀ x : Hy E, P x → Ev (f i i =ᶠ[𝓝 x] id))
    (seg_comp : ∀ i j l : Hy ℕ, Ev (i ≤ j) → Ev (j ≤ l) → Ev (l ≤ N) →
      ∀ x : Hy E, P x → Ev (f i l =ᶠ[𝓝 x] f j l ∘ f i j))
    (step : ∀ i : Hy ℕ, Ev (i < N) → ∀ x : Hy E, P x → JetAt b (k+1) H (f i (i+1) - id) x)
    (cost : Nat.cast N * H ≲[b] 1) :
    ∀ i j : Hy ℕ, Ev (i ≤ j) → Ev (j ≤ N) → ∀ x : Hy E, P x → JetAt b (k+1) 1 (f i j) x := by
  induction k with
  | zero =>
    intro i j ij jN x hx
    obtain ⟨sm, v, d, _⟩ := seg i j ij jN x hx
    apply jet_of_der sm v
    exact JetAt.of_order_zero (sm.mono fun h => h.fderiv_right (by simp)) d
  | succ k ih =>

    specialize ih (fun n a y h => (step n a y h).of_le (.of_forall (Nat.le_succ _)))
    intro i j ij jN x hx
    obtain ⟨sm, v, d, hz⟩ := seg i j ij jN x hx
    apply jet_of_der sm v
    apply jet_of_der (sm.mono fun h => h.fderiv_right (by simp)) d
    apply jet_clm; intro u
    apply jet_clm; intro w
    let F : Hy (ℕ → E → E) := fun n => propH u w (f i n) (f n j)
    have iN := ev_and.mpr ⟨ij, jN⟩ |>.mono fun p => Nat.le_trans p.1 p.2
    have bound : Nat.cast (j-i) ≲[b] Nat.cast N := by
      apply Budget.Bound.of_abs_le
      filter_upwards [jN] with q h
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.sub_le j i).trans h
    suffices JetAt b k (Nat.cast (j-i) * H) (F j - F i) x by
      apply (this.mono (by ugrow [cost, bound])).congr
      filter_upwards [sm, ident i iN x hx, ident j jN _ hz]
        with q d a g using prop_ends u w d a g
    apply telescope ij
    intro n a b'
    let m : Hy ℕ := n+1
    have nm : Ev (n ≤ m) := .of_forall (Nat.le_succ _)
    have mN : Ev (m ≤ N) := (ev_and.mpr ⟨b', jN⟩).mono fun p => Nat.le_trans p.1 p.2
    have nN := (ev_and.mpr ⟨nm, mN⟩).mono fun p => Nat.le_trans p.1 p.2
    have im := (ev_and.mpr ⟨a, nm⟩).mono fun p => Nat.le_trans p.1 p.2
    obtain ⟨sf, _, _, yg⟩ := seg i n a nN x hx
    have zl := (seg i m im mN x hx).2.2.2
    have sg := (seg n m nm mN _ yg).1
    have sl := (seg m j b' jN _ zl).1
    have ff := ih i n a nN x hx
    have kk : Ev (k ≤ k+1) := .of_forall (Nat.le_succ _)
    have pow : b.PowClosed k := .const _
    have ll := ((ih i m im mN x hx).of_le kk).comp_left (ih m j b' jN _ zl).fderiv pow
    have gg := (ff.of_le kk).comp_left
      ((step n mN _ yg).fderiv.fderiv.congr (sg.mono fun d => hess_diff d)) pow
    have jet (v : E) := ff.fderiv.clm_apply_const (c := v) (B := 1) (by ugrow [])
    refine ((ll.clm_apply ((gg.clm_apply (jet u) pow).clm_apply (jet w) pow) pow).mono
      (by ugrow [])).congr ?_
    filter_upwards [sf, sg, sl, seg_comp i n m a nm mN x hx, seg_comp n m j nm b' jN _ yg]
      with q d e g r s using prop_delta u w d e g r s

end Discrete

section Flow
open SmoothBranching.Extensions

open MeasureTheory

/-! Continuous time on a compact domain. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Some smooth families of self maps, smooth in (x, t) globally.

@[expose] public def Family (F : ℝ → E → E) : Prop :=
  ContDiff ℝ ∞ (fun q : E × ℝ => F q.2 q.1)

public theorem Family.slice {F : ℝ → E → E} (h : Family F) (t : ℝ) :
    ContDiff ℝ ∞ (F t) :=
  (show ContDiff _ _ _ from h).comp (contDiff_id.prodMk contDiff_const)

private theorem Family.velocity {F : ℝ → E → E} (h : Family F) :
    ∃ G : ℝ → E → E, Family G ∧ ∀ t x, HasDerivAt (fun r => F r x) (G t x) t := by
  unfold Family at *
  let f (q : E × ℝ) := F q.2 q.1
  refine ⟨fun t x => fderiv ℝ f (x, t) (0, 1), ?_, fun t x => ?_⟩
  · exact (h.fderiv_right (by simp)).clm_apply contDiff_const
  · exact (h.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

variable [FiniteDimensional ℝ E]

private theorem jstep (k : ℕ) {F G : ℝ → E → E} {t C : ℝ}
    (h : Family G) (hd : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (ht : 0 ≤ t) (x : E)
    (hc : ∀ r ∈ Icc 0 t, jnorm k (G r) x ≤ C) :
    jnorm k (F t - F 0) x ≤ C * t := by
  unfold Family at h
  have e : F t - F 0 = fun y => ∫ r in Icc 0 t, G r y := by
    funext y
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    have ct : Continuous (fun r => G r y) :=
      h.continuous.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r y)
      (ct.intervalIntegrable _ _)).symm
  have d := jnorm_setIntegral_compact (μ := volume) (f := fun y r => G r y)
    isCompact_Icc (fun _ _ => h.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤))) hc
  rw [e]
  simpa [Real.volume_real_Icc_of_le ht] using d

private theorem Family.tiny (k : ℕ) {F V : ℝ → E → E} {S : Set E}
    (h : Family V) (hd : ∀ t x, HasDerivAt (fun r => F r x) (V t x) t)
    (hc : IsCompact S) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ S,
      jnorm k (F (N:ℝ)⁻¹ - F 0) x ≤ (jnorm k (V 0) x + 1) * (N:ℝ)⁻¹ := by
  obtain ⟨G, hg, dg⟩ := h.velocity
  have sm : ContDiff ℝ k (fun q : E × ℝ => G q.2 q.1) :=
    (show ContDiff ℝ ∞ _ from hg).of_le (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤))
  obtain ⟨C, c⟩ := ((hc.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).image
    sm.continuous_jnorm).bddAbove
  obtain ⟨N, n⟩ := exists_nat_gt (max C 1)
  obtain ⟨nc, n1⟩ := max_lt_iff.mp n
  have np : (0:ℝ) < N := zero_lt_one.trans n1
  refine ⟨N, by exact_mod_cast np, fun x hx => jstep k h hd (by positivity) x ?_⟩
  intro r hr
  have a t (ht : t ∈ Icc 0 r) : jnorm k (G t) x ≤ (N:ℝ) := by
    refine (jnorm_partial_left (sm.contDiffAt (x := (x, t)))).trans ?_
    have le := ht.2.trans (hr.2.trans (inv_le_one_of_one_le₀ n1.le))
    exact le_trans (c ⟨(x, t), ⟨hx, ht.1, le⟩, rfl⟩) nc.le
  have d t := (h.slice t).contDiffAt (x := x) |>.of_le (m := k)
    (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤))
  have plus := jnorm_add (f := V 0) (g := V r - V 0) (d 0) ((d r).sub (d 0))
  rw [add_sub_cancel] at plus
  refine plus.trans (add_le_add le_rfl ((jstep k hg dg hr.1 x a).trans ?_))
  exact (mul_le_mul_of_nonneg_left hr.2 np.le).trans_eq (mul_inv_cancel₀ np.ne')

/-- We evaluate a flow at time one. Thus a variable amount of time can
be included by adding a (stationary) state variable. -/
public structure OneFlow (S : Set E) (F : ℝ → E → E) (V : E → E) : Prop where
  compact : IsCompact S
  sm : Family F
  zero : F 0 = id
  add (s t) : F (s + t) = F t ∘ F s
  maps (t : ℝ) : t ∈ Icc 0 1 → MapsTo (F t) S S
  vel (x : E) : HasDerivAt (fun t => F t x) (V x) 0

private theorem mesh (k : ℕ) {F : ℝ → E → E} {V : E → E} {S : Set E}
    (h : OneFlow S F V) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ S,
      jnorm k (F (N:ℝ)⁻¹ - id) x ≤ (jnorm k V x + 1) * (N:ℝ)⁻¹ := by
  obtain ⟨G, hg, dg⟩ := h.sm.velocity
  have e : G 0 = V := funext fun x => (dg 0 x).unique (h.vel x)
  simpa only [e, h.zero] using hg.tiny k dg h.compact

public theorem flow_jet {b : Budget} {F : Hy (ℝ → E → E)} {V : Hy (E → E)} {S : Hy (Set E)}
    (h : Ev (OneFlow S F V))
    (vv : ∀ x : Hy E, Ev (x ∈ S) → ‖x‖ ≲[b] 1 ∧ AllJetAt b 1 V x)
    (first : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → ∀ x : Hy E, Ev (x ∈ S) →
      ‖fderiv ℝ (F t) x‖ ≲[b] 1)
    {x : Hy E} (hx : Ev (x ∈ S)) : AllJetAt b 1 (F 1) x := by
  intro k
  obtain ⟨N, hN⟩ := ev_exists.mp (h.mono fun ok => mesh (k+1) ok)
  obtain ⟨pos, bnd⟩ := ev_and.mp hN
  let H : Hy ℝ := (N:ℝ)⁻¹
  let t : Hy (ℕ → ℕ → ℝ) := fun i j => (j - (i:ℝ)) * H
  have a : Ev (N * H = 1) := pos.mono fun p => mul_inv_cancel₀ (by positivity)
  have cost : Nat.cast N * H ≲[b] 1 := by ugrow [a]
  suffices JetAt b (k+1) 1 (F (t 0 N)) x by
    apply (this.of_le (.of_forall (Nat.le_succ k))).congr
    filter_upwards [a] with i eq
    rw [show t 0 N = 1 by simpa [t]]
  refine segment_jets k (fun y => Ev (y ∈ S)) (fun i j => F (t i j)) ?_ ?_ ?_ ?_
    cost 0 N (.of_forall (Nat.zero_le _)) (.of_forall le_rfl) x hx
  · intro i j ij jN y hy
    have r : Ev (t i j ∈ Icc 0 1) := by
      filter_upwards [ij, jN, a] with q ij jN a
      have hp : 0 ≤ H := by unfold H; positivity
      exact ⟨mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ij)) hp,
        (mul_le_mul_of_nonneg_right ((sub_le_self _ (Nat.cast_nonneg _)).trans
          (Nat.cast_le.mpr jN)) hp).trans a.le⟩
    have hy' : Ev (F (t i j) y ∈ S) := by
      filter_upwards [h, r, hy] with q ok r hy using ok.maps _ r hy
    exact ⟨h.mono fun ok => (ok.sm.slice _).contDiffAt, (vv _ hy').1, first _ r _ hy, hy'⟩
  · intro i _ y _
    filter_upwards [h] with q ok; simp [t, ok.zero]
  · intro i j l _ _ _ y _
    filter_upwards [h] with q ok
    rw [show t i l = t i j + t j l by unfold t; ring, ok.add]
  · intro i _ y hy
    have v := ((vv y hy).2 (k+1)).bound
    refine JetAt.of_bound (B := (jnorm (k+1) V y + 1)*H) (by ugrow [v]) ?_
    filter_upwards [h, bnd, hy] with q ok b hy
    rw [show t i (i+1) = H by simp [t]]
    have s := (ok.sm.slice H).sub contDiff_id
    exact ⟨(s.of_le (WithTop.coe_le_coe.mpr (le_top : ((k+1:ℕ):ℕ∞) ≤ ⊤))).contDiffAt, b y hy⟩

end Flow

section Axial

/-!
One-dimensional autonomous flow. We use it on the closed interval,
with a smooth germ across the boundary, and with the origin, both
endpoints stationary. For convenience make the auxiliary flow global.
-/

public abbrev strip := Icc (-1:ℝ) 1

public structure Axial (v : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  odd : Function.Odd v
  pole : v 1 = 0
  pos (z) : z ∈ Icc (0:ℝ) 1 → 0 ≤ v z

private def cut : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
private def rhs (v : ℝ → ℝ) := (cut : ℝ → ℝ) * v
private def traj (v : ℝ → ℝ) := ode univ (fun p => rhs v p.2)

/-- Latitude (actually its sine) at time t. -/
public def Y (v : ℝ → ℝ) (t z : ℝ) : ℝ := (traj v).flow 0 z t

@[simp] public theorem Y_zero (v : ℝ → ℝ) (z : ℝ) : Y v 0 z = z := Evolution.flow_self ..

namespace Axial
variable {v : ℝ → ℝ} (h : Axial v)

private theorem rhs_local {z : ℝ} (hz : z ∈ strip) : rhs v =ᶠ[𝓝 z] v := by
  have hd : dist z 0 < cut.rIn := by
    rw [Real.dist_0_eq_abs]; exact (abs_le.mpr hz).trans_lt (by norm_num [cut])
  filter_upwards [Metric.closedBall_mem_nhds_of_mem hd] with x hx
    using (show cut x * v x = v x by rw [cut.one_of_mem_closedBall hx, one_mul])

include h

private theorem body : ContDiff ℝ ∞ (rhs v) := cut.contDiff.mul h.smooth

private theorem good : (traj v).Good :=
  ode_good_of_contDiff isOpen_univ ((h.body.comp contDiff_snd).of_le (by simp))

private theorem lives (t z) : (traj v).Lives 0 z t := by
  have cs : HasCompactSupport (rhs v) := cut.hasCompactSupport.mul_right
  obtain ⟨k, lip⟩ := h.body.lipschitzWith_of_hasCompactSupport cs (by simp)
  obtain ⟨γ, g, e⟩ := ode_solvable (v := fun p => rhs v p.2)
    isPreconnected_univ (h.body.continuous.comp continuous_snd).continuousOn
    continuousOn_const (fun _ _ => lip) (mem_univ 0) z
  rw [univ_prod_univ] at g
  rw [← e]
  exact h.good.lives_of_sol isPreconnected_univ g trivial trivial

public theorem Y_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Y v p.1 p.2) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  have a := h.good.contDiffAt_flowMap (h.lives p.1 p.2) (k := ∞)
    (by simp) (by simp) (fun _ _ => (h.body.comp contDiff_snd).contDiffAt)
  exact a.comp p (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))

public theorem Y_slice (t) : ContDiff ℝ ∞ (Y v t) :=
  h.Y_smooth.comp (contDiff_const.prodMk contDiff_id)

private theorem raw (t z) :
    HasDerivAt (fun r => Y v r z) (rhs v (Y v t z)) t :=
  (h.good.sol_flow 0 z t (h.lives t z)).2.hasDerivAt
    ((h.good.isOpen_life 0 z).mem_nhds (h.lives t z))

private theorem unique {γ : ℝ → ℝ} {z} (e : γ 0 = z)
    (d : ∀ t, HasDerivAt γ (rhs v (γ t)) t) (t) : Y v t z = γ t := by
  rw [← e]
  exact h.good.eq_of_sol isPreconnected_univ
    (fun r _ => ⟨trivial, (d r).hasDerivWithinAt⟩) trivial trivial

public theorem Y_add (t s z) : Y v (t+s) z = Y v t (Y v s z) := by
  refine (h.unique (γ := fun r => Y v (r+s) z) (by simp) (fun r => ?_) t).symm
  exact (h.raw _ z).comp_add_const r s

public theorem Y_neg (t z) : Y v t (-z) = -Y v t z := by
  apply h.unique (γ := fun r => -Y v r z) (by simp)
  intro r
  rw [show rhs v (-Y v r z) = -rhs v (Y v r z) by simp [rhs, cut.neg, h.odd _]]
  exact (h.raw r z).neg

public theorem Y_equator (t) : Y v t 0 = 0 := Function.Odd.map_zero (h.Y_neg t)

public theorem Y_pole (t) : Y v t 1 = 1 :=
  h.unique (γ := fun _ => 1) rfl
    (fun r => by simpa [rhs, h.pole] using hasDerivAt_const r (1:ℝ)) t

public theorem Y_strict (t) : StrictMono (Y v t) := by
  intro x y lt
  by_contra! le
  have c z := continuous_iff_continuousAt.mpr fun s => (h.raw s z).continuousAt
  obtain ⟨s, _, e⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ t)
    ((c x).sub (c y)).continuousOn (show 0 ∈ _ from ⟨by simpa using lt.le, sub_nonneg.mpr le⟩)
  apply lt.ne
  simpa [← h.Y_add] using congrArg (Y v (-s)) (sub_eq_zero.mp e)

public theorem Y_mem (t) {z} (hz : z ∈ strip) : Y v t z ∈ strip := by
  simpa [h.Y_neg, h.Y_pole] using And.intro ((h.Y_strict t).monotone hz.1)
    ((h.Y_strict t).monotone hz.2)

public theorem Y_vel (t) {z} (hz : z ∈ strip) :
    HasDerivAt (fun r => Y v r z) (v (Y v t z)) t := by
  rw [← (rhs_local (v := v) (h.Y_mem t hz)).eq_of_nhds]
  exact h.raw t z

public theorem Y_north (t) {z} (hz : z ∈ Icc 0 1) : Y v t z ∈ Icc 0 1 := by
  simpa [h.Y_equator, h.Y_pole] using And.intro ((h.Y_strict t).monotone hz.1)
    ((h.Y_strict t).monotone hz.2)

public theorem Y_mono {z} (hz : z ∈ Icc 0 1) : Monotone (fun t => Y v t z) := by
  have d t := h.Y_vel t (z := z) ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hz.1, hz.2⟩
  exact monotone_of_hasDerivAt_nonneg d (fun t => h.pos _ (h.Y_north t hz))

public theorem Y_der (t z) : HasDerivAt (Y v t) (deriv (Y v t) z) z :=
  ((h.Y_slice t).differentiable (by simp) z).hasDerivAt

public theorem Y_commute (t) {z} (hz : z ∈ strip) :
    deriv (Y v t) z * v z = v (Y v t z) := by
  have l := (h.Y_der t _).comp 0 (h.Y_vel 0 hz)
  have r := (h.Y_vel _ hz).comp_const_add t 0
  rw [add_zero] at r
  rw [Y_zero] at l
  simpa [Y_zero] using l.unique (r.congr_of_eventuallyEq
    (.of_forall fun x => (h.Y_add t x z).symm))

public theorem Y_comp {g f : ℝ → ℝ} {t a b}
    (dg : HasDerivAt g a t) (df : HasDerivAt f b t) (hz : f t ∈ strip) :
    HasDerivAt (fun s => Y v (g s) (f s))
      (a * v (Y v (g t) (f t)) + b * deriv (Y v (g t)) (f t)) t := by
  have d := (h.Y_smooth.differentiable (by simp) (g t, f t)).hasFDerivAt
  have both := d.comp_hasDerivAt t (dg.prodMk df) (f := fun x => (g x, f x))
  have vt := d.comp_hasDerivAt (g t) (f := fun x => (x, f t)) (f' := (1, 0))
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (f t)))
  have time := vt.unique (h.Y_vel (g t) hz)
  have vs := d.comp_hasDerivAt (f t) (f := fun x => (g t, x)) (f' := (0, 1))
    ((hasDerivAt_const _ (g t)).prodMk (hasDerivAt_id _))
  have state := vs.unique (h.Y_der (g t) (f t))
  rw [show (a, b) = a • ((1:ℝ), (0:ℝ)) + b • (0, 1) by ext <;> simp,
    map_add, map_smul, map_smul, time, state] at both
  exact both

private theorem Y_variation (t) {z} (hz : z ∈ strip) :
    HasDerivAt (fun s => deriv (Y v s) z)
      (deriv (Y v t) z * deriv v (Y v t z)) t := by
  have g := h.good.hasDerivAt_stateDeriv_apply (h.lives t z)
    (fun _ _ => ((h.body.comp contDiff_snd).of_le (by simp)).contDiffAt) 1
  change HasDerivAt (fun s => deriv (Y v s) z)
    (fderiv ℝ (rhs v) (Y v t z) (deriv (Y v t) z)) t at g
  rw [(rhs_local (v := v) (h.Y_mem t hz)).fderiv_eq, ← toSpanSingleton_deriv] at g
  exact g

end Axial

/-- Saturated logarithmic growth rate; along the trajectory we use
the square of the stretching divided by `v^2 + δ^2`. -/
@[expose] public def satRate (v : ℝ → ℝ) (δ z : ℝ) :=
  deriv v z * δ ^ 2 / (v z ^ 2 + δ ^ 2)

public structure Safe (v : ℝ → ℝ) (S δ : ℝ) : Prop extends Axial v where
  time : 1 ≤ S
  delta : 0 < δ
  sat (z) : z ∈ strip → satRate v δ z ≤ 1 / S

private theorem saturated {δ K : ℝ} (hδ : 0 < δ) {J u a : ℝ → ℝ}
    (dj : ∀ t, HasDerivAt J (J t * a t) t)
    (du : ∀ t, HasDerivAt u (a t * u t) t)
    (bound : ∀ t, a t * δ ^ 2 / (u t ^ 2 + δ ^ 2) ≤ K) :
    Antitone (fun t => J t ^ 2 / (u t ^ 2 + δ ^ 2) * Real.exp (-2*K*t)) := by
  let D t := u t ^ 2 + δ ^ 2
  have pos t : 0 < D t := by unfold D; positivity
  let f' t := (2 * J t ^ 2 / D t * Real.exp (-2*K*t)) * (a t * δ ^ 2 / D t - K)
  apply antitone_of_hasDerivAt_nonpos (f' := f')
  · intro t
    have q := ((dj t).pow 2).div (((du t).pow 2).add_const (δ^2)) (pos t).ne'
    convert! q.mul (((hasDerivAt_id' t).const_mul (-2*K)).exp) using 1
    unfold f' D
    simp only [Pi.pow_apply, Pi.div_apply]
    field_simp; ring
  · intro t
    exact mul_nonpos_of_nonneg_of_nonpos (by have := pos t; positivity) (sub_nonpos.mpr (bound t))

private theorem safe_bound {v : ℝ → ℝ} {S δ z t} (h : Safe v S δ)
    (hz : z ∈ strip) (ht : t ∈ Icc 0 S) :
    deriv (Y v t) z ^ 2 ≤ Real.exp 2 * (v (Y v t z)^2 + δ^2) / δ^2 := by
  have dj r := h.toAxial.Y_variation r hz
  have du r := (h.smooth.differentiable (by simp) _).hasDerivAt.comp r (h.toAxial.Y_vel r hz)
  have b := saturated h.delta (a := fun r => deriv v (Y v r z)) (u := fun r => v (Y v r z))
    dj du (fun r => h.sat _ (h.toAxial.Y_mem r hz)) ht.1
  have s := zero_lt_one.trans_le h.time
  have d := h.delta
  have e : Real.exp (-2) ≤ Real.exp (-2 * (1/S) * t) := by
    apply Real.exp_le_exp.mpr
    field_simp
    linarith [ht.2]
  have a := (mul_le_mul_of_nonneg_left (a := deriv (Y v t) z ^ 2 / (v (Y v t z)^2 + δ^2))
    e (by positivity)).trans b
  dsimp only at a
  rw [show Y v 0 = id by ext; exact Y_zero _ _, deriv_id, one_pow, mul_zero,
    Real.exp_zero, mul_one] at a
  have a' := a.trans (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left (sq_nonneg _)))
  rw [Real.exp_neg] at a'
  field_simp at a' ⊢
  simpa only [mul_comm] using a'

end Axial

section Calm

public theorem clm_bound {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {b : Budget} {A : Hy ℝ} {L : Hy (E →L[ℝ] G)}
    (h : ∀ v : E, ‖L v‖ ≲[b] A) : ‖L‖ ≲[b] A := by
  have : JetAt b 0 A (fun _ : E => L) 0 := jet_clm fun v => .const (h v)
  exact this.val

public structure Calm (b : Budget) (v : Hy (ℝ → ℝ)) (S δ : Hy ℝ) : Prop where
  safe : Ev (Safe v S δ)
  time : S ≲[b] 1
  delta : δ ≐[b] 1
  jet {z : Hy ℝ} : Ev (z ∈ strip) → AllJetAt b 1 v z

private def sweep (v : ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) := (q.1, Y v (t*q.1) q.2)

private theorem sweep_flow {v} (h : Axial v) (S : ℝ) :
    OneFlow (Icc 0 S ×ˢ strip) (sweep v) (fun q => (0, q.1 * rhs v q.2)) where
  compact := isCompact_Icc.prod isCompact_Icc
  sm := contDiff_fst.fst.prodMk (h.Y_smooth.comp
    ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd))
  zero := funext fun _ => by simp [sweep]
  add s t := funext fun _ => by simp [sweep, add_comm s t, add_mul, h.Y_add]
  maps _ _ _ hq := ⟨hq.1, h.Y_mem _ hq.2⟩
  vel q := by
    refine (hasDerivAt_const 0 q.1).prodMk (f₂ := fun t => Y v (t*q.1) q.2) ?_
    have d := (h.raw _ q.2).comp (0:ℝ) ((hasDerivAt_id' _).mul_const q.1)
    rw [zero_mul, Y_zero, one_mul, mul_comm] at d
    exact d

private theorem sweep_der {v} (h : Axial v) (t : ℝ) (q e : ℝ × ℝ) (hz : q.2 ∈ strip) :
    fderiv ℝ (sweep v t) q e =
      (e.1, t*e.1 * v (Y v (t*q.1) q.2) + e.2 * deriv (Y v (t*q.1)) q.2) := by
  have line (a b : ℝ) : HasDerivAt (fun r => a + r*b) b 0 := by
    have d := ((hasDerivAt_id' 0).mul_const b).const_add a
    rw [one_mul] at d
    exact d
  have d := (((sweep_flow h 1).sm.slice t).differentiable (by simp) q).hasFDerivAt
  have curve := (line q.1 e.1).prodMk (line q.2 e.2)
  have image := h.Y_comp ((line q.1 e.1).const_mul t) (line q.2 e.2) (by simpa)
  rw [zero_mul, add_zero, zero_mul, add_zero] at image
  exact (d.comp_hasDerivAt_of_eq 0 curve (by simp)).unique ((line q.1 e.1).prodMk image)

variable {b : Budget}

public theorem strip_bound {z : Hy ℝ} (hz : Ev (z ∈ strip)) : z ≲[b] 1 := by
  have h : Ev (|z| ≤ 1) := hz.mono fun h => abs_le.mpr h
  ugrow [h]

public theorem range_bound {S t : Hy ℝ} (ht : Ev (t ∈ Icc 0 S)) (hs : S ≲[b] 1) :
    t ≲[b] 1 := by
  change Ev (0 ≤ t ∧ t ≤ S) at ht
  ugrow [ht, hs]

namespace Calm
variable {v : Hy (ℝ → ℝ)} {S δ : Hy ℝ} (h : Calm b v S δ)
include h

public theorem axial : Ev (Axial v) := h.safe.mono Safe.toAxial

public theorem mem {z : Hy ℝ} (hz : Ev (z ∈ strip)) (t : Hy ℝ) :
    Ev (Y v t z ∈ strip) := by
  filter_upwards [hz, h.axial] with i hz a using a.Y_mem _ hz

public theorem cost {z : Hy ℝ} (hz : Ev (z ∈ strip)) : v z ≲[b] 1 := by
  vgrow [(h.jet hz).val]

public theorem first {z t : Hy ℝ} (hz : Ev (z ∈ strip)) (ht : Ev (t ∈ Icc 0 S)) :
    deriv (Y v t) z ≲[b] 1 := by
  have est := (ev_and.mpr ⟨h.safe, ev_and.mpr ⟨hz, ht⟩⟩).mono fun p =>
    safe_bound p.1 p.2.1 p.2.2
  ugrow [est, h.cost (h.mem hz t), h.delta]

public theorem Y_jet {z t : Hy ℝ} (hz : Ev (z ∈ strip)) (ht : Ev (t ∈ Icc 0 S)) :
    AllJetAt b 1 (fun q : ℝ × ℝ => Y v q.1 q.2) (t, z) := by
  suffices AllJetAt b 1 (sweep v 1) (t, z) from
    this.snd.congr (.of_forall (.of_forall fun q => by simp [sweep]))
  refine flow_jet (h.axial.mono fun a => sweep_flow a S) ?_ ?_ (ev_and.mpr ⟨ht, hz⟩)
  · intro q hq
    obtain ⟨ht, hz⟩ := ev_and.mp (show Ev (q.1 ∈ Icc 0 S ∧ q.2 ∈ strip) from hq)
    have c : ‖q‖ ≲[b] 1 := by vgrow [range_bound ht h.time, strip_bound (b := b) hz]
    have j := AllJetAt.id c
    have k := (h.jet hz).congr (hz.mono fun e => Axial.rhs_local e)
    exact ⟨c, AllJetAt.zero.prodMk ((j.fst.mul (j.snd.comp_left k)).mono (by ugrow []))⟩
  · intro t ht q hq
    apply clm_bound
    intro e
    have hz : Ev (q.2 ∈ strip) := hq.mono And.right
    have time : Ev (t * q.1 ∈ Icc 0 S) := by
      filter_upwards [ht, hq] with i ht hq using ⟨mul_nonneg ht.1 hq.1.1,
        (mul_le_of_le_one_left hq.1.1 ht.2).trans hq.1.2⟩
    have d := (ev_and.mpr ⟨h.axial, hz⟩).mono fun p => sweep_der p.1 t q e p.2
    vgrow [d, h.first hz time, h.cost (h.mem hz (t*q.1)), range_bound (b := b) ht (by ugrow [])]

end Calm
end Calm

section Energy

open MeasureTheory

/-- Time-average along the scalar flow. -/
@[expose] public def J (v r : ℝ → ℝ) (s z : ℝ) : ℝ :=
  ∫ t in Icc (0:ℝ) 1, r (Y v (s*t) z)

public theorem J_eq (v r s z) :
    s * J v r s z = ∫ t in (0:ℝ)..s, r (Y v t z) := by
  by_cases h : s = 0
  · simp [h]
  unfold J
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun t => r (Y v t z)) h, mul_zero, mul_one,
    smul_eq_mul, mul_inv_cancel_left₀ h]

namespace Axial
variable {v r : ℝ → ℝ} (h : Axial v)
include h

public theorem Y_ct (z) : Continuous (fun s => Y v s z) :=
  h.Y_smooth.continuous.comp (continuous_id.prodMk continuous_const)

public theorem J_add (hr : Continuous r) (s t z) :
    (s+t) * J v r (s+t) z = t * J v r t z + s * J v r s (Y v t z) := by
  have i := (hr.comp (h.Y_ct z)).intervalIntegrable (μ := volume)
  rw [J_eq, J_eq, J_eq]
  simp_rw [← h.Y_add _ t z]
  rw [intervalIntegral.integral_comp_add_right (fun a => r (Y v a z)) t, zero_add]
  exact (intervalIntegral.integral_add_adjacent_intervals (i _ _) (i _ _)).symm

public theorem J_neg (hr : Function.Even r) (s) : Function.Even (J v r s) := by
  intro z
  unfold J
  simp_rw [h.Y_neg, hr _]

public theorem J_smooth (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (Function.uncurry (J v r)) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    contDiffAt_setIntegral_compact (K := Icc (0:ℝ) 1) (μ := volume)
      (f := fun (q : ℝ × ℝ) t => r (Y v (q.1*t) q.2)) isCompact_Icc
      (fun _ _ => (hr.comp (h.Y_smooth.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk
        contDiff_fst.snd))).contDiffAt) (by simp)

public theorem J_slice (hr : ContDiff ℝ ∞ r) (s) : ContDiff ℝ ∞ (J v r s) :=
  (h.J_smooth hr).comp (contDiff_const.prodMk contDiff_id)

public theorem J_commute (hr : ContDiff ℝ ∞ r) (s) {z} (hz : z ∈ strip) :
    s * v z * deriv (J v r s) z = r (Y v s z) - r z := by
  have c : Continuous (fun t => r (Y v t z)) := hr.continuous.comp (h.Y_ct z)
  have d (t) : HasDerivAt (fun u => u * J v r u z) (r (Y v t z)) t := by
    simp_rw [J_eq]
    exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have e := (((h.J_slice hr s).differentiable (by simp) _).hasDerivAt.comp 0
    (h.Y_vel 0 hz)).const_mul s
  rw [Y_zero] at e
  have g := ((d _).comp_const_add s 0).sub (d 0)
  rw [add_zero, Y_zero] at g
  rw [mul_assoc, mul_comm (v z)]
  exact e.unique (g.congr_of_eventuallyEq (.of_forall fun t => by
    rw [Pi.sub_apply, h.J_add hr.continuous, add_sub_cancel_left]
    rfl))

end Axial

public theorem time_frac {S s u : ℝ} (hs : s ∈ Icc 0 S) (hu : u ∈ Icc 0 1) :
    s*u ∈ Icc 0 S :=
  ⟨mul_nonneg hs.1 hu.1, (mul_le_of_le_one_right hs.1 hu.2).trans hs.2⟩

namespace Calm

variable {b : Budget} {v r : Hy (ℝ → ℝ)} {S δ : Hy ℝ} (h : Calm b v S δ)
include h

public theorem J_jet (hr : ∀ x : Hy ℝ, Ev (x ∈ strip) → AllJetAt b 1 r x)
    {z s : Hy ℝ} (hz : Ev (z ∈ strip)) (hs : Ev (s ∈ Icc 0 S)) :
    AllJetAt b 1 (Function.uncurry (J v r)) (s, z) := by
  refine (AllJetAt.setIntegral_compact (μ := volume) (A := 1) (K := Icc (0:ℝ) 1)
    (f := fun (q : ℝ × ℝ) t => r (Y v (q.1*t) q.2))
    (.of_forall (fun [_] => isCompact_Icc)) ?_).mono (by ugrow [])
  intro t ht
  have c : ‖((s, z), t)‖ ≲[b] 1 := by
    vgrow [range_bound hs h.time, strip_bound (b := b) hz,
      range_bound (b := b) ht (by ugrow [])]
  have j := AllJetAt.id c
  have input := ((j.fst.fst.mul j.snd).mono (B := 1) (by ugrow [])).prodMk j.fst.snd
  have y := h.Y_jet hz ((ev_and.mpr ⟨hs, ht⟩).mono fun p => time_frac p.1 p.2)
  exact (input.comp_left y).comp_left (hr _ (h.mem hz (s*t)))

end Calm

/-! Some exact mean-value formulas and their immediate cost bounds. -/

public theorem mv {f D : ℝ → ℝ} (h : ∀ z, HasDerivAt f (D z) z) (x y : ℝ) :
    ∃ t ∈ uIcc x y, f y - f x = D t * (y - x) := by
  have a {x y} (l : x < y) : ∃ t ∈ uIcc x y, f y - f x = D t * (y-x) := by
    obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f D l
      (fun z _ => (h z).continuousAt.continuousWithinAt) (fun z _ => h z)
    rw [uIcc_of_le l.le]
    exact ⟨t, Ioo_subset_Icc_self ht, (eq_div_iff (sub_ne_zero.mpr l.ne')).mp e |>.symm⟩
  rcases lt_trichotomy x y with l | rfl | l
  · exact a l
  · exact ⟨x, left_mem_uIcc, by simp⟩
  · obtain ⟨t, ht, e⟩ := a l
    rw [uIcc_comm]
    exact ⟨t, ht, by rw [← neg_sub (f x), e, ← mul_neg, neg_sub]⟩

public theorem mv_int {f : ℝ → ℝ} (h : Continuous f) (x y) :
    ∃ t ∈ uIcc x y, (∫ u in x..y, f u) = f t * (y-x) := by
  simpa using mv (f := fun z => ∫ u in x..z, f u) (D := f)
    (fun _ => intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt) x y

public theorem mv_unit {f : ℝ → ℝ} (h : Continuous f) :
    ∃ t ∈ Icc (0:ℝ) 1, (∫ u in Icc (0:ℝ) 1, f u) = f t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simpa [uIcc_of_le zero_le_one] using mv_int h 0 1

public theorem strip_lip {b : Budget} {f D : Hy (ℝ → ℝ)}
    (d : Ev (∀ z, HasDerivAt f (D z) z))
    (a : ∀ z : Hy ℝ, Ev (z ∈ strip) → D z ≲[b] 1)
    {x y : Hy ℝ} (hx : Ev (x ∈ strip)) (hy : Ev (y ∈ strip)) :
    f x - f y ≲[b] x - y := by
  obtain ⟨t, h⟩ := ev_exists.mp (d.mono fun e => mv e y x)
  have ht : Ev (t ∈ strip) := by
    filter_upwards [h, hx, hy] with i h hx hy
    exact ordConnected_Icc.uIcc_subset hy hx h.1
  ugrow [(ev_and.mp h).2, a t ht]

public theorem jet_deriv {b : Budget} {A : Hy ℝ} {f : Hy (ℝ → ℝ)} {z : Hy ℝ}
    (h : AllJetAt b A f z) : AllJetAt b A (deriv f) z := by
  exact h.fderiv.map (ContinuousLinearMap.apply ℝ ℝ (1:ℝ))

public structure Mild (b : Budget) (f : Hy (ℝ → ℝ)) : Prop where
  sm : Ev (ContDiff ℝ ∞ f)
  jet {z : Hy ℝ} : Ev (z ∈ strip) → AllJetAt b 1 f z

namespace Mild

variable {b : Budget} {f g : Hy (ℝ → ℝ)} (h : Mild b f)
include h

public theorem cost {z : Hy ℝ} (hz : Ev (z ∈ strip)) : f z ≲[b] 1 := by
  vgrow [(h.jet hz).val]

public protected theorem deriv : Mild b (deriv f) where
  sm := h.sm.mono fun c => ContDiff.deriv' (by simpa using c)
  jet hz := jet_deriv (h.jet hz)

public theorem lip {x y : Hy ℝ} (hx : Ev (x ∈ strip)) (hy : Ev (y ∈ strip)) :
    f x - f y ≲[b] x - y :=
  strip_lip (h.sm.mono fun c z => (c.differentiable (by simp) z).hasDerivAt)
    (fun _ => h.deriv.cost) hx hy

end Mild

namespace Axial

variable {v w r g : ℝ → ℝ} (h : Axial v)
include h

public theorem J_integrand (hr : Continuous r) (s z : ℝ) :
    Continuous (fun t => r (Y v (s*t) z)) :=
  hr.comp ((h.Y_ct z).comp (continuous_const.mul continuous_id))

public theorem J_mv (hr : Continuous r) (s z) :
    ∃ t ∈ Icc 0 1, J v r s z = r (Y v (s*t) z) :=
  mv_unit (h.J_integrand hr s z)

private theorem J_change (k : Axial w) (hr : Continuous r) (hg : Continuous g) (s z) :
    ∃ t ∈ Icc 0 1, J w g s z - J v r s z = g (Y w (s*t) z) - r (Y v (s*t) z) := by
  have a := k.J_integrand hg s z
  have c := h.J_integrand hr s z
  unfold J
  rw [← integral_sub a.integrableOn_Icc c.integrableOn_Icc]
  exact mv_unit (a.sub c)

private theorem Y_change (k : Axial w) {s z} (hs : 0 ≤ s) (hz : z ∈ strip) :
    ∃ t ∈ Icc 0 s, Y w s z - Y v s z =
      (w (Y w t z) - v (Y w t z)) * deriv (Y v (s-t)) (Y w t z) * s := by
  have d (t) : HasDerivAt (fun t => Y v (s-t) (Y w t z))
      ((w (Y w t z) - v (Y w t z)) * deriv (Y v (s-t)) (Y w t z)) t := by
    have e := h.Y_comp ((hasDerivAt_id' t).const_sub s) (k.Y_vel t hz) (k.Y_mem t hz)
    rw [← h.Y_commute (s-t) (k.Y_mem t hz)] at e
    rw [show (w (Y w t z) - v (Y w t z)) * deriv (Y v (s-t)) (Y w t z)
        = -1 * (deriv (Y v (s-t)) (Y w t z) * v (Y w t z)) +
          w (Y w t z) * deriv (Y v (s-t)) (Y w t z) by ring]
    exact e
  simpa [uIcc_of_le hs] using mv d 0 s

end Axial

namespace Calm

variable {b : Budget} {v w r g : Hy (ℝ → ℝ)} {S δ : Hy ℝ} (h : Calm b v S δ)
include h

public theorem mild : Mild b v := ⟨h.axial.mono Axial.smooth, h.jet⟩

public theorem mildY {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 S)) : Mild b (Y v s) where
  sm := h.axial.mono fun a => a.Y_slice s
  jet hz := ((AllJetAt.const (by vgrow [range_bound hs h.time])).prodMk
    (.id (by vgrow [strip_bound (b := b) hz]))).comp_left (h.Y_jet hz hs)

public theorem mildJ (hr : Mild b r) {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 S)) :
    Mild b (J v r s) where
  sm := (ev_and.mpr ⟨h.axial, hr.sm⟩).mono fun p => p.1.J_slice p.2 s
  jet hz := ((AllJetAt.const (by vgrow [range_bound hs h.time])).prodMk
    (.id (by vgrow [strip_bound (b := b) hz]))).comp_left (h.J_jet (fun _ => hr.jet) hz hs)

public theorem move {z s : Hy ℝ} (hz : Ev (z ∈ strip)) (hs : Ev (s ∈ Icc 0 S)) :
    Y v s z - z ≲[b] s * v z := by
  have ex : Ev (∃ t ∈ Icc 0 S, Y v s z - z = deriv (Y v t) z * v z * s) := by
    filter_upwards [h.axial, hz, hs] with i a hz hs
    obtain ⟨t, ht, e⟩ := mv (fun r => a.Y_vel r hz) 0 s
    rw [uIcc_of_le hs.1] at ht
    refine ⟨t, ⟨ht.1, ht.2.trans hs.2⟩, ?_⟩
    rw [a.Y_commute t hz]
    simpa using e
  obtain ⟨t, te⟩ := ev_exists.mp ex
  obtain ⟨ht, e⟩ := ev_and.mp te
  ugrow [h.first hz ht, e]

public theorem changeY (k : Ev (Axial w)) {ε : Hy ℝ}
    (dv : ∀ x : Hy ℝ, Ev (x ∈ strip) → w x - v x ≲[b] ε)
    {z s : Hy ℝ} (hz : Ev (z ∈ strip)) (hs : Ev (s ∈ Icc 0 S)) :
    Y w s z - Y v s z ≲[b] s * ε := by
  obtain ⟨t, te⟩ := ev_exists.mp ((ev_and.mpr ⟨h.axial, ev_and.mpr ⟨k, ev_and.mpr ⟨hs, hz⟩⟩⟩).mono
    fun p => p.1.Y_change p.2.1 p.2.2.1.1 p.2.2.2)
  obtain ⟨ht, e⟩ := ev_and.mp te
  have hy := (ev_and.mpr ⟨k, hz⟩).mono fun p => p.1.Y_mem t p.2
  have hr : Ev (s-t ∈ Icc 0 S) := by
    filter_upwards [hs, ht] with i hs ht using
      ⟨sub_nonneg.mpr ht.2, (sub_le_self _ ht.1).trans hs.2⟩
  ugrow [e, h.first hy hr, dv _ hy]

public theorem changeJ (hr : Mild b r) (k : Ev (Axial w)) (hg : Ev (Continuous g)) {ε c : Hy ℝ}
    (dv : ∀ x : Hy ℝ, Ev (x ∈ strip) → w x - v x ≲[b] ε)
    (dr : ∀ x : Hy ℝ, Ev (x ∈ strip) → g x - r x - c ≲[b] ε)
    {z s : Hy ℝ} (hz : Ev (z ∈ strip)) (hs : Ev (s ∈ Icc 0 S)) :
    J w g s z - J v r s z - c ≲[b] ε := by
  obtain ⟨t, te⟩ := ev_exists.mp ((ev_and.mpr ⟨h.axial, ev_and.mpr ⟨k, ev_and.mpr ⟨hr.sm, hg⟩⟩⟩).mono
    fun p => p.1.J_change p.2.1 p.2.2.1.continuous p.2.2.2 s z)
  obtain ⟨ht, e⟩ := ev_and.mp te
  let u : Hy ℝ := s*t
  have hu := (ev_and.mpr ⟨hs, ht⟩).mono fun p => time_frac p.1 p.2
  have hy := (ev_and.mpr ⟨k, hz⟩).mono fun p => p.1.Y_mem u p.2
  have id : Ev (J w g s z - J v r s z - c =
      (g (Y w u z) - r (Y w u z) - c) + (r (Y w u z) - r (Y v u z))) := by
    filter_upwards [e] with i eq
    rw [eq]; dsimp only [u]; ring
  ugrow [id, dr _ hy, hr.lip hy (h.mem hz u), h.changeY k dv hz hu, range_bound hu h.time]

end Calm
end Energy

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro
