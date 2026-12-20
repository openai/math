module
public import OAI.NumberTheory.BSD.C11.B.NoiseSmooth
public import OAI.NumberTheory.BSD.C11.B.Biform
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.NumberTheory.BSD.C10.Pair.Regularity
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace OAI.NumberTheory.BSD.C10.Pair

open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius
open Set Filter Topology MeasureTheory QHerm Noise

variable {ι : Type} [Fintype ι]

lemma c_int (N : Noise) {f : (ι → Θ) → ℝ} (h : Continuous f) :
    Integrable f (N.prod ι) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma compact_deriv (N : Noise) {F G : ℝ → (ι → Θ) → ℝ}
    (h : ∀ᶠ t in 𝓝 0, Continuous (F t) ∧ ∀ x, ContinuousAt (Function.uncurry G) (t,x) ∧
      HasDerivAt (fun s => F s x) (G t x) t) :
    HasDerivAt (fun t => N.E (F t)) (N.E (G 0)) 0 := by
  obtain ⟨K, hK, hsub, hcompact⟩ := LocallyCompactSpace.local_compact_nhds _ _ h
  obtain ⟨C,hC⟩ := (hcompact.prod isCompact_univ).exists_bound_of_continuousOn
    (f := Function.uncurry G) (fun z hz => ((hsub hz.1).2 z.2).1.continuousWithinAt)
  have hg : Continuous (G 0) := continuous_iff_continuousAt.mpr fun x =>
    (h.self_of_nhds.2 x).1.comp (f := fun y => (0,y)) (by fun_prop)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hK
    (h.mono fun _ ht => ht.1.aestronglyMeasurable) (c_int N h.self_of_nhds.1)
    hg.aestronglyMeasurable
    (.of_forall fun x t ht => hC (t,x) ⟨ht,trivial⟩) (integrable_const C)
    (.of_forall fun x _ ht => ((hsub ht).2 x).2)).2

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (N : Noise) {s : Set X} (hs : IsOpen s) {z : X} {v : ι → X}

include hs in
lemma near_jitter (hz : ∀ θ, point v z θ ∈ s) :
    ∀ᶠ w in 𝓝 z, ∀ θ, point v w θ ∈ s := by
  simpa only [mem_univ, forall_const] using
    (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun w θ => point v w θ ∈ s)
      (fun θ _ => (continuous_point v).continuousAt (hs.mem_nhds (hz θ))))

variable {p q r : X → ℝ}

include hs in
lemma D_eq (i : ι) (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (hpq : ∀ w ∈ s, HasLineDerivAt ℝ p (q w) w (v i))
    (hz : ∀ θ, point v z θ ∈ s) :
    N.D i (jitter v p z) = N.E (jitter v q z) := by
  refine (N.hasDerivAt_E_jitter i (fun θ => hp.continuousAt (hs.mem_nhds (hz θ)))).unique ?_
  let u (t : ℝ) := z + t • v i
  have hu : Continuous u := by unfold u; fun_prop
  rw [show jitter v q z = jitter v q (u 0) by simp [u]]
  refine compact_deriv N (G := fun t => jitter v q (u t)) ?_
  have : Tendsto u (𝓝 0) (𝓝 z) := by simpa [u] using hu.tendsto 0
  filter_upwards [this.eventually (near_jitter hs hz)] with t ht
  refine ⟨continuous_jitter (fun θ => hp.continuousAt (hs.mem_nhds (ht θ))), fun θ => ⟨?_, ?_⟩⟩
  · exact (hq.continuousAt (hs.mem_nhds (ht θ))).comp
      (f := fun y : ℝ × (ι → Θ) => point v (u y.1) y.2) (x := (t,θ))
      (((continuous_point v).comp ((hu.comp continuous_fst).prodMk continuous_snd)).continuousAt)
  · simpa only [HasLineDerivAt, hasDerivAt_iff_isLittleO_nhds_zero, jitter, u, point, add_smul,
        zero_add, zero_smul, add_zero, add_assoc, add_comm, add_left_comm] using hpq _ (ht θ)

include hs in
lemma DD_eq (i j : ι) (hp : ContinuousOn p s) (hq : ContinuousOn q s) (hr : ContinuousOn r s)
    (hpq : ∀ w ∈ s, HasLineDerivAt ℝ p (q w) w (v j))
    (hqr : ∀ w ∈ s, HasLineDerivAt ℝ q (r w) w (v i))
    (hz : ∀ θ, point v z θ ∈ s) :
    N.DD i j (jitter v p z) = N.E (jitter v r z) := by
  rw [← D_eq N hs i hq hr hqr hz]
  refine (N.hasDerivAt_D_jitter i j (fun θ => hp.continuousAt (hs.mem_nhds (hz θ)))).unique ?_
  refine (N.hasDerivAt_E_jitter i (fun θ => hq.continuousAt (hs.mem_nhds (hz θ)))).congr_of_eventuallyEq ?_
  have : Tendsto (fun t : ℝ => z + t • v i) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun t : ℝ => z + t • v i) by fun_prop).tendsto 0
  exact (this.eventually (near_jitter hs hz)).mono fun _ => D_eq N hs j hp hq hpq

end

local notation "Ω" => ι → Θ
local notation "P" => QHerm ι

noncomputable def origin : Ω := fun _ => ⟨0, by constructor <;> norm_num⟩

lemma near_origin (N : Noise) {δ : ℝ} (hδ : N.radius < δ) :
    ∀ᵐ θ ∂N.prod ι, dist θ origin < δ := by
  filter_upwards [N.support_radius_prod] with θ hθ
  rw [dist_pi_lt_iff (N.radius_pos.trans hδ)]
  intro i
  simpa [Subtype.dist_eq, origin] using (hθ i).trans_lt hδ

lemma shrink {N : ℕ → Noise} (hN : Tendsto (fun n => (N n).radius) atTop (𝓝 0))
    {f : (Ω) → ℝ} (hf : Continuous f) :
    Tendsto (fun n => (N n).E f) atTop (𝓝 (f origin)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := origin)) _ (half_pos hε)
  filter_upwards [hN.eventually (gt_mem_nhds hδ)] with n hn
  have h' := norm_integral_le_of_norm_le_const (f := fun θ => f θ - f origin)
    ((near_origin (N n) hn).mono fun θ hθ => (h hθ).le)
  rw [integral_sub (c_int _ hf) (integrable_const _)] at h'
  apply lt_of_le_of_lt _ (half_lt_self hε)
  simpa [Noise.E, dist_eq_norm_sub] using h'

lemma two_lim {g : ℕ × ℕ → ℝ} {h : ℕ → ℝ} {c : ℝ} (hh : Tendsto h atTop (𝓝 c))
    (hg : ∀ n, Tendsto (fun m => g (n,m)) atTop (𝓝 (h n))) :
    Tendsto g (atTop.curry atTop) (𝓝 c) := by
  refine tendsto_nhds.mpr fun s hs hsc => eventually_curry_iff.mpr ?_
  filter_upwards [hh.eventually (hs.mem_nhds hsc)] with n hn using (hg n).eventually (hs.mem_nhds hn)

lemma trace_squeeze {α : Type*} {l : Filter α} {q r : α → P} {Q : P}
    (hr : Tendsto r l (𝓝 Q)) (hle : ∀ i, q i ≤ r i)
    (hd : ∀ j, Tendsto (fun i => (q i).diag j) l (𝓝 (Q.diag j))) :
    Tendsto q l (𝓝 Q) := by
  classical
  have ht : Tendsto (fun i => (q i).trace) l (𝓝 Q.trace) := by
    simp_rw [trace_eq_sum_diag]
    exact tendsto_finsetSum _ (fun j _ => hd j)
  have ht' : Tendsto (fun i => (r i-q i).trace) l (𝓝 0) := by
    simpa only [Function.comp_apply, ← inner_one, inner_sub_left, sub_self] using
      ((continuous_trace.tendsto Q).comp hr).sub ht
  simpa using hr.sub (squeeze_zero_norm (fun i => norm_le_trace (sub_nonneg.mpr (hle i))) ht')

omit [Fintype ι] in
lemma uniform {f : ℕ → (Ω) → ℝ} {p : (Ω) → ℝ} {d : ℕ → ℝ}
    (hp : Continuous p) (hd : ∀ m, 0 < d m) (hd0 : Tendsto d atTop (𝓝 0))
    (h : ∀ m θ, |f m θ - p θ| ≤ d m * p θ) : TendstoUniformly f p atTop := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hp.continuousOn
  have : Tendsto (fun m => d m * C) atTop (𝓝 0) := by simpa using hd0.mul_const C
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [this.eventually (gt_mem_nhds hε)] with m hm θ
  rw [dist_comm, Real.dist_eq]
  exact (h m θ).trans_lt ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hC θ trivial)) (hd m).le).trans_lt hm)

lemma cc (a : ℝ) (x y : P) : Continuous (fun q => contract a q x y) := by
  simp_rw [contract_apply]
  fun_prop

variable [DecidableEq ι]
local notation "R" => fun i : ι => rankOne (QCol.e i)

public structure Jet (s : Set P) (a : ℝ) (p : P → ℝ) (Q : P → P) : Prop where
  open_s : IsOpen s
  pos : ∀ w ∈ s, 0 < p w
  cont : ContinuousOn p s
  cQ : ContinuousOn Q s
  first : ∀ w ∈ s, ∀ x, HasLineDerivAt ℝ p (p w * ⟪Q w, x⟫) w x
  second : ∀ w ∈ s, ∀ x y, HasLineDerivAt ℝ (fun u => p u * ⟪Q u, y⟫)
    (p w * contract a (Q w) x y) w x

public structure Accurate (N : Noise) (a : ℝ) (p : P → ℝ) (Q : P → P) (z : P) (ε d δ : ℝ) :
    Prop where
  support : ∀ᵐ θ ∂N.prod ι, Q (point R z θ) ≤ Q z + d • 1
  transfer : ∀ (f : (ι → Θ) → ℝ) (q : P), Continuous f →
    (∀ θ, |f θ - p (point R z θ)| ≤ δ * p (point R z θ)) →
    q ≤ Q z + (2*d) • 1 →
    (∀ i, q.diag i = N.D i f / N.E f) →
    ‖q - Q z‖ ≤ ε ∧ ∀ i j,
      |N.DD i j f / N.E f - contract a q (R i) (R j)| ≤ ε

variable {s : Set (QHerm ι)} {a : ℝ} {p : QHerm ι → ℝ} {Q : QHerm ι → QHerm ι} {z : QHerm ι}

public theorem Accurate.scale {N : Noise} {ε d δ τ : ℝ} (h : Accurate N a p Q z ε d δ)
    (hτ : 0 < τ) {f : (ι → Θ) → ℝ} (hf : Continuous f)
    (hp : ∀ θ, |f θ - τ * p (point R z θ)| ≤ δ * (τ * p (point R z θ)))
    {q : P} (hq : q ≤ Q z + (2*d) • 1) (hd : ∀ i, q.diag i = N.D i f / N.E f) :
    ‖q - Q z‖ ≤ ε ∧ ∀ i j, |N.DD i j f / N.E f - contract a q (R i) (R j)| ≤ ε := by
  have hu (θ) : |f θ / τ - p (point R z θ)| ≤ δ * p (point R z θ) := by
    rw [div_sub' hτ.ne', abs_div, abs_of_pos hτ, div_le_iff₀ hτ, mul_assoc, mul_comm _ τ]
    exact hp θ
  have ht := h.transfer _ _ (hf.div_const τ) hu hq
  unfold Noise.D Noise.DD Noise.E at *
  simp_rw [← mul_div_assoc, integral_div, div_div_div_cancel_right₀ hτ.ne'] at ht
  exact ht hd

lemma point_origin (z : P) : point R z origin = z := by simp [point, origin]

namespace Jet
variable (h : Jet s a p Q) (hz : ∀ θ, point (fun i : ι => rankOne (QCol.e i)) z θ ∈ s)
include h hz

lemma noise [NoiseExistence] (d : ℝ) (hd : 0 < d) :
    ∃ N : Noise, N.radius ≤ d ∧
      ∀ᵐ θ ∂N.prod ι, Q (point R z θ) ≤ Q z + d • 1 := by
  have hc : Continuous (fun θ => Q (point R z θ)) :=
    h.cQ.comp_continuous ((continuous_point _).comp (continuous_const.prodMk continuous_id))
      hz
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := origin)) d hd
  obtain ⟨N,hN⟩ := NoiseExistence.exists_noise (min (δ/2) d) (lt_min (half_pos hδ) hd)
  refine ⟨N, le_trans hN (min_le_right ..), ?_⟩
  filter_upwards [near_origin N ((hN.trans (min_le_left ..)).trans_lt (half_lt_self hδ))]
    with θ hθ
  have h' := h hθ
  rw [point_origin, dist_eq_norm_sub] at h'
  exact sub_le_iff_le_add'.mp ((le_norm_smul _).trans (smul_le_smul_of_nonneg_right h'.le zero_le_one))

lemma cp : Continuous (jitter R p z) :=
  continuous_jitter fun θ => h.cont.continuousAt (h.open_s.mem_nhds (hz θ))

variable {N : ℕ → Noise} (hN : Tendsto (fun n => (N n).radius) atTop (𝓝 0))
include hN

lemma limit {b : P → ℝ} (hb : ContinuousOn b s) :
    Tendsto (fun n => (N n).E (jitter R b z)) atTop (𝓝 (b z)) := by
  have hc : Continuous (jitter R b z) :=
    continuous_jitter fun θ => hb.continuousAt (h.open_s.mem_nhds (hz θ))
  simpa only [jitter, point_origin] using shrink hN hc

lemma dLim (i : ι) : Tendsto (fun n => (N n).D i (jitter R p z)) atTop
    (𝓝 (p z * (Q z).diag i)) := by
  have hc : ContinuousOn (fun w => p w * ⟪Q w, R i⟫) s :=
    h.cont.mul (h.cQ.inner continuousOn_const)
  rw [← eval_e, ← inner_rankOne]
  exact (h.limit hz hN hc).congr (fun n => (D_eq _ h.open_s (v := R) i h.cont hc
    (fun w hw => h.first w hw _) hz).symm)

lemma ddLim (i j : ι) : Tendsto (fun n => (N n).DD i j (jitter R p z)) atTop
    (𝓝 (p z * contract a (Q z) (R i) (R j))) := by
  have hc : ContinuousOn (fun w => p w * ⟪Q w, R j⟫) s :=
    h.cont.mul (h.cQ.inner continuousOn_const)
  have hb : ContinuousOn (fun w => p w * contract a (Q w) (R i) (R j)) s :=
    h.cont.mul ((cc a _ _).comp_continuousOn h.cQ)
  exact (h.limit hz hN hb).congr (fun n => (DD_eq _ h.open_s (v := R) i j h.cont hc hb
    (fun w hw => h.first w hw _) (fun w hw => h.second w hw _ _) hz).symm)

local notation "L" => Filter.curry (atTop : Filter ℕ) (atTop : Filter ℕ)

lemma converge {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    {f : ℕ × ℕ → (Ω) → ℝ} (hf : ∀ k, Continuous (f k))
    (hu : ∀ n, TendstoUniformly (fun m => f (n,m)) (jitter R p z) atTop)
    {q : ℕ × ℕ → P}
    (hq : ∀ k, q k ≤ Q z + (2*d k.1) • 1)
    (hdiag : ∀ k i, (q k).diag i = (N k.1).D i (f k) / (N k.1).E (f k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ‖q k - Q z‖ ≤ ε ∧ ∀ i j,
      |(N k.1).DD i j (f k) / (N k.1).E (f k) - contract a (q k) (R i) (R j)| ≤ ε := by
  have hp := (h.pos _ (by simpa only [point_origin] using hz origin : z ∈ s)).ne'
  have eLim : Tendsto (fun k => (N k.1).E (f k)) L (𝓝 (p z)) :=
    two_lim (h.limit hz hN h.cont)
      (fun n => (N n).tendsto_E (.of_forall fun m => hf _) (hu n))
  have ub : Tendsto (fun k => Q z + (2*d k.1) • 1) L (𝓝 (Q z)) := by
    simpa using (hd.comp (tendsto_fst.mono_left curry_le_prod :
      Tendsto Prod.fst L atTop) |>.const_mul 2).smul_const 1 |>.const_add (Q z)
  have qt : Tendsto q L (𝓝 (Q z)) := by
    refine trace_squeeze ub hq fun i => ?_
    simp_rw [hdiag]
    have td : Tendsto (fun k => (N k.1).D i (f k)) L (𝓝 (p z * (Q z).diag i)) :=
      two_lim (h.dLim hz hN i)
        (fun n => (N n).tendsto_D i (.of_forall fun m => hf _) (hu n))
    simpa only [mul_div_cancel_left₀ _ hp] using! td.div eLim hp
  have : (L).NeBot := by
    rw [Filter.neBot_iff]
    intro hb
    have hh : ∀ᶠ _ in L, False := hb.symm ▸ eventually_bot
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  refine Eventually.exists (f := L) (Eventually.and ?_ ?_)
  · simpa using ((qt.sub_const (Q z)).norm.eventually (ge_mem_nhds (by simpa using hε)))
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have td : Tendsto (fun k => (N k.1).DD i j (f k)) L (𝓝 (p z * contract a (Q z) (R i) (R j))) :=
    two_lim (h.ddLim hz hN i j)
      (fun n => (N n).tendsto_DD i j (.of_forall fun m => hf _) (hu n))
  exact ((td.div eLim hp).sub (((cc a (R i) (R j)).tendsto _).comp qt)).abs.eventually
    (ge_mem_nhds (by simpa only [mul_div_cancel_left₀ _ hp, sub_self, abs_zero] using hε))

omit hN

public theorem accurate [NoiseExistence] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : Noise) (d δ : ℝ), 0 < d ∧ d ≤ ε ∧ 0 < δ ∧ Accurate N a p Q z ε d δ := by
  let d (n : ℕ) := min (1 / (n+1 : ℝ)) ε
  have hd (n) : 0 < d n := lt_min (by positivity) hε
  have hd0 : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun n => (hd n).le) (fun n => min_le_left ..)
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose N hrad hsupp using fun n => h.noise hz _ (hd n)
  have hN : Tendsto (fun n => (N n).radius) atTop (𝓝 0) :=
    squeeze_zero (fun n => (N n).radius_pos.le) hrad hd0
  by_contra hf
  have fail (k : ℕ × ℕ) : ∃ f : (Ω) → ℝ, ∃ q : P, Continuous f ∧
      (∀ θ, |f θ - p (point R z θ)| ≤ d k.2 * p (point R z θ)) ∧
      q ≤ Q z + (2*d k.1) • 1 ∧
      (∀ i, q.diag i = (N k.1).D i f / (N k.1).E f) ∧
      ¬(‖q - Q z‖ ≤ ε ∧ ∀ i j,
        |(N k.1).DD i j f / (N k.1).E f - contract a q (R i) (R j)| ≤ ε) := by
    by_contra hk
    refine hf ⟨_, _, _, hd k.1, min_le_right .., hd k.2, hsupp k.1, ?_⟩
    intro f q hc hp hu hh
    by_contra hn
    exact hk ⟨f,q,hc,hp,hu,hh,hn⟩
  choose f q hc hp hu hh hn using fail
  obtain ⟨k,hk⟩ := h.converge hz hN hd0 hc
    (fun n => uniform (h.cp hz) hd hd0 (fun m => hp (n,m))) hu hh hε
  exact hn k hk

end Jet
end OAI.NumberTheory.BSD.C10.Pair
