module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroParaNonlinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBilinear

/-!
# Nonlinear expansion

Proof of the paralinearization formula (contract `ParaNonlinearAPI`).
We follow the telescoping strategy of A4, with non-endpoint estimates.
Writing Sₖ for low pass at K=2^k and a for the derivative of G,
the high band at k+1 is estimated using
```
   G(Sₖv + w) − G(Sₖv) − L · w,   w = Sₖ₊₁v − Sₖv,
   L = low pass of a(v) at scale ≍ K^0.8.
```
Along this line the derivative of the error is
```
   (a(Sₖv + θ • w) − L) · w.
```
Our estimates are tame estimates on boxes. For this last display,
Moser and smoothing give the gain needed on the first factor at low order;
the case with most derivatives on that factor is also controlled because
w has good decay at low order.

We start with some general lemmas transferring derivative estimates to
bounds for differences, via the MVT.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro Set Filter Topology
open scoped FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

variable {b : Budget} {D : Hy Box} {A : Hy ℝ}

/-! ## MVT in the gauge setting -/

namespace Gauge
section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E} {r : ℝ}

lemma Valid.convex_ball_set (hp : p.Valid) (r : ℝ) : Convex ℝ {x | p x r} := by
  intro x hx y hy a c ha hc h
  have := hp.add (hp.smul a hx) (hp.smul c hy)
  rwa [abs_of_nonneg ha, abs_of_nonneg hc, ← add_mul, h, one_mul] at this

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma face_tendsto {ι : Type*} {l : Filter ι} {d : Box} {f : Face}
    {u : ι → Cu E} {v : Cu E} (hf : f.In d.axes)
    (hu : d.At (Filter.Tendsto (fun i => (u i : E)) l (𝓝 v))) :
    Filter.Tendsto (fun i => d.coeff f.axes (f.pull (u i))) l (𝓝 (d.coeff f.axes (f.pull v))) := by
  simp only [Box.coeff, cdif]
  apply tendsto_const_nhds.smul
  refine tendsto_finsetSum _ fun t _ => Filter.Tendsto.const_smul ?_ _
  exact @Face.In.pull _ _ hf _ hu ⟨t⟩

variable [LocallyConvexSpace ℝ E]

/-- MVT for paths in a locally convex space. -/
lemma mvt_slope {s : Set E} (hs : Convex ℝ s) (hc : IsClosed s)
    {u v : ℝ → E}
    (hu : ∀ t ∈ Icc 0 1, Filter.Tendsto (slope u t) (𝓝[≠] t) (𝓝 (v t)))
    (hv : ∀ t ∈ Icc 0 1, v t ∈ s) :
    u 1 - u 0 ∈ s := by
  by_contra hn
  obtain ⟨L, _, h, h'⟩ := geometric_hahn_banach_point_closed hs hc hn
  have hd t (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (fun t => L (u t)) (L (v t)) t :=
    hasDerivAt_iff_tendsto_slope.mpr
      (((L.continuous.tendsto _).comp (hu t ht)).congr
        (fun a => by rw [Function.comp_apply, slope_def_module, slope_def_module, map_smul, map_sub]))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  rw [map_sub] at h
  simp only [sub_zero, div_one] at he
  exact (he.symm ▸ h : L (v t) < _).not_gt (h' _ (hv t (Ioo_subset_Icc_self ht)))

lemma Valid.box_mvt (hp : p.Valid) (hc : IsClosed {x | p x r})
    {d : Box} {u v : ℝ → Cu E}
    (hu : ∀ t ∈ Icc 0 1, d.At (Filter.Tendsto (slope (fun t => (u t : E)) t)
      (𝓝[≠] t) (𝓝 (v t))))
    (hv : ∀ t ∈ Icc 0 1, p.box d (v t) r) :
    p.box d (u 1 - u 0) r := by
  intro f hf
  change p (d.coeff _ (f.pull (u 1) - f.pull (u 0))) r
  rw [Box.coeff, cdif_sub, smul_sub]
  refine mvt_slope (hp.convex_ball_set r) hc
    (u := fun t => d.coeff f.axes (f.pull (u t))) (v := fun t => d.coeff f.axes (f.pull (v t))) ?_
    (fun t ht => hv t ht f hf)
  intro t ht
  refine (face_tendsto (u := slope u t) hf (hu t ht)).congr fun a => ?_
  rw [slope_def_module, slope_def_module]
  change d.coeff _ ((a-t)⁻¹ • (f.pull (u a) - f.pull (u t))) = _
  simp only [Box.coeff]
  rw [cdif_const_smul, smul_comm, cdif_sub, smul_sub _ (cdif ..)]

end
end Gauge

namespace Ultra.EvValid

lemma telescope {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)}
    (hp : EvValid p) (u : Hy (ℕ → E)) {err : ℕ → ℝ} (he : Summable err)
    (hu0 : u 0 ≲g[b, p] A)
    (hu : ∀ k : Hy ℕ, u (k+1) - u k ≲g[b, p] err k * A)
    (N : Hy ℕ) : u N ≲g[b, p] A := by
  suffices u N - u 0 ≲g[b, p] A from
    (hp.add this hu0).congr (.of_forall (sub_add_cancel ..))
  obtain ⟨C, hC, hc, h⟩ := hp.uniform (fun _ => True)
    (fun k => u (k+1) - u k) (fun k => err k * A) (fun k _ => hu k)
  let M := ∑' k, |err k|
  refine ⟨C * M * |A|, ?_, GRel.scale (hC.mul_left (b.of_bound (.const M))) A⟩
  filter_upwards [hp.ev, hc, h] with i hp hc h
  have hs := hp.sum (t := Finset.range N) (fun k _ => h k trivial)
  rw [Finset.sum_range_sub] at hs
  refine hp.mono hs ?_
  simp only [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [mul_assoc C M]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (he.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)) (abs_nonneg _)) hc.le

end Ultra.EvValid

variable {n d : ℕ} {E F : Type} {r s t : ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "H(" r "," D ")" => Gauge.box (torGauge (sob r)) D

namespace Ultra.GBound

lemma box_tor_mvt (hs : (n:ℝ)/2 < s) (u v : Hy (ℝ → Cu (V n → E)))
    (hu : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) →
      Ev (D.At (∀ x, HasDerivAt (fun t => u t x) (v t x) t)))
    (hv : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → v t ≲g[b, H(s,D)] A) :
    u 1 - u 0 ≲g[b, H(s,D)] A := by
  have h : Ev (∀ t ∈ Icc 0 1, D.At (∀ x, HasDerivAt (fun t => u t x) (v t x) t)) :=
    ev_forall'.mpr (fun t => ev_imp.mpr (hu t))
  obtain ⟨C, hC, _, hb⟩ := ((torGauge_evValid _).box D).uniform_const (fun t => t ∈ Icc 0 1) v A hv
  refine ⟨C, ?_, hC⟩
  filter_upwards [h, hb] with i h hb
  exact (torGauge_valid _).box_mvt (isClosed_torBall (fits_one_sob hs) _)
    (fun t ht _ he => tendsto_pi_nhds.mpr fun x => hasDerivAt_iff_tendsto_slope.mp (h t ht he x)) hb

lemma box_tor_limit (hs : (n:ℝ)/2 < s) (u : Hy (ℕ → Cu (V n → E))) {v : HC (V n → E)}
    (hu : ∀ k : Hy ℕ, u k ≲g[b, H(s,D)] A)
    (ht : Ev (D.At (Tendsto (fun k => (u k : V n → E)) atTop (𝓝 v)))) :
    v ≲g[b, H(s,D)] A := by
  obtain ⟨C, hC, _, hb⟩ := ((torGauge_evValid _).box D).uniform_const
    (fun _ => True) u A (fun k _ => hu k)
  refine ⟨C, ?_, hC⟩
  filter_upwards [hb, ht] with i hb ht f hf
  exact (isClosed_torBall (fits_one_sob hs) C).mem_of_tendsto (Gauge.face_tendsto hf ht)
    (.of_forall fun k => hb k trivial f hf)

attribute [local irreducible] GBound Gauge.box

variable {v : HC (V n → E)}

lemma box_weightPhys (hv : v ≲g[b, H(s,D)] A) (p : Patch n) :
    p.weightPhys v ≲g[b, H(s,D)] A :=
  let ⟨C, _, h⟩ := p.bd_weightPhys (E := E) s
  hv.box_map (torGauge_evValid _) p.weightPhys fun _ hv =>
    hv.map_constant C (.of_forall h)

lemma box_blendPhys (st : Stencil n) (u : HC (Patch n → V n → E))
    (hu : ∀ p, u p ≲g[b, H(s,D)] A) :
    st.blendPhys u ≲g[b, H(s,D)] A := by
  refine (((torGauge_evValid _).box D).sum
    (z := fun i => (st.patch i).weightPhys (u (st.patch i)))
    (t := Finset.univ) (fun i _ => (hu _).box_weightPhys (st.patch i))).congr ?_
  exact .of_forall (funext fun _ => by rw [st.blendPhys_eq, Finset.sum_apply])

variable [FiniteDimensional ℝ E]

lemma box_lowPhys (hv : v ≲g[b, H(s,D)] A)
    (p : Patch n) (hst : s ≤ t) (k : Hy ℕ) :
    p.lowPhys k v ≲g[b, H(t,D)] dyad k ^ (t-s) * A :=
  let ⟨C, _, h⟩ := p.bd_lowPhys (E := E) hst
  hv.box_map (torGauge_evValid _) (p.lowPhys k) fun _ hv =>
    hv.map_factor (b.of_bound (.const_mul C .rfl)) (.of_forall (h k))

lemma box_sub_lowPhys (hv : v ≲g[b, H(s,D)] A)
    (p : Patch n) (hst : t ≤ s) (k : Hy ℕ) :
    v - p.lowPhys k v ≲g[b, H(t,D)] dyad k ^ (t-s) * A :=
  let ⟨C, _, h⟩ := p.bd_sub_lowPhys (E := E) hst
  hv.box_sub_map (torGauge_evValid _) (p.lowPhys k) fun _ hv =>
    hv.map_factor (b.of_bound (.const_mul C .rfl)) (.of_forall (h k))

lemma box_bandPhys (hv : v ≲g[b, H(s,D)] A)
    (p : Patch n) (t : ℝ) (k : Hy ℕ) :
    p.bandPhys k v ≲g[b, H(t,D)] dyad k ^ (t-s) * A :=
  let ⟨C, _, h⟩ := p.bd_bandPhys (E := E) s t
  hv.box_map (torGauge_evValid _) (p.bandPhys k) fun _ hv =>
    hv.map_factor (b.of_bound (.const_mul C .rfl)) (.of_forall (h k))

end Ultra.GBound

attribute [local irreducible] GBound Gauge.box

namespace Micro.Expansion

open Micro.ParaCfg

/-! ## Telescoping the nonlinearity -/

def jac (G : V n × E → F) (z : V n × E) : E →L[ℝ] F :=
  fderiv ℝ (fun v => G (z.1, v)) z.2

def coeff (G : V n × E → F) (v : V n → E) (x : V n) := jac G (x, v x)

lemma growth_jac {G : Hy (V n × E → F)} {m : ℕ} (h : TorGrowth b (m+1) G) :
    TorGrowth b m (jac G) where
  per := by
    filter_upwards [h.per] with i hp v x k
    simp only [jac]
    rw [show (fun v => G (x+grid k, v)) = _ from funext (fun v => hp v x k)]
  jet x v hv := by
    refine ((h.fderiv.map ((ContinuousLinearMap.inr ℝ _ _).precomp F)).jet x v hv).congr ?_
    filter_upwards [(h.jet x v hv).cd] with i hd
    filter_upwards [hd.eventually (by simp)] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right ..)).fderiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

section

variable (p : Patch n) (G : V n × E → F) (v : V n → E) (k : ℕ)

/-- Interpolation between consecutive low passes. -/
def line (θ : ℝ) : V n → E :=
  p.lowPhys k v + θ • p.bandPhys (k+1) v

/-- Smoothed coefficient. -/
def L := p.lowPhys (slow (k+1)) (coeff G v)

def path (θ : ℝ) (x : V n) :=
  G (x, line p v k θ x) - θ • (L p G v k x (p.bandPhys (k+1) v x))

def dpath (θ : ℝ) (x : V n) :=
  ((coeff G (line p v k θ) - L p G v k) x) (p.bandPhys (k+1) v x)

lemma hasDerivAt_path (θ : ℝ) (x : V n)
    (h : DifferentiableAt ℝ (fun v => G (x,v)) (line p v k θ x)) :
    HasDerivAt (fun t => path p G v k t x) (dpath p G v k θ x) θ := by
  have hs {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (w : X) :
      HasDerivAt (fun t => t • w) w θ := by simpa using (hasDerivAt_id' θ).smul_const w
  exact (h.hasFDerivAt.comp_hasDerivAt θ
    ((hs _).const_add (p.lowPhys k v x))).sub (hs _)

/-- Partial sum approximation to the remainder. -/
def approx :=
  (fun x => G (x, p.lowPhys k v x)) - p.highSum 0 k (coeff G v) v

lemma approx_zero :
    approx p G v 0 = (fun x => G (x, p.lowPhys 0 v x)) := by
  simp [approx, Patch.highSum]

lemma approx_step :
    approx p G v (k+1) - approx p G v k = path p G v k 1 - path p G v k 0 := by
  rw [approx, approx, Patch.highSum, Patch.highSum, Finset.sum_Ioc_succ_top (Nat.zero_le k)]
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, path, L, line, one_smul, zero_smul, add_zero, sub_zero,
    Pi.zero_apply, p.bandPhys_succ, LinearMap.sub_apply, add_sub_cancel]
  exact (by intros; abel : ∀ a b c d : F, a - (b+c) - (d-b) = a-c-d) _ _ _ _

/-- High part configuration. -/
def high (st : Stencil n) : ParaCfg n where
  stencil := st
  start := 0
  coarse := false

lemma approx_tendsto [ParaAPI] (st : Stencil n) (hr : n + 3 ≤ r)
    (hf : (torGauge (sob r)).mem v) (ha : (torGauge (sob r)).mem (coeff G v))
    (hg : ∀ x, ContinuousAt (fun w => G (x,w)) (v x)) :
    Tendsto (fun k => st.blendPhys (fun p => approx p G v k)) atTop
      (𝓝 ((high st).premainder G v)) := by
  have hs : (n:ℝ)/2 < r := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h : Tendsto (fun k => st.blendPhys (fun p x => G (x, p.lowPhys k v x))) atTop
      (𝓝 (fun x => G (x,v x))) := by
    rw [← st.blendPhys_const (fun x => G (x,v x))]
    exact st.blendPhys_tendsto fun i => tendsto_pi_nhds.mpr fun x =>
      (hg x).tendsto.comp (tendsto_pi_nhds.mp ((st.patch i).tendsto_lowPhys hs hf) x)
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, ha⟩ := ha
  exact (h.sub ((high st).tendsto_high rfl hr hs ha hf)).congr fun k =>
    (map_sub st.blendPhys _ _).symm

end

/-! ## Box estimates -/

open Micro.Dyadic Ultra.Dyadic

variable {v : HC (V n → E)} {G : Hy (V n × E → F)}

lemma line_range (hv : v ≲g[b, H(r,D)] 1) (p : Patch n) (k : Hy ℕ)
    {θ : Hy ℝ} (hθ : θ ≲[b] 1) :
    (∀ t, r ≤ t → line p v k θ ≲g[b, H(t,D)] dyad (k+1) ^ (t-r)) ∧
    (∀ t, t ≤ r → line p v k θ - v ≲g[b, H(t,D)] dyad (k+1) ^ (t-r)) := by
  have h := (torGauge_evValid (E := E) (n := n))
  have h1 t := ((h (sob t)).box D).smul hθ (hv.box_bandPhys p t (k+1))
  simp only [one_mul, mul_one] at h1
  have h2 (a : ℝ) : dyad k ^ a * 1 ≲ dyad (k+1) ^ a := by
    simpa using (poweq (dp _) (dp _) (dyad_cmp k) a).2
  refine ⟨fun t ht => ((h _).box D).add ((hv.box_lowPhys p ht k).trans_base (h2 _)) (h1 t),
    fun t ht => (((h _).box D).sub (h1 t)
      ((hv.box_sub_lowPhys p ht k).trans_base (h2 _))).congr ?_⟩
  have he (x y z : V n → E) : x - (y - z) = z + x - y := by rw [sub_sub_eq_add_sub, add_comm]
  exact .of_forall (funext fun _ => he _ _ _)

omit [FiniteDimensional ℝ F] in
lemma diff_at [TorBoxAPI] {m : ℕ} (hg : TorGrowth b (m+1) G) (hr : (n:ℝ)/2 < r)
    (hv : v ≲g[b, H(r,D)] 1) :
    Ev (D.At (∀ x, DifferentiableAt ℝ (fun v => G (x,v)) (v x))) := by
  simp only [Box.At, onCube_iff, ev_forall, ev_imp]
  intro e he
  refine ev_forall'.mpr fun x => ?_
  exact (hg.vertical x _ ((hv.vertex he).tor_eval hr x)).cd.mono
    fun h => h.differentiableAt (by simp)

/-- Bundle the hypotheses about regularity and scales. -/
structure Bounds (b : Budget) (D : Hy Box) (d : ℕ) (r s t : ℝ) (A : Hy ℝ)
    (G : Hy (V n × E → F)) (v : HC (V n → E)) : Prop extends NonlinearGain n r s t where
  v0 : v ≲g[b, H(r,D)] 1
  v1 : v ≲g[b, H(s,D)] A
  cost : 1 ≲[b] A
  dim : Ev (D.dim ≤ d)
  growth : TorGrowth b (⌈t⌉₊+d+2) G

def low (n : ℕ) := (n:ℝ)+2

private lemma low_ok (n : ℕ) : 1 + (n:ℝ)/2 < low n := by
  unfold low; linarith [Nat.cast_nonneg (α := ℝ) n]

namespace Bounds

variable (h : Bounds b D d r s t A G v)
include h

section
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma lr : low n ≤ r := by unfold low; linarith only [h.low]
lemma rt : r ≤ t := h.input.trans h.output
lemma regular : 1 + (n:ℝ)/2 < r := (low_ok n).trans_le h.lr
lemma regular' : (n:ℝ)/2 < r := by linarith only [h.regular]
lemma dim_pow : b.PowClosed D.dim := (Budget.PowClosed.const d).of_le h.dim

end

omit [FiniteDimensional ℝ F] in
lemma b_line (p : Patch n) (k : Hy ℕ) {θ : Hy ℝ} (hθ : θ ≲[b] 1) :
    line p v k θ ≲g[b, H(r,D)] 1 := by
  simpa only [sub_self, Real.rpow_zero] using (line_range h.v0 p k hθ).1 r le_rfl

variable [MoserAPI]

lemma b_coeff : coeff G v ≲g[b, H(r,D)] 1 :=
  h.v0.box_tor_comp h.v0 h.regular le_rfl .rfl h.dim
    ((growth_jac h.growth).of_le (by have := Nat.ceil_mono h.rt; omega))

lemma b_hi (p : Patch n) (k : Hy ℕ) {θ : Hy ℝ} (hθ : θ ≲[b] 1) :
    coeff G (line p v k θ) - L p G v k ≲g[b, H(t,D)] dyad (k+1) ^ (t-r) := by
  have hp := dp (k+1)
  have hx := done' (k+1)
  have h1 := (h.b_line p k hθ).box_tor_comp ((line_range h.v0 p k hθ).1 t h.rt)
    h.regular h.rt (b.of_bound (by simpa using powinc hp hx (sub_nonneg.mpr h.rt))) h.dim
    ((growth_jac h.growth).of_le (by omega))
  refine ((torGauge_evValid _).box D).sub h1
    ((h.b_coeff.box_lowPhys p h.rt (slow (k+1))).trans_base ?_)
  simp only [mul_one]
  exact (slow_pow _ _).1.trans (powinc hp hx (by linarith only [h.rt]))

lemma b_lo (p : Patch n) (k : Hy ℕ) {θ : Hy ℝ} (hθ : θ ≲[b] 1) :
    coeff G (line p v k θ) - L p G v k ≲g[b, H(low n,D)] dyad (k+1) ^ (0.8 * (low n - r)) := by
  have hp := dp (k+1)
  have hx := done' (k+1)
  have hd := (line_range h.v0 p k hθ).2 (low n) h.lr
  have hv := h.v0.box_tor_of_le h.lr
  have h1 : coeff G (line p v k θ) - coeff G v ≲g[b, H(low n,D)] dyad (k+1) ^ (low n-r) := by
    have h1 := hv.box_tor_comp_sub hv hd (by simpa only [one_mul] using hd)
      (low_ok n) le_rfl .rfl (b.of_bound (by simpa using powinc hp hx (sub_nonpos.mpr h.lr)))
      (hp.mono fun hp => (Real.rpow_pos_of_pos hp _).ne') h.dim
      ((growth_jac h.growth).of_le (by have := Nat.ceil_mono (h.lr.trans h.rt); omega))
    simp only [one_mul] at h1
    exact h1
  refine (((torGauge_evValid _).box D).add
    (h1.trans_base (powinc hp hx (by linarith only [h.lr])))
    ((h.b_coeff.box_sub_lowPhys p h.lr (slow (k+1))).trans_base ?_)).congr ?_
  · simpa only [mul_one] using (slow_pow (k+1) (low n - r)).1
  · exact .of_forall (funext fun _ => sub_add_sub_cancel ..)

variable [TorBoxAPI]

lemma b_dpath (p : Patch n) (k : Hy ℕ) {θ : Hy ℝ} (hθ : θ ≲[b] 1) :
    dpath p G v k θ ≲g[b, H(t,D)] dyad (k+1) ^ (-0.5 : ℝ) * A := by
  have hb (x y : ℝ) (he : x+y ≤ -0.5) :
      dyad (k+1) ^ x * (dyad (k+1) ^ y * A) ≲[b] dyad (k+1) ^ (-0.5 : ℝ) * A := by
    simp only [← mul_assoc, ← Real.rpow_add (dyad_pos _)]
    exact b.of_bound ((powinc (dp _) (done' _) he).mul .rfl)
  exact (h.b_lo p k hθ).box_tor_bilin_tame (h.b_hi p k hθ)
    (h.v1.box_bandPhys p _ _) (h.v1.box_bandPhys p _ _) (ContinuousLinearMap.id ℝ _)
    (by linarith only [low_ok n]) (h.lr.trans h.rt) h.dim_pow
    (hb _ _ (by unfold low; linarith only [h.gain, h.low]))
    (hb _ _ (by unfold low; linarith only [h.gain]))

lemma b_step (p : Patch n) (k : Hy ℕ) :
    approx p G v (k+1) - approx p G v k ≲g[b, H(t,D)] dyad (k+1) ^ (-0.5 : ℝ) * A := by
  have hb (θ : Hy ℝ) (hθ : Ev (θ ∈ Icc 0 1)) : θ ≲[b] 1 :=
    b.of_bound (.of_le (hθ.mono fun h => h.1) (hθ.mono fun h => h.2))
  simp only [approx_step]
  refine GBound.box_tor_mvt (h.regular'.trans_le h.rt)
    (fun t => path p G v k t) (fun t => dpath p G v k t) ?_
    (fun t ht => h.b_dpath p k (hb t ht))
  intro t ht
  filter_upwards [diff_at h.growth h.regular' (h.b_line p k (hb t ht))] with i hd _ he x
  exact hasDerivAt_path p G v k t x (hd he x)

omit [TorBoxAPI] in
lemma b_init (p : Patch n) :
    approx p G v 0 ≲g[b, H(t,D)] A := by
  have hv := (h.v0.box_lowPhys p h.rt 0).trans_base (.const (dyad 0 ^ (t-r) * 1))
  simp only [approx_zero]
  exact (hv.box_tor_comp hv (h.regular.trans_le h.rt) le_rfl .rfl h.dim
    (h.growth.of_le (by omega))).trans h.cost

lemma b_approx (p : Patch n) (N : Hy ℕ) :
    approx p G v N ≲g[b, H(t,D)] A := by
  refine ((torGauge_evValid _).box D).telescope (fun k => approx p G v k)
    (err := fun k => dyad (k+1) ^ (-0.5 : ℝ)) ?_ (h.b_init p) (h.b_step p) N
  simp only [dyad, ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)]
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).comp_injective Nat.succ_injective

variable [ParaAPI]

lemma b_high (st : Stencil n) :
    (high st).premainder G v ≲g[b, H(t,D)] A := by
  refine GBound.box_tor_limit (h.regular'.trans_le h.rt)
    (fun N => st.blendPhys (fun p => approx p G v N))
    (fun N => GBound.box_blendPhys st _ (fun p => h.b_approx p N)) ?_
  filter_upwards [h.v0.mem, h.b_coeff.mem, diff_at h.growth h.regular' h.v0]
    with i hv ha hd _ he
  exact approx_tendsto G v st h.low
    ⟨_, Gauge.box_at hv.choose_spec he⟩ ⟨_, Gauge.box_at ha.choose_spec he⟩
    (fun x => (hd he x).continuousAt)

lemma remainder [ParaPhysAPI] {c : Hy (ParaCfg n)} (hc : SmallCfg b c) :
    c.premainder G v ≲g[b, H(t,D)] A := by
  obtain ⟨st, he⟩ := hc.1
  have h1 := h.b_coeff.box_change_phys h.v0 h.dim_pow h.low h.lr
    ((high st).small_const b) hc (he.mono fun he => he.symm) t
  simp only [one_mul] at h1
  exact (((torGauge_evValid _).box D).add (h.b_high st) (h1.trans h.cost)).congr
    (.of_forall (funext fun _ => sub_add_sub_cancel ..))

end Bounds
end Micro.Expansion

theorem Micro.makeParaNonlinearAPI [ParaAPI] [ParaPhysAPI] [TorBoxAPI] [MoserAPI] :
    ParaNonlinearAPI where
  box_premainder hv hv' hr hA hc hD hG :=
    Expansion.Bounds.remainder ⟨hr, hv, hv', hA, hD, hG⟩ hc

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.makeParaNonlinearAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
