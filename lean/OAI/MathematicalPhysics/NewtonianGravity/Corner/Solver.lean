module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
namespace OAI.MathematicalPhysics.NewtonianGravity.Corner
section

abbrev K := ℕ∞ × ℕ∞

theorem zero_or_succ (i : ℕ∞) : i = 0 ∨ ∃ k, i = k + 1 := by
  induction i with
  | top => exact .inr ⟨⊤, (WithTop.top_add _).symm⟩
  | coe i =>
    cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨i, Nat.cast_succ i⟩

theorem continuous_of_tendsto {E : Type*} [TopologicalSpace E] {f : ℕ∞ → E}
    (h : Tendsto (fun n : ℕ => f n) atTop (𝓝 (f ⊤))) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun i => ?_
  induction i with
  | top =>
    intro s hs
    obtain ⟨n, hn⟩ := eventually_atTop.mp (h.eventually hs)
    refine (lt_mem_nhds (ENat.natCast_lt_top n)).mono fun i hi => ?_
    induction i with
    | top => exact mem_of_mem_nhds hs
    | coe i => exact hn i (ENat.natCast_lt_natCast.mp hi).le
  | coe i =>
    rw [ContinuousAt, ENat.nhds_natCast]
    exact tendsto_pure_nhds _ _

section Pow
variable {R : Type*} [SeminormedRing R]

/-- Powers of a contraction, extended by zero at infinity. -/
def decay (a : R) : ℕ∞ → R :=
  ENat.recTopCoe 0 (fun n => a ^ n)

@[simp] theorem decay_top (a : R) : decay a ⊤ = 0 := rfl

@[simp] theorem decay_nat (a : R) (n : ℕ) : decay a n = a ^ n := rfl

@[simp] theorem decay_zero (a : R) : decay a 0 = 1 := pow_zero a

theorem decay_succ (a : R) (i : ℕ∞) : decay a (i + 1) = a * decay a i := by
  induction i with
  | top => simp
  | coe i =>
    rw [← Nat.cast_succ, decay_nat, decay_nat, pow_succ']

theorem continuous_decay {a : R} (ha : ‖a‖ < 1) : Continuous (decay a) :=
  continuous_of_tendsto (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha)

end Pow

section Eval

variable {K' : Type*} [TopologicalSpace K'] [CompactSpace K']
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω}

theorem norm_decay_apply_le {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) (i : ℕ∞) (x : E) :
    ‖decay A i x‖ ≤ ‖x‖ := by
  induction i with
  | top => simp
  | coe i =>
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, decay_succ, mul_apply_eq_comp]
      exact (A.le_opNorm_of_le ih).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

theorem cont_partial {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {x : E × F}
    (hf : ContDiffAt ℝ k (Function.uncurry f) x) (hk : 1 ≤ k) :
    ContinuousAt (fun z : E × F => fderiv ℝ (f z.1) z.2) x := by
  have hg : ContDiffAt ℝ k (Function.uncurry fun z : E × F => f z.1) (x, x.2) :=
    ContDiffAt.comp (f := fun z : (E × F) × F => (z.1.1, z.2)) (x, x.2) hf
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hg.fderiv (m := 0) contDiffAt_snd ((zero_add 1).trans_le hk)).continuousAt

theorem cd_eval {f : E → C(K', F)} {x : E}
    (hf : ContDiffAt ℝ k f x) (a : K') :
    ContDiffAt ℝ k (fun y => f y a) x :=
  (ContinuousMap.evalCLM ℝ (M := F) a).contDiff.contDiffAt.comp x hf

open Metric

private theorem op_bound {n : ℕ} {f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ v ∈ closedBall 0 1, ‖f v‖ ≤ ε) :
    ‖f‖ ≤ ε := by
  refine ContinuousMultilinearMap.opNorm_le_bound hε fun v => ?_
  let w := fun i => ‖v i‖⁻¹ • v i
  have hw : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    dsimp [w]; rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one
  have he : (fun i => ‖v i‖ • w i) = v := by
    funext i
    by_cases hi : v i = 0
    · simp [hi]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hi) _
  have hp := f.map_smul_univ (fun i => ‖v i‖) w
  rw [he] at hp
  have hprod : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [hp, norm_smul, Real.norm_of_nonneg hprod, mul_comm]
  exact mul_le_mul_of_nonneg_right (h w (mem_closedBall_zero_iff.mpr hw)) hprod

theorem tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {a : Y} (hs : IsCompact s) {P : X → Y → Prop}
    (h : ∀ x ∈ s, ∀ᶠ z in 𝓝 (x, a), P z.1 z.2) :
    ∀ᶠ y in 𝓝 a, ∀ x ∈ s, P x y :=
  hs.eventually_forall_of_forall_eventually (P := fun y x => P x y)
    fun x hx => (continuous_swap.tendsto (a, x)).eventually (h x hx)

variable [FiniteDimensional ℝ E]

private theorem eval_aux {n : ℕ} {f : E → C(K', F)} {s : Set E}
    (hf : ∀ y ∈ s, ContDiffAt ℝ k f y) (hn : n ≤ k) (hs : IsCompact s)
    (a : K') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ y ∈ s,
      ‖iteratedFDeriv ℝ n (fun x => f x b - f x a) y‖ ≤ ε := by
  let g (p : E × (Fin n → E)) := iteratedFDeriv ℝ n f p.1 p.2
  have hg : ∀ᶠ b in 𝓝 a, ∀ p ∈ s ×ˢ closedBall 0 1, ‖g p b - g p a‖ ≤ ε := by
    refine tube (hs.prod (isCompact_closedBall _ _)) fun p hp => ?_
    have hgp : ContinuousAt g p :=
      (((hf p.1 hp.1).continuousAt_iteratedFDeriv hn).comp continuousAt_fst).eval continuousAt_snd
    have hc : ContinuousAt (g ∘ Prod.fst) (p, a) := hgp.comp (x := (p, a)) continuousAt_fst
    have hd : ContinuousAt (fun z => ‖g z.1 z.2 - g z.1 a‖) (p, a) :=
      ((hc.eval continuousAt_snd).sub (hc.eval continuousAt_const)).norm
    apply hd.eventually (p := (· ≤ ε))
    exact ge_mem_nhds (by simpa)
  filter_upwards [hg] with b hb y hy
  let L : C(K', F) →L[ℝ] F := ContinuousMap.evalCLM ℝ b - ContinuousMap.evalCLM ℝ a
  change ‖iteratedFDeriv ℝ n (L ∘ f) y‖ ≤ ε
  rw [L.iteratedFDeriv_comp_left (hf y hy) hn]
  exact op_bound hε.le fun v hv => hb (y, v) ⟨hy, hv⟩

/-- Differentiated convergence on evaluation. -/
theorem cConv_eval {f : E → C(K', F)} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y)
    {ι : Type*} {a : ι → K'} {b : K'} {l : Filter ι} (ha : Tendsto a l (𝓝 b)) :
    CConv k l x (fun i y => f y (a i)) (fun y => f y b) := by
  obtain ⟨r, hr, hc⟩ := nhds_basis_closedBall.eventually_iff.mp hf
  refine ⟨closedBall x r, closedBall_mem_nhds _ hr,
    fun y hy => cd_eval (hc hy) b, .of_forall fun i y hy => cd_eval (hc hy) (a i),
    fun j hj ε hε => ?_⟩
  have hall : ∀ᶠ z in 𝓝 b, ∀ n ∈ Set.Iic j, ∀ y ∈ closedBall x r,
      ‖iteratedFDeriv ℝ n (fun x => f x z - f x b) y‖ ≤ ε :=
    (eventually_all_finite (Set.finite_Iic _)).mpr fun n hn =>
      eval_aux (fun _ hy => hc hy) ((Nat.cast_le.mpr hn).trans hj) (isCompact_closedBall _ _) b hε
  exact (ha.eventually hall).mono fun i hi y hy =>
    ⟨((cd_eval (hc hy) (a i)).sub (cd_eval (hc hy) b)).of_le hj, fun n hn => hi n hn y hy⟩

end Eval

/-! ### Mixed boundary conditions -/

variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]

/-- Incoming prescribed stable value on `i=0`, outgoing unstable value on `j=0`. -/
structure Boundary (x : C(K, S × U)) (z : S × U) : Prop where
  fst : ∀ j, (x (0, j)).1 = z.1
  snd : ∀ i, (x (i, 0)).2 = z.2

variable {x y : C(K, S × U)} {z w : S × U} {r : ℝ}

theorem mk_norm_le {s : S} {u : U} :
    ‖(s, u)‖ ≤ r ↔ ‖s‖ ≤ r ∧ ‖u‖ ≤ r :=
  max_le_iff

theorem mk_norm_lt {s : S} {u : U} :
    ‖(s, u)‖ < r ↔ ‖s‖ < r ∧ ‖u‖ < r :=
  max_lt_iff

theorem Boundary.sub (hx : Boundary x z) (hy : Boundary y w) :
    Boundary (x - y) (z - w) where
  fst j := congrArg₂ _ (hx.fst j) (hy.fst j)
  snd i := congrArg₂ _ (hx.snd i) (hy.snd i)

theorem Boundary.norm_le (hx : Boundary x z) (hz : ‖z‖ ≤ r)
    (h : ∀ i j, ‖((x (i + 1, j)).1, (x (i, j + 1)).2)‖ ≤ r) :
    ‖x‖ ≤ r := by
  refine x.norm_le_of_nonempty.mpr ?_
  rintro ⟨i, j⟩
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rcases zero_or_succ i with rfl | ⟨k, rfl⟩
    · rw [hx.fst]; exact (norm_fst_le _).trans hz
    · exact (mk_norm_le.mp (h k j)).1
  · rcases zero_or_succ j with rfl | ⟨k, rfl⟩
    · rw [hx.snd]; exact (norm_snd_le _).trans hz
    · exact (mk_norm_le.mp (h i k)).2

end

/-! ### Contractive step relations -/

variable {P S U : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
local notation "X" => S × U

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Good estimates for the step at one label. -/
structure StepOK (k : ℕ∞ω) (q r : ℝ) (G : E → X × X → X) (e : E) : Prop where
  smooth : ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ k (Function.uncurry G) (e, z)
  lip : ∀ {w v}, ‖w‖ ≤ r → ‖v‖ ≤ r → ‖G e w - G e v‖ ≤ q * ‖w - v‖
  small : ‖G e 0‖ < (1 - q) * r

/-- The solution properties at one parameter. -/
structure Sol (G : E → X × X → X) (h : C(K, E)) (r : ℝ) (z : X)
    (x : C(K, X)) : Prop where
  norm_lt : ‖x‖ < r
  boundary : Boundary x z
  step : ∀ i j, G (h (i, j)) (x (i, j + 1), x (i + 1, j)) = ((x (i + 1, j)).1, (x (i, j + 1)).2)
  lip : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ a w v, ‖w‖ ≤ r → ‖v‖ ≤ r →
    ‖G (h a) w - G (h a) v‖ ≤ q * ‖w - v‖

/-! ### Cone comparison -/

/-- Scalar inequality for one step, on norms of differences. -/
def Cone (q a b a' b' : ℝ) : Prop :=
  max a' b ≤ q * max (max a b) (max a' b')

namespace Cone

variable {q : ℝ}

private theorem swap {a b a' b' : ℝ} (h : Cone q a b a' b') : Cone q b' a' b a := by
  unfold Cone
  rw [max_comm, max_comm b', max_comm b a, max_comm (max a' b')]
  exact h

-- The cone where the first component dominates persists backwards;
-- analogously the second component forwards.
private theorem back (hq : q < 1)
    {a b a' b' : ℝ} (h : Cone q a b a' b') (ha : 0 ≤ a) (hd : b' ≤ a') :
    b ≤ a ∧ a' ≤ q * a := by
  unfold Cone at h
  rw [max_eq_left hd, max_assoc, max_comm b a'] at h
  have hm : max a' b ≤ a := by
    by_contra! he
    rw [max_eq_right he.le] at h
    exact (mul_lt_of_lt_one_left (ha.trans_lt he) hq).not_ge h
  rw [max_eq_left hm] at h
  exact ⟨(le_max_right ..).trans hm, (le_max_left ..).trans h⟩

/-- Comparison at every index by exponentially decaying boundary errors. -/
theorem compare (hq0 : 0 ≤ q) (hq : q < 1) {n : ℕ} (a b : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i < n, Cone q (a i) (b i) (a (i + 1)) (b (i + 1))) {i : ℕ} (hi : i ≤ n) :
    max (a i) (b i) ≤ max (q ^ i * a 0) (q ^ (n - i) * b n) := by
  rcases le_total (b i) (a i) with hd | hd
  · rw [max_eq_left hd]
    apply le_max_of_le_left
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih =>
      obtain ⟨hd', hl⟩ := back hq (h i hi) (ha _) hd
      rw [pow_succ', mul_assoc]
      exact hl.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi) hd') hq0)
  · rw [max_eq_right hd]
    apply le_max_of_le_right
    induction hi using Nat.decreasingInduction with
    | self => rw [Nat.sub_self, pow_zero, one_mul]
    | of_succ i hi ih =>
      obtain ⟨hd', hl⟩ := back hq (h i hi).swap (hb _) hd
      rw [show n - i = n - (i + 1) + 1 by omega, pow_succ', mul_assoc]
      exact hl.trans (mul_le_mul_of_nonneg_left (ih hd') hq0)

theorem compare_ray (hq0 : 0 ≤ q) (hq : q < 1) (a b : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, Cone q (a i) (b i) (a (i + 1)) (b (i + 1))) {r : ℝ} (hr : ∀ i, b i ≤ r) (i : ℕ) :
    max (a i) (b i) ≤ q ^ i * a 0 := by
  have ht : Tendsto (fun k : ℕ => q ^ k * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const r
  rw [← max_eq_left (mul_nonneg (pow_nonneg hq0 i) (ha 0))]
  refine ge_of_tendsto (tendsto_const_nhds.max ht) (.of_forall fun k => ?_)
  refine (compare hq0 hq a b ha hb (fun j _ => h j) (Nat.le_add_right i k)).trans ?_
  rw [Nat.add_sub_cancel_left]
  exact max_le_max_left _ (mul_le_mul_of_nonneg_left (hr _) (pow_nonneg hq0 k))

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
/-- A pair of solutions of one Lipschitz step gives the cone inequality. -/
theorem of_step {G : X × X → X} {x x' y y' : X}
    (hx : G (x, x') = (x'.1, x.2)) (hy : G (y, y') = (y'.1, y.2))
    (hl : ‖G (x, x') - G (y, y')‖ ≤ q * ‖(x, x') - (y, y')‖) :
    Cone q ‖x.1 - y.1‖ ‖x.2 - y.2‖ ‖x'.1 - y'.1‖ ‖x'.2 - y'.2‖ := by
  rw [hx, hy] at hl
  exact hl

end Cone

/-! ### Uniqueness on edges -/

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem Boundary.norm_bound {q : ℝ} {x : C(K, X)} {z : X} (hb : Boundary x z)
    (hq : q < 1) (h : ∀ i j, ‖((x (i + 1, j)).1, (x (i, j + 1)).2)‖ ≤ q * ‖x‖) :
    ‖x‖ ≤ ‖z‖ := by
  have hh : ‖x‖ ≤ max ‖z‖ (q * ‖x‖) :=
    hb.norm_le (le_max_left ..) (fun i j => le_max_of_le_right (h i j))
  by_contra! he
  exact hh.not_gt (max_lt he (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt he) hq))

omit [NormedSpace ℝ E] in
theorem norm_pair (x : C(K, E)) (a b : K) : ‖(x a, x b)‖ ≤ ‖x‖ :=
  mk_norm_le.mpr ⟨x.norm_coe_le_norm a, x.norm_coe_le_norm b⟩

namespace Sol

variable {G : E → (S × U) × (S × U) → (S × U)} {h : C(K, E)} {r : ℝ}
variable {x : C(K, S × U)} {z : S × U}

omit [NormedSpace ℝ S] [NormedSpace ℝ U] [NormedSpace ℝ E]

protected theorem norm_sub_le {w : X} {y : C(K, X)}
    (hx : Sol G h r z x) (hy : Sol G h r w y) : ‖x - y‖ ≤ ‖z - w‖ := by
  obtain ⟨q, hq0, hq, hl⟩ := hx.lip
  refine (hx.boundary.sub hy.boundary).norm_bound hq fun i j => ?_
  have hh := hl (i, j) _ _
    ((norm_pair x (i, j + 1) (i + 1, j)).trans hx.norm_lt.le)
    ((norm_pair y (i, j + 1) (i + 1, j)).trans hy.norm_lt.le)
  rw [hx.step, hy.step] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (norm_pair (x - y) _ _) hq0)

theorem norm_le (hx : Sol G h r z x) (h0 : ∀ a, G (h a) 0 = 0) : ‖x‖ ≤ ‖z‖ := by
  have hy : Sol G h r 0 0 := {
    norm_lt := norm_zero.trans_lt ((norm_nonneg _).trans_lt hx.norm_lt)
    boundary := ⟨fun _ => rfl, fun _ => rfl⟩
    step := fun i j => h0 (i, j)
    lip := hx.lip
  }
  simpa only [sub_zero] using hx.norm_sub_le hy

private theorem cones (hx : Sol G h r z x) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i j {y y' : X},
      ‖y‖ ≤ r → ‖y'‖ ≤ r → G (h (i, j)) (y, y') = (y'.1, y.2) →
      Cone q ‖(x (i, j + 1)).1 - y.1‖ ‖(x (i, j + 1)).2 - y.2‖
        ‖(x (i + 1, j)).1 - y'.1‖ ‖(x (i + 1, j)).2 - y'.2‖ := by
  obtain ⟨q, hq0, hq, hl⟩ := hx.lip
  exact ⟨q, hq0, hq, fun i j _ _ hy hy' hs => Cone.of_step (hx.step i j) hs
    (hl _ _ _ ((norm_pair ..).trans hx.norm_lt.le) (mk_norm_le.mpr ⟨hy, hy'⟩))⟩

private theorem bound_sub (hx : Sol G h r z x) (a : K) {y : X} (hy : ‖y‖ ≤ r) :
    ‖x a - y‖ ≤ r + r :=
  (norm_sub_le ..).trans (add_le_add ((x.norm_coe_le_norm a).trans hx.norm_lt.le) hy)

/-- Uniqueness on the left edge with just incoming stable value prescribed. -/
theorem left_unique (hx : Sol G h r z x) {y : ℕ → X}
    (hn : ∀ i, ‖y i‖ ≤ r)
    (hs : ∀ i : ℕ, G (h (i, ⊤)) (y i, y (i + 1)) = ((y (i + 1)).1, (y i).2))
    (h0 : (y 0).1 = z.1) (i : ℕ) : x (i, ⊤) = y i := by
  obtain ⟨q, hq0, hq, hc⟩ := hx.cones
  let a (k : ℕ) := ‖(x (k, ⊤)).1 - (y k).1‖
  let b (k : ℕ) := ‖(x (k, ⊤)).2 - (y k).2‖
  have step (k) : Cone q (a k) (b k) (a (k + 1)) (b (k + 1)) := by
    unfold a b
    rw [Nat.cast_succ]
    exact hc k ⊤ (hn _) (hn _) (hs k)
  have hr (k) : b k ≤ r + r :=
    (norm_snd_le (x (k, ⊤) - y k)).trans (hx.bound_sub _ (hn k))
  have hi := Cone.compare_ray hq0 hq a b (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    step hr i
  have ha : a 0 = 0 := by
    unfold a
    rw [Nat.cast_zero, hx.boundary.fst, h0, sub_self, norm_zero]
  rw [ha, mul_zero] at hi
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hi)

/-- Uniqueness on the right edge with just outgoing unstable value prescribed. -/
theorem right_unique (hx : Sol G h r z x) {y : ℕ → X}
    (hn : ∀ j, ‖y j‖ ≤ r)
    (hs : ∀ j : ℕ, G (h (⊤, j)) (y (j + 1), y j) = ((y j).1, (y (j + 1)).2))
    (h0 : (y 0).2 = z.2) (j : ℕ) : x (⊤, j) = y j := by
  obtain ⟨q, hq0, hq, hc⟩ := hx.cones
  let a (k : ℕ) := ‖(x (⊤, k)).2 - (y k).2‖
  let b (k : ℕ) := ‖(x (⊤, k)).1 - (y k).1‖
  have step (k) : Cone q (a k) (b k) (a (k + 1)) (b (k + 1)) := by
    unfold a b
    rw [Nat.cast_succ]
    exact (hc ⊤ k (hn _) (hn _) (hs k)).swap
  have hr (k) : b k ≤ r + r :=
    (norm_fst_le (x (⊤, k) - y k)).trans (hx.bound_sub _ (hn k))
  have hj := Cone.compare_ray hq0 hq a b (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    step hr j
  have ha : a 0 = 0 := by
    unfold a
    rw [Nat.cast_zero, hx.boundary.snd, h0, sub_self, norm_zero]
  rw [ha, mul_zero, max_comm] at hj
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hj)

end Sol

/-! ### Smooth fixed points -/

open Metric

variable {k : ℕ∞ω}

theorem cd_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : P → E → F} {p : P} {x : E} (hg : ContDiffAt ℝ k (Function.uncurry g) (p, x)) :
    ContDiffAt ℝ k (g p) x :=
  hg.comp (f := fun x => (p, x)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem lip_of_cd {f : P → E} {r q : ℝ} (hk : 1 ≤ k)
    (h : ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ k f z ∧ ‖fderiv ℝ f z‖ ≤ q)
    {w v : P} (hw : ‖w‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖f w - f v‖ ≤ q * ‖w - v‖ :=
  have h' := fun z hz => h z (mem_closedBall_zero_iff.mp hz)
  (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h' z hz).1.differentiableAt (zero_lt_one.trans_le hk).ne')
    (fun z hz => (h' z hz).2)
    (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hw)

/-- A smooth contraction theorem with parameter, on variable closed balls. -/
theorem exists_smooth_fixed [CompleteSpace P] [CompleteSpace E]
    {Ω : Set P} {r : P → ℝ} {T : P → E → E}
    (hk : k ≠ 0) (hΩ : IsOpen Ω)
    (hr : ∀ p ∈ Ω, ContinuousAt r p) (hr0 : ∀ p ∈ Ω, 0 < r p)
    (hT : ∀ p ∈ Ω, ∀ x, ‖x‖ ≤ r p → ContDiffAt ℝ k (Function.uncurry T) (p, x))
    (hb : ∀ p ∈ Ω, ∀ x, ‖x‖ ≤ r p → ‖T p x‖ < r p)
    (hl : ∀ p ∈ Ω, ∃ q : NNReal, q < 1 ∧ LipschitzOnWith q (T p) (closedBall 0 (r p))) :
    ∃ f : P → E, ∀ p ∈ Ω, ContDiffAt ℝ k f p ∧ ‖f p‖ < r p ∧ T p (f p) = f p := by
  have he (p) (hp : p ∈ Ω) : ∃ x, ‖x‖ < r p ∧ T p x = x := by
    obtain ⟨q, hq, hqT⟩ := hl p hp
    have hm : Set.MapsTo (T p) (closedBall 0 (r p)) (closedBall 0 (r p)) :=
      fun x hx => mem_closedBall_zero_iff.mpr
        (hb p hp x (mem_closedBall_zero_iff.mp hx)).le
    obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint' (K := q)
      isClosed_closedBall.isComplete hm ⟨hq, fun x y => hqT x.2 y.2⟩
      (mem_closedBall_self (hr0 p hp).le) (edist_ne_top _ _)
    exact ⟨x, hfix ▸ hb p hp x (mem_closedBall_zero_iff.mp hx), hfix⟩
  choose! f hf using he
  refine ⟨f, fun p hp => ⟨?_, hf p hp⟩⟩
  let g := fun a : P × E => a.2 - T a.1 a.2
  have hT' := hT p hp _ (hf p hp).1.le
  have hg : ContDiffAt ℝ k g (p, f p) := contDiffAt_snd.sub hT'
  have hi : (fderiv ℝ (fun x => g (p, x)) (f p)).IsInvertible := by
    obtain ⟨q, hq, hqT⟩ := hl p hp
    have hn : ‖fderiv ℝ (T p) (f p)‖ < 1 := by
      apply lt_of_le_of_lt _ (show (q : ℝ) < 1 from hq)
      refine norm_fderiv_le_of_lipschitzOn ℝ ?_ hqT
      exact closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (hf p hp).1)
    change (fderiv ℝ (id - T p) (f p)).IsInvertible
    rw [((hasFDerivAt_id (f p)).sub ((cd_slice hT').differentiableAt hk).hasFDerivAt).fderiv]
    exact ⟨.ofUnit (Units.oneSub _ hn), rfl⟩
  obtain ⟨u, hu, hcu, hu', -⟩ := exists_implicit hg hk (sub_eq_zero.mpr (hf p hp).2.symm) hi
  refine hcu.congr_of_eventuallyEq ?_
  have hpu : ‖u p‖ < r p := hu.symm ▸ (hf p hp).1
  filter_upwards [hu', hcu.continuousAt.norm.eventually_lt (hr p hp) hpu, hΩ.mem_nhds hp]
    with a ha hua haΩ
  obtain ⟨q, hq, hqT⟩ := hl a haΩ
  have huT : T a (u a) = u a := (sub_eq_zero.mp ha).symm
  have h := lipschitzOnWith_iff_norm_sub_le.mp hqT
    (mem_closedBall_zero_iff.mpr (hf a haΩ).1.le) (mem_closedBall_zero_iff.mpr hua.le)
  rw [huT, (hf a haΩ).2] at h
  by_contra hn
  exact (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hn) (show (q : ℝ) < 1 from hq)).not_ge h

/-! ### Glue

Reindex the mixed data together with the boundary. In the sup norm this costs a
factor of one.
-/

private theorem splice_cont {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    {i : D → ℕ∞} (hi : Continuous i) (y : Y) {f : D → Y} (hf : Continuous f) :
    Continuous (fun d => if i d = 0 then y else f d) := by
  have hz : IsClopen ({0} : Set ℕ∞) :=
    ⟨isClosed_singleton, ENat.isOpen_singleton ENat.zero_ne_top⟩
  have hd : IsClopen {d | i d = 0} := hz.preimage hi
  exact Continuous.if (fun d h => (show d ∈ (∅ : Set D) by rwa [← hd.frontier_eq]).elim)
    continuous_const hf

private def glue (p : X × C(K, X)) : C(K, X) where
  toFun a :=
    (if a.1 = 0 then p.1.1 else (p.2 (a.1 - 1, a.2)).1,
     if a.2 = 0 then p.1.2 else (p.2 (a.1, a.2 - 1)).2)
  continuous_toFun := by
    have h : Continuous (fun i : ℕ∞ => i - 1) :=
      continuous_id.enatSub continuous_const fun _ => .inr ENat.one_ne_top
    have hp := p.2.continuous
    exact Continuous.prodMk
      (splice_cont continuous_fst _ (hp.comp ((h.comp continuous_fst).prodMk continuous_snd)).fst)
      (splice_cont continuous_snd _ (hp.comp (continuous_fst.prodMk (h.comp continuous_snd))).snd)

section

omit [NormedSpace ℝ S] [NormedSpace ℝ U]

private theorem glue_boundary (p : X × C(K, X)) : Boundary (glue p) p.1 where
  fst _ := rfl
  snd _ := rfl

private theorem glue_step (p : X × C(K, X)) (i j : ℕ∞) :
    ((glue p (i + 1, j)).1, (glue p (i, j + 1)).2) = p.2 (i, j) := by
  have hn (a : ℕ∞) : a + 1 ≠ 0 := by simp
  have he (a : ℕ∞) : a + 1 - 1 = a :=
    (ENat.addLECancellable_of_ne_top ENat.one_ne_top).add_tsub_cancel_right
  simp only [glue, ContinuousMap.coe_mk, ite_eq_right (hn _), he, Prod.mk.eta]

private theorem norm_glue (p : X × C(K, X)) : ‖glue p‖ ≤ ‖p‖ := by
  refine (glue_boundary p).norm_le (norm_fst_le _) fun i j => ?_
  rw [glue_step]
  exact (p.2.norm_coe_le_norm _).trans (norm_snd_le _)

end

private def glueL : X × C(K, X) →L[ℝ] C(K, X) :=
  LinearMap.mkContinuous
    { toFun := glue
      map_add' := fun p q => by
        refine ContinuousMap.ext fun a => Prod.ext ?_ ?_
        <;> simp only [glue, ContinuousMap.add_apply, ContinuousMap.coe_mk,
          Prod.fst_add, Prod.snd_add]
        <;> split <;> rfl
      map_smul' := fun c p => by
        refine ContinuousMap.ext fun a => Prod.ext ?_ ?_
        <;> simp only [glue, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
          Prod.smul_fst, Prod.smul_snd]
        <;> split <;> rfl }
    1 fun p => by rw [one_mul]; exact norm_glue p

private def shift : C(K, E) →L[ℝ] C(K, E × E) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        { toFun := fun a => (x (a.1, a.2 + 1), x (a.1 + 1, a.2))
          continuous_toFun := Continuous.prodMk
            (x.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
            (x.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)) }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le_of_nonempty _).mpr fun _ => norm_pair x _ _

/-! ### Estimates on a step -/

variable {G : E → (S × U) × (S × U) → (S × U)} {q r : ℝ}

namespace StepOK

variable {e : E}

theorem norm_lt (h : StepOK k q r G e) (hq : 0 ≤ q) {w : X × X} (hw : ‖w‖ ≤ r) :
    ‖G e w‖ < r := by
  have hr := (norm_nonneg _).trans hw
  have h1 := h.lip hw (v := 0) (by simpa)
  rw [sub_zero] at h1
  apply lt_of_le_of_lt (norm_le_norm_sub_add (G e w) (G e 0))
  apply (add_lt_add_of_le_of_lt
    (h1.trans (mul_le_mul_of_nonneg_left hw hq)) h.small).trans_eq
  rw [sub_mul, one_mul, add_sub_cancel]

end StepOK

/-! ### The operator on the corner -/

private def mixed (G : E → X × X → X) (u : C(K, E)) (x : C(K, X)) : C(K, X) :=
  superpose K (Function.uncurry G) (u.prodMk (shift x))

variable {u : C(K, E)} {x y : C(K, S × U)}

private theorem cd_at_input (hs : ∀ a, StepOK k q r G (u a)) (hx : ‖x‖ ≤ r) (a : K) :
    ContDiffAt ℝ k (Function.uncurry G) (u.prodMk (shift x) a) :=
  (hs a).smooth _ ((norm_pair x _ _).trans hx)

private theorem mixed_eval (hs : ∀ a, StepOK k q r G (u a)) (hx : ‖x‖ ≤ r) (i j : ℕ∞) :
    mixed G u x (i, j) = G (u (i, j)) (x (i, j + 1), x (i + 1, j)) :=
  superpose_apply (fun a => (cd_at_input hs hx a).continuousAt) _

private theorem mixed_norm (hq : 0 ≤ q) (hr : 0 < r)
    (hs : ∀ a, StepOK k q r G (u a)) (hx : ‖x‖ ≤ r) : ‖mixed G u x‖ < r := by
  apply (ContinuousMap.norm_lt_iff _ hr).mpr
  rintro ⟨i, j⟩
  rw [mixed_eval hs hx]
  exact (hs _).norm_lt hq ((norm_pair x _ _).trans hx)

private theorem op_lip (hq : 0 ≤ q) (hs : ∀ a, StepOK k q r G (u a))
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (z : X) :
    ‖glueL (z, mixed G u x) - glueL (z, mixed G u y)‖ ≤ q * ‖x - y‖ := by
  rw [← map_sub]
  apply (norm_glue _).trans
  change ‖(z - z, mixed G u x - mixed G u y)‖ ≤ _
  rw [mk_norm_le, sub_self, norm_zero]
  refine ⟨mul_nonneg hq (norm_nonneg _), (ContinuousMap.norm_le_of_nonempty _).mpr ?_⟩
  rintro ⟨i, j⟩
  rw [ContinuousMap.sub_apply, mixed_eval hs hx, mixed_eval hs hy]
  apply ((hs _).lip ((norm_pair x _ _).trans hx) ((norm_pair y _ _).trans hy)).trans
  exact mul_le_mul_of_nonneg_left (norm_pair (x - y) _ _) hq

variable [CompleteSpace S] [CompleteSpace U]

private theorem mixed_cd (hs : ∀ a, StepOK k q r G (u a)) (hx : ‖x‖ ≤ r) :
    ContDiffAt ℝ k (Function.uncurry (mixed G)) (u, x) := by
  have hin : ContDiffAt ℝ k (fun p : C(K, E) × C(K, X) => p.1.prodMk (shift p.2)) (u, x) :=
    ContDiffAt.cprodMk contDiffAt_fst
      ((shift (E := X)).contDiff.contDiffAt.comp (u, x) contDiffAt_snd)
  exact (Superpose.contDiffAt (cd_at_input hs hx)).comp
    (f := fun p => p.1.prodMk (shift p.2)) (u, x) hin

/-! ### Existence -/

variable [CompleteSpace P] {h : P → C(K, E)}

/-- Solve the whole contractive system with a parameter and variable ball bound. -/
theorem exists_sol (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) {z : P → X} {r : P → ℝ}
    {Ω : Set P} (hΩ : IsOpen Ω)
    (hh : ∀ p ∈ Ω, ContDiffAt ℝ k h p)
    (hz : ∀ p ∈ Ω, ContDiffAt ℝ k z p) (hr : ∀ p ∈ Ω, ContinuousAt r p)
    (hz' : ∀ p ∈ Ω, ‖z p‖ < r p)
    (hs : ∀ p ∈ Ω, ∀ a, StepOK k q (r p) G (h p a)) :
    ∃ f : P → C(K, X), ∀ p ∈ Ω, ContDiffAt ℝ k f p ∧ Sol G (h p) (r p) (z p) (f p) := by
  let T (p : P) (x : C(K, X)) := glueL (z p, mixed G (h p) x)
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hr0 := fun p hp => (norm_nonneg _).trans_lt (hz' p hp)
  have hc (p) (hp : p ∈ Ω) (x) (hx : ‖x‖ ≤ r p) :
      ContDiffAt ℝ k (Function.uncurry T) (p, x) := by
    have hm := (mixed_cd (hs p hp) hx).comp (f := fun t => (h t.1, t.2)) (p, x)
      (((hh p hp).comp (p, x) contDiffAt_fst).prodMk contDiffAt_snd)
    exact (glueL (S := S) (U := U)).contDiff.contDiffAt.comp (p, x)
      (((hz p hp).comp (p, x) contDiffAt_fst).prodMk hm)
  have hb (p) (hp : p ∈ Ω) (x) (hx : ‖x‖ ≤ r p) : ‖T p x‖ < r p :=
    (norm_glue _).trans_lt (mk_norm_lt.mpr
      ⟨hz' p hp, mixed_norm hq0 (hr0 p hp) (hs p hp) hx⟩)
  obtain ⟨f, hf⟩ := exists_smooth_fixed hk0 hΩ hr hr0 hc hb fun p hp =>
    ⟨⟨q, hq0⟩, hq, lipschitzOnWith_iff_norm_sub_le.mpr fun _ hx _ hy =>
      op_lip hq0 (hs p hp)
        (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy) _⟩
  refine ⟨f, fun p hp => ?_⟩
  obtain ⟨cd, hn, fixed⟩ := hf p hp
  refine ⟨cd, hn, ?_, fun i j => ?_,
    q, hq0, hq, fun a _ _ => (hs p hp a).lip⟩
  · rw [← fixed]; exact glue_boundary _
  · rw [← mixed_eval (hs p hp) hn.le]
    exact (glue_step (z p, mixed G (h p) (f p)) i j).symm.trans
      (congrArg (fun x : C(K, X) => ((x (i + 1, j)).1, (x (i, j + 1)).2)) fixed)

theorem uniform_ball {D Y : Type*} [TopologicalSpace D] [NormedAddCommGroup Y]
    {p : D} {R : ℝ} (hR : 0 < R) {H : D × Y → Prop}
    (hh : ∀ᶠ t in 𝓝 (p, 0), H t) :
    ∃ r, 0 < r ∧ r < R ∧ ∀ᶠ p' in 𝓝 p, ∀ y, ‖y‖ ≤ r → H (p', y) := by
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨b, hb, hbt⟩ := nhds_basis_closedBall.mem_iff.mp ht
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hR hb)
  refine ⟨r, hr, (lt_min_iff.mp hr').1, ?_⟩
  filter_upwards [hs] with p' hp' y hy
  exact hst ⟨hp', hbt (mem_closedBall_zero_iff.mpr (hy.trans (lt_min_iff.mp hr').2.le))⟩

/-- Local version with the boundary values as additional parameters. -/
theorem exists_sol_local (hk : 1 ≤ k) {p₀ : P}
    (hh : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ k h p)
    (hG : ∀ a, ∀ᶠ x in 𝓝 (h p₀ a, 0), ContDiffAt ℝ k (Function.uncurry G) x)
    (h0 : ∀ a, G (h p₀ a) 0 = 0)
    (h1 : ∀ a, ‖fderiv ℝ (G (h p₀ a)) 0‖ < 1) {R : ℝ} (hR : 0 < R) :
    ∃ r, 0 < r ∧ r < R ∧ ∃ f : P × X → C(K, X),
      ∀ᶠ p in 𝓝 p₀, ∀ z : X, ‖z‖ < r →
        ContDiffAt ℝ k f (p, z) ∧ Sol G (h p) r z (f (p, z)) := by
  have hc := hh.self_of_nhds.continuousAt
  let b (t : E × (X × X)) := ‖fderiv ℝ (G t.1) t.2‖
  have hb (a) : ContinuousAt b (h p₀ a, 0) :=
    (cont_partial (hG a).self_of_nhds hk).norm
  have hb' : Continuous (fun a => b (h p₀ a, 0)) :=
    continuous_iff_continuousAt.mpr fun a =>
      (hb a).comp (x := a) (f := fun a => (h p₀ a, 0))
        ((h p₀).continuous.continuousAt.prodMk continuousAt_const)
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hb'.continuousOn
  obtain ⟨q, hq', hq⟩ := exists_between (h1 m)
  let H (t : E × (X × X)) := ContDiffAt ℝ k (Function.uncurry G) t ∧ b t ≤ q
  have he : ∀ᶠ t : P × (X × X) in 𝓝 (p₀, 0), ∀ a ∈ Set.univ, H (h t.1 a, t.2) := by
    refine tube isCompact_univ fun a ha => ?_
    have hc' : ContinuousAt (fun t : K × (P × (X × X)) => (h t.2.1 t.1, t.2.2)) (a, p₀, 0) :=
      ((hc.comp (x := (a, p₀, 0)) continuousAt_snd.fst).eval continuousAt_fst).prodMk
        continuousAt_snd.snd
    have he' : ∀ᶠ t in 𝓝 (h p₀ a, 0), H t :=
      (hG a).and ((hb a).eventually (ge_mem_nhds ((hm ha).trans_lt hq')))
    exact hc'.eventually he'
  obtain ⟨r, hr, hr', he⟩ := uniform_ball hR he
  have he0 : ∀ᶠ p in 𝓝 p₀, ∀ a ∈ Set.univ, ‖G (h p a) 0‖ < (1 - q) * r := by
    refine tube isCompact_univ fun a _ => ?_
    have hc' : ContinuousAt (fun t : K × P => (h t.2 t.1, (0 : X × X))) (a, p₀) :=
      ((hc.comp (x := (a, p₀)) continuousAt_snd).eval continuousAt_fst).prodMk continuousAt_const
    refine hc'.eventually (p := fun t => ‖Function.uncurry G t‖ < _) ?_
    apply (hG a).self_of_nhds.continuousAt.norm.eventually (p := (· < (1 - q) * r))
    refine gt_mem_nhds ?_
    change ‖G (h p₀ a) 0‖ < _
    rw [h0, norm_zero]
    exact mul_pos (sub_pos.mpr hq) hr
  have hs : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ k h p ∧ ∀ a, StepOK k q r G (h p a) := by
    filter_upwards [hh, he, he0] with p hcp he' he0'
    refine ⟨hcp, fun a => ?_⟩
    have ha := fun w hw => he' w hw a trivial
    exact ⟨fun w hw => (ha w hw).1,
      lip_of_cd hk (fun w hw => ⟨cd_slice (ha w hw).1, (ha w hw).2⟩), he0' a trivial⟩
  obtain ⟨s, hss, hs, hp₀⟩ := _root_.mem_nhds_iff.mp hs
  have ho : IsOpen (s ×ˢ ball (0 : X) r) := hs.prod isOpen_ball
  obtain ⟨f, hf⟩ := exists_sol (h := h ∘ Prod.fst) (z := Prod.snd)
    (r := fun _ => r) hk ((norm_nonneg _).trans hq'.le) hq ho (fun t ht => (hss ht.1).1.comp t contDiffAt_fst)
    (fun _ _ => contDiffAt_snd) (fun _ _ => continuousAt_const)
    (fun _ ht => mem_ball_zero_iff.mp ht.2) (fun _ ht => (hss ht.1).2)
  refine ⟨r, hr, hr', f, ?_⟩
  filter_upwards [hs.mem_nhds hp₀] with p hp z hz
  exact hf (p, z) ⟨hp, mem_ball_zero_iff.mpr hz⟩

end OAI.MathematicalPhysics.NewtonianGravity.Corner
