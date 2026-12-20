module
public import OAI.NumberTheory.BSD.C09.Derivative.Contact
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public import OAI.NumberTheory.BSD.C09.Vol.Basic
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

/-!
# Pricing frames

Frame: moments (mass μ, comass ν, mixed q, error δ) for each edge,
and *actual* width increment for each vertex. The corresponding
Hermitian variation and centering cost are linear on frames.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C09.Derivative

/-- Moments; pointwise multiplication. -/
abbrev M := ℝ × ℝ × ℍ × ℝ

def flip : M →ₗ[ℝ] M where
  toFun m := (m.2.1, m.1, star m.2.2.1, m.2.2.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [star_smul]

def info (p : WaveSum) : M := (p.mass, p.comass, p.q, p.err)

def ray {G : PhaseGroup} (z : Z G) : M := (1, z.freq, z.mark, z.rho)

section
variable (p q : WaveSum)

@[simp] lemma info_zero : info 0 = 0 := by simp [info]
@[simp] lemma info_add : info (p+q) = info p + info q := by simp [info]
@[simp] lemma info_star : info (star p) = flip (info p) := by simp [info, flip]
@[simp] lemma info_tr {G} (z : Z G) : info (p.tr z) = info p * ray z := by
  simp [info, ray, mul_comm]

lemma info_smul {r : ℝ} (hr : 0 ≤ r) : info (r • p) = r • info p := by
  simp [info, WaveSum.mass_smul, WaveSum.comass_smul, WaveSum.q_smul, WaveSum.err_smul, hr]

end

abbrev Frame (ι : Type) := (ι → ι → M) × (ι → ℝ)

variable {ι : Type}

def frame (A : WGraph ι) (w : ι → ℝ) : Frame ι := (fun i j => info (A i j), w)

lemma frame_add (A B : WGraph ι) (u v) :
    frame (A+B) (u+v) = frame A u + frame B v := by
  simp [frame]
  rfl

lemma frame_smul {r : ℝ} (hr : 0 ≤ r) (A : WGraph ι) (u) :
    frame (r • A) (r • u) = r • frame A u := by
  simp [frame, info_smul _ hr]
  rfl

def wide : (ι → ℝ) →ₗ[ℝ] Frame ι := LinearMap.inr ..

@[simp] lemma frame_zero (u : ι → ℝ) : frame 0 u = wide u := by
  simp [frame]
  rfl

lemma frame_decomp (A : WGraph ι) (u) : frame A u = frame A 0 + wide u := by
  simpa using frame_add A 0 0 u

variable [Fintype ι]

/-- Effective widths. -/
def budget : Frame ι →ₗ[ℝ] ι → ℝ where
  toFun F i := F.2 i - ∑ j, (F.1 j i).1
  map_add' _ _ := by funext i; simp [Finset.sum_add_distrib]; ring
  map_smul' _ _ := by funext i; simp [mul_sub, Finset.mul_sum]

lemma budget_frame (A : WGraph ι) (w) : budget (frame A w) = A.eff w := rfl

section
variable [DecidableEq ι]

/-- Key (off-diagonal given by q, diagonal by effective width/a).
Symmetrized to handle arbitrary frames. -/
def matrix (N : Numerics) : Frame ι →ₗ[ℝ] QHerm ι where
  toFun F := {
    m := Matrix.of fun i j =>
      if i = j then ((budget F i / N.a : ℝ) : ℍ)
      else (2:ℝ)⁻¹ • ((F.1 j i).2.2.1 + star (F.1 i j).2.2.1)
    herm := by
      ext i j : 1
      by_cases h : i = j
      · subst i; simp [-Quaternion.coe_div]
      · simp [h, Ne.symm h, star_smul, add_comm]
  }
  map_add' _ _ := by
    ext i j : 2
    by_cases h : i = j
    · simp [h, add_div]
    simp [h, smul_add]; abel
  map_smul' _ _ := by
    ext i j : 2
    by_cases h : i = j
    · simp [h, mul_div_assoc]; rw [Algebra.smul_def]; rfl
    simp [h, star_smul, ← mul_smul, mul_comm]

lemma diagonal_matrix (N : Numerics) (F : Frame ι) (i) :
    matrix N F i i = ((budget F i / N.a : ℝ) : ℍ) := ite_eq_left rfl

lemma off_matrix (N : Numerics) (F : Frame ι) {i j} (h : i ≠ j)
    (he : star (F.1 j i).2.2.1 = (F.1 i j).2.2.1) :
    matrix N F j i = (F.1 i j).2.2.1 := by
  simp [matrix, h.symm, he, ← two_smul ℝ]

end

variable (ord : ι → ℕ)

/-- Error (sum of wave errors on all edges and comasses on forward edges). -/
def fault : Frame ι →ₗ[ℝ] ℝ where
  toFun F := ∑ i, ∑ j,
    ((F.1 i j).2.2.2 + if ord i ≤ ord j then (F.1 i j).2.1 else 0)
  map_add' _ _ := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> simp
    ring
  map_smul' _ _ := by
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> simp [mul_add]

lemma fault_zero {α : Type*} {l : Filter α} {F : α → Frame ι}
    (he : ∀ i j, Tendsto (fun n => ((F n).1 i j).2.2.2) l (𝓝 0))
    (hf : ∀ i j, ord i ≤ ord j → Tendsto (fun n => ((F n).1 i j).2.1) l (𝓝 0)) :
    Tendsto (fun n => fault ord (F n)) l (𝓝 0) := by
  conv_rhs => rw [show (0:ℝ) = ∑ _i : ι, ∑ _j : ι, (0:ℝ) by simp]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  by_cases h : ord i ≤ ord j
  · simpa [h] using (he i j).add (hf i j h)
  simpa [h] using he i j

/-- A perturbation of a fixed background graph. `w` is actual width
minus incoming mass of the background graph; `k` is effective width. -/
structure State (ι : Type) where
  A : WGraph ι
  w : ι → ℝ

namespace State
variable (N : Numerics) (B : WGraph ι) (s : State ι)

def pack := frame s.A s.w
def k := s.A.eff s.w
def err := fault ord s.pack
def value := N.vol (B + s.A) s.k

lemma budget_pack : budget s.pack = s.k := rfl

omit [Fintype ι] in
private lemma per_nonneg (i j) :
    0 ≤ (s.A i j).err + (if ord i ≤ ord j then (s.A i j).comass else 0) :=
  add_nonneg (s.A i j).err_nonneg (by split; exact (s.A i j).comass_nonneg; exact le_rfl)

lemma err_nonneg : 0 ≤ s.err ord :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => s.per_nonneg ord i j

private lemma per_le (i j) :
    (s.A i j).err + (if ord i ≤ ord j then (s.A i j).comass else 0) ≤ s.err ord := by
  apply le_trans _ (Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg (fun j _ => s.per_nonneg ord i j)) (Finset.mem_univ i))
  exact Finset.single_le_sum (fun j _ => s.per_nonneg ord i j) (Finset.mem_univ j)

lemma err_le (i j) : (s.A i j).err ≤ s.err ord := by
  apply le_trans _ (s.per_le ord i j)
  exact le_add_of_nonneg_right (by split; exact (s.A i j).comass_nonneg; exact le_rfl)

lemma comass_le {i j} (h : ord i ≤ ord j) : (s.A i j).comass ≤ s.err ord := by
  apply le_trans _ (s.per_le ord i j)
  rw [ite_eq_left h]
  exact le_add_of_nonneg_left (s.A i j).err_nonneg

variable (e : ℝ) (A : WGraph ι) (w : ι → ℝ)

/-- Perturbation of a state. -/
def move : State ι := ⟨s.A + e • A, s.w + e • w⟩

variable {e}

omit [Fintype ι] in
lemma pack_move (h : 0 ≤ e) :
    (s.move e A w).pack = s.pack + e • frame A w := by
  simp [pack, move, frame_add, frame_smul h]

lemma value_move (h : 0 ≤ e) :
    (s.move e A w).value N B =
      N.vol (B + s.A + e • A) (s.k + e • A.eff w) := by
  rw [value, ← budget_pack, pack_move _ _ _ h, map_add, map_smul, add_assoc]
  rfl

variable [DecidableEq ι]

def key (s : State ι) := matrix N s.pack

lemma key_diag (i) : s.key N i i = ((s.k i / N.a : ℝ) : ℍ) :=
  diagonal_matrix _ _ _

lemma key_off {i j} (h : i ≠ j) : s.key N j i = (s.A i j).q := by
  refine off_matrix N s.pack h ?_
  change star (s.A j i).q = (s.A i j).q
  rw [← WaveSum.q_star, s.A.rev]

end State
end OAI.NumberTheory.BSD.C09.Derivative
end
end

public section
noncomputable section

open Filter Set MeasureTheory Topology

namespace OAI.NumberTheory.BSD.C09.Derivative.Up

variable {f : ℕ → ℝ} {c : ℝ}

lemma tendsto_max (h : Up f c) :
    Tendsto (fun n => max (f n) c) atTop (𝓝 c) :=
  tendsto_order.2 ⟨fun _ hx => .of_forall fun _ => hx.trans_le (le_max_right ..),
    fun _ hx => (h _ hx).mono fun _ hy => max_lt hy hx⟩

lemma tendsto_of_neg (h : Up f c) (hn : Up (fun n => -f n) (-c)) :
    Tendsto f atTop (𝓝 c) :=
  tendsto_order.2 ⟨fun _ hx => (hn _ (neg_lt_neg hx)).mono fun _ hy =>
    neg_lt_neg_iff.mp hy, h⟩

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma integral {f : ℕ → X → ℝ} {g b : X → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hg : Integrable g μ) (h : ∀ x, Up (fun n => f n x) (g x))
    (hb : Integrable b μ) (hbound : ∀ᶠ n in atTop, ∀ x, f n x ≤ b x) :
    Up (fun n => ∫ x, f n x ∂μ) (∫ x, g x ∂μ) := by
  apply (tendsto (tendsto_integral_filter_of_dominated_convergence
    (F := fun n => f n ⊔ g)
    _ (.of_forall (fun n => ((hf n).sup hg).1)) ?bound (hb.sup hg.norm)
    (.of_forall fun x => (h x).tendsto_max))).mono
  · exact .of_forall fun n => integral_mono (hf n) ((hf n).sup hg) le_sup_left
  case bound =>
    filter_upwards [hbound] with n hn
    refine .of_forall fun x => ?_
    change |max (f n x) (g x)| ≤ max (b x) |g x|
    exact abs_le'.mpr ⟨max_le_max (hn _) (le_abs_self _),
      le_max_of_le_right ((neg_le_neg (le_max_right ..)).trans (neg_le_abs _))⟩

lemma average {u g : X → ℝ} (hu : 0 ≤ u) (hne : ∃ x, 0 < u x)
    (hui : Integrable u μ) (hg : Integrable (fun x => u x * g x) μ)
    (h : ∀ x, 0 < u x → Up f ((∫ z, u z ∂μ) * g x + c)) :
    Up f ((∫ x, u x * g x ∂μ) + c) := by
  rcases (integral_nonneg (μ := μ) hu).eq_or_lt with e|e
  · have e' := (integral_eq_zero_iff_of_nonneg hu hui).mp e.symm
    have eq : (∫ x, u x * g x ∂μ) = ∫ _ : X, (0:ℝ) ∂μ :=
      integral_congr_ae (e'.mono fun x hx => by simp [hx])
    obtain ⟨x,hx⟩ := hne
    simpa [eq, ← e] using h x hx
  intro d hd
  by_contra h'
  have lo (x) (hx : 0 < u x) : d - c ≤ (∫ z, u z ∂μ) * g x := by
    rw [sub_le_iff_le_add]
    by_contra! lt
    exact h' (h x hx d lt)
  have cmp : (∫ x, u x * (d - c) ∂μ) ≤ ∫ x, u x * g x * (∫ z, u z ∂μ) ∂μ := by
    refine integral_mono (hui.mul_const _) (hg.mul_const _) fun x => ?_
    rcases (hu x).eq_or_lt with hx|hx
    · simp [← hx]
    change 0 < u x at hx
    linear_combination u x * lo x hx
  rw [integral_mul_const, integral_mul_const, mul_comm _ (d - c)] at cmp
  exact (mul_le_mul_iff_left₀ e).mp cmp |>.not_gt (by linarith)

end

/-- Saturation of a linear upper estimate propagates to all width shifts
using separate convexity, even when working in the limit. -/
lemma saturate {ι : Type*} [DecidableEq ι] [Fintype ι]
    {f : ℕ → (ι → ℝ) → ℝ} {p : (ι → ℝ) → ℝ}
    (upper : ∀ k, Up (fun n => f n k) (p k))
    (zero : ∀ n, f n 0 = 0)
    (add : ∀ a b, p (a + b) = p a + p b)
    (cvx : ∀ n k i t, f n k + f n k ≤
      f n (k + Pi.single i t) + f n (k + Pi.single i (-t)))
    (k : ι → ℝ) :
    Tendsto (fun n => f n k) atTop (𝓝 (p k)) := by
  apply (upper k).tendsto_of_neg
  rw [← Finset.univ_sum_single k]
  have zero' : p 0 = 0 := by simpa using (add 0 0)
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simpa [zero, zero'] using (upper 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm]
    set x := ∑ j ∈ s, Pi.single j (k j)
    apply ((((ih.add ih).add (upper (x + Pi.single i (-(k i))))).mono
      (.of_forall fun n => by linarith only [cvx n x i (k i)])).weaken)
    rw [add, add]
    have e := add (Pi.single i (k i)) (Pi.single i (-(k i)))
    rw [← Pi.single_add, add_neg_cancel, Pi.single_zero, zero'] at e
    linarith

end OAI.NumberTheory.BSD.C09.Derivative.Up
end
end

/-!
# Testing first variation

Price of frames near an upper contact. Perturbation gain, exact gain
for width perturbations, domination, and reformulation on a scaled graph.
-/

noncomputable section
open Filter Topology

namespace OAI.NumberTheory.BSD.C09.Derivative

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N : Numerics} {ord : ι → ℕ} {B : WGraph ι}

@[expose] public section

abbrev Trial (N : Numerics) (ord : ι → ℕ) (B : WGraph ι) :=
  Contact (State.key N) (State.err ord) (State.value N B)

namespace Trial

variable (T : Trial N ord B)

/-- Linear price at a contact. -/
def price : Frame ι →ₗ[ℝ] ℝ :=
  (T.grad.toLinearMap.comp (matrix N)) + T.fee • fault ord

/-- Normalized gain on adding waveform and incrementing width. -/
def gain (n : ℕ) (A : WGraph ι) (w : ι → ℝ) : ℝ :=
  (N.vol (B + (T.x n).A + T.ep n • A) ((T.x n).k + T.ep n • A.eff w)
    - (T.x n).value N B) / T.ep n

/-- Graph of state `T.x n` magnified by 1/ε. -/
def graph (n : ℕ) := (T.ep n)⁻¹ • (B + (T.x n).A)

/-- Magnified effective widths. -/
def widths (n : ℕ) := (T.ep n)⁻¹ • (T.x n).k

/-- Normalization factor. -/
def factor (n : ℕ) := T.ep n ^ Fintype.card ι / T.ep n

end Trial

end

namespace Trial

variable (T : Trial N ord B)

public lemma gain_up (A w) : Up (fun n => T.gain n A w) (T.price (frame A w)) := by
  apply (T.test (fun n => (T.x n).move (T.ep n) A w)
    (matrix N (frame A w)) (fault ord (frame A w)) ?_ ?_).mono
  · exact .of_forall fun n => by rw [gain, State.value_move _ _ _ _ _ (T.ep_pos n).le]
  · exact .of_forall fun n => by simp [State.key, State.pack_move _ _ _ (T.ep_pos n).le]
  · exact .of_forall fun n => by simp [State.err, State.pack_move _ _ _ (T.ep_pos n).le]

public lemma factor_pos (n) : 0 < T.factor n := by
  unfold factor
  have := T.ep_pos n
  positivity

public lemma graph_shrink (n) : T.ep n • T.graph n = B + (T.x n).A := by
  ext
  simp [graph, WaveSum.smul_smul_of_nonneg (T.ep_pos n).le, (T.ep_pos n).ne']

public lemma widths_shrink (n) : T.ep n • T.widths n = (T.x n).k := by
  simp [widths, (T.ep_pos n).ne']

variable [N.Basic]

public lemma gain_scaled (n A w) :
    T.gain n A w = T.factor n *
      (N.vol (T.graph n + A) (T.widths n + w - A.mass)
        - N.vol (T.graph n) (T.widths n)) := by
  rw [gain, factor, div_mul_eq_mul_div, mul_sub,
      ← N.vol_scale _ _ _ (T.ep_pos n),
      ← N.vol_scale _ _ _ (T.ep_pos n),
      smul_add, add_sub_assoc, smul_add,
      T.graph_shrink, T.widths_shrink]
  rfl

private lemma mid (G : WGraph ι) (k : ι → ℝ) (i : ι) (t : ℝ) :
    N.vol G k + N.vol G k ≤
      N.vol G (k + Pi.single i t) + N.vol G (k + Pi.single i (-t)) := by
  have h := (N.vol_convex G k i).2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp at h
  linarith

public lemma width_exact (w) :
    Tendsto (fun n => T.gain n 0 w) atTop (𝓝 (T.price (wide w))) := by
  apply Up.saturate (p := fun w => T.price (wide w))
  · intro k; simpa using T.gain_up 0 k
  · simp [T.gain_scaled]
  · simp
  · intro n k i t
    simp [T.gain_scaled, ← add_assoc]
    have hn := T.factor_pos n
    linear_combination T.factor n * mid (N := N) (T.graph n) (T.widths n + k) i t

omit [N.Basic] in
private lemma k_tends (i : ι) :
    Tendsto (fun n => (T.x n).k i) atTop (𝓝 ((T.point.1 i i).re * N.a)) := by
  let f (D : QHerm ι) := (D i i).re * N.a
  have hf : Continuous f :=
    (Quaternion.continuous_re.comp (by fun_prop : Continuous (fun D : QHerm ι => D i i))).mul continuous_const
  apply (hf.continuousAt.tendsto.comp T.tends.fst_nhds).congr
  intro n
  change f ((T.x n).key N) = _
  unfold f; rw [State.key_diag, Quaternion.re_coe, div_mul_cancel₀ _ N.a_pos.ne']

private lemma gain_le (n A w) : T.gain n A w ≤ T.gain n 0 w := by
  simp only [T.gain_scaled, add_zero, Edges.mass_zero, sub_zero]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (T.factor_pos n).le
  apply (N.vol_add_le _ _ _).trans
  rw [sub_add_cancel]

private lemma gain_sec (n i) (t : ℝ) :
    T.gain n 0 (Pi.single i t) ≤
      |t| * ∏ j : {j // j ≠ i}, max 0 ((T.x n).k j) := by
  simp only [gain, Edges.eff, Edges.mass_zero, sub_zero, smul_zero, add_zero, State.value,
    ← Pi.single_smul, smul_eq_mul]
  rw [div_le_iff₀' (T.ep_pos n), ← mul_assoc]
  have h := mul_nonneg (T.ep_pos n).le (abs_nonneg t)
  apply le_trans _ (le_trans (N.vol_secant_le (B + (T.x n).A) (T.x n).k i h)
    (mul_le_mul_of_nonneg_left (N.vol_le _ _) h))
  apply sub_le_sub_right
  apply N.vol_mono
  exact add_le_add le_rfl (Pi.single_le_single.mpr
    (mul_le_mul_of_nonneg_left (le_abs_self t) (T.ep_pos n).le))

/-- One-sided domination by the absolute layer slope, uniformly in the
waveform increment. Suffices with the layer law's first moment. -/
public lemma domination (i : ι) :
    ∃ b : ℝ, ∀ᶠ n in atTop, ∀ t A,
      T.gain n A (Pi.single i t) ≤ |t| * b := by
  have h := tendsto_finsetProd (Finset.univ (α := {j // j ≠ i})) (fun j _ =>
    (tendsto_const_nhds (x := (0:ℝ))).max (T.k_tends j))
  obtain ⟨b, hb⟩ := h.isBoundedUnder_le
  refine ⟨b, ?_⟩
  filter_upwards [hb] with n hn t A
  exact (T.gain_le ..).trans ((T.gain_sec ..).trans (mul_le_mul_of_nonneg_left hn (abs_nonneg _)))

end Trial
end OAI.NumberTheory.BSD.C09.Derivative
end

/-! Sweeping plans: augment a fixed target probe with negative waves.
Each stage uses waves of common length; the sequence orders the windows
so error contributions on forward pairs tend to zero. -/

noncomputable section
open Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C09.Derivative

variable {ι : Type}

@[expose] public section

/-- Probes of sufficient width, with error-to-amplitude ratio `d`. -/
structure Ready [Fintype ι] (p : ι → WaveSum) (W d : ℝ) : Prop where
  room : (∑ i, (p i).mass) < W
  ratio (i) : (p i).err = d * (p i).amp

/-- Probe sequence approaching mixed column x. -/
structure Plan [Fintype ι] (ord : ι → ℕ) (W d : ℕ → ℝ)
    (x : QCol ι) (p : ℕ → ι → WaveSum) : Prop where
  ready (n) : Ready (p n) (W n) (d n)
  mixed (n i) : (p n i).q = star (x i ())
  err (i) : Tendsto (fun n => (p n i).err) atTop (𝓝 0)
  prod_err (i j) : Tendsto (fun n => (p n i).amp * (p n j).err) atTop (𝓝 0)
  separated {i j} (h : ord i < ord j) :
    Tendsto (fun n => (p n j).mass * (p n i).comass) atTop (𝓝 0)

end

private def length (n : ℕ) : ℝ := 2 + n
private def rate (n) := (Real.sqrt (length n))⁻¹

private lemma long (n) : 1 < length n - 0 := by unfold length; linarith [Nat.cast_nonneg (α:=ℝ) n]

private lemma rate_lim : Tendsto rate atTop (𝓝 0) := by
  have h : Tendsto length atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (Real.tendsto_sqrt_atTop.comp h).inv_tendsto_atTop

variable [Fintype ι] (ord : ι → ℕ)

/-- Move windows together by a large spacing parameter. -/
private def spread (p : ι → WaveSum) (r : ℝ) (i : ι) :=
  (p i).weight (ord i * r) (-(ord i * r))

private def small (p : ι → WaveSum) (n : ℕ) : Prop :=
  ∀ i j, ord i < ord j → (p j).mass * (p i).comass < rate n

private lemma spread_small (p : ι → WaveSum) (n : ℕ) :
    ∀ᶠ r in atTop, small ord (spread ord p r) n := by
  unfold small
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : ord i < ord j
  · simp only [h, true_implies]
    have h' : (ord i : ℝ) - ord j < 0 := sub_neg.mpr (Nat.cast_lt.mpr h)
    apply Tendsto.eventually_lt_const (show 0 < rate n by unfold rate length; positivity)
    have lim := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h')
    rw [← zero_mul ((p j).mass * (p i).comass)]
    apply (lim.mul_const _).congr
    intro r
    simp [spread, add_mul, sub_eq_add_neg, Real.exp_add]
    ring
  · simp [h]

private lemma plan_of_small {p : ℕ → ι → WaveSum} {W : ℕ → ℝ} {x : QCol ι}
    (ready : ∀ n, Ready (p n) (W n) (rate n))
    (mixed : ∀ n i, (p n i).q = star (x i ()))
    (h : ∀ n, small ord (p n) n)
    (a : ι → ℝ) (ha : ∀ n i, (p n i).amp = a i) :
    Plan ord W rate x p := by
  have err (i) : Tendsto (fun n => (p n i).err) atTop (𝓝 0) := by
    simp only [(ready _).ratio, ha]
    simpa using rate_lim.mul_const (a i)
  refine ⟨ready, mixed, err, fun i j => ?_, fun {i j} hij => ?_⟩
  · simp only [ha]
    simpa using (err j).const_mul (a i)
  · exact squeeze_zero (fun _ => mul_nonneg (WaveSum.mass_nonneg _) (WaveSum.comass_nonneg _))
      (fun n => (h n i j hij).le) rate_lim

public theorem plans (x : QCol ι) :
    ∃ W d p q,
      Plan ord W d x p ∧ Plan ord W d 0 q ∧ (∀ n, ∃ r, q n = p n + r) := by
  let A (n) (i) := WaveSum.single (star (x i ())) 0 (length n)
  let B (n) (i) := WaveSum.single (-star (x i ())) 0 (length n)
  choose r hr hq using fun n =>
    ((spread_small ord (A n) n).and (spread_small ord (A n + B n) n)).exists
  let p (n) := spread ord (A n) (r n)
  let q (n) := spread ord (A n + B n) (r n)
  choose W hw using fun n => exists_gt (max (∑ i, (p n i).mass) (∑ i, (q n i).mass))
  refine ⟨W, rate, p, q, plan_of_small ord (fun n => ⟨(max_lt_iff.mp (hw n)).1, ?_⟩)
    ?_ hr (fun i => 8 * ‖x i ()‖) ?_, plan_of_small ord
    (fun n => ⟨(max_lt_iff.mp (hw n)).2, ?_⟩) ?_ hq (fun i => 16 * ‖x i ()‖) ?_, ?extra⟩
  case extra =>
    intro n
    exact ⟨spread ord (B n) (r n), funext fun _ => WaveSum.weight_add ..⟩
  all_goals simp [p, q, spread, rate, A, B,
    WaveSum.err_single _ (long _), WaveSum.amp_single _ (long _), WaveSum.q_single _ (long _)]
  all_goals intros; ring


namespace Ready

variable {p q : ι → WaveSum} {W d : ℝ}

public lemma gt_mass (h : Ready p W d) (i) : (p i).mass < W :=
  (Finset.single_le_sum (fun j _ => (p j).mass_nonneg) (Finset.mem_univ i)).trans_lt h.room

public lemma zero (h : Ready p W d) : Ready (ι := ι) 0 W d := by
  have : 0 < W := (Finset.sum_nonneg (fun i _ => (p i).mass_nonneg)).trans_lt h.room
  exact ⟨by simpa, by simp⟩

/-- To sweep through many vertices, sufficient to handle a step in one
coordinate (while keeping enough room at the probe). -/
public theorem sweep {R : (ι → WaveSum) → (ι → WaveSum) → Prop}
    (refl : ∀ x, R x x)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (step : ∀ {x y}, Ready x W d → Ready y W d →
      ∀ (i : ι) (v : WaveSum), y i = x i + v → (∀ j ≠ i, x j = y j) → R x y)
    (hp : Ready p W d) (hq : Ready q W d) (hpq : ∃ r, q = p+r) :
    R p q := by
  classical
  obtain ⟨r,hr⟩ := hpq
  let g (s : Finset ι) (i) := if i ∈ s then q i else p i
  have ready (s) : Ready (g s) W d := by
    constructor
    · refine (Finset.sum_le_sum (fun i _ => ?_)).trans_lt hq.room
      unfold g
      split
      · exact le_rfl
      simp [hr]
    · intro i
      unfold g
      split
      · exact hq.ratio i
      exact hp.ratio i
  suffices ∀ s, R p (g s) by simpa [g] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [g] using refl p
  | @insert i s hi ih =>
    refine trans ih (step (ready s) (ready _) i (r i) (by simp [g, hi, hr]) ?_)
    intro j hj; simp [g, hj]

end Ready
end OAI.NumberTheory.BSD.C09.Derivative
