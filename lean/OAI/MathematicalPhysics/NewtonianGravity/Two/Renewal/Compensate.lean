module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Control
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Filter Metric Set

variable {V : Type*} [NormedAddCommGroup V]

/-- Points attainable with a given budget (uniform level, additive cost). We include
a norm bound in the cost. -/
structure Budget (V : Type*) [NormedAddCommGroup V] where
  has : ℕ → ℝ → V → Prop
  zero (L) : has L 0 0
  add : ∀ {L a b x y}, has L a x → has L b y → has L (a + b) (x + y)
  up : ∀ {L L' a b x}, has L a x → L ≤ L' → a ≤ b → has L' b x
  bound : ∀ {L a x}, has L a x → ‖x‖ ≤ a

namespace Budget

variable [NormedSpace ℝ V] (B : Budget V)

/-- Steps in any direction, radius not too small. -/
def Large : Prop :=
  ∀ v, ‖v‖ ≤ 1 → ∃ L a r x, B.has L a x ∧ 2 ≤ r ∧ ‖r • v - x‖ ≤ r / 4

/-- Small differences in any direction; polynomial cost in bit count. -/
def Fine (p : ℕ) : Prop :=
  ∀ v, ∃ L C, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∃ x y,
    B.has L (C * (j + 1 : ℝ) ^ p) x ∧ B.has L (C * (j + 1 : ℝ) ^ p) y ∧
      ‖v - (2 ^ j : ℝ) • (y - x)‖ ≤ 1 / 4

/-! ### Coarse resolution -/

def Step (L : ℕ) (C : ℝ) (v : V) : Prop :=
  ∃ r x, B.has L C x ∧ 2 ≤ r ∧ r ≤ C ∧ ‖r • v - x‖ ≤ r / 2

lemma steps [ProperSpace V] (h : B.Large) :
    ∃ L C, 1 ≤ C ∧ ∀ v ∈ closedBall (0 : V) 1, B.Step L C v := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ v ∈ closedBall (0 : V) 1, B.Step n n v by
    obtain ⟨n, hn, hv⟩ := ((eventually_ge_atTop 1).and this).exists
    exact ⟨_, _, by exact_mod_cast hn, hv⟩
  refine IsCompact.ng_eventually_forall (isCompact_closedBall ..) fun v hv => ?_
  obtain ⟨L, a, r, x, hx, hr, ha⟩ := h v (mem_closedBall_zero_iff.mp hv)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop L),
    (tendsto_natCast_atTop_atTop.comp tendsto_fst).eventually (eventually_ge_atTop (max r a)),
    ((tendsto_snd.const_smul r).sub_const x).norm.eventually
      (gt_mem_nhds (a := r / 2) (ha.trans_lt (by linarith only [hr])))]
    with z hz le ht
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp le
  exact ⟨r, x, B.up hx hz h₂, hr, h₁, ht.le⟩

lemma coarse [ProperSpace V] (h : B.Large) :
    ∃ L C, 1 ≤ C ∧ ∀ x, ∃ y, B.has L (C * ‖x‖) y ∧ ‖x - y‖ ≤ C := by
  obtain ⟨L, C, hC, hstep⟩ := B.steps h
  have hC' := zero_le_one.trans hC
  refine ⟨L, C, hC, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  induction n generalizing x with
  | zero => rw [Nat.cast_zero] at hn; exact (hn.not_ge (norm_nonneg x)).elim
  | succ n ih =>
    rcases le_or_gt ‖x‖ C with hsmall | hlarge
    · exact ⟨0, B.up (B.zero L) le_rfl (mul_nonneg hC' (norm_nonneg x)),
        (sub_zero x).symm ▸ hsmall⟩
    have hx := hC'.trans_lt hlarge
    let v := ‖x‖⁻¹ • x
    have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hx)
    obtain ⟨r, y, hy, hl, hu, hs⟩ := hstep v (by rw [mem_closedBall, dist_zero_right, hv])
    have hdist : ‖x - r • v‖ = ‖x‖ - r := by
      rw [show x - r • v = (‖x‖ - r) • v from by
        rw [sub_smul, smul_inv_smul₀ hx.ne']]
      rw [norm_smul_of_nonneg (sub_nonneg.mpr (hu.trans hlarge.le)), hv, mul_one]
    have drop : 1 + ‖x - y‖ ≤ ‖x‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub x (r • v) y
      rw [hdist] at h
      linarith only [h, hs, hl]
    rw [Nat.cast_succ] at hn
    obtain ⟨z, hz, ha⟩ := ih (x - y) (by linarith only [drop, hn])
    rw [sub_sub] at ha
    have hl' := mul_le_mul_of_nonneg_left drop hC'
    rw [mul_add, mul_one] at hl'
    exact ⟨y + z, B.up (B.add hy hz) le_rfl hl', ha⟩

/-! ### Fine resolution -/

lemma twice_pow {L c x} (hx : B.has L c x) (n : ℕ) :
    B.has L (2 ^ n * c) ((2 ^ n : ℝ) • x) := by
  induction n with
  | zero => rwa [pow_zero, one_mul, one_smul]
  | succ n ih =>
    rw [pow_succ, mul_two, add_mul, add_smul]
    exact B.add ih ih

lemma scale_cost (j k p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    2 ^ k * (C * ((j + k : ℕ) + 1 : ℝ) ^ p) ≤ (2 ^ k * C * (k + 1 : ℝ) ^ p) * (j + 1 : ℝ) ^ p := by
  rw [← mul_assoc, mul_assoc _ _ ((j + 1 : ℝ) ^ p), ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by
      rw [Nat.cast_add]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg j)]) p)
    (mul_nonneg (by positivity) hC)

/-- Solve on a compact set with alternatives relative to one common baseline.
First amplify to include any missing finite scales. -/
lemma patches {p : ℕ} (h : B.Fine p) {s} (hs : IsCompact s) :
    ∃ L C, 0 ≤ C ∧ ∀ j : ℕ, ∃ x, B.has L (C * (j + 1 : ℝ) ^ p) x ∧
      ∀ v ∈ s, ∃ y, B.has L (C * (j + 1 : ℝ) ^ p) y ∧ ‖v - (2 ^ j : ℝ) • (y - x)‖ ≤ 1 / 2 := by
  apply hs.induction_on (p := fun s ↦
    ∃ L C, 0 ≤ C ∧ ∀ j : ℕ, ∃ x, B.has L (C * (j + 1 : ℝ) ^ p) x ∧
      ∀ v ∈ s, ∃ y, B.has L (C * (j + 1 : ℝ) ^ p) y ∧ ‖v - (2 ^ j : ℝ) • (y - x)‖ ≤ 1 / 2)
  case he =>
    exact ⟨0, 0, le_rfl, fun j ↦ ⟨0, by rw [zero_mul]; exact B.zero 0, fun _ h ↦ h.elim⟩⟩
  case hmono =>
    intro _ _ hst ht
    obtain ⟨L, C, hC, ht⟩ := ht
    refine ⟨L, C, hC, fun j ↦ ?_⟩
    obtain ⟨_, hx, hy⟩ := ht j
    exact ⟨_, hx, fun v h ↦ hy v (hst h)⟩
  case hunion =>
    intro _ _ h₁ h₂
    obtain ⟨L, C, hC, h₁⟩ := h₁
    obtain ⟨M, D, hD, h₂⟩ := h₂
    refine ⟨max L M, C + D, add_nonneg hC hD, fun j ↦ ?_⟩
    rw [add_mul]
    obtain ⟨x₁, hx₁, hy₁⟩ := h₁ j
    obtain ⟨x₂, hx₂, hy₂⟩ := h₂ j
    replace hx₁ := B.up hx₁ (le_max_left L M) le_rfl
    replace hx₂ := B.up hx₂ (le_max_right L M) le_rfl
    refine ⟨x₁ + x₂, B.add hx₁ hx₂, fun v hv ↦ ?_⟩
    rcases hv with hv | hv
    · obtain ⟨y, hy, ha⟩ := hy₁ v hv
      exact ⟨y + x₂, B.add (B.up hy (le_max_left ..) le_rfl) hx₂,
        by rwa [add_sub_add_right_eq_sub]⟩
    · obtain ⟨y, hy, ha⟩ := hy₂ v hv
      exact ⟨x₁ + y, B.add hx₁ (B.up hy (le_max_right ..) le_rfl),
        by rwa [add_sub_add_left_eq_sub]⟩
  case hnhds =>
    intro v _
    obtain ⟨L, C, hC, hf⟩ := h v
    obtain ⟨k, hk⟩ := eventually_atTop.1 hf
    refine ⟨ball v (1 / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by norm_num)),
      L, 2 ^ k * C * (k + 1 : ℝ) ^ p, by positivity, fun j ↦ ?_⟩
    obtain ⟨x, y, hx, hy, ha⟩ := hk (j + k) (Nat.le_add_left k j)
    refine ⟨_, B.up (B.twice_pow hx k) le_rfl (scale_cost j k p hC), fun w hw ↦
      ⟨_, B.up (B.twice_pow hy k) le_rfl (scale_cost j k p hC), ?_⟩⟩
    rw [← smul_sub, ← mul_smul, ← pow_add]
    rw [mem_ball, dist_eq_norm] at hw
    exact (norm_sub_le_norm_sub_add_norm_sub w v _).trans
      ((add_le_add hw.le ha).trans (by norm_num))

lemma cost_step (p n : ℕ) {C D u v : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : u ≤ v + D * (n + 1 : ℝ) ^ p) :
    (C * u + (C + 1) * D * (n : ℝ) ^ (p + 1)) + D * (n + 1 : ℝ) ^ p ≤
      C * v + (C + 1) * D * (n + 1 : ℝ) ^ (p + 1) := by
  rw [pow_succ, pow_succ _ p]
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n)
    (le_add_of_nonneg_right zero_le_one) p
  refine le_trans (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h hc)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
      (by positivity))) _) ?_
  exact le_of_eq (by ring)

/-- Arbitrary correction to k bits at polynomial cost. -/
theorem resolve [ProperSpace V] {p : ℕ} (h : B.Large) (h' : B.Fine p) :
    ∃ L C D, 1 ≤ C ∧ 0 ≤ D ∧ ∀ (k : ℕ) (v : V), ∃ y,
      B.has L (C * ‖v‖ + D * (k + 1 : ℝ) ^ (p + 1)) y ∧ ‖v - y‖ ≤ (2 ^ k : ℝ)⁻¹ := by
  obtain ⟨L, C, hC, hc⟩ := B.coarse h
  obtain ⟨M, D, hD, hd⟩ := B.patches h' (isCompact_closedBall 0 C)
  have hc' := zero_le_one.trans hC
  refine ⟨max L M, C, (C + 1) * D, hC, by positivity, ?_⟩
  suffices aux : ∀ (n : ℕ) (v : V), ∃ y,
      B.has (max L M) (C * ‖v‖ + (C + 1) * D * (n : ℝ) ^ (p + 1)) y ∧
      2 ^ n * ‖v - y‖ ≤ if n = 0 then C else 1 by
    intro k v
    obtain ⟨y, hy, ha⟩ := aux (k + 1) v
    rw [Nat.cast_add_one] at hy
    rw [ite_eq_right (Nat.succ_ne_zero k)] at ha
    refine ⟨y, hy, ?_⟩
    rw [← one_div, le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (norm_nonneg _)).trans ha
  intro n v
  induction n generalizing v with
  | zero =>
    rw [Nat.cast_zero, zero_pow (Nat.succ_ne_zero p), mul_zero, add_zero, ite_eq_left rfl]
    obtain ⟨y, hy, ha⟩ := hc v
    exact ⟨y, B.up hy (le_max_left ..) le_rfl, by rwa [pow_zero, one_mul]⟩
  | succ n ih =>
    -- Include level-n baseline x when solving the previous problem, then
    -- tune to cancel the residual.
    obtain ⟨x, hx, tune⟩ := hd n
    obtain ⟨z, hz, ha⟩ := ih (v - x)
    obtain ⟨y, hy, ht⟩ := tune ((2 ^ n : ℝ) • (v - x - z)) (by
      rw [mem_closedBall, dist_zero_right, norm_smul_of_nonneg (by positivity)]
      exact ha.trans (by split <;> first | exact le_rfl | exact hC))
    replace hy := B.up hy (le_max_right L M) le_rfl
    rw [ite_eq_right (Nat.succ_ne_zero n), Nat.cast_succ]
    refine ⟨z + y, B.up (B.add hz hy) le_rfl (cost_step p n hc' hD
      ((norm_sub_le v x).trans (add_le_add le_rfl (B.bound hx)))), ?_⟩
    rw [← smul_sub, show v - x - z - (y - x) = v - (z + y) by abel,
      norm_smul_of_nonneg (by positivity)] at ht
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht (by norm_num)).trans (by norm_num)

end Budget

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

/-! ## Compensation -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Symp Filter Metric
open Tick (Peak variation)
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

set_option maxSynthPendingDepth 3

variable {d k : ℕ} {ι : Type} [Fintype ι] {U : ι → Tick d → PC d → PC d}

local notation "act" => run Tick.equiv

public lemma Tick.Peak.bound {l : List (Tick d)} {B} (h : Peak k 1 B l)
    {m} (hm : m <+: l) {x : PC d} (hx : ‖x‖ ≤ 1) : CBound k (act m) x B :=
  h hm (CBound.id.mono (max_le le_rfl hx))

/-- Higher derivative bound for a score's field throughout the unit ball. -/
public lemma Separated.variation_bound (h : Separated U) (k : ℕ) {B} (hB : 0 ≤ B) :
    ∃ C, 0 ≤ C ∧ ∀ l, Peak (k+1) 1 B l →
      ∀ i x, ‖x‖ ≤ 1 → CBound k (variation l (U i)) x (C * l.length) := by
  obtain ⟨D, hD⟩ := family_bound
    (fun it : ι × Tick d => (h.ham it.1 it.2).smooth.of_le (to_infty k)) B
  refine ⟨readCost d k B * max 0 D,
    mul_nonneg (readCost_nonneg _ _ hB) (le_max_left ..), fun l hl i x hx => ?_⟩
  suffices ∀ m, m <+: l →
      CBound k (variation m (U i)) x (readCost d k B * max 0 D * m.length) from
    this l (List.prefix_refl _)
  intro m
  induction m using List.reverseRecOn with
  | nil =>
    intro
    rw [List.length_nil, Nat.cast_zero, mul_zero]
    exact CBound.zero
  | append_singleton m t ih =>
    intro hm
    have hm' : m <+: l := (List.prefix_append ..).trans hm
    have hp := hl.bound hm' hx
    have hb := ((hD (i,t) _ hp.norm_le).mono
      (le_max_right 0 D)).readField hp (Tick.run_ratio m)
    rw [abs_one, inv_one, mul_one] at hb
    rw [List.length_append, List.length_singleton, Nat.cast_add_one, mul_add, mul_one,
      Tick.variation_append, Tick.variation_cons, Tick.variation_nil, map_zero, add_zero]
    exact (ih hm').add hb

namespace Compensation

lemma tendsto_half : Tendsto (fun n : ℕ => (2 ^ n : ℝ)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : AddSubmonoid V)

lemma amplify (n : ℕ) {x : V} (hx : x ∈ M) : (2 ^ n : ℝ) • x ∈ M := by
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat] using
    M.nsmul_mem hx (2^n)

def halved : AddSubmonoid V where
  carrier := {x | ∃ n : ℕ, (2 ^ n : ℝ) • x ∈ M}
  zero_mem' := ⟨0, by rw [smul_zero]; exact M.zero_mem⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [smul_add, pow_add, mul_smul _ _ y, mul_comm, mul_smul]
    exact M.add_mem (amplify M m hn) (amplify M n hm)

lemma limit_ray (x y : V) (h : ∀ n : ℕ, y + (2 ^ n : ℝ) • x ∈ M) :
    x ∈ (halved M).topologicalClosure := by
  have ht := (tendsto_half.smul_const y).add_const x
  rw [zero_smul, zero_add] at ht
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
  refine ⟨n, ?_⟩
  rw [smul_add, smul_inv_smul₀ (by positivity)]
  exact h _

end

def Rel (l : List (Tick d)) : Prop := act l = .refl _

lemma Rel.nil : Rel (d := d) [] := rfl

lemma Rel.prepend {l : List (Tick d)} (hl : Rel l) (m) : act (l ++ m) = act m := by
  rw [run_append, hl]; rfl

lemma Rel.append {l m : List (Tick d)} (hl : Rel l) (hm : Rel m) : Rel (l ++ m) :=
  (hl.prepend _).trans hm

lemma Rel.insert {l p q : List (Tick d)} (hl : Rel l) (hpq : Rel (p ++ q)) :
    Rel (p ++ (l ++ q)) := by
  rw [Rel, run_append, hl.prepend, ← run_append]
  exact hpq

variable (h : Separated U)

include h in
def response (l : List (Tick d)) : ι → HamSpace d :=
  fun i => ⟨variation l (U i), mem_hamSubmodule.mpr (Tick.isHam_variation _ (h.ham i) l)⟩

lemma response_prepend {l} (hl : Rel (d := d) l) (m) :
    response h (l ++ m) = response h l + response h m := by
  refine funext fun i => Subtype.ext ?_
  change variation (l ++ m) (U i) = _
  rw [Tick.variation_append, hl, readField_refl]
  rfl

lemma repeated {l} (hl : Rel (d := d) l) (n : ℕ) :
    ∃ m, Rel m ∧ response h m = (2 ^ n : ℝ) • response h l := by
  induction n with
  | zero => rw [pow_zero, one_smul]; exact ⟨l, hl, rfl⟩
  | succ n ih =>
    obtain ⟨_, hm, he⟩ := ih
    exact ⟨_, hm.append hm, by rw [response_prepend h hm, he, pow_succ, mul_two, add_smul]⟩

abbrev Score (ι : Type) (d k : ℕ) := ι → hamJets d k

def score (k : ℕ) (l : List (Tick d)) : Score ι d k :=
  fun i => through k (response h l i)

lemma score_nil : score h k [] = 0 := funext fun _ => map_zero _

lemma score_prepend (k) {l} (hl : Rel (d := d) l) (m) :
    score h k (l ++ m) = score h k l + score h k m := by
  unfold score
  rw [response_prepend h hl]
  exact funext fun i => map_add _ (response h l i) (response h m i)

def pull {A : PC d ≃ PC d} (ha : Ratio A 1) :
    HamSpace d →ₗ[ℝ] HamSpace d :=
  (readField A ∘ₗ (hamSubmodule (std d)).subtype).codRestrict _
    (fun X => mem_hamSubmodule.mpr ((hamiltonian X).readField ha))

def observe (k : ℕ) {A : PC d ≃ PC d} (ha : Ratio A 1) :
    (ι → HamSpace d) →ₗ[ℝ] Score ι d k :=
  LinearMap.pi (fun i => through k ∘ₗ pull ha ∘ₗ LinearMap.proj i)

lemma score_insert (k) {A : PC d ≃ PC d} (ha : Ratio A 1)
    {l p} (hl : Rel (d := d) l) (hp : act p = A) (q) :
    score h k (p ++ (l ++ q)) = score h k (p ++ q) + observe k ha (response h l) := by
  funext i
  change through k (response h _ i) =
    through k (response h _ i) + through k (pull ha (response h l i))
  rw [← map_add]
  refine congrArg _ (Subtype.ext ?_)
  change variation _ (U i) = variation _ (U i) + readField A (variation l (U i))
  rw [Tick.variation_append, Tick.variation_append, hl, readField_refl, map_add,
    Tick.variation_append, hp, add_assoc, add_comm (readField _ (variation l _))]

def scores (k) : AddSubmonoid (Score ι d k) where
  carrier := {x | ∃ l, Rel l ∧ score h k l = x}
  zero_mem' := ⟨[], .nil, score_nil h⟩
  add_mem' := by
    rintro _ _ ⟨_, hl, rfl⟩ ⟨_, hm, rfl⟩
    exact ⟨_, hl.append hm, score_prepend h k hl _⟩

def cone (k) := (halved (scores h k)).topologicalClosure

lemma observe_mem {A : PC d ≃ PC d} (ha : Reachable A)
    {l} (hl : Rel (d := d) l) : observe k ha.ratio (response h l) ∈ cone h k := by
  obtain ⟨q, hq⟩ := ha.symm
  obtain ⟨p, hp⟩ := id ha
  have hpq : Rel (p ++ q) := by rw [Rel, run_append, hp, hq, Equiv.self_trans_symm]
  refine limit_ray (scores h k) _ (score h k (p ++ q)) (fun n => ?_)
  obtain ⟨m, hm, he⟩ := repeated h hl n
  refine ⟨_, hm.insert hpq, ?_⟩
  rw [score_insert h k ha.ratio hm hp, he, map_smul]

lemma jet_limit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E → F} {g : E → F} (h : CConv k atTop 0 f g) :
    Tendsto (fun n => jet k (f n) 0) atTop (𝓝 (jet k g 0)) := by
  have hf : Tendsto (fun n : ℕ => (n, (0 : E))) atTop (atTop ×ˢ 𝓝 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  have ht := h.tendsto_jet.comp hf
  exact ht

lemma observe_word (hd : 2 ≤ d) {l} (hl : Rel (d := d) l) (w : Word d) :
    observe k w.isChart (response h l) ∈ cone h k := by
  obtain ⟨A, hA, hc⟩ := dense_ticks hd w
  have ht : Tendsto (fun n => observe k (hA n).ratio (response h l))
      atTop (𝓝 (observe k w.isChart (response h l))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_subtype_rng.mpr ?_
    let X := response h l i
    have hcv : CConv ∞ atTop 0 (fun n => readField (A n) X.val)
        (readField w.equiv X.val) := by
      simp only [readField_eq w.isChart, readField_eq (hA _).ratio, inv_one, one_smul]
      exact (((hc 0).fderiv (by simp)).clm _).clm_apply
        ((cConv_fixed (Eventually.of_forall fun _ => (hamiltonian X).smooth.contDiffAt)).comp (hc 0))
    change Tendsto (fun n => jet k (readField (A n) X.val) 0)
      atTop (𝓝 (jet k (readField w.equiv X.val) 0))
    exact jet_limit (hcv.of_le (to_infty k))
  exact (halved (scores h k)).isClosed_topologicalClosure.mem_of_tendsto ht
    (Eventually.of_forall fun n => observe_mem h (hA n) hl)

lemma dense (hd : 2 ≤ d) (k : ℕ) : Dense (halved (scores h k) : Set (Score ι d k)) := by
  let S := {l // Rel (d := d) l}
  have : Nonempty S := ⟨⟨[], .nil⟩⟩
  have hf : Control.Free (fun s : S => fun i => (response h s.1 i).val) 0 :=
    ⟨fun _ _ => hasRate_zero.mpr (hamiltonian _),
      fun a ha => h.sep a (fun l hl => ha ⟨l, hl⟩)⟩
  intro z
  obtain ⟨n, hn⟩ := (hf.control hd k).exists
  obtain ⟨a, -, he⟩ := hn z
  let p (j) := observe k (a j).2.isChart (response h (a j).1.1)
  have hp : ∑ j, p j = z := by
    funext i
    rw [← he i, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change through k (pull (a j).2.isChart _) = _
    refine congrArg _ (Subtype.ext ?_)
    change _ = readField _ _ - (0:ℝ) • _
    rw [zero_smul, sub_zero]
    rfl
  rw [← hp]
  exact (cone h k).sum_mem (fun j _ => observe_word h hd (a j).1.2 (a j).2)

/-! ## Fine-scale variations by moving a relation -/

section

open ContinuousLinearMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def drop (k : ℕ) (v : E) : Jet (k+1) E E →L[ℝ] Jet k E E :=
  Jet.clmL (apply ℝ E v) ∘L Jet.truncL k ∘L Jet.fderivL

lemma drop_eq (v : E) {X : E → E} (hX : ContDiffAt ℝ ((k+1 : ℕ) : ℕ∞ω) X 0) :
    drop k v (jet (k+1) X 0) = jet k (fun x => fderiv ℝ X x v) 0 := by
  rw [drop, comp_apply, comp_apply, Jet.fderivL_apply, Jet.truncL_apply,
    jet_fderiv hX le_rfl, Jet.clmL_apply, ← jet_clm _ (hX.fderiv_right (by simp))]
  rfl

lemma diff_limit (v : E) {X : E → E} (hX : ContDiffAt ℝ ((k+1 : ℕ) : ℕ∞ω) X 0) (n : ℕ) :
    Tendsto (fun j : ℕ => (2 ^ j : ℝ) •
      (jet k X ((2 ^ (j+n) : ℝ)⁻¹ • v) - jet k X 0))
      atTop (𝓝 (drop k v ((2 ^ n : ℝ)⁻¹ • jet (k+1) X 0))) := by
  have hs : ContDiffAt ℝ 1 (jet k X) 0 :=
    contDiffAt_jet (by rw [add_comm, ← Nat.cast_add_one]; exact hX)
  have hc : Tendsto (fun j : ℕ => ‖(2 ^ j : ℝ)‖) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_abs_self _)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have ht := (hs.differentiableAt (by simp)).hasFDerivAt.lim ((2 ^ n : ℝ)⁻¹ • v) hc
  rw [map_smul, drop_eq v hX, ← fderiv_jet hX v]
  simpa only [map_smul, zero_add, smul_smul, ← mul_inv, ← pow_add] using ht

end

lemma drop_onto (v : PC d) (hv : v ≠ 0) (p : hamJets d k) :
    ∃ q : hamJets d (k+1), drop k v q.val = p.val := by
  obtain ⟨Y, hY, -, he⟩ := IsHam.antideriv p.property (isSymp_std d) p.val.poly hv
  refine ⟨through (k+1) (⟨Y, mem_hamSubmodule.mpr hY⟩ : HamSpace d), ?_⟩
  change drop k v (jet (k+1) Y 0) = _
  rw [drop_eq v ((hY.smooth.of_le (to_infty _)).contDiffAt), funext he, p.val.jet_zero]

lemma move_eq {l p} (hl : Rel (d := d) l) {v} (hp : act p = Equiv.addRight v)
    (q) (i) :
    ((score h k (p ++ (l ++ q)) - score h k (l ++ (p ++ q))) i).val =
      jet k (response h l i).val v - jet k (response h l i).val 0 := by
  rw [score_prepend h k hl, add_comm (score h k l), score_insert h k
    (IsChart.addRight _ v) hl hp, add_sub_add_left_eq_sub]
  let X := (response h l i).val
  change jet k (readField (Equiv.addRight v) X) 0 - jet k X 0 = _
  rw [readField_addRight, show (fun x => X (x + v)) = fun x => X (v + x) from
    funext fun _ => congrArg _ (add_comm ..), jet_translate, add_zero]

lemma moving (hd : 2 ≤ d) (v : PC d) (hv : v ≠ 0) (z : Score ι d k) :
    ∃ (l : List (Tick d)) (n : ℕ), Rel l ∧ ∀ᶠ j : ℕ in atTop,
      ∀ p, act p = Equiv.addRight ((2 ^ (j+n) : ℝ)⁻¹ • v) → ∀ q,
        ‖z - (2 ^ j : ℝ) • (score h k (p ++ (l ++ q)) - score h k (l ++ (p ++ q)))‖ ≤ 1 / 4 := by
  choose y hy using fun i => drop_onto v hv (z i)
  have he : ∀ᶠ x : Score ι d (k+1) in 𝓝 y, ∀ i, ‖(z i).val - drop k v (x i).val‖ < 1 / 4 := by
    refine eventually_all.mpr fun i => ?_
    have ha : Continuous (fun x : Score ι d (k+1) => x i) := continuous_apply i
    have hc : Continuous (fun x : Score ι d (k+1) =>
        ‖(z i).val - drop k v (x i).val‖) :=
      (continuous_const.sub ((drop k v).continuous.comp
        (continuous_subtype_val.comp ha))).norm
    refine (hc.tendsto y).eventually (gt_mem_nhds ?_)
    rw [hy, sub_self, norm_zero]
    norm_num
  obtain ⟨x, hx, n, l, hl, heq⟩ := mem_closure_iff_nhds.mp (dense h hd _ y) _ he
  have he' : (2 ^ n : ℝ)⁻¹ • score h (k+1) l = x := by
    rw [heq, inv_smul_smul₀ (by positivity)]
  rw [← he'] at hx
  let X (i) := (response h l i).val
  have hj : ∀ᶠ j : ℕ in atTop, ∀ i,
      ‖(z i).val - (2 ^ j : ℝ) •
        (jet k (X i) ((2 ^ (j+n) : ℝ)⁻¹ • v) - jet k (X i) 0)‖ < 1 / 4 := by
    refine eventually_all.mpr fun i => ?_
    have ht := diff_limit v (ham_contDiff (k+1) (response h l i)).contDiffAt n
    exact (ht.const_sub (z i).val).norm.eventually (gt_mem_nhds (hx i))
  refine ⟨l, n, hl, hj.mono (fun j ht p hp q => ?_)⟩
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
  rw [← Submodule.norm_coe, Pi.sub_apply, Pi.smul_apply, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, move_eq h hl hp]
  exact (ht i).le

/-! ## Accounting and resolution -/

def budget (k) : Budget (Score ι d k) where
  has L a x := ‖x‖ ≤ a ∧ ∃ l, Rel l ∧ Peak (k+2) 1 (L+1) l ∧
    (l.length : ℝ) ≤ a ∧ score h k l = x
  zero L := ⟨(norm_zero).le, [], .nil,
    .nil (le_add_of_nonneg_left (Nat.cast_nonneg L)), by simp, score_nil h⟩
  add := by
    rintro _ _ _ _ _ ⟨hx, l, hl, pl, bl, rfl⟩ ⟨hy, m, hm, pm, bm, rfl⟩
    refine ⟨(norm_add_le ..).trans (add_le_add hx hy), _,
      hl.append hm, pl.join pm hl, ?_, score_prepend h k hl _⟩
    rw [List.length_append, Nat.cast_add]
    exact add_le_add bl bm
  up := by
    rintro _ _ _ _ _ ⟨hx, l, hl, pl, bl, he⟩ hL ha
    exact ⟨hx.trans ha, l, hl, pl.mono (add_le_add_left (Nat.cast_le.mpr hL) _),
      bl.trans ha, he⟩
  bound := fun hx => hx.1

lemma score_bound (k : ℕ) {B} (hB : 0 ≤ B) :
    ∃ C, 1 ≤ C ∧ ∀ l, Peak (k+2) 1 B l → ‖score h k l‖ ≤ C * l.length := by
  obtain ⟨C, hC, hv⟩ := h.variation_bound (k+1) hB
  refine ⟨max C 1, le_max_right .., fun l hl => le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _))⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Nat.cast_nonneg _))).mpr fun i => ?_
  rw [← Submodule.norm_coe]
  change ‖jet k (response h l i).val 0‖ ≤ _
  rw [norm_jet (ham_contDiff k _).contDiffAt]
  exact ((hv _ hl i 0 (by simp)).of_le k.le_succ).jNorm_le

lemma large (hd : 2 ≤ d) : (budget h k).Large := by
  intro v _
  obtain ⟨x, hx, hv⟩ := Metric.mem_closure_iff.mp (dense h hd k ((2:ℝ) • v))
    (1 / 2) (by norm_num)
  obtain ⟨n, l, hl, he⟩ := hx
  obtain ⟨B, hp⟩ := Tick.exists_peak (k+2) 1 l
  obtain ⟨L, hL⟩ := exists_nat_gt B
  replace hp := hp.mono (hL.le.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨L, max ‖score h k l‖ l.length, 2^n * 2, score h k l,
    ⟨le_max_left .., l, hl, hp, le_max_right .., rfl⟩,
    le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num)), ?_⟩
  rw [he, mul_smul, ← smul_sub, norm_smul_of_nonneg (by positivity),
    mul_div_assoc, show (2/4 : ℝ) = 1/2 by norm_num, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left hv.le (by positivity)

lemma fine (hd : 2 ≤ d) : (budget h k).Fine 8 := by
  let i : Fin d := ⟨0, lt_of_lt_of_le (by decide) hd⟩
  have hv : eQ i ≠ 0 := by
    intro h0
    have h1 : (eQ i).1 i = 1 := by simp only [eQ, Pi.single_eq_same]
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨B, hB, pos⟩ := Synth.raw_step hd (k+2) 1
  obtain ⟨D, _, neg⟩ := Synth.raw_step hd (k+2) B
  intro z
  obtain ⟨l, n, hl, hm⟩ := moving h hd _ hv z
  obtain ⟨R, pl⟩ := Tick.exists_peak (k+2) B l
  obtain ⟨L, hL⟩ := exists_nat_gt (max B (max R D))
  have hmax := hL.le.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hb, hr, hd'⟩ := And.imp_right max_le_iff.mp (max_le_iff.mp hmax)
  obtain ⟨C, hC, hc⟩ := score_bound h k (B := L + 1) (by positivity)
  refine ⟨L, C, zero_le_one.trans hC, ?_⟩
  have he : ∀ᶠ j : ℕ in atTop, l.length +
      (B * ((j+n : ℕ) + 1 : ℝ) ^ 7 + D * ((j+n : ℕ) + 1 : ℝ) ^ 7) ≤ (j+1 : ℝ) ^ 8 := by
    growth
  filter_upwards [hm, he] with j hj hj'
  have ok (m : List (Tick d)) (hm : Rel m) (hp : Peak (k+2) 1 (L+1) m)
      (hb : (m.length : ℝ) ≤ (j+1 : ℝ) ^ 8) :
      (budget h k).has L (C * (j+1 : ℝ) ^ 8) (score h k m) :=
    ⟨(hc _ hp).trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hC)),
      m, hm, hp, hb.trans (le_mul_of_one_le_left (by positivity) hC), rfl⟩
  have ht : |(2 ^ (j+n) : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have dy := DyadAt.inv_two_pow (j+n)
  obtain ⟨p, ep, bp, pp⟩ := pos dy ht (.p i)
  obtain ⟨q, eq, bq, pq⟩ := neg dy.neg ((abs_neg _).trans_le ht) (.p i)
  have hpq : Rel (p ++ q) := by
    rw [Rel, run_append, ep, eq, ← Gen.equiv_add, add_neg_cancel, Gen.equiv_zero]
  replace pq := pq.mono hd'
  replace pl := pl.mono hr
  have pl' : Peak (k+2) 1 (L+1) l :=
    fun _ hs _ _ hs' => pl hs (hs'.mono hB)
  have le := (add_le_add (le_refl _) (add_le_add bp bq)).trans hj'
  refine ⟨_, _, ok _ (hl.append hpq) (pl'.join ((pp.append pq).mono
    (max_le hb le_rfl)) hl) ?_, ok _ (hl.insert hpq) ((pp.append (pl.join pq hl)).mono
    (max_le hb le_rfl)) ?_, hj p (ep.trans (Equiv.ext fun _ => rfl)) q⟩
  · simpa only [List.length_append, Nat.cast_add] using le
  · rw [List.length_append, List.length_append, Nat.cast_add, Nat.cast_add,
      add_left_comm]
    exact le

end Compensation

open Compensation

/-- Compile one step of bounded dyadic time to full bit accuracy on a separated
family. Peaks bounded through order `k+2`, length polynomial in requested bits
(which must also cover the dyadic denominator). -/
public theorem Separated.compensate (h : Separated U) (hd : 2 ≤ d) (k : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ t, DyadAt n t → |t| ≤ 1 → ∀ g : Gen d, ∃ l,
      act l = g.equiv t ∧ Peak (k+2) 1 B l ∧ (l.length : ℝ) ≤ (n + 1 : ℝ) ^ 10 ∧
      ∀ i, jNorm k (variation l (U i)) 0 ≤ (2 ^ n : ℝ)⁻¹ := by
  obtain ⟨R, hR, raw⟩ := Synth.raw_step hd (k+2) 1
  obtain ⟨A, hA, ha⟩ := score_bound h k (zero_le_one.trans hR)
  obtain ⟨L, C, D, hC, _, res⟩ := (budget h k).resolve (large h hd) (fine h hd)
  refine ⟨max R (L+1), le_max_of_le_left hR, ?_⟩
  have he : ∀ᶠ n : ℕ in atTop, C * (A * (R * (n+1 : ℝ) ^ 7)) + D * (n+1 : ℝ) ^ 9 +
      R * (n+1 : ℝ) ^ 7 ≤ (n + 1 : ℝ) ^ 10 := by growth
  refine he.mono fun n hn t dy ht g => ?_
  obtain ⟨m, em, bm, pm⟩ := raw dy ht g
  have b' := (ha _ pm).trans (mul_le_mul_of_nonneg_left bm (zero_le_one.trans hA))
  obtain ⟨_, ⟨-, l, hl, pl, bl, rfl⟩, he⟩ := res n (- score h k m)
  refine ⟨l ++ m, (hl.prepend _).trans em, (pl.mono (le_max_right ..)).join
    (pm.mono (le_max_left ..)) hl, ?_, fun i => ?_⟩
  · rw [norm_neg] at bl
    rw [List.length_append, Nat.cast_add]
    exact (add_le_add (bl.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left b' (zero_le_one.trans hC)) _)) bm).trans hn
  · have hs : ‖score h k (l ++ m)‖ ≤ (2 ^ n : ℝ)⁻¹ := by
      rw [score_prepend h k hl, ← norm_neg, neg_add_rev, ← sub_eq_add_neg]
      exact he
    change jNorm k (response h (l ++ m) i).val 0 ≤ _
    rw [← norm_jet (ham_contDiff _ _).contDiffAt]
    change ‖(score h k (l ++ m) i).val‖ ≤ _
    rw [Submodule.norm_coe]
    exact (norm_le_pi_norm _ _).trans hs

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
