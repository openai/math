module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Kakutani.Freudenthal
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Coding components on Cantor space
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Kakutani
open Set Function Filter Topology

variable {E : Type*} [CostSpace E] {h : E}

/-- Binary tree with root of mass `base` in the lattice, splitting at each level
according to a component of `h`. -/
structure Tree (h : E) where
  base : E
  nonneg : 0 ≤ base
  le : base ≤ h
  e : ℕ → E
  perp : ∀ i, Perp (e i) (h-e i)

abbrev Ω := ℕ → Bool

variable (T : Tree h)
namespace Tree

def branch (b : Bool) : Tree h where
  base := T.base ⊓ (if b then T.e 0 else h - T.e 0)
  nonneg := le_inf T.nonneg (by split; exact (T.perp 0).left; exact (T.perp 0).right)
  le := inf_le_left.trans T.le
  e i := T.e (i+1)
  perp i := T.perp (i+1)

lemma siblings : Perp (T.branch true).base (T.branch false).base :=
  ((T.perp 0).symm.mono (T.branch true).nonneg inf_le_right).symm.mono
    (T.branch false).nonneg inf_le_right

lemma split : (T.branch true).base + (T.branch false).base = T.base := by
  rw [← T.siblings.join]
  change (T.base ⊓ T.e 0) ⊔ (T.base ⊓ (h-T.e 0)) = _
  rw [← inf_sup_left, (T.perp 0).join, add_sub_cancel, inf_eq_left.mpr T.le]

def cons (b : Bool) (ω : Ω) : Ω
  | 0 => b
  | i+1 => ω i

def shift (b : Bool) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f := f ∘ cons b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def eval (T : Tree h) : ℕ → (Ω → ℝ) →ₗ[ℝ] E
  | 0 =>
    { toFun := fun f => (f (fun _ => false)) • T.base
      map_add' := fun _ _ => add_smul ..
      map_smul' := fun r f => mul_smul r (f _) T.base }
  | n+1 =>
    ((T.branch true).eval n).comp (shift true) +
    ((T.branch false).eval n).comp (shift false)

lemma eval_zero (f) : T.eval 0 f = (f (fun _ => false)) • T.base := by rw [eval]; rfl

lemma eval_step (n : ℕ) (f) : T.eval (n+1) f =
    (T.branch true).eval n (f ∘ cons true) + (T.branch false).eval n (f ∘ cons false) := by
  rw [eval]; rfl

lemma constant (r : ℝ) (n : ℕ) : T.eval n (fun _ => r) = r • T.base := by
  induction n generalizing T with
  | zero => rw [eval_zero]
  | succ n ih =>
    rw [eval_step]
    simp only [Function.comp_def, ih, ← smul_add, split]

lemma mono (n : ℕ) : Monotone (T.eval n) := by
  induction n generalizing T with
  | zero =>
    intro f g hfg
    rw [eval_zero, eval_zero]
    exact smul_le_smul_of_nonneg_right (hfg _) T.nonneg
  | succ n ih =>
    intro f g hfg
    rw [eval_step, eval_step]
    exact add_le_add (ih _ (fun _ => hfg _)) (ih _ (fun _ => hfg _))

lemma perp_eval {x : E} (p : Perp x T.base) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (n : ℕ) :
    Perp x (T.eval n f) := by
  induction n generalizing T f with
  | zero => rw [eval_zero]; exact p.smul (hf _)
  | succ n ih =>
    rw [eval_step]
    apply Perp.add
    · exact ih _ (p.mono (T.branch true).nonneg inf_le_left) (fun _ => hf _)
    · exact ih _ (p.mono (T.branch false).nonneg inf_le_left) (fun _ => hf _)

lemma disjoint (n : ℕ) (f g : Ω → ℝ) (p : ∀ ω, f ω ⊓ g ω = 0) :
    Perp (T.eval n f) (T.eval n g) := by
  have hf (ω) : 0 ≤ f ω := (p ω) ▸ inf_le_left
  have hg (ω) : 0 ≤ g ω := (p ω) ▸ inf_le_right
  induction n generalizing T f g with
  | zero =>
    rw [eval_zero, eval_zero]
    have hp := p (fun _ => false)
    rcases le_total (f (fun _ => false)) (g _) with h | h
    · rw [inf_eq_left.mpr h] at hp
      rw [hp, zero_smul]
      exact (Perp.zero (smul_nonneg (hg _) T.nonneg)).symm
    · rw [inf_eq_right.mpr h] at hp
      rw [hp, zero_smul]
      exact Perp.zero (smul_nonneg (hf _) T.nonneg)
  | succ n ih =>
    rw [eval_step, eval_step]
    apply Perp.symm
    apply Perp.add <;> apply Perp.symm <;> apply Perp.add
    · exact ih _ _ _ (fun _ => p _) (fun _ => hf _) (fun _ => hg _)
    · exact perp_eval _ (perp_eval _ T.siblings.symm (fun _ => hf _) n).symm (fun _ => hg _) n
    · exact perp_eval _ (perp_eval _ T.siblings (fun _ => hf _) n).symm (fun _ => hg _) n
    · exact ih _ _ _ (fun _ => p _) (fun _ => hf _) (fun _ => hg _)

lemma positivePart (n : ℕ) (f : Ω → ℝ) : T.eval n f⁺ = (T.eval n f)⁺ := by
  have p := T.disjoint n f⁺ f⁻ (fun ω => posPart_inf_negPart_eq_zero (f ω))
  unfold Perp at p
  rwa [inf_eq_sub_posPart_sub, sub_eq_zero, ← map_sub, posPart_sub_negPart] at p

def bit (i : ℕ) : C(Ω, ℝ) where
  toFun ω := if ω i then 1 else 0
  continuous_toFun := (continuous_of_discreteTopology (f := fun b : Bool => if b then 1 else 0)).comp
    (continuous_apply i)

lemma eval_bit (n i : ℕ) (hi : i < n) :
    T.eval n (bit i) = T.e i ⊓ T.base := by
  induction n generalizing T i with
  | zero => omega
  | succ n ih =>
    rw [eval_step]
    cases i with
    | zero =>
      change (T.branch true).eval n (fun _ => 1) + (T.branch false).eval n (fun _ => 0) = _
      rw [constant, constant, zero_smul, add_zero, one_smul, inf_comm]
      rfl
    | succ i =>
      change (T.branch true).eval n (bit i) + (T.branch false).eval n (bit i) = _
      rw [ih _ _ (by omega), ih _ _ (by omega)]
      have next (b) : (T.branch b).e i = T.e (i+1) := rfl
      rw [next, next]
      have p := T.siblings
      have left (b : Bool) := le_inf (T.perp (i+1)).left (T.branch b).nonneg
      rw [← ((p.symm.mono (left _) inf_le_right).symm.mono (left _) inf_le_right).join,
        ← inf_sup_left, p.join, split]

lemma refinement (n m : ℕ) (hn : n ≤ m) (f : Ω → ℝ) (ε : ℝ)
    (hf : ∀ x y : Ω, (∀ i < n, x i = y i) → |f x - f y| ≤ ε) :
    |T.eval m f - T.eval n f| ≤ ε • T.base := by
  induction n generalizing T m f with
  | zero =>
    rw [eval_zero, ← T.constant _ m, ← map_sub, ← T.constant ε m, abs, ← map_neg]
    apply sup_le
    · exact T.mono _ (fun _ => le_trans (le_abs_self _) (hf _ _ (by simp)))
    · exact T.mono _ (fun _ => le_trans (neg_le_abs _) (hf _ _ (by simp)))
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have step (b : Bool) : ∀ x y : Ω, (∀ i < n, x i = y i) →
          |(f ∘ cons b) x - (f ∘ cons b) y| ≤ ε := fun x y hxy => hf _ _ (by
            rintro (_|i) hi; · rfl
            exact hxy i (by omega))
      rw [eval_step, eval_step, add_sub_add_comm, ← T.split, smul_add]
      exact (abs_add_le _ _).trans (add_le_add
        (ih _ m (by omega) _ (step _)) (ih _ m (by omega) _ (step _)))

lemma cauchy (f : C(Ω, ℝ)) : CauchySeq fun n => T.eval n f := by
  rw [Metric.cauchySeq_iff']
  intro δ hδ
  let ε := δ / (‖T.base‖ + 1)
  have hε : 0 < ε := by unfold ε; positivity
  let : MetricSpace Ω := PiNat.metricSpace
  let : UniformSpace Ω := (inferInstance : MetricSpace Ω).toUniformSpace
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1/2:ℝ) < 1)
  refine ⟨n, fun m hm => ?_⟩
  have hb := T.refinement n m hm f ε (fun x y hxy =>
    (hu ((PiNat.mem_cylinder_iff_dist_le.mp hxy).trans_lt hn)).le)
  rw [dist_eq_norm]
  refine (norm_le_norm_of_abs_le_abs (hb.trans (le_abs_self _))).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg hε.le]
  dsimp [ε]
  field_simp
  linarith

def value (f : C(Ω, ℝ)) : E := (cauchySeq_tendsto_of_complete (T.cauchy f)).choose

lemma limit (f : C(Ω, ℝ)) : Tendsto (fun n => T.eval n f) atTop (𝓝 (T.value f)) :=
  (cauchySeq_tendsto_of_complete (T.cauchy f)).choose_spec

def encode : C(Ω, ℝ) →ₗ[ℝ] E where
  toFun := T.value
  map_add' _ _ := tendsto_nhds_unique_of_eventuallyEq (T.limit _) ((T.limit _).add (T.limit _))
    (Eventually.of_forall fun n => map_add (T.eval n) _ _)
  map_smul' r _ := tendsto_nhds_unique_of_eventuallyEq (T.limit _) ((T.limit _).const_smul r)
    (Eventually.of_forall fun n => map_smul (T.eval n) _ _)

lemma encode_posPart (f : C(Ω, ℝ)) : T.encode f⁺ = (T.encode f)⁺ :=
  tendsto_nhds_unique_of_eventuallyEq (T.limit _) ((T.limit f).sup_nhds tendsto_const_nhds)
    (Eventually.of_forall fun n => T.positivePart n f)

lemma encode_one : T.encode 1 = T.base :=
  tendsto_nhds_unique_of_eventuallyEq (T.limit _) tendsto_const_nhds
    (Eventually.of_forall fun n => (T.constant 1 n).trans (one_smul ..))

lemma encode_bit (i : ℕ) : T.encode (bit i) = T.e i ⊓ T.base :=
  tendsto_nhds_unique_of_eventuallyEq (T.limit _) tendsto_const_nhds
    ((eventually_gt_atTop i).mono fun n hn => T.eval_bit n i hn)

end Tree
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Kakutani
