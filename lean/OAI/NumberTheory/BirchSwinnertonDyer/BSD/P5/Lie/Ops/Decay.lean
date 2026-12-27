module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.FlowDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum

/-!
# Decay at depth, summation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {p : Nat.Primes} {O : Ops p} {I : Type*} {u v : I → ℝ} {j : I → ℕ}

section

variable {a b : Type} [Finite a] [Finite b] [O.Laws] [O.Complete] {X Y : Matrix a b O.R}

theorem Fit.tame (h : O.Fit X) (u : I → ℝ) : O.Tame u (fun _ => X) :=
  (h.reindex (fun _ : I => ())).mono (.const _ _)

theorem Fit.zero : O.Fit (0 : Matrix a b O.R) := Weight.zero

theorem Fit.neg (h : O.Fit X) : O.Fit (-X) := Weight.neg h

theorem Fit.add (h : O.Fit X) (h' : O.Fit Y) : O.Fit (X + Y) := Weight.add h h'

theorem Fit.sub (h : O.Fit X) (h' : O.Fit Y) : O.Fit (X - Y) := Weight.sub h h'

theorem Fit.mul {c : Type} [Fintype c] {X : Matrix a c O.R} {Y : Matrix c b O.R}
    (h : O.Fit X) (h' : O.Fit Y) : O.Fit (X * Y) :=
  Weight.tmul h h'

theorem Fit.smul (h : O.Fit X) (r : ℝ) : O.Fit (r • X) :=
  Weight.smul_moderate h (.const _ _)

end

section

variable {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
  {X Y : ∀ i, Matrix (a i) (b i) O.R}

namespace Decay

theorem congr (h : O.Decay u j X) (h' : ∀ i, X i = Y i) : O.Decay u j Y :=
  funext h' ▸ h

theorem reindex (h : O.Decay u j X) {J : Type*} (r : J → I) :
    O.Decay (fun k => u (r k)) (fun k => j (r k)) (fun k => X (r k)) := by
  obtain ⟨δ,hδ,h⟩ := h; exact ⟨_,hδ,h.reindex r⟩

variable [O.Laws] [O.Complete]

theorem mono (h : O.Decay u j X) (hu : Poly v u) : O.Decay v j X := by
  obtain ⟨δ,hδ,h⟩ := h; exact ⟨_,hδ,h.mono hu⟩

theorem depth_mono (h : O.Decay u j X) {k : I → ℕ} (hle : ∀ i, k i ≤ j i) :
    O.Decay u k X := by
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨_,hδ,h.of_le fun i => ?_⟩
  gcongr; exact hle i

theorem tame (h : O.Decay u j X) : O.Tame u X := by
  obtain ⟨δ,hδ,h⟩ := h; exact h.of_le fun _ => neg_nonpos.mpr (by positivity)

theorem zero : O.Decay u j (fun i => (0 : Matrix (a i) (b i) O.R)) :=
  ⟨_,zero_lt_one,.zero⟩

theorem neg (h : O.Decay u j X) : O.Decay u j (fun i => -X i) := by
  obtain ⟨δ,hδ,h⟩ := h; exact ⟨_,hδ,h.neg⟩

theorem add (h : O.Decay u j X) (h' : O.Decay u j Y) :
    O.Decay u j (fun i => X i + Y i) := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨δ',hδ',h'⟩ := h'
  refine ⟨_,lt_min hδ hδ', Weight.add (h.of_le fun i => ?_) (h'.of_le fun i => ?_)⟩
  · gcongr; exact min_le_left _ _
  · gcongr; exact min_le_right _ _

theorem sub (h : O.Decay u j X) (h' : O.Decay u j Y) :
    O.Decay u j (fun i => X i - Y i) :=
  (h.add h'.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem smul (h : O.Decay u j X) {r : I → ℝ} (hr : Moderate u r) :
    O.Decay u j (fun i => r i • X i) := by
  obtain ⟨δ,hδ,h⟩ := h; exact ⟨_,hδ,h.smul_moderate hr⟩

section

variable {c : I → Type} [∀ i, Fintype (c i)]
  {M : ∀ i, Matrix (a i) (c i) O.R} {N : ∀ i, Matrix (c i) (b i) O.R}

theorem mul_tame (h : O.Decay u j M) (h' : O.Tame u N) :
    O.Decay u j (fun i => M i * N i) := by
  obtain ⟨δ,hδ,h⟩ := h; exact ⟨_,hδ,h.mult h'⟩

theorem tame_mul (h' : O.Decay u j N) (h : O.Tame u M) :
    O.Decay u j (fun i => M i * N i) := by
  obtain ⟨δ,hδ,h'⟩ := h'; exact ⟨_,hδ,h.tmul h'⟩

end
end Decay

theorem Weight.fit [O.Laws] [O.Complete] (h : O.Weight u v X) (i : I) :
    O.Fit (X i) :=
  ((h.reindex (fun _ : Unit => i)).mono (.const _ _)).tame (.const _ _)

end

variable [O.Laws] [O.Complete]

theorem Decay.const_eq_zero {a b : Type} [Finite a] [Finite b] {X : Matrix a b O.R}
    (h : O.Fades (fun _ => X)) : X = 0 := by
  obtain ⟨δ,hδ,P,h⟩ := h
  refine Complete.cost_sep X fun t => nonpos_iff_eq_zero.mp ?_
  rw [← ENNReal.ofReal_zero]
  apply ge_of_tendsto (ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hu : Poly pc (fun j => P (|pc j| + s) - t) := by growth_bound
  obtain ⟨j,hj⟩ := (hu.eventually_lt_mul tendsto_natCast_atTop_atTop hδ).exists
  refine (Laws.cost_mono X ?_).trans (h j s hs)
  change - (δ * j) + _ ≤ t
  linarith [lt_of_abs_lt hj]

private theorem exists_grading (u : I → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Grading (paced u) (fun _ => ℕ),
      Poly G.param (fun x => paced u (x.1.1, x.2 + x.1.2)) ∧
      ∀ k m, (G.deg k m : ℝ) ≤ δ * m := by
  let D : I × ℕ → ℕ → ℕ := fun _ m => ⌊δ * m⌋₊
  let J : I × ℕ → Type := fun _ => ℕ
  have hm : Moderate (fun x : Sigma J => |paced u x.1| + ell (D x.1 x.2)) (fun x => (x.2 : ℕ)) := by
    refine Moderate.of_le' (f := fun x => (D x.1 x.2 + 1 : ℝ) / δ) ?_ ?_
    · refine Moderate.div_const (Moderate.add ?_ (.const _ _)) δ; growth_bound
    · intro x; rw [abs_of_nonneg (by positivity), le_div_iff₀ hδ, mul_comm]
      exact (Nat.lt_floor_add_one _).le
  refine ⟨Grading.ofCode D ⟨fun _ => id, fun _ => Function.injective_id, hm⟩,
    ?_, fun k m => Nat.floor_le (by positivity)⟩
  change Poly (fun x : Sigma J => |paced u x.1| + ell (D x.1 x.2)) _
  dsimp only [J,paced,pc] at *
  simp only [Nat.cast_add]
  growth_bound

/-- Sequences with decaying differences converge with a decaying tail. -/
theorem Decay.limit {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
    (X : ∀ i, ℕ → Matrix (a i) (b i) O.R)
    (h : O.Decay (paced u) Prod.snd (fun k => X k.1 (k.2 + 1) - X k.1 k.2)) :
    ∃ Y : ∀ i, Matrix (a i) (b i) O.R, O.Decay (paced u) Prod.snd (fun k => Y k.1 - X k.1 k.2) := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨G,hp,hle⟩ := exists_grading u hδ
  let Z i m := O.arrow (X i (m+1)) - O.arrow (X i m)
  let F (k : I × ℕ) m := Z k.1 (m + k.2)
  let w (k : I × ℕ) := -(δ * k.2)
  have hF : P3.Vol.Weight G.param (G.decay w) (fun x => F x.1 x.2) := by
    dsimp only [F,Z]
    simp only [← map_sub]
    refine ((h.reindex (fun x : Σ _ : I × ℕ, ℕ => (x.1.1, x.2 + x.1.2))).mono hp).arrow.of_le fun x => ?_
    simp only [Grading.decay, w, Nat.cast_add, mul_add]
    linarith [hle x.1 x.2]
  refine ⟨fun i => X i 0 + O.arrow.symm (∑' m, Z i m), δ,hδ,?_⟩
  apply Weight.of_arrow
  refine (P3.Vol.Weight.tsum (F := F) G hF).congr fun k => ?_
  have hz : Summable (Z k.1) := P3.Vol.Weight.summable (F := F) G hF (k.1,0)
  rw [map_sub,map_add,LinearEquiv.apply_symm_apply, ← hz.sum_add_tsum_nat_add k.2]
  simp only [Z, F]
  rw [Finset.sum_range_sub (fun x => O.arrow (X k.1 x))]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
