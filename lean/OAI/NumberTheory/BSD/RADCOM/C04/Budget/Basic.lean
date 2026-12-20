module

public import OAI.NumberTheory.BSD.RADCOM.C04.Budget.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Operations on budgets
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Budget

variable {I : Type*} {J : Type*}

namespace Term
section Eval
variable {L : Type*} [Lattice L] {lo hi : L} {x : I → J → L}

/-- Induction on terms. -/
theorem eval_invariant (P : L → Prop) (hlo : P lo) (hhi : P hi)
    (hx : ∀ i j, P (x i j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b))
    (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (t : Term I J) : P (eval lo hi x t) := by
  induction t with
  | bot => exact hlo
  | top => exact hhi
  | atom i j => exact hx i j
  | sup a b ha hb => exact hsup _ _ ha hb
  | inf a b ha hb => exact hinf _ _ ha hb

theorem eval_mem (h : lo ≤ hi) (hx : ∀ i j, x i j ∈ Set.Icc lo hi)
    (t : Term I J) : eval lo hi x t ∈ Set.Icc lo hi :=
  eval_invariant _ ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ hx
    (fun _ _ ha hb => ⟨ha.1.trans le_sup_left, sup_le ha.2 hb.2⟩)
    (fun _ _ ha hb => ⟨le_inf ha.1 hb.1, inf_le_left.trans ha.2⟩) t

theorem eval_rel {L' : Type*} [Lattice L'] {lo' hi' : L'} {x' : I → J → L'}
    (R : L → L' → Prop) (hlo : R lo lo') (hhi : R hi hi') (hx : ∀ i j, R (x i j) (x' i j))
    (hsup : ∀ a a' b b', R a a' → R b b' → R (a ⊔ b) (a' ⊔ b'))
    (hinf : ∀ a a' b b', R a a' → R b b' → R (a ⊓ b) (a' ⊓ b'))
    (t : Term I J) : R (eval lo hi x t) (eval lo' hi' x' t) := by
  induction t with
  | bot => exact hlo
  | top => exact hhi
  | atom i j => exact hx i j
  | sup a b ha hb => exact hsup _ _ _ _ ha hb
  | inf a b ha hb => exact hinf _ _ _ _ ha hb

private theorem eval_foldl_le_iff {K : Type*} (a : K → Term I J) (l : List K)
    (t : Term I J) (z : L) :
    eval lo hi x (l.foldl (fun s k => s.sup (a k)) t) ≤ z ↔
      eval lo hi x t ≤ z ∧ ∀ k ∈ l, eval lo hi x (a k) ≤ z := by
  induction l generalizing t with
  | nil => simp
  | cons k l ih => simp [ih, eval, and_assoc]

variable [Fintype J]

theorem eval_cover_le_iff (t : Term I J) (i : I) (z : L) :
    eval lo hi x (t.cover i) ≤ z ↔ eval lo hi x t ≤ z ∧ ∀ j, x i j ≤ z := by
  simp [cover, eval_foldl_le_iff, eval]

theorem eval_cover_eq (h : lo ≤ hi) (hx : ∀ i j, x i j ∈ Set.Icc lo hi) (i : I)
    (hcover : ∀ z, lo ≤ z → (∀ j, x i j ≤ z) → hi ≤ z) (t : Term I J) :
    eval lo hi x (t.cover i) = hi :=
  le_antisymm (eval_mem h hx _).2
    (hcover _ (eval_mem h hx _).1 (((eval_cover_le_iff t i _).mp le_rfl).2))

end Eval

section EvalK
variable {L : Type*} [Lattice L] {lo hi : L} {x : I → J → L}

theorem evalK_invariant (P : L → Prop) (hlo : P lo) (hhi : P hi)
    (hx : ∀ i j, P (x i j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b))
    (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (t : Term I J) : P (evalK lo hi x t) :=
  eval_invariant (L := Lᵒᵈ) P hhi hlo hx hinf hsup t

theorem evalK_mem (h : lo ≤ hi) (hx : ∀ i j, x i j ∈ Set.Icc lo hi)
    (t : Term I J) : evalK lo hi x t ∈ Set.Icc lo hi :=
  evalK_invariant _ ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ hx
    (fun _ _ ha hb => ⟨ha.1.trans le_sup_left, sup_le ha.2 hb.2⟩)
    (fun _ _ ha hb => ⟨le_inf ha.1 hb.1, inf_le_left.trans ha.2⟩) t

theorem evalK_rel {L' : Type*} [Lattice L'] {lo' hi' : L'} {x' : I → J → L'}
    (R : L → L' → Prop) (hlo : R lo lo') (hhi : R hi hi') (hx : ∀ i j, R (x i j) (x' i j))
    (hsup : ∀ a a' b b', R a a' → R b b' → R (a ⊔ b) (a' ⊔ b'))
    (hinf : ∀ a a' b b', R a a' → R b b' → R (a ⊓ b) (a' ⊓ b'))
    (t : Term I J) : R (evalK lo hi x t) (evalK lo' hi' x' t) :=
  eval_rel (L := Lᵒᵈ) (L' := L'ᵒᵈ) R hhi hlo hx hinf hsup t

theorem evalK_cover_eq [Fintype J] (h : lo ≤ hi) (hx : ∀ i j, x i j ∈ Set.Icc lo hi) (i : I)
    (hcover : ∀ z, z ≤ hi → (∀ j, z ≤ x i j) → z ≤ lo) (t : Term I J) :
    evalK lo hi x (t.cover i) = lo :=
  @eval_cover_eq I J Lᵒᵈ _ hi lo x _ h (fun i j => ⟨(hx i j).2, (hx i j).1⟩) i hcover t

variable (lo hi x)

@[simp] theorem evalK_bot : evalK lo hi x .bot = hi := rfl
@[simp] theorem evalK_top : evalK lo hi x .top = lo := rfl
@[simp] theorem evalK_atom (i : I) (j : J) : evalK lo hi x (.atom i j) = x i j := rfl
@[simp] theorem evalK_sup (t u) : evalK lo hi x (.sup t u) =
    evalK lo hi x t ⊓ evalK lo hi x u := rfl
@[simp] theorem evalK_inf (t u) : evalK lo hi x (.inf t u) =
    evalK lo hi x t ⊔ evalK lo hi x u := rfl

end EvalK
end Term

variable [Fintype J] {b c : Term I J → ℝ}

theorem Law.zero : Law (fun _ : Term I J => 0) :=
  ⟨rfl, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem Law.add (hb : Law b) (hc : Law c) : Law (fun t => b t + c t) where
  bot := by rw [hb.bot, hc.bot, add_zero]
  submod t u := by
    rw [add_add_add_comm, add_add_add_comm (b t)]
    exact add_le_add (hb.submod t u) (hc.submod t u)
  cover i t := by rw [hb.cover, hc.cover]

theorem Law.mul (hb : Law b) {r : ℝ} (hr : 0 ≤ r) : Law (fun t => r * b t) where
  bot := by rw [hb.bot, mul_zero]
  submod t u := by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hb.submod t u) hr
  cover i t := by rw [hb.cover]

theorem Law.sum {K : Type*} (s : Finset K) {d : K → Term I J → ℝ}
    (hd : ∀ k ∈ s, Law (d k)) : Law (fun t => ∑ k ∈ s, d k t) where
  bot := Finset.sum_eq_zero (fun k hk => (hd k hk).bot)
  submod t u := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk => (hd k hk).submod t u
  cover i t := Finset.sum_congr rfl (fun k hk => (hd k hk).cover i t)

variable (b c) in
theorem defect_add (i : I) :
    defect (fun t => b t + c t) i = defect b i + defect c i := by
  rw [defect, defect, defect, Finset.sum_add_distrib, add_sub_add_comm]

variable (b) in
theorem defect_mul (r : ℝ) (i : I) :
    defect (fun t => r * b t) i = r * defect b i := by
  rw [defect, defect, ← Finset.mul_sum, mul_sub]

theorem defect_sum {K : Type*} (s : Finset K) (d : K → Term I J → ℝ) (i : I) :
    defect (fun t => ∑ k ∈ s, d k t) i = ∑ k ∈ s, defect (d k) i := by
  unfold defect
  rw [Finset.sum_comm, Finset.sum_sub_distrib]

/-- Subtracting a slope times width shift. -/
theorem Law.sub_modular (hb : Law b) {s : Term I J → ℝ} (hbot : s .bot = 0)
    (hcover : ∀ i t, s (Term.cover i t) = s .top)
    (hmod : ∀ t u, s (.sup t u) + s (.inf t u) = s t + s u) (r : ℝ) :
    Law (fun t => b t - r * s t) where
  bot := by rw [hb.bot, hbot, mul_zero, sub_zero]
  cover i t := by rw [hb.cover, hcover]
  submod t u := by
    rw [sub_add_sub_comm, sub_add_sub_comm (b t), ← mul_add, ← mul_add, hmod]
    exact sub_le_sub (hb.submod t u) le_rfl

open Filter Topology
variable {K : Type*} {F : Filter K} {d : K → Term I J → ℝ}

theorem tendsto_defect (h : ∀ t, Tendsto (d · t) F (𝓝 (b t))) (i : I) :
    Tendsto (fun k => defect (d k) i) F (𝓝 (defect b i)) :=
  (tendsto_finsetSum _ fun _ _ => h _).sub (h _)

theorem Law.limit [F.NeBot] (h : ∀ t, Tendsto (d · t) F (𝓝 (b t)))
    (hd : ∀ᶠ k in F, Law (d k)) : Law b where
  bot := tendsto_nhds_unique_of_eventuallyEq (h _) tendsto_const_nhds (hd.mono fun _ h => h.bot)
  cover i t := tendsto_nhds_unique_of_eventuallyEq (h _) (h _) (hd.mono fun _ h => h.cover i t)
  submod t u := le_of_tendsto_of_tendsto ((h _).add (h _)) ((h _).add (h _))
    (hd.mono fun _ h => h.submod t u)

private theorem atom_le {M : ℝ} (hlo : ∀ t, M ≤ b t) (i : I) (j : J) :
    b (.atom i j) ≤ defect b i + b .top - (∑ _j : J, M) + M := by
  rw [defect, sub_add_cancel, ← Finset.sum_sub_distrib, ← sub_le_iff_le_add]
  exact Finset.single_le_sum (f := fun j => b (.atom i j) - M)
    (fun j _ => sub_nonneg.mpr (hlo _)) (Finset.mem_univ j)

private theorem bound (hd : ∀ᶠ k in F, Law (d k)) {L : ℝ}
    (hlo : ∀ᶠ k in F, ∀ t, L ≤ d k t)
    (htop : ∃ M, ∀ᶠ k in F, d k .top ≤ M)
    (hdef : ∀ i, ∃ M, ∀ᶠ k in F, defect (d k) i ≤ M)
    (t : Term I J) :
    ∃ M, ∀ᶠ k in F, d k t ≤ M := by
  induction t with
  | bot => exact ⟨0, hd.mono fun k h => h.bot.le⟩
  | top => exact htop
  | atom i j =>
    obtain ⟨D, hD⟩ := hdef i
    obtain ⟨M, hM⟩ := htop
    refine ⟨D + M - (∑ _j : J, L) + L, ?_⟩
    filter_upwards [hlo, hD, hM] with k hlo hD hM
    exact (atom_le hlo i j).trans
      (add_le_add (sub_le_sub (add_le_add hD hM) le_rfl) le_rfl)
  | sup a b ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B - L, ?_⟩
    filter_upwards [hd, hlo, hA, hB] with k hd hlo hA hB
    rw [le_sub_iff_add_le]
    exact (add_le_add le_rfl (hlo _)).trans ((hd.submod _ _).trans (add_le_add hA hB))
  | inf a b ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B - L, ?_⟩
    filter_upwards [hd, hlo, hA, hB] with k hd hlo hA hB
    rw [le_sub_iff_add_le, add_comm _ L]
    exact (add_le_add (hlo _) le_rfl).trans ((hd.submod _ _).trans (add_le_add hA hB))

/-- Ultralimit of laws with lower and upper bounds exists. -/
theorem Law.ultralimit {U : Ultrafilter K} (hd : ∀ᶠ k in U, Law (d k)) {L : ℝ}
    (hlo : ∀ᶠ k in U, ∀ t, L ≤ d k t)
    (htop : ∃ M, ∀ᶠ k in U, d k .top ≤ M)
    (hdef : ∀ i, ∃ M, ∀ᶠ k in U, defect (d k) i ≤ M) :
    ∃ b, Law b ∧ ∀ t, Tendsto (d · t) U (𝓝 (b t)) := by
  have ex (t) : ∃ y, Tendsto (d · t) U (𝓝 y) := by
    obtain ⟨M, hM⟩ := bound hd hlo htop hdef t
    have h : Set.Icc L M ∈ U.map (d · t) := by
      change ∀ᶠ k in U, d k t ∈ Set.Icc L M
      exact (hlo.and hM).mono (fun _ h => ⟨h.1 t, h.2⟩)
    obtain ⟨y, -, hy⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc _ h
    exact ⟨y, hy⟩
  choose b hb using ex
  exact ⟨b, Law.limit hb hd, hb⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Budget
