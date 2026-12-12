module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Targets
import Mathlib.Order.WellQuasiOrder

/-!
# An instability measure

We use integer weights and as cost the sum of pairwise distances
(in the positive direction), as in the Gini mean difference.
We require the vector being destabilized to have filtration weight
at least `m`, a positive integer. The objective is `cost / m`.

* Two cost-minimizing weight vectors that are permutations of one
  another cannot occur simultaneously on one basis unless equal.
* Attainment in the integral program comes from Dickson's lemma.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U

open Matrix
open OAI.NumberTheory.Transcendence Groups

variable {n : Type} [Fintype n]

def cost (d : n → ℤ) : ℤ :=
  ∑ i, ∑ j, max 0 (d i - d j)

lemma cost_perm (d : n → ℤ) (e : Equiv.Perm n) :
    cost (d ∘ e) = cost d := by
  unfold cost
  exact Fintype.sum_equiv e _ _ (fun i => Fintype.sum_equiv e _ _ (fun _ => rfl))

private lemma inv_exists (d : n → ℤ) (e : Equiv.Perm n)
    (h : d ∘ e ≠ d) :
    ∃ i j, d i < d j ∧ d (e j) < d (e i) := by
  obtain ⟨i, hi⟩ : ∃ i, d i < d (e i) := by
    by_contra! hc
    exact h (funext fun i =>
      (Finset.sum_eq_sum_iff_of_le (fun k _ => hc k)).mp
        (Equiv.sum_comp e d) i (Finset.mem_univ _))
  obtain ⟨j, hj, hk⟩ : ∃ j, d i < d j ∧ d (e j) ≤ d i := by
    by_contra! hc
    let f := fun k => if d i < d k then (1 : ℕ) else 0
    have : ∑ k, f k < ∑ k, f (e k) :=
      Finset.sum_lt_sum
        (fun k _ => by
          specialize hc k; unfold f
          split_ifs <;> omega)
        ⟨i, Finset.mem_univ _, by simp [f, hi]⟩
    rw [Equiv.sum_comp e] at this; exact this.false
  exact ⟨i, j, hj, hk.trans_lt hi⟩

lemma cost_strict (d c : n → ℤ) (e : Equiv.Perm n) (h : d ∘ e = c)
    (hne : d ≠ c) : cost (d + c) < cost d + cost c := by
  subst c
  obtain ⟨i, j, hi, hj⟩ := inv_exists d e hne.symm
  unfold cost
  simp only [Pi.add_apply, Function.comp_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum fun l _ => by omega)
  exact ⟨_, Finset.mem_univ i, Finset.sum_lt_sum (fun _ _ => by omega)
    ⟨_, Finset.mem_univ j, by omega⟩⟩

private def debt (d : n → ℤ) (i j : n) : ℕ := (d i - d j).toNat

private lemma cost_sub (c d : n → ℤ) (h : debt c ≤ debt d) :
    cost (d - c) = cost d - cost c := by
  unfold cost
  simp only [← Finset.sum_sub_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h₁ := h i j
  have h₂ := h j i
  unfold debt at h₁ h₂
  rw [Int.toNat_le] at h₁ h₂
  grind

private lemma skinny {S X : Type*} [PartialOrder S] [WellQuasiOrderedLE S]
    [Nonempty X] (tag : X → S) (size : X → ℕ) (val : X → ℚ)
    (hb : ∀ x y, tag x ≤ tag y → val y < val x →
      ∃ z, size z < size y ∧ val z ≤ val y) :
    ∃ x, ∀ y, val x ≤ val y := by
  let thin (x) := ∀ z, val z ≤ val x → ¬ size z < size x
  let T := {x // thin x}
  have cover (x) : ∃ y : T, val y ≤ val x := by
    obtain ⟨y, hy, best⟩ := (measure size).wf.has_min
      {z | val z ≤ val x} ⟨x, le_refl (val x)⟩
    exact ⟨⟨y, fun z h => best z (h.trans hy)⟩, hy⟩
  have wf : WellFounded (fun x y : T => val x < val y) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    rintro ⟨f, hf⟩
    have h : StrictAnti (fun i => val (f i)) := strictAnti_nat_of_succ_lt hf
    obtain ⟨i, j, lt, le⟩ := wellQuasiOrdered_le (fun i => tag (f i))
    obtain ⟨z, hz, hv⟩ := hb _ _ le (h lt)
    exact (f j).prop z hv hz
  obtain ⟨x, -, hx⟩ := wf.has_min Set.univ ⟨(cover (Classical.ofNonempty)).choose, trivial⟩
  refine ⟨x, fun y => ?_⟩
  obtain ⟨z, hz⟩ := cover y
  exact (le_of_not_gt (hx z trivial)).trans hz

/-- Dickson argument for attainment. `σ` records the constraint slacks. -/
lemma attain {S : Type*} [PartialOrder S] [WellQuasiOrderedLE S]
    (σ : ℤ → (n → ℤ) → S) (OK : ℤ → (n → ℤ) → Prop)
    (init : ∃ m d, 0 < m ∧ OK m d)
    (less : ∀ {k m c d}, σ k c ≤ σ m d → OK m d → OK (m-k) (d-c)) :
    ∃ m d, 0 < m ∧ OK m d ∧
      ∀ k c, 0 < k → OK k c → cost d * k ≤ cost c * m := by
  let X := {p : ℤ × (n → ℤ) // 0 < p.1 ∧ OK p.1 p.2}
  have : Nonempty X := by
    obtain ⟨m, d, h⟩ := init
    exact ⟨⟨(m, d), h⟩⟩
  let size (x : X) := x.val.1.toNat
  let tag (x : X) := (size x, debt x.val.2, σ x.val.1 x.val.2)
  let score (x : X) := (cost x.val.2 : ℚ) / x.val.1
  have cmp (x y : X) :
      score x ≤ score y ↔ cost x.val.2 * y.val.1 ≤ cost y.val.2 * x.val.1 := by
    unfold score
    rw [div_le_div_iff₀ (by exact_mod_cast x.prop.1) (by exact_mod_cast y.prop.1)]
    norm_cast
  suffices ∃ x, ∀ y, score x ≤ score y by
    obtain ⟨x, h⟩ := this
    exact ⟨_, _, x.prop.1, x.prop.2, fun k c h₁ h₂ =>
      (cmp x ⟨(k, c), h₁, h₂⟩).mp (h _)⟩
  apply skinny tag size
  rintro ⟨⟨k, c⟩, hk, _⟩ ⟨⟨m, d⟩, hm, hd⟩ ⟨le, hc, hs⟩ lt
  rw [← not_le, cmp] at lt
  change 0 < k at hk
  change 0 < m at hm
  change k.toNat ≤ m.toNat at le
  change ¬ cost c * m ≤ cost d * k at lt
  have drop := cost_sub c d hc
  have pos : 0 < m - k := by
    by_contra! h
    have eq : k = m := by omega
    subst k
    apply lt
    apply mul_le_mul_of_nonneg_right _ hm.le
    rw [← sub_nonneg, ← drop]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left ..
  refine ⟨⟨(m-k, d-c), pos, less hs hd⟩, ?_, (cmp ..).mpr ?_⟩
  · change (m-k).toNat < m.toNat
    omega
  · change cost (d-c) * m ≤ cost d * (m-k)
    rw [drop, sub_mul, mul_sub]
    exact sub_le_sub le_rfl (lt_of_not_ge lt).le

end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U
