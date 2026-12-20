module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Listing zeros of an entire function
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.E1

/-- Roots with multiplicity (for a nonzero entire function). -/
structure Root (f : ℂ → ℂ) where
  /-- Location. -/
  val : ℂ
  /-- Multiplicity index. -/
  idx : Fin (analyticOrderNatAt f val)

/-- Entire and not identically zero. -/
structure Entire (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  ne : ∃ z, f z ≠ 0

open Complex Metric
variable {f : ℂ → ℂ}

lemma Root.zero (r : Root f) : f r.val = 0 :=
  apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.ne_zero_of_lt r.idx.isLt)

namespace Root
variable (f)

/-- All occurrences of the root `z`. -/
def atVal (z : ℂ) : Finset (Root f) :=
  Finset.univ.map ⟨fun i : Fin (analyticOrderNatAt f z) => ⟨z, i⟩, by intro i j h; cases h; rfl⟩

lemma card_atVal (z) : (atVal f z).card = analyticOrderNatAt f z := by simp [atVal]

variable {f}
@[simp] lemma mem_atVal {r : Root f} {z} : r ∈ atVal f z ↔ r.val = z := by
  rw [atVal, Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩; rfl
  · rintro rfl; exact ⟨r.idx, Finset.mem_univ _, rfl⟩

end Root

namespace Entire
variable (hf : Entire f)
include hf
open Root

lemma ana : AnalyticOnNhd ℂ f univ := hf.diff.differentiableOn.analyticOnNhd isOpen_univ

lemma finite_ord (z) : analyticOrderAt f z ≠ ⊤ := by
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z (fun _ => hf.ana _ trivial)]
  obtain ⟨x, hx⟩ := hf.ne
  rintro e; rw [e] at hx; exact hx rfl

lemma pos_iff (z) : 0 < analyticOrderNatAt f z ↔ f z = 0 := by
  rw [Nat.pos_iff_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞),
    Nat.cast_analyticOrderNatAt (hf.finite_ord _)]
  exact (hf.ana z trivial).analyticOrderAt_ne_zero

/-- First occurrence. -/
def root {z} (hz : f z = 0) : Root f := ⟨z, 0, (hf.pos_iff z).mpr hz⟩

lemma finite {s} (hs : IsCompact s) : {r : Root f | r.val ∈ s}.Finite := by
  obtain ⟨x, hx⟩ := hf.ne
  have h := hs.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (subset_univ _)
    (hf.ana.preimage_zero_mem_codiscreteWithin hx trivial isConnected_univ))
  apply (h.preimage' (f := val) ?_).subset
  · exact fun r hr => ⟨hr, not_not_intro r.zero⟩
  · intro z _
    convert (atVal f z).finite_toSet using 1
    ext; simp

lemma countable : Countable (Root f) := by
  rw [← Set.countable_univ_iff]
  apply (Set.countable_iUnion (fun n : ℕ =>
    (hf.finite (isCompact_closedBall 0 n)).countable)).mono
  intro r _
  obtain ⟨n, hn⟩ := exists_nat_gt (dist r.val 0)
  exact mem_iUnion.mpr ⟨n, hn.le⟩

lemma split {a} (ha : f a = 0) : ∃ g, Entire g ∧ (∀ z, f z = (z - a) * g z) ∧
    ∀ z, analyticOrderNatAt f z = (if a = z then 1 else 0) + analyticOrderNatAt g z := by
  have eq (z) : f z = (z - a) * dslope f a z := by
    simpa [ha] using (sub_smul_dslope f a z).symm
  have hg : Entire (dslope f a) := by
    constructor
    · rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
      exact hf.diff.differentiableOn
    · obtain ⟨x, hx⟩ := hf.ne
      rw [eq] at hx
      exact ⟨x, right_ne_zero_of_mul hx⟩
  refine ⟨_, hg, eq, fun z => ?_⟩
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add,
    Nat.cast_analyticOrderNatAt (hf.finite_ord z),
    Nat.cast_analyticOrderNatAt (hg.finite_ord z)]
  have h : analyticOrderAt f z = analyticOrderAt (fun w => w - a) z +
      analyticOrderAt (dslope f a) z := by
    rw [← analyticOrderAt_mul (by fun_prop) (hg.ana z trivial)]
    congr 1
    exact funext eq
  rw [h]
  congr 1
  split
  · subst z
    simp
  · next hn =>
    rw [Nat.cast_zero]
    exact analyticOrderAt_eq_zero.mpr (Or.inr (sub_ne_zero.mpr (Ne.symm hn)))

/-- Factor off any finite set of roots, keeping track of the remaining multiplicities. -/
lemma factor (s : Finset (Root f)) : ∃ g, Entire g ∧
    (∀ z, f z = (∏ r ∈ s, (z - r.val)) * g z) ∧
    ∀ z, analyticOrderNatAt g z = (atVal f z \ s).card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, hf, by simp, by simp [card_atVal]⟩
  | @insert r s hr ih =>
    obtain ⟨g, hg, eq, n⟩ := ih
    obtain ⟨k, hk, eq', n'⟩ := hg.split (a := r.val) (by
      rw [← hg.pos_iff, n]
      exact Finset.card_pos.mpr ⟨r, by simp [hr]⟩)
    refine ⟨_, hk, fun z => ?_, fun z => ?_⟩
    · rw [eq, eq', Finset.prod_insert hr]
      ring
    · have t : atVal f z \ insert r s = (atVal f z \ s).erase r := by
        ext; simp; tauto
      rw [t, Finset.card_erase_eq_ite]
      simp [hr, ← n, n']
      split <;> omega

/-- All roots in a closed disk. -/
def disk (a : ℂ) (r : ℝ) : Finset (Root f) :=
  (hf.finite (isCompact_closedBall a r)).toFinset

lemma mem_disk {a R r} : r ∈ hf.disk a R ↔ dist r.val a ≤ R := by
  simp [disk, mem_closedBall]

lemma tendsto_disk (a) : Tendsto (hf.disk a) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  have e (r : Root f) (_ : r ∈ s) : ∀ᶠ R in atTop, r ∈ hf.disk a R := by
    simp only [mem_disk]
    apply eventually_ge_atTop
  exact (s.eventually_all.2 e)

lemma factor_disk (a : ℂ) (R : ℝ) : ∃ g, Entire g ∧
    (∀ z, f z = (∏ r ∈ hf.disk a R, (z - r.val)) * g z) ∧
    ∀ z ∈ ball a R, g z ≠ 0 := by
  obtain ⟨g, hg, eq, n⟩ := hf.factor (hf.disk a R)
  refine ⟨_, hg, eq, fun z hz => ?_⟩
  rw [Ne, ← hg.pos_iff, n, Finset.card_pos]
  rintro ⟨r, hr⟩
  rw [Finset.mem_sdiff, mem_atVal, mem_disk] at hr
  exact hr.2 (hr.1 ▸ (mem_ball.mp hz).le)

end Entire
end OAI.NumberTheory.HeckeWeil.E1
