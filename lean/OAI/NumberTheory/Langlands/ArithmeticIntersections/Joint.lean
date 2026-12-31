module

public import OAI.NumberTheory.Langlands.AbelSb
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Abel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Families with jointly surjective evaluations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

variable {C : Ac} [Abel C] {ι : Type*} {X : C} {Y : ι → C}

/-- For each index there are inputs isolating it: zero on the other evaluations
and surjecting at this one. For finite families equivalent to surjectivity
of the joint map. -/
def Joint (s : Finset ι) (f : (i : ι) → Mor X (Y i)) : Prop :=
  ∀ i ∈ s, ∃ U : Sb X, (f i).push U = ⊤ ∧ ∀ j ∈ s, j ≠ i → U ≤ (f j).ker

namespace Joint

variable {s : Finset ι} {f : (i : ι) → Mor X (Y i)} {i : ι}

lemma subset (h : Joint s f) {t} (ht : t ⊆ s) : Joint t f := by
  intro i hi
  obtain ⟨U,e,H⟩ := h i (ht hi)
  exact ⟨U,e,fun j hj => H j (ht hj)⟩

lemma epic (h : Joint s f) (hi : i ∈ s) : (f i).Epic := by
  obtain ⟨U,e,_⟩ := h i hi
  exact Mor.epic_iff_range.mpr (top_unique (e.ge.trans (Mor.push_le_range ..)))

lemma ker_sup (h : Joint s f) (hi : i ∈ s) {j} (hj : j ∈ s) (ne : i ≠ j) :
    (f i).ker ⊔ (f j).ker = ⊤ := by
  obtain ⟨U,e,H⟩ := h i hi
  have p := (f i).pull_push U
  rw [e, Mor.pull_top] at p
  exact top_unique (p.le.trans (sup_le ((H j hj ne.symm).trans le_sup_right) le_sup_left))

/-- Transport across epics on the targets. -/
lemma transport (h : Joint s f)
    {X' : C} {Y' : ι → C} {g : (i : ι) → Mor X' (Y' i)}
    (u : Mor X X') (v : (i : ι) → Mor (Y i) (Y' i))
    (hv : ∀ i ∈ s, (v i).Epic)
    (sq : ∀ i ∈ s, u ≫ₐ g i = f i ≫ₐ v i) : Joint s g := by
  intro i hi
  obtain ⟨U,e,H⟩ := h i hi
  refine ⟨u.push U, ?_, fun j hj ne => ?_⟩
  · rw [← Mor.seq_push, sq i hi, Mor.seq_push, e, Mor.push_top, (hv i hi).range]
  rw [Mor.push_le_iff, ← Mor.ker_seq, sq j hj]
  exact (H j hj ne).trans (Mor.ker_le_seq ..)

lemma rank_criterion (r : Sb X → ℝ) (w : (i : ι) → Sb (Y i) → ℝ)
    (strict : ∀ i, StrictMono (w i))
    (eq : ∀ i U, w i ((f i).push U) = r U - r (U ⊓ (f i).ker)) :
    let L := r ⊤ - r (s.inf (fun i => (f i).ker))
    let R := ∑ i ∈ s, w i ⊤
    L ≤ R ∧ (Joint s f ↔ R ≤ L) := by
  classical
  let U (t : Finset ι) := t.inf (fun i => (f i).ker)
  let L (t) := r ⊤ - r (U t)
  let R (t : Finset ι) := ∑ i ∈ t, w i ⊤
  have left i t : L (insert i t) = w i ((f i).push (U t)) + L t := by
    rw [eq]
    simp only [L, U, Finset.inf_insert]
    rw [inf_comm]
    abel
  have right {i} {t : Finset ι} (hi : i ∉ t) : R (insert i t) = w i ⊤ + R t := Finset.sum_insert hi
  have le (t) : L t ≤ R t := by
    induction t using Finset.induction_on with
    | empty => simp [L,U,R]
    | @insert i t hi ih =>
      rw [left, right hi]
      exact add_le_add ((strict i).monotone le_top) ih
  change L s ≤ R s ∧ (Joint s f ↔ R s ≤ L s)
  refine ⟨le s, ?_, ?_⟩
  · induction s using Finset.induction_on with
    | empty => simp [L,U,R]
    | @insert i s hi ih =>
      intro h
      rw [left, right hi]
      obtain ⟨V,e,H⟩ := h i (Finset.mem_insert_self _ _)
      have inc : V ≤ U s := Finset.le_inf fun j hj => H j (Finset.mem_insert_of_mem hj)
        (by rintro rfl; contradiction)
      exact add_le_add ((strict i).monotone (e.ge.trans ((f i).push_mono inc)))
        (ih (h.subset (Finset.subset_insert ..)))
  · intro h i hi
    rw [← Finset.insert_erase hi, left, right (Finset.notMem_erase _ _)] at h
    refine ⟨U (s.erase i), ?_, fun j hj ne => Finset.inf_le (Finset.mem_erase.mpr ⟨ne,hj⟩)⟩
    by_contra hn
    exact h.not_gt (add_lt_add_of_lt_of_le (strict i (lt_top_iff_ne_top.mpr hn)) (le _))

end Joint
end OAI.NumberTheory.Langlands.ArithmeticIntersections

end

/-! Rank criteria for joint surjectivity. Reflection by reduction. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Joint

open scoped Ac
open Arith

variable {R : Arith} {ι : Type*} (s : Finset ι)

lemma degree {X : R.C} {Y : ι → R.C} [∀ i, IsTorsion (Y i)] (f : (i : ι) → Mor X (Y i)) :
    let L := R.deg X - R.deg (s.inf fun i => (f i).ker).obj
    let S := ∑ i ∈ s, R.deg (Y i)
    L ≤ S ∧ (Joint s f ↔ S ≤ L) := by
  simpa only [R.deg_top] using
    rank_criterion (f := f) (s := s) (fun U => R.deg U.obj) (fun _ V => R.deg V.obj)
      (fun _ => R.deg_strictMono) (fun i => R.deg_push _)

lemma generic {X : R.G} {Y : ι → R.G} (f : (i : ι) → Mor X (Y i)) :
    let L := R.rank X - R.rank (s.inf fun i => (f i).ker).obj
    let S := ∑ i ∈ s, R.rank (Y i)
    L ≤ S ∧ (Joint s f ↔ S ≤ L) := by
  have step := rank_criterion (f := f) (s := s) (len R.G).sb (fun _ => (len R.G).sb)
    (fun _ => (len_faithful R.G).sb_strictMono _)
    (fun i U => eq_sub_of_add_eq ((len R.G).sb_push_add (f i) U))
  simp only [Length.sb_top] at step
  exact step

variable (A : R.Bundle) (B : ι → R.Bundle)
  (f : (i : ι) → Mor A.obj (B i).obj)
  (v : R.Place)

private lemma deg (a b) : R.deg (v.reduce a b A.obj) = v.weight * width a b * A.rank := by
  rw [v.deg_reduce, Arith.rk, R.rank_iso A.iso]
  rfl

private lemma red (a b) :
    let L := v.weight * width a b * A.rank -
      R.deg (s.inf fun i => ((v.reduce a b).map (f i)).ker).obj
    let S := v.weight * width a b * ∑ i ∈ s, (B i).rank
    L ≤ S ∧ (Joint s (fun i => (v.reduce a b).map (f i)) ↔ S ≤ L) := by
  simpa only [deg,Finset.mul_sum] using degree s (fun i => (v.reduce a b).map (f i))

lemma reduced_square (a b) (eq : (∑ i ∈ s, (B i).rank) = A.rank) :
    Joint s (fun i => (v.reduce a b).map (f i)) ↔
      s.inf (fun i => ((v.reduce a b).map (f i)).ker) = ⊥ := by
  rw [(red s A B f v a b).2, eq, le_sub_self_iff]
  exact ⟨fun h => R.eq_bot_of_deg_eq_zero (le_antisymm h (R.deg_nonneg _)),
    fun h => by rw [h,R.deg_bot]⟩

private lemma bot (X : R.G) : R.rank (⊥ : Sb X).obj = 0 :=
  (len R.G).sb_bot X

lemma generic_square {X : R.G} {Y : ι → R.G} (f : (i : ι) → Mor X (Y i))
    (eq : (∑ i ∈ s, R.rank (Y i)) = R.rank X) :
    Joint s f ↔ s.inf (fun i => (f i).ker) = ⊥ := by
  rw [(generic s f).2, eq, le_sub_self_iff, ← bot X]
  have strict : StrictMono (fun U : Sb X => R.rank U.obj) :=
    (len_faithful R.G).sb_strictMono _
  exact ⟨fun le => by_contra fun h => le.not_gt (strict (bot_lt_iff_ne_bot.mpr h)), fun h => by rw [h]⟩

lemma reflect (σ : Specialization v) (good : σ.Good)
    {a b} (hab : a < b)
    (h : Joint s (fun i => (v.reduce a b).map (f i))) :
    Joint s (fun i => A.map (B i) (f i)) := by
  have size (C : R.Bundle) (U : C.Cut) :
      R.deg (σ.sp a b C U).obj = v.weight * width a b * R.rank U.obj := by
    rw [mul_assoc, ← good.len_sp', Place.len, mul_div_cancel₀ _ v.weight_pos.ne']
  apply (generic s _).2.mpr
  let K := s.inf fun i => (A.map (B i) (f i)).ker
  change ∑ i ∈ s, (B i).rank ≤ A.rank - R.rank K.obj
  refine le_of_mul_le_mul_left ?_ (mul_pos v.weight_pos
    (show 0 < width a b from (sub_pos.mpr hab).trans_le (le_max_left ..)))
  rw [mul_sub, ← size]
  refine ((red s A B f v a b).2.mp h).trans (sub_le_sub le_rfl ?_)
  apply R.deg_strictMono.monotone
  refine Finset.le_inf fun i hi => ?_
  rw [← Mor.pull_bot, ← Mor.push_le_iff]
  have e : σ.sp a b (B i) ⊥ = ⊥ :=
    R.eq_bot_of_deg_eq_zero (by rw [size, bot, mul_zero])
  rw [← e]
  apply good.push_sp_le'
  rw [Mor.push_le_iff, Mor.pull_bot]
  exact Finset.inf_le hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Joint

end
