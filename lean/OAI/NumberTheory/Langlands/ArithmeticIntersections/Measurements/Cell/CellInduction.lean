module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellSeparation

/-! Binary-cut induction.

A subcell can be obtained from its parent by successive legitimate cuts. This
gives an induction from a subcell back up to the parent. It also means any proof
stable under recombining both sides of a cut can assume the cell decides any given
finite family (each test cell contains the cell or is disjoint from it). In
particular, additivity for binary cuts suffices to check subdivision additivity. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Cell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c d : Cell E}

/-- Climb from a subcell to the parent, undoing a legitimate cut at each step. -/
theorem induction_from [FiniteDimensional ℝ E] (hle : d ≤ c) {P : Cell E → Prop}
    (base : P d)
    (step : ∀ a, a ≤ c → ∀ (v : E) (b : ℝ) (h : a.CanCut v b),
      d ≤ a.cut v b h → P (a.cut v b h) → P a) :
    P c := by
  classical
  -- Auxiliary induction for a family of cuts legitimate in a smaller starting cell.
  have aux (a : Cell E) (ha : a ≤ c) (s : Finset (E × ℝ))
      (heq : ∀ x, x ∈ d ↔ x ∈ a ∧ ∀ i ∈ s, x ∈ half i.1 i.2)
      (hcan : ∀ i ∈ s, a.CanCut i.1 i.2) : P a := by
    induction s using Finset.induction_on generalizing a with
    | empty =>
      have : d = a := ext (fun x => by simpa using heq x)
      exact this ▸ base
    | @insert i s _ ih =>
      rw [Finset.forall_mem_insert] at hcan
      have heq' (x) :
          x ∈ d ↔ x ∈ a.cut i.1 i.2 hcan.1 ∧ ∀ j ∈ s, x ∈ half j.1 j.2 := by
        rw [heq, Finset.forall_mem_insert, mem_cut, and_assoc]
        rfl
      have hl := cut_le hcan.1
      refine step a ha _ _ hcan.1 (fun x hx => ((heq' x).mp hx).1)
        (ih _ (hl.trans ha) heq' ?_)
      exact fun j hj => (hcan.2 j hj).mono hl
  -- Bottom via an empty half-space cut.
  by_cases hbot : d = ⊥
  · have hn : c.CanCut 0 (-1) := Or.inl (by norm_num)
    have he : c.cut 0 (-1) hn = d := by ext; simp [hbot]
    exact step c le_rfl _ _ hn he.ge (he.symm ▸ base)
  obtain ⟨s, hs⟩ := d.finite_half
  have hs' (x : E) : x ∈ d ↔ ∀ i ∈ s, x ∈ half i.1 i.2 := by
    change x ∈ d.carrier ↔ _
    rw [hs, mem_iInter₂]
  have heq {a : Cell E} (ha : d ≤ a) (x : E) :
      x ∈ d ↔ x ∈ a ∧ ∀ i ∈ s, x ∈ half i.1 i.2 := by
    rw [← hs']
    exact ⟨fun hx => ⟨ha hx, hx⟩, And.right⟩
  -- Central: the half-spaces defining d are all legitimate.
  by_cases hc : d.IsCentral
  · refine aux c le_rfl s (heq hle) (fun i hi => Or.inl ?_)
    have : 0 < i.2 := by simpa using (hs' 0).mp hc i hi
    exact this.ne'
  -- Otherwise, first cut to a noncentral cell containing d.
  obtain ⟨v, b, hb, hd⟩ := separate_zero hc
  have h : c.CanCut v b := Or.inl hb.ne
  have hle' : d ≤ c.cut v b h := fun x hx => ⟨hle hx, hd x hx⟩
  have hnc : ¬(c.cut v b h).IsCentral := by simp [IsCentral, hb.not_gt]
  refine step c le_rfl v b h hle' (aux _ (cut_le h) s (heq hle') ?_)
  intro i hi
  by_cases hv : i.1 = 0
  · obtain ⟨x, hx⟩ := ne_bot_iff.mp hbot
    have : 0 < i.2 := by simpa [hv] using (hs' x).mp hx i hi
    exact Or.inl this.ne'
  · exact Or.inr ⟨hv, hnc⟩

variable [FiniteDimensional ℝ E]

/-- If we can recombine both children of a cut, reduce to cells deciding finitely
many tests. -/
theorem induction_decide (s : Finset (Cell E)) {P : Cell E → Prop}
    (base : ∀ a, a ≤ c → (∀ d ∈ s, a ≤ d ∨ Disjoint a d) → P a)
    (step : ∀ a, a ≤ c → ∀ (v : E) (b : ℝ) (h : a.CanCut v b),
      P (a.cut v b h) → P (a.cut (-v) (-b) h.neg) → P a) :
    P c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact base c le_rfl (by simp)
  | @insert d s _ ih =>
    refine ih (fun a ha has => ?_)
    have small {x : Cell E} (hx : x ≤ a) (hd : x ≤ d ∨ Disjoint x d) : P x :=
      base x (hx.trans ha) (by
        rw [Finset.forall_mem_insert]
        exact ⟨hd, fun y hy => (has y hy).imp (hx.trans ·) (·.mono_left hx)⟩)
    -- Undo the cuts producing a ∩ d. The discarded child is disjoint from d.
    refine induction_from (d := a ⊓ d) inf_le_left
      (small inf_le_left (Or.inl inf_le_right)) ?_
    intro x hx v b h hh hp
    refine step x (hx.trans ha) v b h hp
      (small ((cut_le h.neg).trans hx) (Or.inr ?_))
    intro y hy hyd
    exact disjoint_cut h ((le_inf (hy.trans ((cut_le h.neg).trans hx)) hyd).trans hh) hy

variable [MeasurableSpace E] [BorelSpace E]

/-- Binary-cut additivity implies subdivision additivity. It suffices that the
binary law holds within `c`. -/
theorem Subdivision.sum_of_cut {ι : Type*} {s : Finset ι} {f : ι → Cell E}
    (hs : Subdivision s f c) {A : Type*} [AddCommMonoid A]
    (g : Cell E → A) (hbot : g ⊥ = 0)
    (hcut : ∀ a, a ≤ c → ∀ (v : E) (b : ℝ) (h : a.CanCut v b),
      g (a.cut v b h) + g (a.cut (-v) (-b) h.neg) = g a) :
    ∑ i ∈ s, g (f i) = g c := by
  classical
  have heq : ∑ i ∈ s, g (f i) = ∑ i ∈ s, g (f i ⊓ c) :=
    Finset.sum_congr rfl fun i hi => by rw [inf_eq_left.mpr (hs.le i hi)]
  rw [heq]
  refine induction_decide (P := fun a => ∑ i ∈ s, g (f i ⊓ a) = g a)
    (s.image f) ?_ ?_
  · intro a ha hdec
    by_cases he : a = ⊥
    · simp [he, hbot]
    obtain ⟨x, hx⟩ := ne_bot_iff.mp he
    obtain ⟨i, hi, hxi⟩ := hs.cover_closure (subset_closure (ha hx))
    have hle : a ≤ f i := (hdec _ (Finset.mem_image_of_mem f hi)).resolve_right fun hd =>
      Set.disjoint_left.mp (disjoint_closure hd) hx hxi
    rw [Finset.sum_eq_single_of_mem i hi, inf_eq_right.mpr hle]
    intro j hj hn
    rw [disjoint_iff.mp ((hs.disjoint hj hi hn).mono_right hle), hbot]
  · intro a ha v b h h₁ h₂
    rw [← hcut a ha v b h, ← h₁, ← h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inf_cut, inf_cut]
    exact (hcut _ (inf_le_right.trans ha) v b (h.mono inf_le_right)).symm

end Cell
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
