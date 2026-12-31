module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Stencil.Striped
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Stencil coarsening and expectation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Set

variable {E : Type} [CompleteLattice E] [Ranked E]

namespace Stencil

def avg (S : Stencil E) (f : S.I → ℝ) := ∑ i, S.wt i * f i

lemma avg_const (S : Stencil E) (c : ℝ) : S.avg (fun _ => c) = c := by
  unfold avg; rw [← Finset.sum_mul, S.sum, one_mul]

lemma avg_add (S : Stencil E) (f g : S.I → ℝ) :
    S.avg (fun i => f i + g i) = S.avg f + S.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

lemma avg_sub (S : Stencil E) (f g : S.I → ℝ) :
    S.avg (fun i => f i - g i) = S.avg f - S.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

lemma avg_scale (S : Stencil E) (f : S.I → ℝ) (c : ℝ) :
    S.avg (fun i => f i * c) = S.avg f * c := by
  simp only [avg, ← mul_assoc, Finset.sum_mul]

structure Collapse (S T : Stencil E) where
  cell : S.I → T.I
  mono : Monotone cell
  onto : Function.Surjective cell
  pre {s} (hs : IsLowerSet s) : row S.pin (cell ⁻¹' s) = row T.pin s

def Collapse.refl (S : Stencil E) : Collapse S S :=
  ⟨id,monotone_id,Function.surjective_id, fun _ => rfl⟩

variable {S T U V : Stencil E}

lemma Collapse.lower (c : Collapse S T) {s} (hs : IsLowerSet s) :
    IsLowerSet (c.cell ⁻¹' s) := fun _ _ l => hs (c.mono l)

lemma Collapse.pin (c : Collapse S T) (i) :
    row S.pin (c.cell ⁻¹' Iic i) = T.pin i :=
  (c.pre (isLowerSet_Iic i)).trans (row_principal T.mono _)

lemma Collapse.le_pin (c : Collapse S T) (i) : S.pin i ≤ T.pin (c.cell i) := by
  rw [← c.pin]; exact le_row _ (mem_Iic.mpr le_rfl)

lemma pre_of_pin (f : S.I → T.I) (h : ∀ i, row S.pin (f ⁻¹' Iic i) = T.pin i)
    {s} (hs : IsLowerSet s) : row S.pin (f ⁻¹' s) = row T.pin s := by
  refine le_antisymm (row_le fun i hi => le_trans ?_ (le_row T.pin (show f i ∈ s from hi)))
    (row_le fun i hi => ?_)
  · rw [← h]
    exact le_row _ (mem_Iic.mpr le_rfl)
  · rw [← h]
    exact row_mono _ (fun _ l => hs l hi)

lemma Collapse.fiber (c : Collapse S T) (i) :
    ∑ j, (c.cell ⁻¹' {i}).indicator S.wt j = T.wt i := by
  have e : c.cell ⁻¹' {i} = c.cell ⁻¹' Iic i \ (c.cell ⁻¹' Iio i) := by
    ext j
    exact ⟨fun g => by rw [mem_preimage, mem_singleton_iff] at g; simp [g],
      fun h => (mem_Iic.mp h.1).eq_or_lt.resolve_right h.2⟩
  have l : c.cell ⁻¹' Iio i ⊆ c.cell ⁻¹' Iic i := fun _ l => (mem_Iio.mp l).le
  rw [e, indicator_sdiff l]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  rw [← S.mass (c.lower (isLowerSet_Iic _)), ← S.mass (c.lower (isLowerSet_Iio _)),
    c.pin, c.pre (isLowerSet_Iio _), T.rk_pin, add_sub_cancel_right]

lemma Collapse.move (c : Collapse S T) (f : T.I → ℝ) :
    S.avg (fun i => f (c.cell i)) = T.avg f := by
  unfold avg
  simp_rw [← c.fiber, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (c.cell i)]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

def Cross.left (h : Cross S T) : Collapse h.pair S where
  cell := Prod.fst
  mono := fun _ _ l => l.1
  onto := fun i => ⟨(i,Classical.ofNonempty), rfl⟩
  pre {s} hs := by
    change row (cells S T) (Prod.fst ⁻¹' s) = _
    have e : Prod.fst ⁻¹' s = s ×ˢ (univ : Set T.I) := by ext; simp
    rw [e,h.rect hs isLowerSet_univ, T.full, inf_top_eq]

def Cross.right (h : Cross S T) : Collapse h.pair T where
  cell := Prod.snd
  mono := fun _ _ l => l.2
  onto := fun j => ⟨(Classical.ofNonempty,j), rfl⟩
  pre {s} hs := by
    change row (cells S T) (Prod.snd ⁻¹' s) = _
    have e : Prod.snd ⁻¹' s = (univ : Set S.I) ×ˢ s := by ext; simp
    rw [e,h.rect isLowerSet_univ hs, S.full, top_inf_eq]

def Collapse.pair (a : Collapse S U) (b : Collapse T V) (h : Cross S T) (k : Cross U V) :
    Collapse h.pair k.pair where
  cell := Prod.map a.cell b.cell
  mono := fun _ _ l => ⟨a.mono l.1,b.mono l.2⟩
  onto := by
    rintro ⟨i,j⟩
    obtain ⟨x,rfl⟩ := a.onto i
    obtain ⟨y,rfl⟩ := b.onto j
    exact ⟨(x,y),rfl⟩
  pre := pre_of_pin (S := h.pair) (T := k.pair) (Prod.map a.cell b.cell) fun (i,j) => by
    change row (cells S T) ((a.cell ⁻¹' Iic i) ×ˢ (b.cell ⁻¹' Iic j)) =
      U.pin i ⊓ V.pin j
    rw [h.rect (a.lower (isLowerSet_Iic i)) (b.lower (isLowerSet_Iic j)), a.pin,b.pin]

end Stencil

end OAI.NumberTheory.Langlands.BlochKato.Sheets
