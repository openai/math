module
public import OAI.NumberTheory.BSD.RADCOM.C09.Center.BaseLaw
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Width
import OAI.NumberTheory.BSD.RADCOM.HMat.BlockBasic

/-!
# Single-width operations and deletion bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical

variable {ι κ : Type}

theorem widths_select (a : ℕ) [Finite κ] (D : HMat ι) (f : κ → ι) :
    widths a (D.select f) = widths a D ∘ f := by
  funext i
  simp [widths, HMat.diagonal]

section Diagonal

variable [Finite ι] [Finite κ] (a : ℕ)

theorem select_wdiag (k : ι → ℝ) {f : κ → ι} (hf : Function.Injective f) :
    (wdiag a k).select f = wdiag a (k ∘ f) := by
  apply HMat.ext_apply; intro i j
  simp [wdiag_apply, hf.eq_iff]

theorem select_wdiag_atOne {f : κ → ι} (hf : Function.Injective f) (i : κ) (s : ℝ) :
    (wdiag a (atOne (f i) s)).select f = wdiag a (atOne i s) := by
  rw [select_wdiag _ _ hf]
  congr 1
  funext; simp [atOne, hf.eq_iff]

theorem select_wdiag_atOne_zero {f : κ → ι} {i : ι}
    (hi : i ∉ Set.range f) (s : ℝ) :
    (wdiag a (atOne i s)).select f = 0 := by
  apply HMat.ext_apply; intro j k
  simp [wdiag_apply, show f j ≠ i from fun eq => hi ⟨_, eq⟩]

theorem block_add_wdiag_inl (A : HMat ι) (X : QMat ι κ) (C : HMat κ)
    (i : ι) (s : ℝ) :
    A.block X C + wdiag a (atOne (.inl i) s) =
      (A + wdiag a (atOne i s)).block X C := by
  rw [show atOne (Sum.inl (β := κ) i) s = Sum.elim (atOne i s) 0 by
    funext i; cases i <;> simp [atOne]]
  rw [wdiag_block, wdiag_zero, HMat.add_block, add_zero, add_zero]

theorem block_add_wdiag_inr (A : HMat ι) (X : QMat ι κ) (C : HMat κ)
    (i : κ) (s : ℝ) :
    A.block X C + wdiag a (atOne (.inr i) s) =
      A.block X (C + wdiag a (atOne i s)) := by
  rw [show atOne (Sum.inr (α := ι) i) s = Sum.elim (0 : ι → ℝ) (atOne i s) by
    funext i; cases i <;> simp [atOne]]
  rw [wdiag_block, wdiag_zero, HMat.add_block, add_zero, add_zero]

theorem aug_add_wdiag_inl (D : HMat ι) (x : QCol ι) (t : ℝ) (i : ι) (s : ℝ) :
    D.aug x t + wdiag a (atOne (.inl i) s) =
      (D + wdiag a (atOne i s)).aug x t :=
  block_add_wdiag_inl ..

theorem aug_add_wdiag_inr (D : HMat ι) (x : QCol ι) (t s : ℝ) :
    D.aug x t + wdiag a (atOne (.inr ()) s) =
      D.aug x (t + s / a) := by
  have h : wdiag a (atOne () s) = HMat.scalar (s / a) := by
    apply HMat.ext_apply; rintro ⟨⟩ ⟨⟩; simp
  rw [HMat.aug, block_add_wdiag_inr, h, ← HMat.scalar_add, HMat.aug]

end Diagonal

namespace Sky

variable {G : QGroup} {a : ℕ} (S : Sky G a)

section
variable [Finite ι]

/-- Centered volume after deletion of one vertex. -/
def without (B : Edges ι Packet) (D : HMat ι) (i : ι) : ℝ :=
  S.center (B.erase i) (D.select Subtype.val)

theorem without_add (B : Edges ι Packet) (D : HMat ι) (i : ι) (s : ℝ) :
    S.without B (D + wdiag a (atOne i s)) i = S.without B D i := by
  rw [without, HMat.add_select, select_wdiag_atOne_zero, add_zero, without]
  rintro ⟨j, hj⟩; exact j.2 hj

variable [S.BaseLaw]

theorem center_congr [Finite κ] {B : Edges ι Packet} {B' : Edges κ Packet}
    {D : HMat ι} {D' : HMat κ} (e : κ ≃ ι)
    (hb : B.submatrix e = B') (hd : D.select e = D') :
    S.center B D = S.center B' D' := by
  rw [← hb, ← hd, S.center_reindex]

theorem center_isEmpty [IsEmpty ι] (B : Edges ι Packet) (D : HMat ι) :
    S.center B D = 1 := by
  let := Fintype.ofFinite ι
  have hb : B = 0 := Edges.ext fun i => isEmptyElim i
  have hd : D = wdiag a 0 := HMat.ext_apply fun i => isEmptyElim i
  rw [hb, hd, S.center_wdiag_zero]; simp

theorem without_nonneg (B : Edges ι Packet) (D : HMat ι) (i : ι) :
    0 ≤ S.without B D i :=
  S.center_nonneg ..

theorem without_reindex [Finite κ] (B : Edges ι Packet) (D : HMat ι)
    (e : κ ≃ ι) (i : κ) :
    S.without (B.submatrix e) (D.select e) i = S.without B D (e i) := by
  symm
  apply S.center_congr (Equiv.subtypeEquiv e (by simp))
  · rfl
  · apply HMat.ext_apply; intro r c; simp

theorem without_aug_inr (B : Edges ι Packet) (p : ι → Packet)
    (D : HMat ι) (x : QCol ι) (t : ℝ) :
    S.without (B.aug p) (D.aug x t) (.inr ()) = S.center B D := by
  refine S.center_congr (eraseProbe ι) rfl ?_
  apply HMat.ext_apply; intro r c; simp

theorem without_aug_inl (B : Edges ι Packet) (p : ι → Packet)
    (D : HMat ι) (x : QCol ι) (t : ℝ) (i : ι) :
    S.without (B.aug p) (D.aug x t) (.inl i) =
      S.center ((B.erase i).aug (verase p i))
        ((D.select Subtype.val).aug (QMat.select (Subtype.val : {j // j ≠ i} → ι) * x) t) := by
  refine S.center_congr (eraseInl i Unit) (Edges.submatrix_eraseInl ..) ?_
  apply HMat.ext_apply; rintro (r|r) (c|c) <;> simp

theorem without_block_inl [Finite κ] (B : Edges ι Packet) (B' : Edges κ Packet)
    (D : HMat ι) (D' : HMat κ) (i : ι) :
    S.without (B.block B' 0) (D.block 0 D') (.inl i) =
      S.without B D i * S.center B' D' := by
  rw [without, without, ← S.center_block]
  apply S.center_congr (eraseInl i κ)
  · apply Edges.ext; rintro (r|r) (c|c) <;> rfl
  · apply HMat.ext_apply; rintro (r|r) (c|c) <;> simp

theorem center_le_without (B : Edges ι Packet) (D : HMat ι) (i : ι) :
    S.center B D ≤ max (widths a D i) 0 * S.without B D i := by
  let s := max (widths a D i) 0
  let D' := D - wdiag a (atOne i s)
  have he : D' + wdiag a (atOne i s) = D := sub_add_cancel _ _
  have hw : widths a D' i ≤ 0 := by
    rw [widths_sub, widths_wdiag (Basic.pos' S), Pi.sub_apply, atOne_self]
    exact sub_nonpos.mpr (le_max_left _ _)
  have h := (S.center_secant B D' i (le_max_right (widths a D i) 0)).2
  change S.center B (D' + _) - S.center B D' ≤ s * S.without B D' i at h
  rw [← S.without_add B D' i s, he, S.center_eq_zero _ hw, sub_zero] at h
  exact h

theorem center_aug_le (B : Edges ι Packet) (p : ι → Packet)
    (D : HMat ι) (x : QCol ι) (t : ℝ) :
    S.center (B.aug p) (D.aug x (t/a)) ≤ max t 0 * S.center B D := by
  have h := S.center_le_without (B.aug p) (D.aug x (t/a)) (.inr ())
  rwa [widths_aug (Basic.pos' S), vaug_inr, S.without_aug_inr] at h

theorem center_aug_secant (B : Edges ι Packet) (p : ι → Packet)
    (D : HMat ι) (x : QCol ι) {t u : ℝ} (h : t ≤ u) :
    S.center (B.aug p) (D.aug x (u/a)) - S.center (B.aug p) (D.aug x (t/a)) ∈
      Set.Icc 0 ((u-t) * S.center B D) := by
  rw [← S.without_aug_inr B p D x (t/a)]
  simpa only [without, aug_add_wdiag_inr, ← add_div, add_sub_cancel] using
    S.center_secant (B.aug p) (D.aug x (t/a)) (.inr ()) (sub_nonneg.mpr h)

theorem center_le_select_finset (B : Edges ι Packet) (D : HMat ι)
    [Finite κ] {f : κ → ι} (hf : Function.Injective f)
    (s : Finset ι) (hs : ∀ i, i ∈ s ↔ i ∉ Set.range f) :
    S.center B D ≤
      S.center (B.submatrix f) (D.select f) * ∏ i ∈ s, max (widths a D i) 0 := by
  induction s using Finset.induction_on generalizing κ with
  | empty =>
    have hb : Function.Bijective f :=
      ⟨hf, fun i => not_not.mp (fun h => Finset.notMem_empty i ((hs i).mpr h))⟩
    rw [Finset.prod_empty, mul_one]
    exact (S.center_reindex B D (Equiv.ofBijective f hb)).ge
  | @insert i s hi ih =>
    let g : κ ⊕ Unit → ι := vaug f i
    have hfi k : f k ≠ i := fun h =>
      (hs i).mp (Finset.mem_insert_self ..) ⟨_, h⟩
    have hg : Function.Injective g := by
      rintro (_|_) (_|_) <;> simp [g, hf.eq_iff, hfi, Ne.symm (hfi _)]
    have hs' j : j ∈ s ↔ j ∉ Set.range g := by
      constructor
      · rintro hj ⟨k|u, rfl⟩
        · exact (hs _).mp (Finset.mem_insert_of_mem hj) ⟨_, rfl⟩
        · exact hi hj
      · intro hj
        have hne : j ≠ i := fun he => hj ⟨.inr (), he.symm⟩
        simpa [hne] using (hs j).mpr (by rintro ⟨k, rfl⟩; exact hj ⟨.inl k, rfl⟩)
    apply (ih hg hs').trans
    rw [Finset.prod_insert hi, ← mul_assoc, mul_comm _ (max (widths a D i) 0)]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => le_max_right ..)
    have h := S.center_le_without (B.submatrix g) (D.select g) (.inr ())
    have he : S.without (B.submatrix g) (D.select g) (.inr ()) =
        S.center (B.submatrix f) (D.select f) := by
      refine S.center_congr (eraseProbe κ) rfl ?_
      apply HMat.ext_apply; intro r c; simp [g]
    rw [he, widths_select] at h
    exact h

end

variable [S.BaseLaw]

theorem center_le_select [Fintype ι] [Finite κ] (B : Edges ι Packet) (D : HMat ι)
    {f : κ → ι} (hf : Function.Injective f) [DecidablePred (fun i => i ∉ Set.range f)] :
    S.center B D ≤
      S.center (B.submatrix f) (D.select f) * ∏ i with i ∉ Set.range f, max (widths a D i) 0 :=
  S.center_le_select_finset B D hf _ (by simp)

theorem center_eq_zero_of_select [Finite ι] [Finite κ] {B : Edges ι Packet} {D : HMat ι}
    {f : κ → ι} (hf : Function.Injective f)
    (h : S.center (B.submatrix f) (D.select f) = 0) :
    S.center B D = 0 := by
  let := Fintype.ofFinite ι
  apply le_antisymm _ (S.center_nonneg ..)
  simpa [h] using S.center_le_select B D hf

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
