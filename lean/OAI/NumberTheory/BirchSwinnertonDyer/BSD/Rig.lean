module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Basic.Real.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory Limits

namespace BSD

namespace H2

structure Rig where
  Ob : Type
  [cat : SmallCategory Ob]
  [pre : Preadditive Ob]
  [mon : MonoidalCategory Ob]
  [symm : SymmetricCategory Ob]
  [mp : MonoidalPreadditive Ob]
  /-- Copy count. -/
  count : Ob → ℕ
  pos' : ∀ A, 0 < count A
  mul' : ∀ A B, count (A ⊗ B) = count A * count B
  unit' : count (𝟙_ Ob) = 1
  iso' {A B} : (A ≅ B) → count A = count B
  /-- Same grade. -/
  rel : Ob → Ob → Prop
  equiv' : Equivalence rel
  single' (A) : ∃ B, rel A B ∧ count B = 1
  sum' {A B} : rel A B → ∃ C, count C = count A + count B ∧ Nonempty (SumFrame A B C)
  has_iso' {A B} : rel A B → count A = count B → Nonempty (A ≅ B)
  nz' : ∀ A : Ob, 𝟙 A ≠ 0
  sparse' {A B} (f : A ⟶ B) : f ≠ 0 → rel A B

attribute [instance] Rig.cat Rig.pre Rig.mon Rig.symm Rig.mp
instance : CoeSort Rig Type := ⟨Rig.Ob⟩

variable {G H : Rig} {A B C : G}

/-- Copy count. -/
def cnt (A : G) : ℕ := G.count A

/-- Grade compatibility. -/
def Gd (A B : G) : Prop := G.rel A B

theorem cnt_pos (A : G) : 0 < cnt A := G.pos' A

@[simp] theorem cnt_tensor (A B : G) : cnt (A ⊗ B) = cnt A * cnt B := G.mul' ..

@[simp] theorem cnt_unit (G : Rig) : cnt (𝟙_ G.Ob) = 1 := G.unit'

theorem cnt_iso (e : A ≅ B) : cnt A = cnt B := G.iso' e

@[simp] theorem rig_id_ne_zero (A : G) : 𝟙 A ≠ 0 := G.nz' A

theorem gd_of_ne_zero {f : A ⟶ B} (h : f ≠ 0) : Gd A B := G.sparse' f h

namespace Gd

@[refl, simp] theorem refl (A : G) : Gd A A := G.equiv'.refl _

@[symm] theorem symm (h : Gd A B) : Gd B A := G.equiv'.symm h

theorem trans (h : Gd A B) (h' : Gd B C) : Gd A C := G.equiv'.trans h h'

instance : Trans (Gd (G := G)) Gd Gd := ⟨trans⟩

theorem sum (h : Gd A B) : ∃ C, Nonempty (SumFrame A B C) := by
  obtain ⟨_, _, hs⟩ := G.sum' h
  exact ⟨_, hs⟩

theorem iso (h : Gd A B) (h' : cnt A = cnt B) : Nonempty (A ≅ B) := G.has_iso' h h'

end Gd

theorem gd_bare (A : G) : ∃ B, Gd A B ∧ cnt B = 1 := G.single' A

theorem gd_iso (e : A ≅ B) : Gd A B :=
  gd_of_ne_zero (f := e.hom) (fun h => rig_id_ne_zero _ (by rw [← e.hom_inv_id, h, zero_comp]))

end H2

namespace SumFrame

open H2
variable {G : Rig} {A B C : G} (s : SumFrame A B C)
include s

theorem gd₁ : Gd A C :=
  gd_of_ne_zero (f := s.inl) (fun h => rig_id_ne_zero _ (by rw [← s.inl_fst, h, zero_comp]))

theorem gd₂ : Gd B C := s.swap.gd₁

theorem gd : Gd A B := s.gd₁.trans s.gd₂.symm

theorem cnt_eq : cnt C = cnt A + cnt B := by
  obtain ⟨_, hc, ⟨t⟩⟩ := G.sum' s.gd
  exact (cnt_iso (s.bin.iso t.bin)).trans hc

end SumFrame

namespace H2

variable {G H : Rig} {A B C : G}

theorem Gd.map (h : Gd A B) (F : G.Ob ⥤ H.Ob) [F.Additive] : Gd (F.obj A) (F.obj B) := by
  obtain ⟨_, ⟨s⟩⟩ := h.sum
  exact (s.image F).gd

theorem Gd.left (h : Gd A B) (X : G) : Gd (X ⊗ A) (X ⊗ B) := h.map (tensorLeft X)

theorem Gd.right (h : Gd A B) (X : G) : Gd (A ⊗ X) (B ⊗ X) := h.map (tensorRight X)

theorem Gd.tensor (h : Gd A B) {C D : G} (h' : Gd C D) : Gd (A ⊗ C) (B ⊗ D) :=
  (h.right C).trans (h'.left B)

theorem gd_count (A : G) (n : ℕ) (hn : 0 < n) : ∃ B, Gd A B ∧ cnt B = n := by
  induction n with
  | zero => simp at hn
  | succ n ih =>
    by_cases hn' : n = 0
    · exact hn'.symm ▸ gd_bare A
    obtain ⟨B, bg, bc⟩ := ih (Nat.pos_of_ne_zero hn')
    obtain ⟨C, cg, cc⟩ := gd_bare A
    obtain ⟨_, ⟨s⟩⟩ := (bg.symm.trans cg).sum
    exact ⟨_, bg.trans s.gd₁, by rw [s.cnt_eq, bc, cc]⟩

theorem gd_frame (hg : Gd A C) (hg' : Gd B C) (h : cnt C = cnt A + cnt B) :
    Nonempty (SumFrame A B C) := by
  obtain ⟨_, ⟨s⟩⟩ := (hg.trans hg'.symm).sum
  obtain ⟨e⟩ := (s.gd₁.symm.trans hg).iso (s.cnt_eq.trans h.symm)
  exact ⟨s.changePt e⟩

@[elab_as_elim]
theorem Rig.induction (motive : G → Prop)
    (bare : ∀ A, cnt A = 1 → motive A)
    (sum : ∀ {A B C}, SumFrame A B C → motive A → motive B → motive C)
    (C : G) : motive C := by
  induction h : cnt C using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases hu : n = 1
    · exact bare _ (h.trans hu)
    have hn : n > 1 := by have := cnt_pos C; omega
    obtain ⟨A, ag, ac⟩ := gd_count C (n - 1) (by omega)
    obtain ⟨B, bg, bc⟩ := gd_bare C
    obtain ⟨s⟩ := gd_frame ag.symm bg.symm (by omega)
    exact sum s (ih _ (by omega) A ac) (ih _ hn B bc)

/-- Count as a weight. -/
def wt (A : G) : ℝ := cnt A

def share (A B : G) : ℝ := wt A / (wt A + wt B)

theorem wt_pos (A : G) : 0 < wt A := Nat.cast_pos.mpr (cnt_pos _)

@[simp] theorem wt_unit (G : Rig) : wt (𝟙_ G) = 1 := by simp [wt]

@[simp] theorem wt_tensor (A B : G) : wt (A ⊗ B) = wt A * wt B := by simp [wt]

theorem wt_iso (e : A ≅ B) : wt A = wt B := by simp [wt, cnt_iso e]

theorem share_pos (A B : G) : 0 < share A B :=
  div_pos (wt_pos _) (add_pos (wt_pos _) (wt_pos _))

@[simp] theorem add_share (A B : G) : share A B + share B A = 1 := by
  unfold share
  rw [add_comm (wt B), ← add_div, div_self (add_pos (wt_pos _) (wt_pos _)).ne']

theorem share_lt_one (A B : G) : share A B < 1 :=
  (lt_add_of_pos_right _ (share_pos B A)).trans_eq (add_share ..)

theorem share_iso {C D : G} (e : A ≅ C) (f : B ≅ D) : share A B = share C D := by
  unfold share
  rw [wt_iso e, wt_iso f]

@[simp] theorem share_self (A : G) : share A A = 1 / 2 := by
  apply (eq_div_iff two_ne_zero).2
  rw [mul_two, add_share]

@[simp] theorem share_tensor_right (A B C : G) : share (A ⊗ C) (B ⊗ C) = share A B := by
  simp [share, ← add_mul, mul_div_mul_right _ _ (wt_pos C).ne']

@[simp] theorem share_tensor_left (A B C : G) : share (C ⊗ A) (C ⊗ B) = share A B := by
  simp [share, ← mul_add, mul_div_mul_left _ _ (wt_pos C).ne']

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.wt_eq (s : SumFrame A B C) : wt C = wt A + wt B := by
  simp [wt, s.cnt_eq]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.wt_share (s : SumFrame A B C) : wt C * share A B = wt A := by
  unfold share
  rw [← s.wt_eq, mul_div_cancel₀ _ (wt_pos C).ne']

/-- An additive functor is allowed to scale counts. However it preserves the proportions
within each grade. -/
theorem share_map (F : G ⥤ H) [F.Additive] (h : Gd A B) :
    share (F.obj A) (F.obj B) = share A B := by
  obtain ⟨X, hx, hc⟩ := gd_bare A
  have H (Y : G) : Gd Y X → wt (F.obj Y) = wt Y * wt (F.obj X) := by
    induction Y using Rig.induction with
    | bare Y hy =>
      intro g
      obtain ⟨e⟩ := g.iso (hy.trans hc.symm)
      rw [wt_iso (F.mapIso e)]
      simp [wt, hy]
    | sum s l r =>
      intro g
      rw [(s.image F).wt_eq, l (s.gd₁.trans g), r (s.gd₂.trans g), ← add_mul, ← s.wt_eq]
  unfold share
  rw [H _ hx, H _ (h.symm.trans hx), ← add_mul]
  exact mul_div_mul_right _ _ (wt_pos _).ne'

end H2
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
