module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Products
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Contraction

/-!
ValuedLattice valuation rules (cf. PeriodBounds.LabelOperators.Exactness and PeriodBounds.DigitWindows.WireGrading).

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

variable [M : World] [Arith M] [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
variable {A B C : Wire}

lemma exchange (f : Hom A B) (x : b.Obj A) (y : b.Obj B) :
    size (x ⊓ pull f y) + size (push f x ⊔ y) = size x + size y := by
  simpa [pull_pair, push_coprod] using size_grade (Hom.ses_graph f) (prod x y)

lemma valuation (x y : b.Obj A) :
    size (x ⊓ y) + size (x ⊔ y) = size x + size y := by
  simpa using exchange (.id A) x y

instance : ValuedOrder (b.Obj A) where
  ht := size
  ht_strict := size_strict
  balance := valuation

instance : IsModularLattice (b.Obj A) := ValuedOrder.modular

@[simp] lemma ht_eq (x : b.Obj A) : ht x = size x := rfl

lemma gap_eq (x y : b.Obj A) : gap x y = size (x ⊔ y) - size y := rfl

lemma size_inf (x y : b.Obj A) : size (x ⊓ y) = size x - gap x y := ht_inf x y
lemma size_sup (x y : b.Obj A) : size (x ⊔ y) = gap x y + size y := ht_sup x y

lemma gap_adj (f : Hom A B) (x : b.Obj A) (y : b.Obj B) :
    gap (push f x) y = gap x (pull f y) := by
  have h := exchange f x y
  rw [size_inf,size_sup] at h
  linarith only [h]

lemma gap_push (f : Hom A B) (x y : b.Obj A) : gap (push f x) (push f y) ≤ gap x y :=
  (gap_adj ..).trans_le (gap_anti_right (le_pull_push ..) x)

lemma gap_pull (f : Hom A B) (x y : b.Obj B) : gap (pull f x) (pull f y) ≤ gap x y :=
  (gap_adj ..).symm.trans_le (gap_mono_left (push_pull_le ..) y)

lemma joint_push (f : Hom A B) : Joint (push (b := b) f) :=
  .of_sup (gap_push f) (push_sup f)
lemma joint_pull (f : Hom A B) : Joint (pull (b := b) f) :=
  .of_inf (gap_pull f) (pull_inf f)

lemma gap_prod (x x' : b.Obj A) (y y' : b.Obj B) :
    gap (prod x y) (prod x' y') = gap x x' + gap y y' := by
  simp [gap_eq,← prod_sup]
  ring

@[simp] lemma gap_bot (x : b.Obj A) : gap x ⊥ = size x := by simp [gap_eq]
@[simp] lemma gap_top (x : b.Obj A) : gap ⊤ x = A.mass ρ - size x := by simp [gap_eq]

lemma size_push_le (f : Hom A B) (x : b.Obj A) : size (push f x) ≤ size x := by
  simpa using gap_push f x ⊥

variable {f : Hom A B}

lemma pull_bot (h : f.Inj) : pull (b := b) f ⊥ = ⊥ := by
  symm
  refine eq_of_size_le bot_le ?_
  simpa using (size_grade (b := b) h.ses ⊥).le

lemma push_top (h : f.Surj) : push (b := b) f ⊤ = ⊤ := by
  refine eq_of_size_le le_top ?_
  have g := size_grade (b := b) h.ses ⊤
  rw [pull_top,size_top,size_top,← h.ses.mass] at g
  rw [size_top,add_left_cancel g]

lemma size_push_inj (h : f.Inj) (x : b.Obj A) : size (push f x) = size x := by
  rw [← gap_bot,gap_adj,pull_bot h,gap_bot]

lemma size_pull_surj (h : f.Surj) (y : b.Obj B) :
    size (pull f y) = size y + f.kernel.mass ρ := by
  have e := gap_adj f ⊤ y
  rw [push_top h,gap_top,gap_top,← h.ses.mass] at e
  linarith only [e]

lemma pull_push (h : f.Inj) (x : b.Obj A) : pull f (push f x) = x := by
  symm
  apply eq_of_size_le (le_pull_push ..)
  rw [← size_push_inj h, (adj f).l_u_l_eq_l, size_push_inj h]

lemma push_pull (h : f.Surj) (y : b.Obj B) : push f (pull f y) = y := by
  apply eq_of_size_le (push_pull_le ..)
  rw [← add_le_add_iff_right (f.kernel.mass ρ),← size_pull_surj h,
    ← size_pull_surj h, (adj f).u_l_u_eq_u]

lemma push_inv (h : f.Bij) (y : b.Obj B) : push f.inv y = pull f y := by
  conv_lhs => rw [← push_pull h.surj y]
  rw [← push_comp,h.inv_comp,push_id]

lemma size_push (f : Hom A B) (x : b.Obj A) :
    size (push f x) = size x - size (pull f.kin x) := by
  have h : size (push f x) = size (push f.cover x) := by
    conv_lhs => rw [← Hom.factorization f]
    rw [push_comp,size_push_inj f.embed_inj]
  rw [h,← size_grade (Hom.kernel_seq f) x,add_sub_cancel_left]

lemma size_pull (f : Hom A B) (y : b.Obj B) :
    size (pull f y) = size y - size (push f.cout y) + f.kernel.mass ρ := by
  have h₁ := size_grade (Hom.cokernel_seq f) y
  have h₂ := size_pull_surj f.cover_surj (pull f.embed y)
  rw [← pull_comp,Hom.factorization] at h₂
  have h₃ := (Hom.kernel_seq f).mass ρ
  have h₄ := f.cover_surj.ses.mass ρ
  linarith only [h₁,h₂,h₃,h₄]

lemma size_push_lower (f : Hom A B) (x : b.Obj A) :
    size x - f.kernel.mass ρ ≤ size (push f x) := by
  rw [size_push]
  gcongr
  exact size_le _

lemma size_push_iso (h : f.kernel.mass ρ = 0) (x : b.Obj A) : size (push f x) = size x :=
  (size_push_le ..).antisymm (by simpa [h] using size_push_lower f x)

lemma size_pull_coker (h : f.cokernel.mass ρ = 0) (y : b.Obj B) :
    size (pull f y) = size y + f.kernel.mass ρ := by
  have z : size (push f.cout y) = 0 := ((size_le ..).trans_eq h).antisymm (size_nonneg _)
  rw [size_pull,z,sub_zero]

lemma pull_push_iso (h : f.kernel.mass ρ = 0) (x : b.Obj A) : pull f (push f x) = x := by
  symm
  apply eq_of_size_le (le_pull_push ..)
  rw [← size_push_iso h, (adj f).l_u_l_eq_l, size_push_iso h]

lemma push_pull_iso (h : f.cokernel.mass ρ = 0) (y : b.Obj B) : push f (pull f y) = y := by
  apply eq_of_size_le (push_pull_le ..)
  rw [← add_le_add_iff_right (f.kernel.mass ρ),← size_pull_coker h,
    ← size_pull_coker h, (adj f).u_l_u_eq_u]

/-- Push by a bijection, as an order isomorphism. -/
def pushBij (b : ValuedLattice ρ) (h : f.Bij) : b.Obj A ≃o b.Obj B where
  toFun := push f
  invFun := pull f
  left_inv := pull_push h.inj
  right_inv := push_pull h.surj
  map_rel_iff' := by
    intro x y
    change push f x ≤ push f y ↔ x ≤ y
    rw [adj,pull_push h.inj]

@[simp] lemma pushBij_apply (h : f.Bij) (x : b.Obj A) : pushBij b h x = push f x := rfl

lemma gap_push_inj (h : f.Inj) (x y : b.Obj A) : gap (push f x) (push f y) = gap x y := by
  rw [gap_adj,pull_push h]
lemma gap_pull_surj (h : f.Surj) (x y : b.Obj B) : gap (pull f x) (pull f y) = gap x y := by
  rw [← gap_adj,push_pull h]

lemma push_inf (h : f.Inj) (x y : b.Obj A) :
    push f (x ⊓ y) = push f x ⊓ push f y := by
  refine eq_of_size_le (le_inf (push_mono _ inf_le_left) (push_mono _ inf_le_right)) ?_
  rw [size_inf,gap_push_inj h,size_push_inj h,size_push_inj h,size_inf]

lemma pull_sup (h : f.Surj) (x y : b.Obj B) :
    pull f (x ⊔ y) = pull f x ⊔ pull f y := by
  symm
  refine eq_of_size_le (sup_le (pull_mono _ le_sup_left) (pull_mono _ le_sup_right)) ?_
  rw [size_sup,gap_pull_surj h,size_pull_surj h,size_pull_surj h,size_sup,add_assoc]

end OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
