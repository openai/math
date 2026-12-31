module

public import OAI.NumberTheory.Langlands.DG.Cpx
import OAI.NumberTheory.Langlands.DG.CpxMatrix
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory Limits

namespace cpx

open CategoryTheory.Langlands

variable {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]

section Regrade

variable (A : (cpx C).Obj) (s : A.idx → ℤ) (n : ℤ) (h : ∀ i, s i = A.shift i + n)

/-- Regrade a complex by constant offset with no sign change. -/
@[instance_reducible]
def regrade (A : (cpx C).Obj) (s : A.idx → ℤ) (n : ℤ) (h : ∀ i, s i = A.shift i + n) :
    (cpx C).Obj :=
  mk A.idx A.cell s A.d (fun i j w => A.d_zero i j (by rw [h,h] at w; omega)) A.d_sq

open Linear

private def flip (x : C) (k : ℤ) : x ≅ x where
  hom := sign k • 𝟙 x
  inv := sign k • 𝟙 x
  hom_inv_id := by rw [smul_comp,Category.id_comp,smul_smul,sign_sq,one_smul]
  inv_hom_id := by rw [smul_comp,Category.id_comp,smul_smul,sign_sq,one_smul]

theorem regrade_iso : Nonempty (regrade A s n h ≅ tw.sh A n) := by
  refine ⟨permIso _ _ (.refl _) h (fun i => flip _ (A.shift i * n)) ?_⟩
  intro i j
  change (sign _ • 𝟙 (A.cell i)) ≫ (sign n • A.d i j) = A.d i j ≫ (sign _ • 𝟙 (A.cell j))
  rw [smul_comp,Category.id_comp,smul_smul,comp_smul,Category.comp_id]
  by_cases e : A.shift i = A.shift j + 1
  · rw [e,add_mul,one_mul,sign_add,mul_assoc,sign_sq,mul_one]
  · rw [A.d_zero i j e,smul_zero,smul_zero]

end Regrade

/-- Cutting a complex into a head and a tail. -/
structure Cut (A : (cpx C).Obj) where
  I : Fidx
  J : Fidx
  l : I → A.idx
  r : J → A.idx
  bij : Function.Bijective (Sum.elim l r)
  zero (i j) : A.d (r j) (l i) = 0

namespace Cut

variable {A : (cpx C).Obj} (p : Cut A)

open Preadditive

private theorem split (i j) :
    (∑ k, A.d i (p.l k) ≫ A.d (p.l k) j) + (∑ k, A.d i (p.r k) ≫ A.d (p.r k) j) = 0 := by
  have e := A.d_sq i j
  rw [← (Equiv.ofBijective _ p.bij).sum_comp, Fintype.sum_sum_type] at e
  exact e

/-- Shifted down by 1 so it maps to the tail. -/
@[instance_reducible]
def head : (cpx C).Obj :=
  cpx.mk p.I (fun i => A.cell (p.l i)) (fun i => A.shift (p.l i) - 1)
    (fun i j => -A.d (p.l i) (p.l j))
    (fun i j w => by rw [A.d_zero _ _ (by omega),neg_zero])
    (fun i j => by simpa [p.zero] using p.split (p.l i) (p.l j))

@[instance_reducible]
def tail : (cpx C).Obj :=
  cpx.mk p.J (fun i => A.cell (p.r i)) (fun i => A.shift (p.r i))
    (fun i j => A.d (p.r i) (p.r j))
    (fun _ _ => A.d_zero _ _)
    (fun i j => by simpa [p.zero] using p.split (p.r i) (p.r j))

private def cross : (cpx C).Z p.head p.tail :=
  z _ _ (fun i j => A.d (p.l i) (p.r j)) {
    grade i j w := A.d_zero _ _ (by
      change A.shift (p.l i) - 1 ≠ A.shift (p.r j) at w
      omega)
    comm i j := by
      change (∑ k, A.d (p.l i) (p.r k) ≫ A.d (p.r k) (p.r j)) =
        ∑ k, (-A.d (p.l i) (p.l k)) ≫ A.d (p.l k) (p.r j)
      simp_rw [neg_comp,Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_right (p.split ..) }

private abbrev cone := (tw.coneOf p.cross).obj

private def align :
    ∀ i, p.cone.cell i ≅ A.cell (Sum.elim p.l p.r i)
  | .inl _ => .refl _
  | .inr _ => .refl _

private theorem shift : ∀ i, p.cone.shift i = A.shift (Sum.elim p.l p.r i)
  | .inl _ => sub_add_cancel ..
  | .inr _ => rfl

private theorem cone_iso : Nonempty (p.cone ≅ A) := by
  refine ⟨permIso _ _ (.ofBijective _ p.bij) p.shift p.align ?_⟩
  rintro (i|i) (j|j)
  · change 𝟙 _ ≫ A.d (p.l i) (p.l j) = (- -A.d (p.l i) (p.l j)) ≫ 𝟙 _
    rw [neg_neg,Category.id_comp,Category.comp_id]
  · exact (Category.id_comp (A.d (p.l i) (p.r j))).trans (Category.comp_id _).symm
  · change 𝟙 _ ≫ A.d (p.r i) (p.l j) = 0 ≫ 𝟙 _
    rw [p.zero,comp_zero,zero_comp]
  · exact (Category.id_comp (A.d (p.r i) (p.r j))).trans (Category.comp_id _).symm

theorem tri : ∃ (f : p.head ⟶ p.tail) (g : p.tail ⟶ A), (cpx C).Tri f g := by
  obtain ⟨e⟩ := p.cone_iso
  exact ⟨_,_,p.cross,tw.coneOf _,e,rfl,rfl⟩

end Cut
end cpx
end OAI.NumberTheory.Langlands.DG
