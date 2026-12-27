module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Frame
public import Mathlib.CategoryTheory.Preadditive.Opposite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Wide

universe v₁ u₁
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {V I K : Type}

/-!
## Split three-by-three

Construct splittings in a commuting grid. Splittings are explicit
polynomials in the other arrows. Thus estimates on the latter transfer
via closure properties. The formulas here will be used for both
ordinary tameness and depth estimates.

Rows are split. If the left and middle columns are split, we split
the right column; dually on the left. For example, the section for
the right column is obtained by lifting on the bottom row, applying
the middle column section, and projecting on the middle row.
-/

namespace Splitting
open Preadditive

section
variable {A B D : C} {i : A ⟶ B} {p : B ⟶ D}

/-- Change the section and retraction simultaneously. -/
def shear (t : Splitting i p) (d : D ⟶ A) : Splitting i p where
  r := t.r - p ≫ d
  s := t.s + d ≫ i
  zero := t.zero
  i_r := by simp [comp_sub, t.zero_assoc, t.i_r]
  s_p := by simp [add_comp, t.zero, t.s_p]
  total := by
    rw [sub_comp, comp_add, Category.assoc, ← t.total]
    abel

def op (t : Splitting i p) : Splitting p.op i.op where
  r := t.s.op
  s := t.r.op
  zero := Quiver.Hom.unop_inj t.zero
  i_r := Quiver.Hom.unop_inj t.s_p
  s_p := Quiver.Hom.unop_inj t.i_r
  total := by rw [add_comm]; exact Quiver.Hom.unop_inj t.total

end

def unop {A B D : Cᵒᵖ} {i : A ⟶ B} {p : B ⟶ D} (t : Splitting i p) : Splitting p.unop i.unop where
  r := t.s.unop
  s := t.r.unop
  zero := Quiver.Hom.op_inj t.zero
  i_r := Quiver.Hom.op_inj t.s_p
  s_p := Quiver.Hom.op_inj t.i_r
  total := by rw [add_comm]; exact Quiver.Hom.op_inj t.total

variable {A₁ A₂ A₃ B₁ B₂ B₃ D₁ D₂ D₃ : C}
variable {i₁ : A₁ ⟶ B₁} {i₂ : A₂ ⟶ B₂} {i₃ : A₃ ⟶ B₃}
variable {p₁ : B₁ ⟶ D₁} {p₂ : B₂ ⟶ D₂} {p₃ : B₃ ⟶ D₃}
variable {a : A₁ ⟶ A₂} {b : B₁ ⟶ B₂} {d : D₁ ⟶ D₂}
variable {m : A₂ ⟶ A₃} {n : B₂ ⟶ B₃} {q : D₂ ⟶ D₃}

/-- Transfer along an epic map if the splitting maps descend. -/
@[instance_reducible] def descend (G : Splitting b n)
    (p₁ : B₁ ⟶ D₁) (p₂ : B₂ ⟶ D₂) (p₃ : B₃ ⟶ D₃) [Epi p₁] [Epi p₂] [Epi p₃]
    (r : D₂ ⟶ D₁) (s : D₃ ⟶ D₂)
    (hd : p₁ ≫ d = b ≫ p₂) (hq : p₂ ≫ q = n ≫ p₃)
    (hr : p₂ ≫ r = G.r ≫ p₁) (hs : p₃ ≫ s = G.s ≫ p₂) :
    Splitting d q where
  r := r
  s := s
  zero := by rw [← cancel_epi p₁, reassoc_of% hd, hq, G.zero_assoc, Limits.zero_comp, Limits.comp_zero]
  i_r := by rw [← cancel_epi p₁, reassoc_of% hd, hr, G.i_r_assoc, Category.comp_id]
  s_p := by rw [← cancel_epi p₃, reassoc_of% hs, hq, G.s_p_assoc, Category.comp_id]
  total := by
    rw [← cancel_epi p₂, comp_add, reassoc_of% hr, reassoc_of% hq, hd, hs, G.out, Category.comp_id]

/-- Transfer along a retract of complexes. -/
@[instance_reducible] def retract (G : Splitting b n)
    (i₁ : A₁ ⟶ B₁) (i₂ : A₂ ⟶ B₂) (i₃ : A₃ ⟶ B₃)
    (r₁ : B₁ ⟶ A₁) (r₂ : B₂ ⟶ A₂) (r₃ : B₃ ⟶ A₃)
    (h₁ : i₁ ≫ r₁ = 𝟙 _) (h₂ : i₂ ≫ r₂ = 𝟙 _) (h₃ : i₃ ≫ r₃ = 𝟙 _)
    (ha : a ≫ i₂ = i₁ ≫ b) (hm : m ≫ i₃ = i₂ ≫ n)
    (hb : r₁ ≫ a = b ≫ r₂) (hn : r₂ ≫ m = n ≫ r₃) :
    Splitting a m where
  r := i₂ ≫ G.r ≫ r₁
  s := i₃ ≫ G.s ≫ r₂
  zero := by
    rw [← Category.comp_id m, ← h₃, reassoc_of% hm, reassoc_of% ha, G.zero_assoc, Limits.zero_comp, Limits.comp_zero]
  i_r := by rw [reassoc_of% ha, G.i_r_assoc, h₁]
  s_p := by rw [Category.assoc, Category.assoc, hn, G.s_p_assoc, h₃]
  total := by rw [Category.assoc, Category.assoc, hb, reassoc_of% hm, ← comp_add, G.out, h₂]

/-- Split the right column from left and middle, by first shearing
the middle splitting to preserve the left column. -/
@[instance_reducible] def finishRight
    (t : Splitting i₁ p₁) (u : Splitting i₂ p₂) (v : Splitting i₃ p₃)
    (F : Splitting a m) (G : Splitting b n)
    (ha : i₁ ≫ b = a ≫ i₂) (hm : i₂ ≫ n = m ≫ i₃)
    (hd : p₁ ≫ d = b ≫ p₂) (hq : p₂ ≫ q = n ≫ p₃) :
    Splitting d q :=
  let c := v.r ≫ F.s ≫ i₂ ≫ G.r
  let H := G.shear c
  have := t.ses.epi; have := u.ses.epi; have := v.ses.epi
  H.descend p₁ p₂ p₃ (u.s ≫ H.r ≫ p₁) (v.s ≫ G.s ≫ p₂) hd hq
    (u.factor_p _ (by
      have hh : i₂ ≫ H.r = F.r ≫ i₁ := by
        change i₂ ≫ (G.r - n ≫ v.r ≫ F.s ≫ i₂ ≫ G.r) = _
        rw [comp_sub, reassoc_of% hm, v.i_r_assoc, sub_eq_iff_eq_add]
        rw [← Category.comp_id i₁, ← G.i_r]
        rw [reassoc_of% ha, F.out]
      rw [reassoc_of% hh, t.zero, Limits.comp_zero]))
    (by
      have hh : i₃ ≫ H.s = F.s ≫ i₂ := by
        change i₃ ≫ (G.s + c ≫ b) = _
        simp only [comp_add, c, Category.assoc, v.i_r_assoc]
        rw [add_comm, ← F.s_p_assoc (i₃ ≫ G.s), ← reassoc_of% hm]
        simpa only [Category.assoc] using G.into (F.s ≫ i₂)
      have k := v.factor_p (H.s ≫ p₂) (by rw [reassoc_of% hh, u.zero, Limits.comp_zero])
      change p₃ ≫ v.s ≫ (G.s + c ≫ b) ≫ p₂ = _ at k
      rw [add_comp, comp_add] at k
      have z : v.s ≫ (c ≫ b) ≫ p₂ = 0 := by simp only [c, Category.assoc, v.s_r_assoc, Limits.zero_comp]
      rwa [z, add_zero] at k)

/-- Split the left column from middle and right. -/
@[instance_reducible] def finishLeft
    (t : Splitting i₁ p₁) (u : Splitting i₂ p₂) (v : Splitting i₃ p₃)
    (G : Splitting b n) (H : Splitting d q)
    (ha : i₁ ≫ b = a ≫ i₂) (hm : i₂ ≫ n = m ≫ i₃)
    (hd : p₁ ≫ d = b ≫ p₂) (hq : p₂ ≫ q = n ≫ p₃) :
    Splitting a m :=
  (finishRight (d:=m.op) (q:=a.op) v.op u.op t.op H.op G.op
    (Quiver.Hom.unop_inj hq.symm) (Quiver.Hom.unop_inj hd.symm)
    (Quiver.Hom.unop_inj hm.symm) (Quiver.Hom.unop_inj ha.symm)).unop

section
variable (t : Splitting i₁ p₁) (u : Splitting i₂ p₂) (v : Splitting i₃ p₃)
  (F : Splitting a m) (G : Splitting b n) (H : Splitting d q)
  (ha : i₁ ≫ b = a ≫ i₂) (hm : i₂ ≫ n = m ≫ i₃)
  (hd : p₁ ≫ d = b ≫ p₂) (hq : p₂ ≫ q = n ≫ p₃)

lemma finishRight_r :
    (finishRight t u v F G ha hm hd hq).r =
      u.s ≫ (G.r - n ≫ v.r ≫ F.s ≫ i₂ ≫ G.r) ≫ p₁ := rfl

lemma finishRight_s :
    (finishRight t u v F G ha hm hd hq).s = v.s ≫ G.s ≫ p₂ := rfl

lemma finishLeft_r :
    (finishLeft t u v G H ha hm hd hq).r = (i₂ ≫ G.r) ≫ t.r := rfl

lemma finishLeft_s :
    (finishLeft t u v G H ha hm hd hq).s =
      (i₃ ≫ (G.s - (((G.s ≫ p₂) ≫ H.r) ≫ t.s) ≫ b)) ≫ u.r := rfl
end

def finishEpic (p₂ : B₂ ⟶ D₂) (v : SplitEpi p₃)
    (G : SplitEpi n) (hq : p₂ ≫ q = n ≫ p₃) :
    SplitEpi q :=
  ⟨v.section_ ≫ G.section_ ≫ p₂, by rw [Category.assoc, Category.assoc, hq, G.id_assoc, v.id]⟩

end Splitting
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
