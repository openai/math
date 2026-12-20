module

public import OAI.NumberTheory.BSD.C15.Independent.Twist
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.Central.Point.Core
import OAI.NumberTheory.BSD.Central.Point.Basic
import OAI.NumberTheory.BSD.Central.Point.Exact
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C14.Dual.Strict

/-!
# Moving up using marker exactness: categorical lemmas

We will have factorizations
`aᵢ = u rᵢ + v tᵢ`, `aᵢ = u rᵢ + tᵢ v`.
Thus:
* u,v jointly detect dual cuts when the row from a₀,a₁ is surjective;
* so do u and the row from t₀,t₁.

Moreover on a dual cut killed by u, the image by that t-row
can be pulled back along a marker row (from a₀,a₁ at a
different width), by an alternation relation and exactness.
We can control the fee.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C15.Independent

section Raw
variable {C : Stage} {X Y Z W : C.Obj} {a₀ a₁ : Z ⟶ₒ X} {u : Y ⟶ₒ X} {r₀ r₁ : Z ⟶ₒ Y}

private theorem test (h : Surjective ((-a₁).desc a₀))
    (x : X.DAtom) (h₀ : a₀.dapply x = 0) (h₁ : a₁.dapply x = 0) : x = 0 := by
  apply Hom.injective_dapply.mpr h
  rw [map_zero, Hom.desc]
  simp [h₀,h₁]

public theorem detect_factored {v : Y ⟶ₒ X} {t₀ t₁ : Z ⟶ₒ Y}
    (h : Surjective ((-a₁).desc a₀))
    (e₀ : a₀ = u ∘ₒ r₀ + v ∘ₒ t₀) (e₁ : a₁ = u ∘ₒ r₁ + v ∘ₒ t₁) :
    u.dker ⊓ v.dker ≤ ⊥ := by
  rw [DCut.le_def]
  simp only [DCut.mem_inf, Hom.mem_dker, DCut.mem_bot]
  rintro x ⟨hu,hv⟩
  exact test h x (by simp [e₀,hu,hv]) (by simp [e₁,hu,hv])

public theorem detect_row {t₀ t₁ : W ⟶ₒ X} {v : Z ⟶ₒ W}
    (h : Surjective ((-a₁).desc a₀))
    (e₀ : a₀ = u ∘ₒ r₀ + t₀ ∘ₒ v) (e₁ : a₁ = u ∘ₒ r₁ + t₁ ∘ₒ v) :
    Disjoint u.dker ((-t₁).desc t₀).dker := by
  rw [disjoint_iff_inf_le, DCut.le_def]
  simp only [DCut.mem_inf, Hom.mem_dker, DCut.mem_bot]
  rintro x ⟨hu,ht⟩
  have h₀ : t₀.dapply x = 0 := by
    rw [← Hom.desc_inr (-t₁) t₀, Hom.comp_dapply, ht, map_zero]
  have h₁ : t₁.dapply x = 0 := by
    rw [← neg_eq_zero, ← Hom.neg_dapply, ← Hom.desc_inl (-t₁) t₀, Hom.comp_dapply, ht, map_zero]
  exact test h x (by simp [e₀,hu,h₀]) (by simp [e₁,hu,h₁])

end Raw

variable {A : AC}

private def row {X Y : A.Bundle} (a b : X ⟶ᵦ Y) : X ×ᵦ X ⟶ᵦ Y :=
  -b ∘ᵦ X.fst X + a ∘ᵦ X.snd X

private theorem row_obj {X Y : A.Bundle} (a b : X ⟶ᵦ Y) :
    (row a b).obj = (-b.obj).desc a.obj := rfl

private theorem row_fiber {X Y : A.Bundle} (a b : X ⟶ᵦ Y) :
    (row a b).fiber = (-b.fiber).desc a.fiber := rfl

public theorem surj_row_fiber {X Y : A.Bundle} (a b : X ⟶ᵦ Y)
    (h : Surjective ((-b.obj).desc a.obj)) :
    Surjective ((-b.fiber).desc a.fiber) := by
  rw [← row_fiber]
  exact (row a b).surjective_fiber (by rw [row_obj]; exact h)

public theorem surj_row_point [A.Tensor] (P : A.Point) {X Y : A.Bundle} (a b : X ⟶ᵦ Y)
    (h : Surjective ((-b.obj).desc a.obj)) :
    Surjective ((-P.map b).desc (P.map a)) := by
  have hs : Surjective (P.map (row a b)) :=
    P.map_surjective (by rw [row_obj]; exact h)
  rw [row,P.map_add,P.map_comp,P.map_comp,P.map_neg] at hs
  rintro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨(P.map (X.fst X) x, P.map (X.snd X) x), rfl⟩

private theorem climbCore {X Y L M : A.Bundle}
    (col : L ⟶ᵦ M) (row : M ⟶ᵦ Y) (hshort : col.obj.Short row.obj) (t : M ⟶ᵦ X)
    {B : X.DCut} (hB : X.DGood B)
    (hker : B ≤ (t.fiber ∘ₒ col.fiber).dker)
    (hdis : Disjoint B t.fiber.dker) :
    ∃ D, Y.DGood D ∧ len D = len B ∧ Y.fee D ≤ X.fee B := by
  have hf := col.short_fiber hshort
  have hr : t.fiber.dmap B ≤ row.fiber.drange := by
    rw [← show col.fiber.dker = row.fiber.drange from congrArg OrderDual.toDual hf.exact,
      Hom.dmap_le_iff_le_dcomap, Hom.dker, ← Hom.comp_dcomap]
    exact hker
  let D := row.fiber.dcomap (t.fiber.dmap B)
  have hd : Y.DGood D := (hB.dmap t).dcomap row
  have e : row.fiber.dmap D = t.fiber.dmap B :=
    (row.fiber.dmap_dcomap _).trans (inf_eq_right.mpr hr)
  refine ⟨D,hd,?_,?_⟩
  · rw [← Hom.len_dmap_of_injective (Hom.injective_dapply.mpr hf.surjective) D, e,
      t.fiber.len_dmap, gap, hdis.eq_bot, DCut.len_bot, sub_zero]
  · rw [← row.fee_dmap hshort.surjective hd, e]
    have := t.fee_add_dmap_le hB
    rwa [hdis.eq_bot, X.fee_bot, zero_add] at this

/-- Pull a non-collapsing image up the marker sequence. -/
public theorem climb [A.Tensor] {X Y L M : A.Bundle} {W : A.G.Obj}
    (a b : L ⟶ᵦ M) (a' b' : M ⟶ᵦ Y)
    (hshort : (a.obj.prod b.obj).Short ((-b'.obj).desc a'.obj))
    {Ω : Amb} {c : A.Coord Ω} {cost : Lit.Budget Ω}
    {t₀ t₁ : M.fiber ⟶ₒ X.fiber}
    (ht₀ : M.Integral (c.tw cost X) t₀) (ht₁ : M.Integral (c.tw cost X) t₁)
    {u : W ⟶ₒ X.fiber} {r : L.fiber ⟶ₒ W}
    (he : t₀ ∘ₒ b.fiber - t₁ ∘ₒ a.fiber = u ∘ₒ r)
    (hdis : Disjoint u.dker ((-t₁).desc t₀).dker)
    {B : X.DCut} (hB : X.DGood B) (hu : B ≤ u.dker) :
    ∃ D, Y.DGood D ∧ len D = len B ∧ Y.fee D ≤ cost.degree * len B + X.fee B := by
  rw [← c.fee_tw cost X hB]
  apply climbCore (a.prod b) (row a' b') _ (row ht₀.lift ht₁.lift)
    ((c.dgood_tw cost X _).mpr hB)
  · rw [row_fiber, AC.Bundle.Integral.lift_fiber, AC.Bundle.Integral.lift_fiber,
      AC.Bundle.Hom.prod_fiber, Hom.desc_prod, Hom.neg_comp, add_comm, ← sub_eq_add_neg, he,
      Hom.dker, Hom.comp_dcomap]
    exact hu.trans (u.dker_le_dcomap _)
  · rw [row_fiber, AC.Bundle.Integral.lift_fiber, AC.Bundle.Integral.lift_fiber]
    exact hdis.mono_left hu
  · rwa [row_obj, AC.Bundle.Hom.prod_obj]

end OAI.NumberTheory.BSD.C15.Independent
