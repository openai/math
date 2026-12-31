module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize

/-!
# Cardinality bookkeeping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Cardinal

theorem smallSigma {κ : Cardinal.{0}} (hi : ℵ₀ ≤ κ)
    {α : Type} {β : α → Type} (ha : #α ≤ κ) (hb : ∀ i, #(β i) ≤ κ) :
    #(Sigma β) ≤ κ := by
  rw [mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : α => κ) := sum_le_sum _ _ hb
    _ = #α * κ := by simp
    _ ≤ κ * κ := mul_le_mul_left ha κ
    _ = κ := mul_eq_self hi

theorem smallSb {C : Ac.{0}} [Abel C] {κ} (hi : ℵ₀ ≤ κ) (h : C.SizeLE κ) (X : C) :
    #(Sb X) ≤ κ := by
  let f (p : Σ Y, Mor Y X) := p.2.range
  refine le_trans (mk_le_of_surjective (f := f) ?_)
    (smallSigma hi h.obj (fun Y => h.mor Y X))
  intro c
  exact ⟨⟨_,c.incl⟩,c.range_incl⟩

theorem smallIso {C : Ac.{0}} {κ} (h : C.SizeLE κ) (X Y : C) : #(IsoA X Y) ≤ κ :=
  (mk_le_of_injective (f := IsoA.hom) (fun _ _ => IsoA.ext)).trans (h.mor X Y)

theorem smallPi {α : Type} {β : α → Type} {κ} (hb : ∀ i, #(β i) ≤ κ) :
    #(∀ i, β i) ≤ κ ^ #α := by
  rw [mk_pi]
  calc
    _ ≤ Cardinal.prod (fun _ : α => κ) := prod_le_prod _ _ hb
    _ = _ := by simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
