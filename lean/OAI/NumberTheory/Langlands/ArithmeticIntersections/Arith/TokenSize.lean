module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize
import Mathlib.Order.Filter.Cocardinal

/-!
# Counting tokens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Cardinal Token

instance : Finite Side :=
  Finite.of_surjective (cond · Side.c Side.g) (by
    rintro (_|_)
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)

variable {R : Arith} {κ : Cardinal.{0}}

theorem sizeLE_of_token (h : #R.Token ≤ κ) : R.SizeLE κ := by
  have side (s : Side) : (s.cat R).SizeLE κ :=
    ⟨(mk_le_of_injective (f := Token.obj s) (by intro _ _ e; cases e; rfl)).trans h,
      fun X Y => (mk_le_of_injective (f := @Token.arr R s X Y)
        (by intro _ _ e; cases e; rfl)).trans h⟩
  exact ⟨side .c, side .g⟩

open Filter in
theorem SizeLE.token (h : R.SizeLE κ) (hi : ℵ₀ ≤ κ) : #R.Token ≤ κ := by
  let l := cocardinal R.Token (isRegular_succ hi)
  have all {α : Type} {p : R.Token → α → Prop} (hα : #α ≤ κ) :
      (∀ a, ∀ᶠ t in l, p t a) → ∀ᶠ t in l, ∀ a, p t a :=
    (eventually_cardinal_forall (Order.lt_succ_iff.mpr hα)).mpr
  have ne t' : ∀ᶠ t in l, t ≠ t' := eventually_cocardinal_ne _
  have iso {C : Ac.{0}} (hc : C.SizeLE κ) (X Y : C) : #(IsoA X Y) ≤ κ :=
    (mk_le_of_injective (f := IsoA.hom) (fun _ _ => IsoA.ext)).trans (hc.mor X Y)
  have both : ∀ᶠ t in l, ∀ s : Side,
        (∀ X, t ≠ .obj s X) ∧
        (∀ X Y f, t ≠ @Token.arr R s X Y f) ∧
        (∀ X Y Z i, t ≠ @Token.mul R s X Y Z i) ∧
        (∀ X i, t ≠ @Token.unit R s X i) := by
    rw [eventually_all]
    intro s
    have hs : (s.cat R).SizeLE κ := match s with
      | .c => h.c
      | .g => h.g
    rw [eventually_and, eventually_and, eventually_and]
    exact ⟨all hs.obj (fun _ => ne _),
      all hs.obj fun _ => all hs.obj fun _ => all (hs.mor ..) fun _ => ne _,
      all hs.obj fun _ => all hs.obj fun _ => all hs.obj fun _ => all (iso hs ..) fun _ => ne _,
      all hs.obj fun _ => all (iso hs ..) fun _ => ne _⟩
  have fiber : ∀ᶠ t in l, ∀ X P i, t ≠ @Token.fiber R X P i :=
    all h.c.obj fun _ => all h.g.obj fun _ => all (iso h.g ..) fun _ => ne _
  have hf : ∀ᶠ _ in l, False := by
    filter_upwards [both, fiber] with t ht hη
    cases t with
    | obj s => exact (ht s).1 _ rfl
    | arr s => exact (ht s).2.1 _ _ _ rfl
    | mul s => exact (ht s).2.2.1 _ _ _ _ rfl
    | unit s => exact (ht s).2.2.2 _ _ rfl
    | fiber => exact hη _ _ _ rfl
  simpa [l, Order.lt_succ_iff] using hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
