module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal.Flip.CoalFlip
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Carried switch when first alphabet at least as large
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Real Function

variable {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]

def Rescue (e : X × Y ≃ X × Y) : Prop :=
  ∃ (Z : Type) (_ : Finite Z) (_ : Nonempty Z) (f : X × Y → Z),
    log (Nat.card Z) ≤ log 4 + (log (Nat.card X) - log (Nat.card Y)) ∧
    ∀ u v, u.2 = v.2 → f u = f v → (e u).1 = (e v).1

lemma fuse (a b : ℕ) (hb : 0 < b) (h : b ≤ a) :
    log (Nat.card (Flip.Fuse a b)) ≤ log 4 + (log a - log b) := by
  have hi : (2*(a/b+1))*b ≤ 4*a := by
    rw [mul_assoc,add_mul,one_mul]
    have := Nat.div_mul_le_self a b
    omega
  have ha : 0 < (a : ℝ) := by exact_mod_cast hb.trans_le h
  have hb : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [← Real.log_div ha.ne' hb.ne', ← Real.log_mul (by norm_num) (by positivity),
    ← mul_div_assoc]
  refine log_le_log (by exact_mod_cast (Nat.card_pos (α := Flip.Fuse a b))) ((le_div_iff₀ hb).mpr ?_)
  simpa [Flip.Fuse] using (show (↑(2*(a/b+1)) : ℝ) * b ≤ 4*a by exact_mod_cast hi)

omit [Nonempty X] in
lemma rescue : ∃ e : X × Y ≃ X × Y, Involutive e ∧
    (Nat.card Y ≤ Nat.card X → Rescue e) := by
  by_cases h : Nat.card Y ≤ Nat.card X
  · let : NeZero (Nat.card Y) := ⟨Nat.card_pos.ne'⟩
    let φ := Finite.equivFin X
    let := Fintype.ofFinite Y
    let ψ : Y ≃ ZMod (Nat.card Y) := Fintype.equivOfCardEq (by simp [Nat.card_eq_fintype_card])
    let g := φ.prodCongr ψ
    let e := fun t => g.symm (Flip.flip h (g t))
    have k : Involutive e := by intro x; simp only [e,Equiv.apply_symm_apply,
      Flip.invol h _,Equiv.symm_apply_apply]
    refine ⟨k.toPerm,k,fun _ =>
      ⟨_,inferInstance,inferInstance,fun x => Flip.carry h (g x),fuse _ _ Nat.card_pos h,?_⟩⟩
    exact fun _ _ e' hf => congrArg φ.symm (Flip.recover h (congrArg ψ e') hf)
  · exact ⟨.refl _,fun _ => rfl,fun k => (h k).elim⟩

end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
