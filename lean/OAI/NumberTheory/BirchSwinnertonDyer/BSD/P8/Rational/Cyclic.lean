module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepFinite
public import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open BSD.Common _root_.Representation Representation
open scoped RepNotation

section character
variable {G : Type} [Group G] [Finite G] {d : ℕ}

theorem character_cycle (ψ : G →* ℂ) (hψ : Function.Injective ψ)
    (hd : Nat.card G = d) (j : Fin d) (g : G) :
    ((leftRegular ℂ G).tprod (line (ψ ^ j.val))).character g -
      (line (ψ ^ j.val)).character g =
        ∑ i : {i : Fin d // i ≠ j}, (line (ψ ^ i.val.val)).character g := by
  classical
  subst d
  rw [sub_eq_iff_eq_add, add_comm,
    ← Fintype.sum_eq_add_sum_subtype_ne (fun i => (line (ψ ^ i.val)).character g) j,
    char_tensor, Pi.mul_apply, character_leftRegular]
  simp only [character_line, MonoidHom.pow_apply]
  split
  · next h => simp [h]
  · next h =>
    have hne : ψ g ≠ 1 := fun e => h (hψ (by simp [e]))
    rw [Fin.sum_univ_eq_sum_range (fun i => ψ g ^ i), geom_sum_eq hne,
      zero_mul, ← map_pow, pow_card_eq_one']
    simp

end character

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
