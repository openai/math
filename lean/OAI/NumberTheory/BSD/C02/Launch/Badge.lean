module

public import OAI.NumberTheory.BSD.C02.Launch.Defs

/-!
# Basic degree consequences of realization
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Launch.Badge
open HeckeWeil AR G

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : AC} [A.Tensor]
variable {Λ : ℝ} {place : P → A.Place} {B : A.Bundle}
variable {a : S.F} {p : Pixel S a B.fiber}
variable (b : Badge Λ place B p)
include b

public theorem good_iff (hΛ : 0 < Λ) (x : Obj (S.X a)) :
    B.Good (p x) ↔ S.h (ind x) ≠ ⊤ := by
  rw [← B.deg_ne_bot, b.deg, Ne, negTop_eq_bot]
  by_cases hx : S.h (ind x) = ⊤
  · rw [hx, WithTop.mul_top]
    simpa using (show Λ ≠ 0 ∧ B.rank ≠ 0 from ⟨hΛ.ne', p.pos.ne'⟩)
  · exact iff_of_true (WithTop.mul_ne_top WithTop.coe_ne_top hx) hx

public theorem price {x : Obj (S.X a)} {c : ℝ} (hx : S.h (ind x) = ↑c) :
    B.price (p x) = -(Λ * B.rank * c) := by
  have e := b.deg x
  rw [hx, ← WithTop.coe_mul, negTop_coe] at e
  rw [B.deg_eq ((B.deg_ne_bot _).mp (e.symm ▸ WithBot.coe_ne_bot))] at e
  exact WithBot.coe_eq_coe.mp e

public theorem le_deg (hΛ : 0 < Λ) {x : Obj (S.X a)} {c : ℝ}
    (hx : S.h (ind x) ≤ ↑c) :
    ↑(-(Λ * B.rank * c)) ≤ B.deg (p x) := by
  rw [b.deg, le_negTop, negBot_coe, neg_neg]
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ((hx.trans_lt (WithTop.coe_lt_top _)).ne)
  rw [← ht, ← WithTop.coe_mul, WithTop.coe_le_coe]
  exact mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.mp (ht.trans_le hx))
    (mul_pos hΛ p.pos).le

end OAI.NumberTheory.BSD.C02.Launch.Badge
