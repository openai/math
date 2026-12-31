module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Coil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Dip

/-!
# Pair receipts to letter curves

Using nonnegative integral prices in `Dip`. Parameter `g` matters at zero
height only. Pair self-receipts at zero recover both solo prices.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Real Measurements Filter
open scoped Topology ENNReal
open Cuts

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Finite X]

namespace Cuts

variable {c : LocalScene p N}

structure Paid (c : LocalScene p N) (x : State c.D.data X) (v : ℝ) : Prop where
  center : c.D.record (0,0) id ≤ x
  price : x.val.price = v

lemma Paid.real {x : State c.D.data X} {v : ℝ} (h : Paid c x v) :
    x.val.price.toReal = v := by rw [h.price, EReal.toReal_coe]

lemma Paid.clear {x : State c.D.data X} {v : ℝ} (h : Paid c x v) :
    Clear c x :=
  ⟨h.center, by rw [h.real, h.price]⟩

/-- Pair receipt with total additive base, energy, gap and cutoff. -/
def Slip (c : LocalScene p N) (x y : State c.D.data X) (t e g B : ℝ) : Prop :=
  ∀ H, 0 ≤ H →
    ∃ r : ℝ≥0∞, (both c H x y).val.price = r ∧ Dip H (log (Nat.card X)) t e g B r

lemma castReal {r : ℝ≥0∞} (h : r ≠ ∞) :
    (r : EReal) = (r.toReal : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal h]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

variable {x y : State c.D.data X} {a b t e g B : ℝ}


lemma Slip.zero (h : Slip c x y t e g B) :
    (x ⊔ y).val.price = (((t+g)/2 : ℝ) : EReal) := by
  obtain ⟨r,hr,hd⟩ := h 0 le_rfl
  have h0 : c.D.vertState 0 y = y := State.ext (c.D.vert_zero _)
  rwa [both,h0,castReal hd.finite,hd.zero rfl] at hr

lemma Slip.paid (h : Slip c x x (a+a) e 0 B) (hx : c.D.record (0,0) id ≤ x) :
    Paid c x a :=
  ⟨hx, by simpa only [sup_idem, add_zero, add_self_div_two] using h.zero⟩

lemma Slip.link (h : Slip c x y t e g B) (hx : Paid c x a) (hy : Paid c y b)
    {H} (hH : 0 ≤ H) :
    Link c H x y := by
  obtain ⟨r,hr,hd⟩ := h H hH
  exact ⟨hx.clear, hy.clear, hx.center.trans le_sup_left,
    by rw [hr, castReal hd.finite, EReal.toReal_coe]⟩

end Cuts

namespace Epoch

lemma curve_of_slips (r : Epoch p N) {x y : r.Clip (fun _ => X)}
    {a b e g : ℕ → ℝ} {v B : ℝ}
    (hx : ∀ s, Paid (r.c s) (x s) (a s))
    (hy : ∀ s, Paid (r.c s) (y s) (b s))
    (h : ∀ s, Slip (r.c s) (x s) (y s) (a s + b s) (e s) (g s) B)
    (he : Tendsto e atTop (𝓝 v)) :
    r.Curve (fun _ => 1) x y v where
  link s _ hH := (h s).link (hx s) (hy s) hH.le

  tends J hJ := by
    choose w hw hd using fun s => h s (height J s) (mul_pos (scale_pos _) hJ).le
    have hH : Tendsto (height J) atTop atTop := scale_top.atTop_mul_const hJ
    apply Tendsto.mono_left _ haze_free
    exact (dip_limit (m := fun _ => log (Nat.card X)) (c := fun s => a s+b s) hH he
      (Eventually.of_forall hd)).congr fun s => by
        rw [div_one, bill, hw, castReal (hd s).finite, EReal.toReal_coe, (hx s).real, (hy s).real]

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
