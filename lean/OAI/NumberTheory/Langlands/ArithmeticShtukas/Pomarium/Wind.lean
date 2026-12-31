module

public import OAI.ArithmeticGeometry.Langlands.Slot
public import OAI.NumberTheory.Langlands.Price.MapBounded
import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle
import OAI.NumberTheory.Langlands.MassBasic

/-! # Phase displacement for a contact edge -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open CategoryTheory UpperHalfPlane

/-- Lower phase transport with shifted source price at every height;
and an upper estimate at some height and every center. -/
@[expose] def Wind {C : TriCat.{0}} (P : ℍ → Price C) (T : C → C) : Prop :=
  (∃ d : ℝ, 0 < d ∧
    ∀ z w : ℍ, w.im = z.im → z.re = w.re + d →
      ∀ p X, (P w).Ge p X → (P z).Ge p (T X)) ∧
  ∃ y : ℝ, 0 < y ∧ ∀ z : ℍ, z.im = y →
    ∃ w, ∀ p X, (P w).Low p X → (P z).Low (p + 1/8) (T X)

namespace Wind

open ArithmeticGeometry.Langlands

variable {R : Type} {r : R → ℝ}
  {S : Slot r} {d : ℕ} {b : Slot.Table}
  {T : S.Act ⥤ S.Act}

lemma lower (h : Wind S.P T.obj) (box : S.Boxes d b)
    (cost : ∀ z w, (S.P w).MapBounded (S.P z) T)
    {t : R} {x η : ℝ} (ht : x ≤ r t) (hη : 0 < η) :
    ∃ (w : ℍ) (D : ℝ), -w.re = x ∧ w.im < η ∧ 0 < D ∧
      (∀ p A, (S.P w).Ge p A → S.Q.Ge (p - 1/3) ((S.Γ t).obj (T.obj A))) ∧
      ∀ A, S.Q.mass ((S.Γ t).obj (T.obj A)) ≤ D * (S.P w).mass A := by
  obtain ⟨a,ha,go⟩ := h.1
  have small : (0 : ℝ) < 1/3 := by norm_num
  have hr := Slot.reach_pos d small
  obtain ⟨y, hy, hlt⟩ := exists_between (lt_min hη (div_pos ha hr))
  let z : ℍ := ⟨⟨-x + a, y⟩, hy⟩
  let w : ℍ := ⟨⟨-x, y⟩, hy⟩
  obtain ⟨K, mk⟩ := (cost z w).mass
  obtain ⟨C, hc, ev⟩ := box.eval_cost z t
  refine ⟨w, C * (max K 1), neg_neg x, (lt_min_iff.mp hlt).1, by positivity, ?_, ?_⟩
  · intro p A ha
    have small' : d * Slot.angle z (r t) < 1/3 := by
      apply Slot.angle_small small
      exact ((lt_div_iff₀' hr).mp (lt_min_iff.mp hlt).2).le.trans (by
        change a ≤ r t + (-x+a)
        linarith only [ht])
    exact fun q hq => box.eval_ge t (go z w rfl rfl p A ha) (by linarith only [small', hq])
  · intro A
    rw [mul_assoc]
    exact (ev _).trans (mul_le_mul_of_nonneg_left ((mk A).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ((S.P w).mass_nonneg _))) hc.le)

lemma upper (h : Wind S.P T.obj) (box : S.Boxes d b)
    (t : R) :
    ∃ w, ∀ p A, (S.P w).Low p A → S.Q.Low (p + 1/3) ((S.Γ t).obj (T.obj A)) := by
  obtain ⟨y, hy, go⟩ := h.2
  let z : ℍ := ⟨⟨-r t - Slot.reach d (1/8) * y, y⟩, hy⟩
  have small : d * (1 - Slot.angle z (r t)) < 1/8 := by
    apply Slot.complement_small (by norm_num)
    change _ * y ≤ -(r t + (-r t - Slot.reach d (1/8) * y))
    exact le_of_eq (by ring)
  obtain ⟨w, rise⟩ := go z rfl
  refine ⟨w, fun p A ha => ?_⟩
  exact S.Q.low_mono (box.eval_low t (rise p A ha)) (by linarith only [small])

end Wind
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
