module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Add

/-!
# Binary geodesic hull
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P2
namespace BSD.FullSha.Terminal

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Obtained from seeds satisfying p by repeated binary
interpolation (no topological closure). -/
inductive Hull (p : SimpleScore L → Prop) : SimpleScore L → Prop
  | leaf {x} (h : p x) : Hull p x
  | branch {x y a b} (hx : Hull p x) (hy : Hull p y)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
      Hull p (x.scale a + y.scale b)

namespace Hull

variable {p q : SimpleScore L → Prop} {x : SimpleScore L}

theorem bind (hx : Hull p x) (pq : ∀ y, p y → Hull q y) : Hull q x := by
  induction hx with
  | leaf h => exact pq _ h
  | branch _ _ ha hb hab u v => exact .branch u v ha hb hab

theorem mono (hx : Hull p x) (pq : ∀ y, p y → q y) : Hull q x :=
  hx.bind fun y h => .leaf (pq y h)

/-- To show a property for elements of the hull, may assume both
coefficients at each interpolation are positive. -/
theorem pos (hx : Hull p x)
    (leaf : ∀ y, p y → q y)
    (branch : ∀ y z a b, Hull p y → Hull p z → 0 < a → 0 < b → a+b=1 →
      q y → q z → q (y.scale a + z.scale b)) :
    q x := by
  induction hx with
  | leaf h => exact leaf _ h
  | branch hy hz ha hb hab u v =>
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab]
    rcases hb.eq_or_lt with rfl | hb
    · rw [add_zero] at hab
      simpa [hab]
    exact branch _ _ _ _ hy hz ha hb hab u v

lemma lower (hx : Hull p x) (c : ℝ)
    (leaf : ∀ y, p y → SimpleScore.const c ≤ y) : SimpleScore.const c ≤ x := by
  induction hx with
  | leaf h => exact leaf _ h
  | @branch _ _ a b _ _ ha hb hab u v =>
    have := SimpleScore.add_mono (SimpleScore.scale_mono a u) (SimpleScore.scale_mono b v)
    rwa [SimpleScore.scale_const ha, SimpleScore.scale_const hb, SimpleScore.const_add_const,
      ← add_mul, hab, one_mul] at this

lemma upper (hx : Hull p x) (c : ℝ)
    (leaf : ∀ y, p y → y ≤ SimpleScore.const c) : x ≤ SimpleScore.const c := by
  induction hx with
  | leaf h => exact leaf _ h
  | @branch _ _ a b _ _ ha hb hab u v =>
    have := SimpleScore.add_mono (SimpleScore.scale_mono a u) (SimpleScore.scale_mono b v)
    rwa [SimpleScore.scale_const ha, SimpleScore.scale_const hb, SimpleScore.const_add_const,
      ← add_mul, hab, one_mul] at this

end Hull
end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
