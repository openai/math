module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Offer
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler

/-!
# Full-value tag specialization of Kiosk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable (C : Pre O K s)

/-- Additive generation up to supply by individually displayed coupons. -/
def Reach (G : C.V → ℝ → Prop) :=
  ∀ P : C.V → Prop, P 0 → (∀ x y, P x → P y → P (x+y)) →
    (∀ x y, C.bill x ≤ C.bill y → P y → P x) →
    (∀ x a, G x a → P x) → ∀ x, P x

structure Stall (p : Finset I) (w : ℝ) (G : C.V → ℝ → Prop) : Prop
    extends Display C p w G where
  ne : p.Nonempty
  one : G C.u 1
  times {x y a b} : G x a → G y b →
    ∃ z, G z (a*b) ∧ C.bill z = C.bill x * C.bill y
  reach : Reach C G
  compare {m n : ℕ} {x : Fin m → C.V} {y : Fin n → C.V} {a b} :
    (∀ i, G (x i) (a i)) → (∀ i, G (y i) (b i)) →
    C.Supply s (∑ i : Fin m, C.tag p i (x i)) (∑ i : Fin n, C.tag p i (y i)) →
    softs w b ≤ softs w a

variable {C} {p : Finset I} {w : ℝ} {G : C.V → ℝ → Prop}

theorem Stall.charge (L : Stall C p w G) (api : KioskAPI) :
    ∃ h : Charge C, h.width p = w ∧ ∀ x a, G x a → h.h x = a := by
  have : Finite s := L.full ▸ inferInstanceAs (Finite (p : Set I))
  let D := L.toDisplay
  have times {x y a b} (f : G x a) (g : G y b) :
      ∃ z, G z (a*b) ∧ C.Supply s z (C.t x y) := by
    obtain ⟨z, h, e⟩ := L.times f g
    exact ⟨z, h, Pre.bill_le_iff.mp (by rw [e, C.bill_t])⟩
  have B := D.book times
  let keep x := Lot w (listAt C G) (C.bill x)
  have one : keep C.u 1 := Lot.single (listed C L.one)
  have K : Kiosk C p w G keep := by
    refine ⟨D.full, L.ne, D.width, D.nn, times, ?_, one, ?_, ?_, ?_⟩
    · simp_rw [D.offer]
      refine L.reach _ ?_ ?_ ?_ ?_
      · rw [C.bill_zero]
        exact ⟨_, Sale.zero⟩
      · rintro x y ⟨_, h⟩ ⟨_, k⟩
        exact ⟨_, (B.plus h k).drop (C.bill_add_le x y)⟩
      · rintro x y l ⟨_, h⟩
        exact ⟨_, Sale.drop l h⟩
      · exact fun x a h => ⟨_, Sale.single (listed C h)⟩
    · intro x y a b h k
      refine ⟨C.t x y, ?_, Pre.bill_le_iff.mp le_rfl⟩
      unfold keep
      rw [C.bill_t]
      refine D.stock.mul ?_ h k
      rintro _ _ _ _ ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
      obtain ⟨z, l, e⟩ := L.times f g
      exact Lot.single ⟨z, l, e⟩
    · exact fun h => D.offer.mpr (Lot.sale h)
    · rintro y _ _ h ⟨m, x, a, f, l, rfl⟩
      obtain ⟨n, t, b, g, e, rfl⟩ := D.flatten h
      exact L.compare f g (Pre.bill_le_iff.mp (by rw [D.tags t, e]; exact l.bill_le))
  obtain ⟨h, _, exactly⟩ := api C K
  refine ⟨h, h.width_eq p w (exactly _ _ ?_), fun x a g =>
    exactly x a (.single (listed C g))⟩
  unfold keep
  rw [C.bill_pair D.full]
  exact .plus one one

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
