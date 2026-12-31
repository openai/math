module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room

/-!
# Gauge theorem ABI
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  (C : Pre O K s)

def softs {α : Type} [Fintype α] (w : ℝ) (c : α → ℝ) : ℝ :=
  if w = 0 then
    if h : (Finset.univ : Finset α).Nonempty then Finset.univ.sup' h c else 0
  else (∑ i, (c i) ^ w⁻¹) ^ w

/-- An offer of full tags, supplying x. -/
def Offers (p : Finset I) (w : ℝ) (Show : C.V → ℝ → Prop) (x : C.V) (t : ℝ) : Prop :=
  ∃ (n : ℕ) (v : Fin n → C.V) (c : Fin n → ℝ), (∀ i, Show (v i) (c i)) ∧
    C.Supply s (∑ i : Fin n, C.tag p i (v i)) x ∧ t = softs w c

/-- Gauge market with nonnegative prices on generators. Require
products of generators can be supplied at product cost (up to local
restriction); protected targets attainable at stated cost and forming
a monoid (up to restriction). -/
structure Kiosk (p : Finset I) (w : ℝ) (Show Keep : C.V → ℝ → Prop) : Prop where
  full : (↑p : Set I) = s
  active : p.Nonempty
  width : 0 ≤ w
  nn {x a} : Show x a → 0 ≤ a
  times {x y a b} : Show x a → Show y b →
    ∃ z, Show z (a*b) ∧ C.Supply s z (C.t x y)
  cover (x) : ∃ a, Offers C p w Show x a
  unit : Keep C.u 1
  join {x y a b} : Keep x a → Keep y b →
    ∃ z, Keep z (a*b) ∧ C.Supply s (C.t x y) z
  upper {x a} : Keep x a → Offers C p w Show x a
  lower {x a b} : Keep x a → Offers C p w Show x b → a ≤ b

def KioskAPI : Prop :=
  ∀ {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
    (C : Pre O K s) {p w} {Show Keep : C.V → ℝ → Prop},
    Kiosk C p w Show Keep → ∃ h : Charge C,
      (∀ x a, Show x a → h.h x ≤ a) ∧
      (∀ x a, Keep x a → h.h x = a)

end OAI.NumberTheory.Langlands.BlochKato.Price
