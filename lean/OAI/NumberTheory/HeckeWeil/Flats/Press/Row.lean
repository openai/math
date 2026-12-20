module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Page

/-! An integral tensor network on a row. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

/-- Gate at a position; takes socket data (`J → ℕ`) and cable end data. -/
structure Gate (D J : Type) where
  w : Port D → ℕ
  sign : (J → ℕ) → (Port D → ℕ) → ℤ

/-- Network of gates, with underlying fabric `Row.web`. -/
structure Row (D B X J : Type) where
  graph : Frame D B X
  gate : B × X → Gate D J

variable {D B X J : Type}

/-- Ternary gate entries. -/
def Gate.Small (g : Gate D J) : Prop := ∀ e x, |g.sign e x| ≤ 1

/-- Cable index (source and direction). -/
@[oom_inline] abbrev Cable (D B X : Type) := (B × X) × D

/-- From global cable data to incident cable data. -/
def Frame.feed [AddCommGroup X] (g : Frame D B X)
    (x : Cable D B X → ℕ) (z : B × X) : Port D → ℕ
  | (d, false) => x (z, d)
  | (d, true) => x (g.send (d, true) z, d)

namespace Row

variable (r : Row D B X J)

/-- Underlying wiring with widths. -/
def web : Fabric D B X := ⟨r.graph, fun z => (r.gate z).w⟩

/-- Cable width (source mark). -/
def width (p : Cable D B X) := r.web.w p.1 (p.2, false)

/-- Ternary entries. -/
def Small : Prop := ∀ z, (r.gate z).Small

variable [Fintype D] [Fintype B] [Fintype X]

/-- All assignments to cables. -/
def input := page r.width

lemma card_input : #(r.input) = 2 ^ r.web.W := by
  rw [input, card_page, Fintype.sum_prod_type]; rfl

variable [AddCommGroup X]

/-- Contraction value on exterior data: product of gates summed over cable assignments. -/
def eval (e : B × X → J → ℕ) : ℤ :=
  ∑ x ∈ r.input, ∏ z, (r.gate z).sign (e z) (r.graph.feed x z)

lemma feed_ok (good : r.web.Good) {x} (hx : x ∈ r.input) (z p) :
    r.graph.feed x z p < 2 ^ (r.gate z).w p := by
  rcases p with ⟨d, _ | _⟩
  · exact mem_page.mp hx (z, d)
  · change _ < 2 ^ r.web.w z _
    rw [good.2]
    exact mem_page.mp hx (r.graph.send (d, true) z, d)

lemma abs_eval_le (h : r.Small) (e) : |r.eval e| ≤ 2 ^ r.web.W := calc
  _ ≤ ∑ _x ∈ r.input, (∏ _ : B × X, (1 : ℤ)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun x _ => ?_
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun z _ => h z ..)
  _ = _ := by simp [r.card_input]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Row
