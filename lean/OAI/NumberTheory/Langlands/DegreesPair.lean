module

public import OAI.NumberTheory.Langlands.Concave
import Mathlib.Tactic.Linarith

/-!
# A pair of degrees

Separate axes, mixed degree and proximal surplus. For Paper 9 SW replication R2,
sr-pressure §§19, 23.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [PseudoMetricSpace X]

namespace Concave

/-- Multiply values by a positive constant. -/
def scale (f : Concave X) (a : ℝ) (ha : 0 < a) : Concave X where
  dom := f.dom
  val x := a * f x
  nonempty := f.nonempty
  concave := ⟨f.concave.1, by
    intro x hx y hy t t₁ t₂
    linarith [mul_le_mul_of_nonneg_left (f.concave.2 hx hy t₁ t₂) ha.le]⟩
  isClosed c := by simpa only [div_le_iff₀' ha] using f.isClosed (c / a)

/-- Sum two objectives with a common point of finiteness. -/
def add (f g : Concave X) (h : (f.dom ∩ g.dom).Nonempty) : Concave X where
  dom := f.dom ∩ g.dom
  val x := f x + g x
  nonempty := h
  concave := by
    constructor
    · intro x hx y hy t t₁ t₂
      exact ⟨f.concave.1 hx.1 hy.1 t₁ t₂, g.concave.1 hx.2 hy.2 t₁ t₂⟩
    intro x hx y hy t t₁ t₂
    linarith [f.concave.2 hx.1 hy.1 t₁ t₂, g.concave.2 hx.2 hy.2 t₁ t₂]
  isClosed c := by
    convert isClosed_iInter (fun t => (f.isClosed t).union (g.isClosed (c - t))) using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · rintro ⟨⟨hx, hy⟩, hx'⟩ t
      rcases le_total t (f x) with h | h
      · exact .inl ⟨hx, h⟩
      · exact .inr ⟨hy, by linarith⟩
    intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases h (c - g x - 1) with a | a
      · exact a.1
      linarith [a.2]
    · rcases h (f x + 1) with a | a
      · linarith [a.2]
      exact a.1
    rcases h ((f x + c - g x)/2) with a | a <;> linarith [a.2]

end Concave

/-- A pair of concave functions, finite at a common point. -/
structure DegreePair (X : Type*) [PseudoMetricSpace X] where
  h : Concave X
  v : Concave X
  nonempty : (h.dom ∩ v.dom).Nonempty

namespace DegreePair

variable (D : DegreePair X)

def dom : Set X := D.h.dom ∩ D.v.dom

/-- Totalization to avoid hypotheses on the definition of `mix`. -/
def pos (a : ℝ) : ℝ := if 0 < a then a else 1

theorem pos_pos (a : ℝ) : 0 < pos a := by
  unfold pos
  split <;> [assumption; exact one_pos]

/-- Weighted sum (for positive weights). -/
def mix (a b : ℝ) : Concave X :=
  (D.h.scale (pos a) (pos_pos a)).add (D.v.scale (pos b) (pos_pos b)) D.nonempty

@[simp]
theorem mix_dom (a b : ℝ) : (D.mix a b).dom = D.dom := rfl

theorem mix_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : X) :
    D.mix a b x = a * D.h x + b * D.v x := by
  change pos a * _ + pos b * _ = _
  simp only [pos, ite_eq_left ha, ite_eq_left hb]

@[simp]
theorem mix_one_one (x : X) : D.mix 1 1 x = D.h x + D.v x := by
  rw [D.mix_apply zero_lt_one zero_lt_one, one_mul, one_mul]

/-- Unnormalized surplus `σ_{a,b}`. -/
def surplus (a b : ℝ) (x : X) : ℝ :=
  (D.mix a b).M 1 x - a * D.h.M a x - b * D.v.M b x

/-- Sharp surplus lower bound $χ ab$. -/
def HasReserve (χ : ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → ∀ x, a * b * χ ≤ D.surplus a b x

/-- Uniform quadratic lower bound (typically $A$ nonnegative). -/
def HasError (A : ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → ∀ x, -(A * (a+b)^2) ≤ D.surplus a b x

end DegreePair
end OAI.NumberTheory.Langlands
