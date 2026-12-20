module

public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Kinds
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

open Filter Topology

/-- Active X/Y columns for evaluations. -/
abbrev Active (k : Kinds) (c : Bool) (x : QCol ℕ) : Prop :=
  x.Graded (fun _ => qReal) k (fun _ => c)

/-- Orthogonality condition for higher moments. -/
structure Orth (k : Kinds) (p : Pairs) (n : ℕ) {m : ℕ}
    (c : Fin m → Bool) (x : Fin m → QCol ℕ) : Prop where
  active (i) : Active k (c i) (x i)
  eq_zero (i j) : c i = false → c j = true →
    (x i).adj * p.pairing n * x j = 0

/-- Shift moments bounded, per stage eventually. -/
structure Bounds (k : Kinds) (p : Pairs) (n : ℕ)
    (M : ℕ → ℝ) (l : Filter ℕ)
    (D : ℕ → Deck) (g : (i : ℕ) → (D i).α → HMat ℕ) : Prop where
  valid (i a) : k.Valid (p.axes n) true (g i a)
  moment (j r s : ℕ) : ∀ᶠ i in l,
    (D i).avg (fun a => ‖g i a r s‖ ^ j) ≤ M j

/-- Moment input: two finite laws along the limit filter. -/
structure Input (k : Kinds) (p : Pairs) (n : ℕ)
    (β : ℝ) (M : ℕ → ℝ) (l : Filter ℕ)
    (D E : ℕ → Deck)
    (g : (i : ℕ) → (D i).α → HMat ℕ)
    (h : (i : ℕ) → (E i).α → HMat ℕ) : Prop where
  lane : Bounds k p n M l D g
  step : Bounds k p n M l E h
  orth {m} (c : Fin m → Bool) (x : Fin m → QCol ℕ) :
    Orth k p n c x →
    Tendsto (fun i ↦
      (E i).avg (fun a ↦ ∏ j, (h i a).quad (x j)) -
      (D i).avg (fun a ↦ ∏ j, (g i a).quad (x j))) l (𝓝 0)
  mixed (x y : QCol ℕ) :
    Active k false x → Active k true y →
    Tendsto (fun i ↦
      (E i).avg (fun a ↦ (h i a).quad x * (h i a).quad y) -
      (D i).avg (fun a ↦ (g i a).quad x * (g i a).quad y))
      l (𝓝 (β * ((x.adj * p.pairing n * y).tr) ^ 2))

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
