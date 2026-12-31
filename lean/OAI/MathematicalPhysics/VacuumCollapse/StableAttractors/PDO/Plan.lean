module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Terms
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Symbol estimates

A common language for:

* ordinary smooth symbol calculus uniform in parameters (V A3.2);
* symbols depending on K, with derivative scales depending on K (Conv.2);
* symbols also needed at unrestricted frequencies (think Outer, EUltra).

All uniform assertions are expressed by testing sequences.
This makes estimates through an arbitrarily large but fixed number of derivatives
particularly easy to manipulate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

@[expose] public section
noncomputable section

open Torus

/-- Spatial/frequency derivative exponents and a lower bound on the pair gain. -/
structure Rates (d : ℕ) where
  δ : Fin d → ℝ
  ρ : Fin d → ℝ
  gain : ℝ
  delta_nn (i) : 0 ≤ δ i
  rho_le (i) : ρ i ≤ 1
  gain_pos : 0 < gain
  gain_le (i) : gain ≤ ρ i - δ i

/-- A symbol calculus with fixed gain.
`R` shifts the inhomogeneous frequency weight.
Gauge `ordinary` means true big-O, `K.g` allows K-subpower losses. -/
structure Plan (d : ℕ) extends Rates d where
  g : Gauge
  R : ℋ ℝ
  one_le_R : Ev (1 ≤ R)

variable {d : ℕ}

/-- Isotropic rates, with full gain. -/
def Rates.iso (ρ δ : ℝ) (h₁ : 0 ≤ δ) (h₂ : δ < ρ) (h₃ : ρ ≤ 1) : Rates d where
  δ _ := δ
  ρ _ := ρ
  gain := ρ - δ
  delta_nn _ := h₁
  rho_le _ := h₃
  gain_pos := sub_pos.mpr h₂
  gain_le _ := le_rfl

/-- Ordinary gauge, unit frequency floor. -/
def Rates.ord (r : Rates d) : Plan d where
  toRates := r
  g := ordinary
  R := 1
  one_le_R := Ev.all le_rfl

/-- Derivative letters, as for `pd`. -/
abbrev Letter (d : ℕ) := Fin d ⊕ Fin d

/-- Order change per derivative. -/
def Rates.cost (r : Rates d) : Letter d → ℝ :=
  Sum.elim r.δ fun i => -r.ρ i

/-- Total order change for a derivative word. -/
def Rates.deg (r : Rates d) (w : List (Letter d)) : ℝ :=
  (w.map r.cost).sum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Plan

variable (P : Plan d)

def atRates (r : Rates d) : Plan d :=
  ⟨r, P.g, P.R, P.one_le_R⟩

/-- Frequency magnitude with floor R. -/
def L [Cur] (ξ : X d) : ℝ := brR P.R ξ

/-- Multiplicative cost per derivative. -/
def cap [Cur] (ξ : X d) (i : Letter d) : ℝ := P.L ξ ^ P.cost i

/-- Symbol class. Order `m`, amplitude `s` (absolute value). The derivative of word `w` has
order `m + P.deg w`.

By default, `P.S m s a` asserts the estimates at all fixed orders.
Representatives need not be smooth: each fixed derivative must exist and obey the symbol
estimates eventually. Thus identities of symbols or operators asserted as consequences
of symbol bounds typically also hold eventually.

The optional argument `k` is for through-order-`k` (rough) estimates.
-/
structure S (m : ℝ) (s : ℋ ℝ) (a : ℋ (Symb d E)) (k : ℕ∞ := ⊤) : Prop where
  per : Ev (∀ ξ, Per fun x => a (x, ξ))
  jet (z : ℋ (X d × X d)) : P.g.Sym k a z (P.cap z.2) (s * P.L z.2 ^ m)

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
