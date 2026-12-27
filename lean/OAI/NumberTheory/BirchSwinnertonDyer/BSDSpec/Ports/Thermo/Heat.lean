module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Calibration

/-!
# Heating with prices

Extra requirement to control the integral comparison of arch reels.

For this requirement, heat at base by one root arch raise exactly covering desired
negative depth, as in Calibration. Also fix the other pin raises: large, at 2-adic place;
constant on leaves and making root width exactly window length. This simple dose suffices
for the quantitative rigidity argument, using controlled prices for heating columns
and splits.

Leaf raises are fixed before asking for arbitrarily long windows and price control.
Columns and rows both pay for log scale (`r`) and log window size (`lg n`);
columns pay also for width relative to scale. (Here "scale" is `exp r`.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Thermo

set_option autoImplicit false

open Laurent

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
  {M : Menu} {S : Finset Nat.Primes}
  (N : Lookout L) (s : Scene M S)

/-- Prescribed raises to heat window [-n,n) with leaf raise height m. -/
def Dose (v : s.W.V) (a : Shape N.I) (m n : ℤ) (d : Chart N.w N.I) : Prop :=
  ∀ i : N.I, d.val i =
    if i.val = a.root then
      N.base.val i + (n : ℝ) • s.W.pin s.arch ⊤ + ((n : ℝ) - N.b) • s.W.pin v ⊤
    else if i.val ∈ a.face then N.base.val i + (m : ℝ) • s.W.pin v ⊤
    else N.base.val i

/-- Pointwise form of `Board.Weigh` with weight zero and exponent q. -/
def Soft (q : ℕ) (u : ℝ) {B : Board L ℝ} {X Y : Grain B} (f : X.Map Y) : Prop :=
  ∀ h : ℝ, 1 ≤ h →
    B.cost f.arch (0 + (2 + (|u| + h))^q) ≤ ENNReal.ofReal (Real.exp (-h))

variable {N s} {A : Chronicle N.rig s.W} {stock : Inventory M S C D s.W.V}

def Entry.Seasoned (f : Entry N s A stock) : Prop :=
  ∀ X a ha v, s.range v ⟨2, Nat.prime_two⟩ →
  ∃ m₀ : ℤ, ∀ m ≥ m₀, ∃ n₀ : ℤ, ∃ q q' : ℕ, ∀ n ≥ n₀, ∀ d,
    Dose N s v (N.shape a ha) m n d → ∀ le : N.base ≤ d,
  ∀ r,
    let R := stock.L X a r s.arch
    ∃ H, Lit N s A (N.shape a ha) (M.systemOf X) R (f.enter X a ha r s.arch) (-n) n d le H ∧
      (∀ i j, R.d j ∈ Set.Ico (-n) n →
        Soft q (|r| + lg n) (H.row i j)) ∧
      (∀ i j, R.d j ∈ Set.Ico (-n) n →
        Soft q' (|r| + lg n + 2 * n / Real.exp r) (H.column i j))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Thermo
