module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer
public import OAI.NumberTheory.BSD.RADCOM.C14.Returns
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bracket
public import OAI.NumberTheory.BSD.RADCOM.LogPrime

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult Filter

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

/-- Local bracket kernel in the two-marker system. -/
def brCut (v : W.Place) (b : ℝ) (x y : Post a) (A B : HMat ℕ)
    (d : Coord) (q : ℕ) (r : ℚ) : W.C.Back.Cut :=
  (M.redShort v b (x.fr ⊔ y.fr) (A+B) (d.brWidth x.z y.z q r)
    (d.bracket T.E x.z y.z q r)).ker

/-- The bracket used for comparison at q. -/
abbrev cmpCut (v : W.Place) (b : ℝ) (c : ℚ) (x y : Post a)
    (n : ℚ) (d : Coord) (q : ℕ) :=
  M.brCut v b x y (n • x.ray c) ((q * n) • y.ray c) d q (0.03 * n)

variable [W.Here]

def Hit (c : ℚ) (x y : Post a)
    (n : ℚ) (q : Nat.Primes) (b : ℝ)
    (X Y : W.G.Back.Cut) (d : Coord) : Prop :=
  let v := W.place (some q)
  let S := v.bar b (M.host c x n) X ⊛ v.bar b (M.host c y (q.val * n)) Y
  0.0001 * W.bmass S ≤ W.bmass (S ⊓ M.cmpCut v b c x y n d q.val)

/-- Comparison for the given two posts, for all low widths. -/
def Comparable (v : W.Place) (R : ℝ) (c : ℚ) (x y : Post a) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 0.0001 ∧
    ∀ᶠ (q : Nat.Primes) in cofinite, ∀ X Y : W.G.Back.Cut,
      M.Admissible v R c x n X → M.Admissible v R c y (q.val * (n : ℚ)) Y →
      ∀ d, M.Hit c x y n q (ρ * logPrime q) X Y d

end OAI.NumberTheory.BSD.RADCOM.Mix
