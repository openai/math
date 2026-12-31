module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The finite-stage cap-radius axioms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

variable (E : Point) {V : Type} [AddCommGroup V] [Module E.R V]

/-- Axioms for having a representative of radius ≤ r.

`M`: modulus. `vol`: relative volume. `C`: absolute constant.
Only radii ≥1 matter. Algebraic costs: a fixed factor. Residue covering cost:
a polynomial factor in H and p, after paying entropy proportional to volume/H.
Also need (separately, depending on geometry) estimates at critical cuts.
-/
structure Radius (M : ℕ) (vol C : ℝ) (P : ℝ → Set V) : Prop where
  nonneg : 0 ≤ vol
  one_le : 1 ≤ C
  zero : 0 ∈ P 1
  stable {r : ℝ} (hr : 1 ≤ r) : E.Stable (P r)
  mono {r s : ℝ} (hr : 1 ≤ r) (h : r ≤ s) : P r ⊆ P s
  add {r : ℝ} (hr : 1 ≤ r) {x y : V} : x ∈ P r → y ∈ P r → x + y ∈ P (C * r)
  zsmul {r : ℝ} (hr : 1 ≤ r) (n : ℤ) (hn : n ≠ 0) {x : V} :
    x ∈ P r → n • x ∈ P (C * |(n : ℝ)| * r)
  detect {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : n ∣ M) (h : C * r < n) (x : V) :
    n • x ∈ P r → n • x = 0
  cover {p : ℕ} (hp : p.Prime) (hd : p ∣ M) {H : ℝ} (h : 2 ≤ H) :
    E.h Set.univ {x | ∃ y : V, x - p • y ∈ P ((H * (p : ℝ)) ^ C)} ≤
      ENNReal.ofReal (C * vol * (1 + Real.log M)/H)

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
