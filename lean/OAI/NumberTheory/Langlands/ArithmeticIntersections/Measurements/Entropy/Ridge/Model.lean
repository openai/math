module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Input estimates for ridge averaging

An interface for applying the analysis of Paper 1
`measurements:sec:I`, `measurements:N:ridge`.
All quantities for a packet are divided by number of lanes
**and** the sector weight `aperture`; tagging rates `a,b` in the axial coordinate;
divide the height and entropy by neither degree nor order.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open Filter
open Real (log exp)

/-- Sector weight `Ω_[l,h](v)`, in slopes `z = r/v`. -/
def aperture (l h : ℝ) : ℝ :=
  (h / Real.sqrt (1 + h ^ 2) - l / Real.sqrt (1 + l ^ 2)) / 2

/-- Admissible indices: sector slope range, order, tag band, box side (exp width). -/
structure Valid (l h : ℝ) (m : ℕ) (a b : ℝ) (N : ℕ) : Prop where
  lower : 1 ≤ l
  sector : l < h
  order : 0 < m
  start : 0 < a
  band : a < b
  side : 0 < N

/-- Normalized entropy and a bound on normalized height. -/
structure Report where
  entropy : ℝ
  height : ℝ
deriving Inhabited

/-- The signature of a predicate for feasible packets. -/
abbrev PackPred := ℝ → ℝ → ℕ → ℝ → ℝ → ℕ → Report → Prop

/-- Restrict packets on a broad sector to the order-`m` problem for
log-coordinate endpoints `x,y` at scale `u`. -/
def broad (pack : PackPred) (l u : ℝ) (m : ℕ) (x y : ℝ) (N : ℕ) :=
  pack l (2*l) m (m * u * exp x) (m * u * exp y) N

/-- Doubling- or tripling-power perturbation, plain or marked.
Uniform in log coordinates; `t` is the number of extra columns. -/
def Perturb (pack : PackPred) (d l u : ℝ) (P r L n t : ℕ) (b A D G : ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, -4 ≤ x → x < y → y ≤ 4 → y-x ≤ 0.61 →
    let low := broad pack l u r (x - exp (-b)) (y + exp (-b)) (P^n)
    let high := broad pack l u (L*r) x y
    let N := P^(L*n+t)
    ∀ ⦃Y Z⦄, low Y → high N Z →
      ∀ ε : ℝ, 0 < ε →
      ∃ (N' : ℕ) (Y' Z' : Report) (loss : ℝ), 0 < N' ∧ N ∣ N' ∧
        log N' ≤ log N + D ∧ (∀ v c : ℝ, ∃ Y₁, low Y₁ ∧
          v * Y₁.height - c * Y₁.entropy ≤ v * Y'.height - c * Y'.entropy) ∧
        high N' Z' ∧ 0 ≤ loss ∧
        Y'.entropy ≤ Y.entropy ∧
        Z.entropy + L * (Y.entropy - Y'.entropy) + loss - A ≤ Z'.entropy ∧
        L * Y.entropy + d * t * log P - A ≤ Z'.entropy ∧
        u * (Z'.height - Z.height) ≤
          L * u * (Y.height - Y'.height) + G * loss + A + ε

/-- Properties used for ridge averaging, for fixed degree `d` and
constant `C` controlling init and charges. `d,C ≥ 1` will be assumed externally. -/
structure Model (d C : ℝ) where
  pack : PackPred
  zero ⦃l h m a b N⦄ (V : Valid l h m a b N) : pack l h m a b N ⟨0, 0⟩
  weaken ⦃l h m a b N⦄ (V : Valid l h m a b N)
    ⦃Y⦄ (hy : pack l h m a b N Y)
    ⦃m' a' b'⦄ (hm₁ : 0 < m') (hm₂ : m' ≤ m) (ha : a ≤ a') (hab : a' < b') (hb : b' ≤ b) :
    pack l h m' a' b' N Y
  ent_nonneg ⦃l h m a b N⦄ (V : Valid l h m a b N)
    ⦃Y⦄ (hy : pack l h m a b N Y) : 0 ≤ Y.entropy
  ent_le ⦃l h m a b N⦄ (V : Valid l h m a b N)
    ⦃Y⦄ (hy : pack l h m a b N Y) : Y.entropy ≤ d * log N
  harvest ⦃l h m a b N⦄ (V : Valid l h m a b N)
    ⦃Y⦄ (hy : pack l h m a b N Y) :
    m * (1/a - 1/b) * Y.entropy / d ≤ Y.height
  exact_ent ⦃l h m a b N⦄ (V : Valid l h m a b N)
    ⦃Y⦄ (hy : pack l h m a b N Y)
    ⦃P : ℕ⦄ (hP : P = 2 ∨ P = 3) (ht : log (b/a) ≤ log P) (hd : P^m ∣ N) :
    Y.entropy ≤ d * log N - m * log (b/a)
  init ⦃l a b N⦄ (V : Valid l (2*l) 1 a b N) (ht : log (b/a) < log 2) :
    ∃ Y, pack l (2*l) 1 a b N Y ∧
      d * log N - log (b/a) ≤ Y.entropy ∧
      Y.height ≤ (1/a - 1/b) * log N + C/a
  join ⦃l h m a b N⦄ (V : Valid l h m a b N)
    ⦃c⦄ (hc : b < c)
    ⦃Y Z⦄ (hy : pack l h m a b N Y) (hz : pack l h m b c N Z)
    ⦃ε : ℝ⦄ (hε : 0 < ε) :
    ∃ X, pack l h m a c N X ∧
      Y.entropy + Z.entropy - d * log (2 * N) ≤ X.entropy ∧
      X.height ≤ Y.height + Z.height + ε
  split ⦃l h m a b N⦄ (V : Valid l h m a b N)
    ⦃X⦄ (hx : pack l h m a b N X)
    ⦃k⦄ (hk : l < k) (hk' : k < h) ⦃ε : ℝ⦄ (hε : 0 < ε) :
    ∃ Y Z, pack l k m a b N Y ∧ pack k h m a b N Z ∧
      (X.entropy - d * log 2) * aperture l h ≤
        Y.entropy * aperture l k + Z.entropy * aperture k h ∧
      Y.height * aperture l k + Z.height * aperture k h ≤ X.height * aperture l h + ε
  shrink ⦃l h m a b N⦄ (V : Valid l h m a b N)
    ⦃N' K B : ℕ⦄ (hn : 0 < N') (hs : N ≤ K * B)
    ⦃Y Z⦄ (hy : pack l h m a b N Y) (hz : pack l h m a b N' Z)
    ⦃ε : ℝ⦄ (hε : 0 < ε) :
    ∃ Y' Z', pack l h m a b K Y' ∧ pack l h m a b (N+B*N') Z' ∧
      Y.entropy + Z.entropy ≤ Y'.entropy + Z'.entropy ∧
      Y'.height + Z'.height ≤ Y.height + Z.height + ε
  plain ⦃l u b : ℝ⦄ (hl : 1 ≤ l) (hu : 0 < u) (hb : 100 ≤ b)
    ⦃P r j n : ℕ⦄ (hP : P = 2 ∨ P = 3) (hr : 0 < r) (hj : 0 < j) (hn : r ≤ n) :
    let L := P^j
    Perturb pack d l u P r L n 0 b (L * exp (-b)) (C * L * b) 0
  marked ⦃l u b : ℝ⦄ (hl : 1 ≤ l) (hu : 0 < u) (hb : 100 ≤ b)
    ⦃j : ℕ⦄ (hj : 0 < j) :
    let L := 2^j
    ∃ t, ∀ᶠ n in atTop, Perturb pack d l u 2 1 L n t b (L * exp (-b)) C (C * b)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
