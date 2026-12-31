module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Weave
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch

/-!
# Ibex: strengthened finite gauges

Interface before weaving.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- The finite input to pro gauges.
`low m r` is the radius `r` ball at modulus `m`.

* Coarse division via modulus change.
* Strict compatibility not required; only bounded loss when descending.
-/
structure BellTower.Ink {E : Point} (T : BellTower E) (C : ℕ)
    (low : T.Banks) : Prop where
  zero (m : ℕ) [NeZero m] : 0 ∈ low m 1
  mono (m : ℕ) [NeZero m] {r s : ℝ} : 1 ≤ r → r ≤ s → low m r ⊆ low m s
  compact (m : ℕ) [NeZero m] {r : ℝ} : 1 ≤ r → E.Compact (low m r)
  neg (m : ℕ) [NeZero m] {r : ℝ} : 1 ≤ r → ∀ x ∈ low m r, -x ∈ low m (C * r)
  sum (m : ℕ) [NeZero m] {k : ℕ} : 0 < k → ∀ {r : ℝ}, 1 ≤ r →
    ∀ x : Fin k → T.V m, (∀ i, x i ∈ low m r) → ∑ i, x i ∈ low m (C * (k * r))
  detect (m : ℕ) [NeZero m] (n : ℕ) (hd : n ∣ m) {r : ℝ} :
    1 ≤ r → C * r < n → ∀ x : T.V m, n • x ∈ low m r → n • x = 0
  red {m n : ℕ} [NeZero m] [NeZero n] (hd : n ∣ m) {r : ℝ} :
    1 ≤ r → Set.MapsTo (T.red hd) (low m r) (low n (2 * r))
  div (m n : ℕ) [NeZero m] [NeZero n] (x : T.V (n * m)) {r : ℝ} :
    1 ≤ r → n • x ∈ low (n*m) (n*r) → T.red (dvd_mul_left m n) x ∈ low m (C * r)

namespace Studio.Cadre

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Two scalar gauges yield an elliptic one via a comparison morphism,
with exact modulus compatibility.
`z` is a spare axis, excluded from `d`.

It's harmless to set `beta d = 0` everywhere else. -/
structure Scion (D : Cadre K) (z n : ℕ) [NeZero n] (C : ℕ)
    (p : D.Pigment) (sm : ∀ d, (D.piano d).Banks) where
  beta (d : ℕ →₀ Pole K) (m : ℕ) [NeZero m] :
    (D.piano d).V m × (D.piano d).V m →ₗ[D.E.R] (D.tower d).V m
  basis {d} (hd : d z = 0) : Function.Bijective (beta d n)
  red {d} (hd : d z = 0) {m k} [NeZero m] [NeZero k] (h : k ∣ m) (x) :
    (D.tower d).red h (beta d m x) =
      beta d k ((D.piano d).red h x.1, (D.piano d).red h x.2)
  wider {d e} (hd : d z = 0) (he : e z = 0) (h : d ≤ e)
    (m : ℕ) [NeZero m] (x y) :
    x.1.val = y.1.val → x.2.val = y.2.val → (beta d m x).val = (beta e m y).val
  force {d} (hd : d z = 0) (m : ℕ) [NeZero m] {H r : ℝ} (hH : 2 ≤ H) (hr : 1 ≤ r)
    (x y) :
    x ∈ sm d m r → y ∈ sm d m r →
      D.E.Force (C * boxVol D.b d / H) (fun g =>
        g • beta d m (x, y) ∈ p.onBox m d ((H * n) ^ C * r))

def Scions (D : Cadre K) (p : D.Pigment) (sm : ∀ d, (D.piano d).Banks) : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ z, D.b z = 1 → ∀ n [NeZero n], 2 ≤ n →
    Nonempty (D.Scion z n C p sm)

/-- Uniform finite bases; scalar gauge also has *exact* reduction. -/
structure Ibex (D : Cadre K) (p : D.Pigment) (sm : ∀ d, (D.piano d).Banks) : Prop where
  ink : ∃ C, 2 ≤ C ∧ ∀ d,
    (D.tower d).Ink C (p.banks d) ∧ (D.piano d).Ink C (sm d)
  all_sm (d) (m : ℕ) [NeZero m] : sm d m m = Set.univ
  exact_sm (d) {m n : ℕ} [NeZero m] [NeZero n] (hd : m ∣ n) {r : ℝ} : 1 ≤ r →
    (D.piano d).red hd '' sm d n r = sm d m r

end Studio.Cadre

end OAI.NumberTheory.Langlands.BlochKato.TP
