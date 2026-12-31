module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rect

/-!
# Strengthened finite Y estimates

The amplitude estimates have two ingredients: pricing the ordinary
response, and pricing the discrepancy between responses at amplitudes
differing by a natural-number factor. Constants uniform even as the
modulus increases.

Also record that the chosen responses commute with reduction of
coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Y

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point} {T X : Type}
  [AddCommGroup T] [Module E.R T] [AddCommGroup X] [Module E.R X]

structure Board.Smooth {V : Type} (s : Board K V E T X)
    (c : ℕ) (Z : s.Moves) : Prop extends s.Plays c Z where
  radius_no_log {x} (hx : s.uses x) {p} (hp : s.wt p = 1) {a : ℕ} (ha : 0 < a) (v)
    {h} (hh : 1 ≤ h) {R} (hR : 1 ≤ R) {t} (ht : s.small R t) {H : ℝ} (hH : 2 ≤ H) :
    E.Force (c * h / H) fun m =>
      s.low (s.crit x v h) (R * a * H ^ c) (m • Z x p a v h t)
  diff {x} (hx : s.uses x) {p} (hp : s.wt p = 1) {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (v)
    {h} (hh : 1 ≤ h) {R} (hR : 1 ≤ R) {t} (ht : s.small R t) {H : ℝ} (hH : 2 ≤ H) :
    E.Force (c * h / H) fun m =>
      s.low (s.crit x v h) (R * k * H ^ c) (m • (Z x p (k*a) v h t - k • Z x p a v h t))

end

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d]

section

variable (D : Cadre K) (P : D.Pigment)
  (sm : ∀ m [NeZero m], ℝ → Set (D.scalar m))
  (χ : Chime K d) (R : Rates K)

abbrev riser (z m : ℕ) [NeZero m] :=
  dais χ R D.b z m (D.X (Coef.pair m)) (sm m) (P.low m)

structure Hymn where
  k : Knobs
  Z (z m : ℕ) [NeZero m] : (riser D P sm χ R z m).Moves
  smooth {z} (hz : D.b z = 1) (m : ℕ) [NeZero m] :
    (riser D P sm χ R z m).Smooth k.unary (Z z m)
  laws {z} (hz : D.b z = 1) {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (riser D P sm χ R z m).Laws k (Z z m)
  red (z) {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n) (x p a v h t) :
    D.map (U := Coef.pair n) (V := Coef.pair m) (bellPair d) (Z z n x p a v h t) =
    Z z m x p a v h ((D.piano 0).red d t)

end

theorem Hymn.fuse {D : Cadre K} {P : D.Pigment} {sm} {χ : Chime K d} {R : Rates K}
    (H : Hymn D P sm χ R) (oil : D.Oiled sm) : Fuse D P χ R :=
  ⟨_, oil, H.k, fun _ hz _ _ hm => ⟨_, H.laws hz hm⟩⟩

end Y

end OAI.NumberTheory.Langlands.BlochKato.TP
