module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Loft

/-!
# The Post criterion

Semantic interface between Pad and analytic geometry. At fixed
middle representation, it asks for comparisons of scores (rank of
label subgroup sequences) with bounds derived from complex lifts.

The band has left width ℓ and right width r. The bit depth at center
is ℓ in width units. Our hot bounds are above ℓ, cold bounds below.
One coordinate may be shown to score especially high (as if hot
starting at ℓ−1).

* With only metric lifts of exponent q (here taken nonnegative), we
obtain bounds at thresholds ℓ±(J+q).
* With flag lifts too, we obtain bounds at ℓ±p (0 ≤ p ≤ q), but with
a score loss of N b + (q−p), b the growth exponent of the digit shift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Filter Rank

/-- Parameters fixed upfront. -/
structure Post where
  /-- Resolution half-width -/
  J : ℕ
  /-- Activation loss coefficient -/
  N : ℝ
  /-- Tiny rate -/
  C : ℝ

namespace Post

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Required bounds at a given frame sequence g. -/
structure Bounds (P : Post) (t : Split ι) (w : ι → ℤ)
    (s : Schedule) (h : s.Shift) (ℓ r : ℕ)
    (g : ℕ → Matrix ι ι ℂ)
    (R : Score t.V) : Prop where
  crude_lower (x : ℕ → t.V → ℤ) (q : ℕ) :
    P.J + q ≤ r →
    s.Meter g .lower t.K (t.target ∘ x) q →
    Hot s (ℓ+r) R (fun n i => (x n i : ℤ_[2])) (ℓ+(P.J+q)) 0
  crude_upper (x : ℕ → t.V → ℤ) (q : ℕ) :
    P.J + q ≤ ℓ →
    s.Meter g .upper t.Lᶜ (t.target ∘ x) q →
    Cold s R (fun n i => (x n i : ℤ_[2])) (ℓ-(P.J+q)) 0
  lower (x : ℕ → t.V → ℤ) (p : ℕ) (q : ℝ) :
    p ≤ r → (p:ℝ) ≤ q →
    s.Meter g .lower t.K (t.target ∘ x) q →
    h.Sees P.C g .lower t.K (t.target ∘ x) 0 w →
    Hot s (ℓ+r) R (fun n i => (x n i : ℤ_[2])) (ℓ+p) (P.N * h.b + (q-p))
  upper (x : ℕ → t.V → ℤ) (p : ℕ) (q : ℝ) :
    p ≤ ℓ → (p:ℝ) ≤ q →
    s.Meter g .upper t.Lᶜ (t.target ∘ x) q →
    h.Sees P.C g .upper t.Lᶜ (t.target ∘ x) 0 w →
    Cold s R (fun n i => (x n i : ℤ_[2])) (ℓ-p) (P.N * h.b + (q-p))
  extra (j : t.V) (q : ℝ) :
    0 ≤ q →
    s.Meter g .lower (t.extras j) (t.target ∘ fun _ => Pi.single j 1) q →
    h.Sees P.C g .lower (t.extras j) (t.target ∘ fun _ => Pi.single j 1) 1 w →
    r + 1 - (P.N * h.b + q) ≤ R (ray (fun _ => Pi.single j 1) 0)

/-- Comparison criterion. For any window, shift, etc., provided the
band is wide enough for the polynomial cost H of the frame, we
have comparison. The bounds on scores are calculated at some phase
sequence within the window (may change with the score). -/
def For (P : Post) (t : Split ι) (w : ι → ℤ) (g : ℂ → Matrix ι ι ℂ)
    {G : Type} [Group G] (ρ : G →* Matrix t.V t.V ℤ_[2]) : Prop :=
  ∀ (s : Schedule) (h : s.Shift) (v : Window) (H ℓ r : ℕ),
    (∀ z, s.Climbs v z → s.Bifit (g ∘ z) H) →
    H + P.J ≤ ℓ →
    H + P.J ≤ r →
    Compare ρ s (ℓ+r)
      (fun R => ∃ z, s.Climbs v z ∧ P.Bounds t w s h ℓ r (g ∘ z) R)

end Post
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
