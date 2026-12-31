module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Test
public import OAI.MathematicalPhysics.NewtonianGravity.Level

/-!
# Signals with two signs (Papers I §ZD, IV §§3–5)

Interface to Paper IV. Here we arrange observations simultaneously
in both directions of time; all bodies, positions and velocities, all
requested times and projections. On a bounded range of joint values,
for each sufficiently large size parameter `n`, all on the same compact
regular launch region. Within a single centered joint:

* on one side we can request a distribution of speed bands, indexed
  by `k`; the bound on volume uses these quotas **in aggregate**, for
  any finite collection of indices (with one total loss allowance);
* on the other, we target a single speed band, indexed by `l`, using
  the first true bit of a stop command.

Even the observation times and directions can depend on the speed
band k (with uniform compactness assumptions).

Both stop requests can depend robustly on a centered joint invariant.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Miss
open Set Filter MeasureTheory
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Velocity scale at step `k` for the geometric test. -/
def speed (b : ℚ) (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((b : ℝ) * (n + (k : ℝ)))

/-- Total requested mass on a finite collection of bands. -/
def request (q : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ k ∈ S, (q (k + 1) - q k)

/-- Allowed small absolute loss, in units of requested mass. -/
def loss (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 10)⁻¹

/-- Readings all comparable to `v`, which has one value for each side. -/
def quick (m : Mass ι) (a : ℝ) {r : ℕ} (T : Fin r → ℝ) (U : Fin r → V d)
    (C : ℝ) (v : Side → ℝ) : Set (Phase ι d) :=
  {x | (m.vf d).times x = univ ∧ (∀ s, m.Normal s x) ∧
    (∀ (s : Side) t, a < t → ‖((m.vf d).flow (s.time t) x).2‖ ≤ C * v s) ∧
    ∀ (s : Side) j,
      let y := (m.vf d).flow (s.time (T j)) x
      ‖y‖ ≤ C * v s ∧ ∀ i,
        v s / C ≤ |⟪U j, y.1 i⟫| ∧ v s / C ≤ |⟪U j, y.2 i⟫|}

/-- Signal bounds at fixed geometric gain parameter. -/
def Both (m : Mass ι) (d : ℕ) (b : ℚ) : Prop :=
  ∀ G θ p, RobustCut m G θ → RobustPast m G p →
    ∀ (s : Side) (r : ℕ) (a A : ℝ), 0 < a → a ≤ A →
    ∀ B : ℝ, ∃ C : ℕ, (0:ℝ) < C ∧ ∀ᶠ n in atTop, ∀ (E : ℝ) (J : Biv d), ‖(E, J)‖ ≤ B →
      centeredInput E J ∈ G → Quota (θ (centeredInput E J) n) →
      ∀ l, p (centeredInput E J) n l = true →
        (∀ i < l, p (centeredInput E J) n i = false) →
        ∀ (S : Finset ℕ) (T : ℕ → Fin r → ℝ) (U : ℕ → Fin r → V d),
          (∀ k j, T k j ∈ Icc a A ∧ ‖U k j‖ ∈ Icc a A) →
          ENNReal.ofReal ((request (θ (centeredInput E J) n) S - loss n) / budget n) ≤
            m.vol (.joint E J) (launch m d n ∩ ⋃ k ∈ S,
              quick m a (T k) (U k) C (fun s' => speed b n (if s' = s then k else l)))

def Bilateral : Prop :=
  ∀ {N d} (m : Mass (Fin N)), 6 ≤ N → d = 2 ∨ d = 3 → m.Pos → m.total = 1 →
    (∀ n, IsCompact (launch m d n) ∧ launch m d n ⊆ m.goodCenter d) ∧
      ∃ b : ℚ, 0 < b ∧ Both m d b

end OAI.MathematicalPhysics.NewtonianGravity.One.Miss
