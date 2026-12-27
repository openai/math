module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Gauss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass.Impl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Diagonal

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MvPolynomial

namespace BSD.P3.Jump
open BSD.Common.Hodge

variable {p : Nat.Primes} {ι : Type} [Fintype ι] {a : ι → Marker.Ori} {d : ℝ} {k : ℕ}

theorem mass_modular_le {X Y : Mlat p ι} (hx : X ≤ cube p a k) (hy : Y ≤ cube p a k) :
    mass a d k (X ⊔ Y) + mass a d k (X ⊓ Y) ≤ mass a d k X + mass a d k Y := by
  exact Mass.mass_modular_le hx hy

theorem mass_shrink {X Y : Mlat p ι} {ε : ℝ} (hε : 0 ≤ ε)
    {r : Cp p} (hr : ‖r‖ ≤ 1) (hv : valp p r ≤ ↑((k : ℝ) * ε))
    (h : ∀ f ∈ cube p a k ⊓ X, r • f ∈ Y) :
    mass a d k X ≤ mass a d k Y + ε := by
  exact Mass.mass_shrink hε hr hv h

/-- Triangular coefficients recovered to within any positive rate error by
finitely many disc tests inside the region. -/
theorem TriTest.finite_gauss (T : TriTest p ι) (a : ι → Marker.Ori)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Gauss p ι), (∀ g ∈ S, g.q ≤ T.q) ∧
      ∀ᶠ k in atTop, ∀ f ∈ cube p a k, (∀ g ∈ S, f ∈ g.lat k) →
        f ∈ T.T.level T.w ((k : ℝ) * (T.b - ε)) := by
  exact GA.finite_gauss T a hε

variable {J K : Type} [Fintype J] [DecidableEq J]

theorem Numbering.read_expand [Field K] (N : Numbering ι J)
    (rev : ι → Bool) (c : ι → K) :
    N.read rev c * N.expand rev c = 1 := by
  exact GA.read_expand N rev c

variable [NormedField K] [IsUltrametricDist K]

/-- A finite family of tests can be diagonalized by an integral change of
coordinates over the embedded subfield, yielding both the exact lattice over K
and the truncated mass over Cp. -/
theorem gauss_diagonal (e : K →+* Cp p) (he : ∀ x, ‖e x‖ = ‖x‖)
    {N : Numbering ι J} (hN : N.Exact a k)
    {α : Type} [Finite α] (g : α → Gauss p ι) (c : α → ι → K)
    (hc : ∀ t i, ((g t).disc i).Near (e (c t i))) :
    ∃ (A B : Matrix J J K) (s : J → ℝ),
      A * B = 1 ∧ (∀ i j, ‖A i j‖ ≤ 1) ∧ (∀ i j, ‖B i j‖ ≤ 1) ∧
      (∀ i, 0 ≤ s i) ∧
      (∀ x, (∀ i, ‖x i‖ ≤ 1) →
        ((∀ t, (g t).Feasible a k N (c t) x) ↔
          ∀ i, ↑(s i) ≤ valp p (A.mulVec x i))) ∧
      ∀ d, mass a d k (gaussLat g k) =
        (∑ i, max ((k : ℝ) * d - s i) 0) / ((k : ℝ) * boxCount a k) := by
  exact GA.gauss_diagonal e he hN g c hc

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
