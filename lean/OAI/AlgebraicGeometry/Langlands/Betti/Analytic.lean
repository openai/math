module

public import OAI.AlgebraicGeometry.Langlands.Betti.KBase
public import OAI.AlgebraicGeometry.Langlands.Betti.Criterion

/-!
Statement seam for the analytic Betti proofs.
The trace will be integration. This isolates the substantial analysis from
the algebraic geometry callers. Compact spaces only in this API.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Form
open scoped ComplexOrder

variable {X : Type} [TopologicalSpace X] [PlotSpace X]

/-- a represents a class in Fᵖ by a degree k form already in Fᵖ,
and its conjugate class lies in Fᑫ as well. -/
structure Both (k p q : ℕ) (a : Form X) : Prop where
  grade : a ∈ grade X k
  fil : a ∈ fil X p
  closed : d a = 0
  also : ∃ b ∈ Form.fil X q, cc a - b ∈ LinearMap.range d

/-- Pairs to zero with any closed form. -/
def Radical (tr : Form X →ₗ[ℂ] ℂ) (a : Form X) : Prop :=
  ∀ b, d b = 0 → tr (a * b) = 0

/-- Outputs about integration trace and harmonic theory. -/
structure AnalyticOutput (n : ℕ) (tr : Form X →ₗ[ℂ] ℂ) : Prop where
  stokes (a) : tr (d a) = 0
  top (a) : tr (proj (2*n) a) = tr a
  conj (a) : tr (cc a) = (starRingEnd ℂ) (tr a)
  nonzero : Nonempty X → tr ≠ 0
  positive (a : Form X) (h : ∀ e : Patch X n, ∀ z ∈ e.source, 0 ≤ Blade.top (a.ev e z))
    (h' : ∃ e : Patch X n, ∃ z ∈ e.source, 0 < Blade.top (a.ev e z)) :
    0 < tr a
  opposite (h : Cusp X n ∨ ∃ ω : Form X, Kaehler ω)
    {k p q : ℕ} (hk : k < p + q) {a} (ha : Both k p q a) :
    Radical tr a
  hard {ω : Form X} (hω : Kaehler ω)
    {k : ℕ} (hk : k ≤ n) {a} (ha : a ∈ grade X k) (hd : d a = 0)
    (he : a * ω^(n-k) ∈ LinearMap.range d) :
    Radical tr a
  hr {ω : Form X} (hω : Kaehler ω)
    {k : ℕ} (hk : k ≤ n) (ho : Odd k)
    (f : Fin (k+1) → Form X) (hf : ∀ p, Both k p.val (k-p.val) (f p))
    (a w : Form X)
    (ha : a = ∑ p, f p)
    (hw : w = ∑ p, (Complex.I^(k-(p:Fin (k+1)).val) / Complex.I^p.val) • cc (f p))
    (hp : a * ω^(n-k+1) ∈ LinearMap.range d)
    (hne : ¬ Radical tr a) :
    0 < (-1)^((k+1)/2) * tr (a * w * ω^(n-k))

end Form

def AnalyticClaim : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PlotSpace X] [Nice X] [CompactSpace X]
    (n : ℕ) [PureDim X n],
  ∃ tr : Form X →ₗ[ℂ] ℂ, Form.AnalyticOutput n tr

end OAI.AlgebraicGeometry.Langlands.Betti
