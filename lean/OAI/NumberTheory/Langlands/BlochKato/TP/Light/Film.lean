module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Clear

/-!
# Light: interface for lit rectangles

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

open scoped NNReal
open Studio.RR (Clear)

/-- Small finite Stone subspace. -/
structure Peb {E : Point} {A : Type} [AddCommGroup A] [Module E.R A] (N : Submodule E.R A) : Prop where
  stone : E.Stone N
  finite : E.length N ≠ ⊤

/-- Rectangle film at two active axes. -/
structure Film (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (E : Point) (A : Type) [AddCommGroup A] [Module E.R A] (D : Type) [AddCommGroup D] where
  x : Pole K →+ D
  y : Pole K →+ D
  u : D → ℝ
  v : D → ℝ
  f : D → ℝ
  w : D → Submodule E.R A
  z : Profile K → D → Submodule E.R A

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}

def cut (p : Film K E A D) (a : Bool → Pole K) : D := p.x (a false) + p.y (a true)

/-- Film laws. The guard axiom asks for pulsed guards only.
Width/rank formulas as in Catalog.Sharp; `lower` not needed.
`read` says kernel filled from tests. -/
structure Lit (p : Film K E A D) (R : Rates K) : Prop where
  clear : Clear E A
  u_cut (d a) : p.u (d - p.cut a) = p.u d - Pole.width (a false)
  v_cut (d a) : p.v (d - p.cut a) = p.v d - Pole.width (a true)
  f_cut (d a) : p.f (d - p.cut a) = p.f d
  f_nonneg (d) : 0 ≤ p.f d
  meet {a b} : a ⊓ b = 0 → ∀ d,
    p.w (d - p.cut a) ⊓ p.w (d - p.cut b) = p.w (d - p.cut a - p.cut b)
  small (d) : Peb (p.w d)
  length (d) : (E.length (p.w d)).toReal = max (p.u d) 0 * max (p.v d) 0 * p.f d
  pull {F a} : Gentle F → 0 ≤ a → ∀ d, p.w (d - p.cut a) ⊓ p.z F d = p.z F (d - p.cut a)
  upper {F} : Gentle F → ∀ d,
    (E.length (p.z F d)).toReal ≤ max (p.u d - F.mass) 0 * max (p.v d - F.moment) 0 * p.f d
  high {F r d} : R.Rated F r → r < p.u d → r < p.v d →
    (E.length (p.z F d)).toReal = ((p.u d - F.mass)*(p.v d - F.moment) - R.energy F) * p.f d
  guard {a b c r d} : R.catalog.PulseGuard a b c r →
    Gentle a.1 → Gentle b.1 → Gentle c.1 → r < p.u d → r < p.v d →
    p.z c.1 (d - p.cut c.2) ≤ p.z a.1 (d - p.cut a.2) ⊔ p.z b.1 (d - p.cut b.2)
  read {F} : Gentle F → ∀ d N,
    N ≤ p.z F d ↔ N ≤ p.w d ∧ ∀ a b, Reads F a b →
      N ≤ p.w (d - p.x a) ⊔ p.w (d - p.y b)

/-- Useful kernel on a pair read. -/
def joint (p : Film K E A D) (a b : Pole K) (F : Profile K) (d : D) : Submodule E.R A :=
  p.z F d ⊔ p.w (d - p.x a) ⊔ p.w (d - p.y b)

end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
