module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Fugue

/-! # Capstone perimeter: wires -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-!
## Grounding clauses at Capstone

Premises this file spells out at the perimeter:

* The wires are the scaled tangents of the pro-pulse systems on the
  exact coefficient kit from `Primer`. The constructions are specified;
  both the embedding of the copied ground module and the quotient projection
  from that same module have ball control both ways.
* Rectangle wires really split with costs on axes, compatible with
  the finite coefficients, and the wire ranks are known.
* There is **also** a scalar version of this rectangle kit, with
  comparison, compatible on as many axes as desired away from a spare.
  This does **not** assert comparison of solutions, or that the equations
  use the scalar version.
* Think of this as warranty of structures on which the equations act.
  Nothing said about their correspondence yet.
-/

namespace Capstone.Wire

variable {E : Point} {S : BellTower E} (A : ProLattice E S.Full) (T : TanShift E)

/-- The lattice: precisely the copied vectors with tame image. -/
abbrev net : Submodule T.target.R (T.copy S.Full) :=
  (A.cloud T).tame.comap (A.lat T)

structure Gauge : Prop where
  proj_onto : Function.Surjective (A.proj T)
  proj_small {r : ℝ} : 0 < r → ∀ x, x ∈ A.raw T r →
    A.proj T x ∈ A.disk T ((A.C:ℝ)^2*r)
  proj_reflect {r : ℝ} : 0 < r → ∀ x, A.proj T x ∈ A.disk T r →
    x ∈ A.raw T ((A.C:ℝ)^4*r)
  proj_scale (x) :
    A.lat T x = A.proj T (T.lin (fun i => (2^i:ℕ) • LinearMap.id) x)

  injective : Function.Injective (A.lat T)
  lat_small {r : ℝ} : 1 ≤ r → ∀ x, x ∈ T.cset (A.ball r) →
    A.lat T x ∈ A.disk T ((A.C:ℝ)^3*r)
  lat_reflect {r : ℝ} : 1 ≤ r → ∀ x, A.lat T x ∈ A.disk T r →
    x ∈ T.cset (A.ball ((A.C:ℝ)^5*r))
  separate (x) : A.lat T x ∈ A.disk T (((A.C:ℝ)^6)⁻¹) → x = 0
  cover {H : ℝ} : 2 ≤ H →
    T.target.h univ {x | ∃ y, x - A.lat T y ∈ A.disk T ((A.C:ℝ)^2 * H^A.C)}
      ≤ .ofReal (A.v/H)

  kernel (m) [NeZero m] (x) : x ∈ net A T →
    (T.extend (S.proj m) x = 0 ↔ ∃ y ∈ net A T, x = m • y)
  onto (m) [NeZero m] (v) : ∃ x ∈ net A T, T.extend (S.proj m) x = v

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)

structure Warranty : Prop where
  elliptic : B.Endorsed T
  simple : B.Tuned T
  bass (d) : Gauge (B.bass d) T
  alto (d) : Gauge (B.alto d) T

  small (d) (m) [NeZero m] (x) : x ∈ B.sm d m m
  /-- Scalar lattice has actual covering with **no** cost. -/
  round (d x) : ∃ y, x - (B.alto d).lat T y ∈ (B.alto d).disk T ((B.C:ℝ)^2)

  spare : {z | D.b z = 1}.Infinite
  compare : B.Crossed T
  /-- Convenience corollary: elliptic wires agree with scalar
  wires at doubled width in one direction. -/
  half {d i a} : BoxHigh D.b d → 0 ≤ a → Pole.width a = boxWidth D.b d i →
    Nonempty ((B.cloud T d).tame ≃ₗ[T.target.R] (B.keys.cloud T (d + Finsupp.single i a)).tame)

end Capstone.Wire
end OAI.NumberTheory.Langlands.BlochKato.TP
