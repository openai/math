module

public import OAI.NumberTheory.Langlands.Donor.CycloPolicy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hushing

/-!
# Permitted subtotals

For P5, the `AuthenticPolicy` will supply both cofinality (needed
to recover at some finite data) and the Weil-conductor subtotal
formula (`permitted`, for the determinant theorem's D⁺).

Use analogous `small` and `units` as in `Hushed`, but for
`policyLevel` instead of `subtotal`. In fact the
policy **is** the permitted level kernel; it's what we construct
the categories over.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
variable (g : Config F) (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Evaluators K] [HasPicard K] [LevelPolicy K]

class AuthenticPolicy : Prop where
  winning : WinningPolicy K
  /-- P5 `pulse:level` and `axes:subtotal`.
  The Lie quotient sees E. The policy kernel in K
  is the common kernel of that quotient and the Weil levels
  for E of conductors supported on S. The latter expressed via
  Picard: mapping to the image of finite idèle units supported off S
  (read all conjugates for an invariant description).
  -/
  permitted {S} (h : g.S₀ ⊆ S) : ∃ L : LieQuotient K,
    L.kernel ≤ KF K g.i ∧ ∀ x : K, x ∈ policyLevel K S ↔
      x ∈ L.kernel ∧ ∀ y, ∃ z : KF K g.i, z.val = y*x*y⁻¹ ∧
        ∃ a ∈ Idele.finiteUnits g.E,
          (∀ v : FinPlace g.E, v.p ∈ S → a v.toPlace = 1) ∧
          IdeleClass.mk g.E a = picard K g.i (1, z)

variable {K} [AuthenticPolicy g K] {S : Finset Nat.Primes}

theorem AuthenticPolicy.small (h : g.S₀ ⊆ S) :
    policyLevel K S ≤ KF K g.i := by
  obtain ⟨L, hL, hh⟩ := AuthenticPolicy.permitted (g := g) (K := K) h
  exact fun x hx => hL ((hh x).mp hx).1

theorem AuthenticPolicy.units (h : g.S₀ ⊆ S) (x : KF K g.i)
    (hx : x.1 ∈ policyLevel K S) :
    ∃ y ∈ Idele.finiteUnits g.E,
      (∀ v : FinPlace g.E, v.p ∈ S → y v.toPlace = 1) ∧
      IdeleClass.mk g.E y = picard K g.i (1, x) := by
  obtain ⟨L, hL, hh⟩ := AuthenticPolicy.permitted (g := g) (K := K) h
  obtain ⟨z,hz,hu⟩ := ((hh x.val).mp hx).2 1
  have e : z = x := Subtype.ext (by simpa using hz)
  exact e ▸ hu

end OAI.NumberTheory.Langlands.ArithmeticShtukas
