module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Rank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Road

/-!
# Supporting chambers in common

A constant kernel offset, split donor, eligible excursion.
A finite collection of parlors can have a common such chamber.

Geometry here; conditional interest pending assay credentials.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable (S : Finset Nat.Primes)

variable {K} in
/-- Supporting road at the parlor. -/
structure Supports (r : Road g K (loose g)) (x : Parlor g) : Prop where
  eligible : (r.excursion _).Eligible S mainU x.toRamp
  kernel (a) : g.frob (r.pre a) = 1
  split : g.frob r.d.F = 1

private lemma large (x : Parlor g) :
    ∀ᶠ B : ℕ in atTop,
      ∀ (r : Road g K (loose g)), r.Wide S B → g.frob r.d.F = 1 →
        Allowed x → Supports S r x := by
  by_cases hx : Allowed x
  · obtain ⟨N,h⟩ := Spacing.size_stable hx.toVariegated
    filter_upwards [eventually_ge_atTop N] with B hb r hr t _
    refine ⟨⟨⟨hx.nonempty, ?_⟩, hr.ok⟩, hr.kernel, t⟩
    intro a ha
    exact hr.color (hx.all _ ha) (h.mono fun _ hi =>
      Spacing.size_le.mp (hi ▸ hb) _ ha)
  · exact Eventually.of_forall fun _ _ _ _ h => (hx h).elim

variable [HasDonors g K]

theorem exists_supporting (T : Finset (Parlor g)) :
    ∃ r : Road g K (loose g), ∀ x ∈ T, Allowed x → Supports S r x := by
  obtain ⟨B,h⟩ := (eventually_all_finset T |>.mpr fun x _ => large K S x).exists
  obtain ⟨r,w,s⟩ := Road.exists_wide g K (loose g) S (Nat.cast_nonneg B) 1
  exact ⟨r, fun x hx => h x hx r w s⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
