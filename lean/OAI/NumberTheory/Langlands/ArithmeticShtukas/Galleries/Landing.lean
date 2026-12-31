module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Lock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative.ConductorLie

/-!
# Exact ladder for a permitted policy
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open scoped Ac Topology
open FundamentalCurve WireSys _root_.Filter

open GlobalLanglandsGroup Relative

variable {F : Type} [Field F] [NumberField F] {g : Config F} {S : Finset Nat.Primes}
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]

/-- Compact level of a single Weil conductor, as a Lie quotient. -/
def small (u : Conductors g S) : LieQuotient K where
  kernel := level K u
  normal := inferInstance
  lie := by
    have := level_lie K u
    exact IsLie.isCompactLie _

/-- Joining a given Lie level to each Weil conductor gives a ladder
for that prescription, hence the Ladder completion at any lock whose
kernel meets the prescription. -/
theorem landing (h : Subgroup K) (p : LieQuotient K)
    (eqn : h = p.kernel ⊓ Relative.kernel g K S) :
    Rungs h (fun u : Conductors g S => p ⊔ small K u) where
  nonempty := ⟨allC ..⟩
  directed u v := by
    obtain ⟨w,left,right⟩ := directed_level K u v
    change small K u ≤ small K w at left
    change small K v ≤ small K w at right
    exact ⟨w, sup_le_sup_left left _, sup_le_sup_left right _⟩
  meet k := by
    have : Nonempty (Conductors g S) := ⟨allC ..⟩
    rw [eqn, Relative.kernel_eq, inf_iInf, Subgroup.mem_iInf]
    simp only [LieQuotient.kernel_sup]
    exact Iff.rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
