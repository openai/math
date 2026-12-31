module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Alight

/-!
# Lag return schema
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

variable [Serre.Available.{0}] {D : Depot L}
variable {Ξ : Galaxy g K}

-- Same criterion as Exact; the ticket type can be inferred, not projected from the service.
def ExactFor {T : Type*} (t : CapPrint D R Ξ)
    (r : Q.RHitch R) (hd : d.p ∉ g.S₀)
    (due : (g.d.High → ℤ) → (Ξ.orbit d hd).V → T → Prop)
    (a : T → Q.film.Tariff D) : Prop :=
  ∀ {p k n x i}, AbsPlan.Shows p d k → R.Salaried p n x i →
    ∀ m {Y}, FoldView d k x Y → (∀ z ∈ x.shape, g.d.Range g.clock d.P (Y z)) →
    ∀ {z v}, due k z v →
    t.stamp p.vista d hd (g.d.highFold k) m x i z =
      RClaim r (a v) p m x.shape i k Y

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
