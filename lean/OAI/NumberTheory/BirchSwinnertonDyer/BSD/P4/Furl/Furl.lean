module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Valuation

/-! # Letter flag definitions -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 Patch _root_.MeasureTheory MeasureTheory

namespace Furl

/-- Laurent degree: mass of the valuation duration. -/
def degree (p : Nat.Primes) (x : (phasePeriod p 1).L) : ℝ :=
  P2.mass (Duration.valuation (x.map (WLoc.red p 1)))

/-- Any bounds on the de Rham weights for each letter. -/
structure Margins (p : Nat.Primes) where
  lower : Letter → ℤ
  upper : Letter → ℤ
  weights (a : Letter) : (a.coeff.localRep p).DRWeights (lower a) (upper a)

def Margins.lo {p} (m : Margins p) (a : Letter) : ℝ := m.lower a
def Margins.hi {p} (m : Margins p) (a : Letter) : ℝ := m.upper a

variable (a : Letter) (p : Nat.Primes) (c : ℝ)

abbrev Change := (Matrix a.ι a.ι (phasePeriod p 1).A)ˣ

/-- New lattice basis in étale coordinates, after a change of basis. -/
def basis (h : Change a p) : (Matrix a.ι a.ι (phasePeriod p 1).L)ˣ :=
  (a.phaseEt p 1 c).toUnit *
    Units.map ((phasePeriod p 1).incl.mapMatrix).toMonoidHom h

structure Flag (lt : a.ι → a.ι → Prop) (h : Change a p) : Prop where
  upper (i j) : lt j i → (basis a p c h).val i j = 0
  upper_inv (i j) : lt j i → ((basis a p c h)⁻¹).val i j = 0
  lo (m : Margins p) (i) : m.lo a * Real.exp c ≤ -(degree p ((basis a p c h).val i i))
  hi (m : Margins p) (i) : -(degree p ((basis a p c h).val i i)) ≤ m.hi a * Real.exp c
  mean : ∑ i, -(degree p ((basis a p c h).val i i)) =
    Fintype.card a.ι * (a.mean p * Real.exp c)

end Furl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
