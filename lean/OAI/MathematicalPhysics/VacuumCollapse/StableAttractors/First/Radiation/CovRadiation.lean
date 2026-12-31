module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Pert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Noise
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovPlane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrum

/-!
# The radiation map

Our interface from [V] D2, D3, D8 to D4–7.
A family linear in the noise, depending polynomially on adaptive metric
and launch inputs. We also need a response to a separate metric insertion.
`Radiation.Available` is our contract to deliver such a family; see
`Cov.Available` for delivery.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Stat Filter
open Poly renaming Map → Deg

/-- Wave and insertion response in real-noise coefficients (index `J`). -/
structure Radiation (J : Type) where
  /-- Wave, noise coefficients. -/
  A : Inlet → J → Met
  /-- Response to metric insertion. -/
  B : Inlet → J → Met →ₗ[ℝ] Met

namespace Radiation

variable [Cut] [Run]
attribute [local instance] Run.curr

/-- Fix a macro point sequence. `c` macro configuration. `M` mass operator
(including cap principal part). `q` domain of adaptive inputs.

* White prices on `A` (also with `ε L`); for `A` positive price gain on difference
  from zero-input.
* `response`: positive-white bound for inserting an adaptive packet into `B` and
  **contracting** an output label with noise.
* `eqn` and `mean`: high-accuracy modified linear equation; expected stress (at fixed input)
  cancels gas plus variation, up to passing.
* `insert`: differentiated versions, `B` playing derivative in an extra metric
  insertion (not a derivative in the inlet variable!), no further gas variation.
* `line`: line moments of zero-input normalized wave, in safe filter. -/
structure Law {J : ℋ Type} [∀ [Cur], Fintype J] (c : ℋ Cell)
    (M : ℋ (Met →ₗ[ℝ] Met)) (q : ℋ (Set Inlet)) (F : ℋ (Radiation J)) : Prop where
  Apos : Price 1 1 .pos (-2.5) (fun (p : ↥q) j (_ : Unit) => F.A p j)
  Aneg : Price 1 1 .neg (-2.5) (fun (p : ↥q) (_ : Unit) j => F.A p j)
  LApos : Price 1 1 .pos (-1.5)
    (fun (p : ↥q) j (_ : Unit) => Tay.Lop c.g c.g (F.A p j))
  LAneg : Price 1 1 .neg (-1.5)
    (fun (p : ↥q) (_ : Unit) j => Tay.Lop c.g c.g (F.A p j))
  small : ∃ e < (-2.5 : ℝ), Price 1 1 .pos e
    (fun (p : ↥q) j (_ : Unit) => F.A p j - F.A 0 j)
  response {P C D : ℋ Type} [∀ [Cur], Nonempty P]
    [∀ [Cur], Fintype C] [∀ [Cur], Nonempty C] [∀ [Cur], Fintype D] [∀ [Cur], Nonempty D]
    (v : ℋ (P → ↥q)) {i t : ℝ} {r : ℋ (P → C → D × J → Met)} :
    Few N C → Few N D → 0.46 ≤ i → i ≤ Iexp → Price i i .pos t r →
      Price 1 1 .pos (-1.5 + t + 1.5*i)
        (fun p h d => ∑ j, F.B (v p) j (r p h (d, j))) ∧
      Price 1 1 .pos (-0.5 + t + 1.5*i)
        (fun p h d => Tay.Lop c.g c.g (∑ j, F.B (v p) j (r p h (d, j))))
  eqn (p : ℋ (↥q)) (j : ℋ J) : Cost 1 1 .slice (-100)
    ((Tay.Lop c.g c.g + KOp c.g M (base p)) (F.A p j))
  mean (p : ℋ (↥q)) : Pass c.g
    ((∑ j, Qw c.g (base p) (F.A p j) (F.A p j)) +
      Red.G c + Red.dG c (Inlet.cell p))
  insert (p : ℋ (↥q)) {i : ℝ} {r : ℋ Met} :
    0.46 ≤ i → i ≤ Iexp → Cost i i .sup (-1.5 - 0.5*i) r →
    (∀ j : ℋ J, Cost 1 1 .slice (-100)
      ((Tay.Lop c.g c.g + KOp c.g M (base p)) (F.B p j r) +
        (2 : ℝ) • Qw c.g (base p) r (F.A p j))) ∧
    Pass c.g (∑ j, ((2 : ℝ) • Qw c.g (base p) (F.A p j) (F.B p j r) +
                     (3 : ℝ) • Tay.Top c.g r (F.A p j) (F.A p j)))
  Bpacket (p : ℋ (↥q)) (j : ℋ J) (r : ℋ Met) :
    Packet 0.46 Iexp r → Packet 1 1 (F.B p j r)
  line : ∀ᶠ x : ℋ (J → ℝ) in safe N J,
    Spectrum.GoodLine N (spectrum c) (freq • ∑ j, x j • F.A 0 j)

/-- Plane comparison for D6. Uses a choice of signed index structure on the noise.
At fixed adaptive input, supply comparator close in slice, admitting short plane test. -/
def HasPlane {I : ℋ Type} [∀ [Cur], Fintype I] (c : ℋ Cell)
    (q : ℋ (Set Inlet)) (F : ℋ (Radiation (I × Bool))) : Prop :=
  ∀ p : ℋ (↥q), ∃ a : ℋ (I × Bool → Met),
    Price 1 1 .sup (-1) (fun (_ : Unit) j (_ : Unit) => a j) ∧
    Price 1 1 .slice (-2) (fun (_ : Unit) j (_ : Unit) => F.A p j - a j) ∧
    ∀ x : ℋ (X 4), Ev (x ≠ 0) →
      ∃ (U : ℋ (I × Bool → I × Bool → ℂ)) (qs : ℋ (PlaneList I)),
        PlaneList.Test N (spectrum c) x (fun j => freq • a j) U qs

/-- Uniform polynomiality, symmetry and continuity across the parameter family.
The response continuity allows an additional packet input. -/
structure Stable {J : ℋ Type} (q : ℋ (X 4 → Set Inlet))
    (F : ℋ (X 4 → Radiation J)) : Prop where
  deg : ∃ n : ℕ, Ev (∀ x ∈ cube, Deg n (F x).A ∧ Deg n (F x).B)
  sym : Ev (∀ x ∈ cube, ∀ p j, ((F x).A p j).Symm ∧ ∀ r, ((F x).B p j r).Symm)
  cont : Ev (Continuous (fun z : ↥(inletGraph q) => (F z.1.1).A z.1.2))
  contB {P : ℋ Type} [∀ [Cur], TopologicalSpace P] [∀ [Cur], Nonempty P]
    (z : ℋ (P → ↥(inletGraph q))) (r : ℋ (P → Met)) :
    Ev (FirstCountableTopology P) → Ev (Continuous z ∧ Continuous r) →
    (∀ p : ℋ P, Packet 0.46 Iexp (r p)) →
      Ev (∀ j, Continuous (fun p : P => (F (z p).1.1).B (z p).1.2 j (r p)))

/-- Can choose the radiation over the macro disk (stable, with law and plane test
at each point) with a common noise space of economical size. -/
def Available (c : ℋ (X 4 → Cell)) (M : ℋ (X 4 → MOp)) : Prop :=
  ∀ q : ℋ (X 4 → Set Inlet), Admits (fun x => (c x).g) q →
    ∃ (I : ℋ Type) (_ : ∀ [Cur], Fintype I) (_ : ∀ [Cur], Nonempty I)
      (F : ℋ (X 4 → Radiation (I × Bool))),
      N.Bd 3 (Nat.cast (R := ℝ) (Fintype.card I)) ∧ Stable q F ∧
      ∀ x : ℋ (X 4), Ev (x ∈ cube) →
        Law (c x) (M x) (q x) (F x) ∧ HasPlane (c x) (q x) (F x)

end Radiation

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
