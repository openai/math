module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemCellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreePair

/-!
# Ward identities for a cell

Reflecting proof. See ADS hcell.
Basic Ward identities for the action gradient, and for gradient columns.
For example the pairings of a column with infinitesimal motions
measure derivatives of the pin constraint in those directions.

Also some more KT calculus exports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Pack
variable [Through]

namespace Bud

/-- Virial scalar on the RHS of the dilation Ward identity. -/
def virial (x : Bud) : K :=
  -(2 * afAction x.lam x.X + x.σ^2 / 2 +
    ∫ᶻ n, x.pot n * x.ρ n ∂kProb2)

/-- Part of the gradient accounting for rotational variation. -/
def gust (x : Bud) : Sheaf :=
  fun v => mADens (fun n => (x.W n : KC)) (x.X v) - rang x.w (x.X v)

structure Ward (x : Bud) : Prop where
  phase (i) : phaseTap x.lam x.G x.X i = 0
  time : budPair x.lam x.G (x.X.rTime 0) = 0
  dil : budPair x.lam x.G x.X.rDil = x.virial
  turn (a) : budPair x.lam x.G (x.X.rTurn a) = budPair x.lam x.gust (x.X.rTurn a)

/-- A chain rule along a curve. -/
structure Chain (z : K → Bud) (y : Bud) : Prop where
  G : HasDifZ (G ∘ z) 0 1 (difZ G (z 0) y)
  ρ : HasDifZ (ρ ∘ z) 0 1 (difZ ρ (z 0) y)
  σ : HasDifZ (σ ∘ z) 0 1 (difZ σ (z 0) y)
  stress : HasDifZ (stress ∘ z) 0 1 (difZ stress (z 0) y)
  impact : HasDifZ (impact ∘ z) 0 1 (difZ impact (z 0) y)
  time : HasDifZ (time ∘ z) 0 1 (difZ time (z 0) y)
  virial : HasDifZ (virial ∘ z) 0 1 (difZ virial (z 0) y)
  gust : HasDifZ (gust ∘ z) 0 1 (difZ gust (z 0) y)
  pot : HasDifZ (pot ∘ z) 0 1 (difZ pot (z 0) y)
  ears (s : Mem.Stem) :
    HasDifZ (fun t => (s.put (z t)).ears) 0 1 ((s.put (z 0)).dEars y)

end Bud

namespace Mem

open Classical

namespace Stem

variable (s : Stem)

/-- Pairing formulas for gradient columns. The tests against infinitesimal
motions can be used just as well for individual chambers:
`budPair_single` reduces them to just one packet slot. -/
structure ColumnTests (ext : Bool) (p : ℝ) : Prop where
  dPins {y : Bud} : y.Fits s.can ext p → ∀ i k,
    budPair s.lam (s.geoCol i k) y.X = s.dPins y i k
  time {i} : s.Pin i → ∀ k,
    budPair s.lam (s.geoCol i k) (s.X.rTime 0) = arr4 1 0 0 0 k
  dil {i} : s.Pin i → ∀ k,
    budPair s.lam (s.geoCol i k) s.X.rDil = arr4 (s.can.τ i) 1 0 0 k
  turn {i} : s.Pin i → ∀ k a,
    budPair s.lam (s.geoCol i k) (s.X.rTurn a) =
      arr4 0 0 (a ⬝ᵥ s.body 0) (a ⬝ᵥ s.body 1) k
  geoCol_phase (i k j) : phaseTap s.lam (s.geoCol i k) s.X j = 0
  phCol_phase {i} : s.Active i → ∀ j,
    phaseTap s.lam (s.phCol i) s.X j = if i = j then 1 else 0
  phaseTest (α : Word) (i) :
    s.phaseTest (s.X.rPhase α) i = if s.Active i then α i else 0

/-- Linearized Ward identities at a solution. -/
structure Echoes (ext : Bool) (p : ℝ) : Prop where
  phase {y : Bud} : y.Fits s.can ext p → ∀ i, phaseTap s.lam (s.dG y) s.X i = 0
  time {y : Bud} : y.Fits s.can ext p → budPair s.lam (s.dG y) (s.X.rTime 0) = 0
  dil {y : Bud} : y.Fits s.can ext p →
    budPair s.lam (s.dG y) s.X.rDil = difZ Bud.virial s.toBud y

end Stem

class WardLaw : Prop where
  ward {x : Bud} : x.Air → x.Ward
  tests {s : Stem} {primary ext p} :
    s.Ready primary p → ext ≤ primary → s.ColumnTests ext p
  echoes {s : Stem} {primary ext p} :
    s.Ready primary p → ext ≤ primary → s.G = 0 → s.Echoes ext p

/-! ## KT calculus -/

namespace Stem

variable (s : Stem)

abbrev dρ : Bud → KS2 → K := difZ Bud.ρ s.toBud

abbrev dσ : Bud → K := difZ Bud.σ s.toBud

structure Variations (ext : Bool) (p : ℝ) : Prop where
  dG {y : Bud} : y.Fits s.can ext p → Sheaf.Fits s.can ext p (s.dG y)
  dρ {y : Bud} : y.Fits s.can ext p → EvenZ p (s.dρ y)
  dσ {y : Bud} : y.Fits s.can ext p → s.dσ y = integralZ kProb2 (s.dρ y)
  price {y : Bud} {q} :
    y.Fits s.can ext p → Price q y → Price (q - c 27) (s.dG y, s.dρ y, s.dσ y)
  dG_add {y z : Bud} :
    y.Fits s.can ext p → z.Fits s.can ext p → s.dG (y + z) = s.dG y + s.dG z
  dG_smul {y : Bud} :
    y.Fits s.can ext p → ∀ t : K, s.dG (t • y) = t • s.dG y
  dρ_add {y z : Bud} :
    y.Fits s.can ext p → z.Fits s.can ext p → s.dρ (y + z) = s.dρ y + s.dρ z
  dρ_smul {y : Bud} :
    y.Fits s.can ext p → ∀ t : K, s.dρ (t • y) = t • s.dρ y
  dσ_add {y z : Bud} :
    y.Fits s.can ext p → z.Fits s.can ext p → s.dσ (y + z) = s.dσ y + s.dσ z
  dσ_smul {y : Bud} :
    y.Fits s.can ext p → ∀ t : K, s.dσ (t • y) = t • s.dσ y
  dG_act {y : Bud} : y.Fits s.can ext p → ∀ r α,
    (s.act r α).dG (y.act r α) = Sheaf.act r α (s.dG y)
  dρ_act {y : Bud} : y.Fits s.can ext p → ∀ r α n,
    (s.act r α).dρ (y.act r α) (KS2.rotate r n) = s.dρ y n
  dσ_act {y : Bud} : y.Fits s.can ext p → ∀ r α,
    (s.act r α).dσ (y.act r α) = s.dσ y
  dG_vacant {P : Sheaf} {v} : Sheaf.Fits s.can ext p P → s.X v = 0 →
    s.dG { (0 : Bud) with X := P } v =
      ((1 / 2 : K) • (afG 0 (s.X + P) v - afG 0 (s.X - P) v) - afG 0 P v) +
      mADens (fun n => (s.pot n : KC)) (P v) - rang s.w (P v) - (v ⬝ᵥ s.nu) • P v
  dG_phase (α) :
    s.dG { (0 : Bud) with X := s.X.rPhase α } = s.G.rPhase α
  dρ_phase (α) : s.dρ { (0 : Bud) with X := s.X.rPhase α } = 0

end Stem

class HighCellarTheory : Prop where
  variations {s : Stem} {primary ext p} :
    s.Ready primary p → ext ≤ primary → s.Variations ext p
  joint {P R : Type} [Reps P R] {U : Set P} {s : P → Stem} {y : P → Bud} {q} :
    (∀ a ∈ U, ∃ primary p, (s a).Ready primary p ∧ (y a).Fits (s a).can primary p) →
    Stem.Joint s U → Bud.Joint y U → (∀ a ∈ U, Price q (y a)) →
    Sheaf.Joint (fun a => (s a).dG (y a)) U ∧
    LiftsOn (fun a : P × KS2 => (s a.1).dρ (y a.1) a.2) {a | a.1 ∈ U} ∧
    LiftsOn (fun a => (s a).dσ (y a)) U
  chain {C primary p ext} : DeckOK C primary p → ext ≤ primary →
    ∀ {z : K → Bud} {t} {y}, (∀ i ∈ delta, (z i).Fits C ext p) →
      Arc z → (∀ i ∈ delta, Price t (z i)) → HasDifZ z 0 1 y → Bud.Chain z y
  travel {s : K → Stem} {y : K → Bud} {primary p ext} {r} :
    ext ≤ primary → (∀ z ∈ delta, (s z).Ready primary p) →
    Arc s → (∀ z ∈ delta, Price (c 30) ((s z).chart - (s 0).chart)) →
    (∀ z ∈ delta, (y z).Fits (s z).can ext p) →
    Arc y → (∀ z ∈ delta, Price r (y z)) →
    Arc (fun z => ((s z).dG (y z), (s z).dρ (y z), (s z).dσ (y z)))

end Mem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
