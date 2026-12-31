module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Along
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rate
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Prod

/-! # Changing pole space in the global model -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Module ℝ P] [Module ℝ Q]
  (g : P →ₗ[ℝ] Q)

/-- Map on arithmetic costs. -/
def mapCost : Cost P →ₗ[ℝ] Cost Q :=
  (Finsupp.mapRange.linearMap g).prodMap LinearMap.id

@[simp] theorem mapCost_fst (c : Cost P) (i : ℕ) : (mapCost g c).1 i = g (c.1 i) := rfl
@[simp] theorem mapCost_snd (c : Cost P) : (mapCost g c).2 = c.2 := rfl

@[simp] theorem mapCost_poi (i : ℕ) (d : P) :
    mapCost g (poi i d) = poi i (g d) := by
  apply cost_ext
  · intro j
    simp only [mapCost_fst, poi_fst, Finsupp.single_apply]
    split <;> simp
  · intro; rfl

@[simp] theorem mapCost_mark (q : ℕ × ℕ) (a : ℝ × ℝ) :
    mapCost g (mark P q a) = mark Q q a :=
  cost_ext (fun _ => map_zero g) (fun _ => rfl)

theorem mapCost_seat {ι : Type} [Fintype ι] (f : ι ↪ ℕ) (p : ι → P) :
    mapCost g (seat f p) = seat f (fun i => g (p i)) := by
  apply cost_ext
  · intro j
    rw [mapCost_fst]
    by_cases h : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      simp
    · rw [seat_off _ _ h, seat_off _ _ h, map_zero]
  · intro; simp

variable [Lattice P] [Lattice Q]

/-- An inf-preserving linear map of pole spaces respecting widths. -/
structure Chart.Respects (A : Chart P) (A' : Chart Q) : Prop where
  inf (x y : P) : g (x ⊓ y) = g x ⊓ g y
  width (x : P) : A'.width (g x) = A.width x

variable {g} {A : Chart P} {A' : Chart Q} (w : Widths)

namespace Chart.Respects

variable (hg : A.Respects g A')
include hg

theorem mapCost_inf (c d : Cost P) :
    mapCost g (c ⊓ d) = mapCost g c ⊓ mapCost g d :=
  cost_ext (fun _ => hg.inf ..) (fun _ => rfl)

theorem gw (i : Axis) (c : Cost P) : A'.gw i (mapCost g c) = A.gw i c := by
  cases i
  · exact hg.width _
  · rfl

theorem wide (i : Axis) (c : Cost P) :
    A'.wide w i (mapCost g c) = A.wide w i c := by
  rw [Chart.wide, Chart.wide, hg.gw]

theorem breadth (s d : Cost P) (i : Axis) (r : ℝ) :
    A'.breadth w (mapCost g s) (mapCost g d) i r = A.breadth w s d i r := by
  rw [Chart.breadth, Chart.breadth, hg.wide, hg.gw]

theorem rest (S : Finset Axis) (c : Cost P) :
    A'.rest w S (mapCost g c) = A.rest w S c := by
  simp only [Chart.rest, factor, hg.wide]

theorem vol (c : Cost P) : A'.vol w (mapCost g c) = A.vol w c := by
  simpa using hg.rest w ∅ c

theorem density (s d : Cost P) :
    A'.density w (mapCost g s) (mapCost g d) = A.density w s d := by
  funext r
  rw [Chart.density, Chart.density, ← map_smul, ← map_add, hg.vol]

theorem rate (I : Band) (S : Finset Axis) (s d : Cost P) :
    A'.rate w I S (mapCost g s) (mapCost g d) = A.rate w I S s d := by
  apply Band.integral_congr
  intro r _
  rw [← map_smul, ← map_add, hg.rest]

end Chart.Respects

/-- Restrict to a new pole space along a map respecting widths and lattice. -/
abbrev restrictPole {R : Type} [CommRing R] (B : Budget R (Cost Q))
    (hg : A.Respects g A') : Budget R (Cost P) :=
  B.along (mapCost g) hg.mapCost_inf

theorem Excellent.restrictPole [IsOrderedAddMonoid Q]
    [IsOrderedAddMonoid P] [PosSMulMono ℝ P] {w : Widths}
    {R : Type} [CommRing R] {B : Budget R (Cost Q)} {E : Point} [Module E.R R]
    (hx : Excellent A' w B E) (hg : A.Respects g A') :
    Excellent A w (restrictPole B hg) E where
  radial := B.along_radial _ _ E hx.radial
  luminous := B.along_luminous _ _ hx.radial.closed hx.luminous
  mass {I} h s d := by
    rw [Pad.restrictPole, B.along_ribbon _ _ hx.radial.closed, hx.mass h, hg.density]
  negative {I s d i} h := by
    rw [Pad.restrictPole, B.along_ribbon _ _ hx.radial.closed]
    exact hx.negative (i := i) (fun r hr => by rw [hg.breadth]; exact h r hr)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
