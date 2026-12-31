module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Flat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-!
# Shortening respects masks

Primitive positive-fare crossing condition on the X,Y joint
recipe.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Filter Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

open scoped Ac

variable {P : PairYears K S} {r : ℝ} {s : P.Slides} {M : Type}

abbrev shorten (h : P.Regular U r s) (m : S.Records) (b : Batch (P.yr.machine m).N) :
    Mor (meal U (P.wide.lamp m) b) (h.incl (meal U (P.yr.lamp m) b)) :=
  h.relayable.down ((P.wide.viewer m).obj b) ((P.yr.viewer m).obj b)
    (fun i => (s i).down ((P.yr.machine m).value b i))

def Cross (h : P.Regular U r s) (m : S.Records) (F : Face) (wide : Qty → Prop)
    (c : Recipe U (P.wide.lamp m) M) (d : Recipe U (P.yr.lamp m) M) : Prop :=
  ∀ {q b y k a}, wide q →
    Swell (P.yr.machine m) (m.station U F) q b y k a →
    ∀ z, (shorten h m b).push (c.k q b z) ≤ h.incl.sub (d.k q b z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
