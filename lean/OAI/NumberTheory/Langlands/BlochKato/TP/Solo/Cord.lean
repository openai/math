module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.MatrixOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gamma

/-!
# Crossing and compression: the criterion
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Function Studio Studio.Fabric Studio.Fabric.Op CX Scale


section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {J L : Type}

abbrev Cord (F : Fabric R D) (J L : Type) :=
  Matrix J L (F.Op F ∅ 0)

abbrev through [Fintype L] (u : Cord F J L) {s d i} :
    (L → (F.slot s d).H i) →ₗ[R] (J → (F.slot s d).H i) :=
  mh (mcut u (Set.empty_subset s)) i (add_zero d).le

def Firm [Fintype L] (u : Cord F J L) : Prop :=
  ∀ {s d i}, Injective (through u (s := s) (d := d) (i := i))

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {E : Point} {U P X : Hull E I K}
variable {J L : Type}

structure Steady (X : Hull E I K) (u : Cord X.F J L) : Prop where
  stirs : ∀ j l, (u j l).Stirs X.spin X.spin I.e

variable [Fintype J] [Fintype L]

/-- Transversality before catalytic transport. -/
def Cross (dock : Dock U P X) (Use : Fabric E.R (HD I K) → Prop)
    (u : Cord X.F J L) (π : Cord P.F L J) : Prop :=
  ∀ {s d i}, Pier Use s d i → ∀ (p : J → P.co s d i) (x : L → X.co s d i),
    (∀ j, dock.Pair (p j) (through u x j)) → through π p = 0 → x = 0

/-- Transversality for catalytic comparison. -/
def Sheer {ι : Type} [Fintype ι] {dock : Dock U P X}
    (k : Rack ι J dock) (u : Cord X.F J L) (π : Cord P.F L J)
    (s : Set (HD I K)) (d : HD I K) (i : ℤ) : Prop :=
  ∀ p x, (p, through u x) ∈ k.gamma s d i → through π p = 0 → x = 0

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
