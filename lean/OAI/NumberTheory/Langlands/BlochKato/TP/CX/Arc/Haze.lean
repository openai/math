module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Fretwork
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Redeem

/-!
# Testing without the choice of VC lift

Even erasing at every vertex the *whole* image coming from
ambiguity of the VC lifts, and even testing after that only
on an adequate mask of vertices, we'll have recovery up to small cost.

The image from the drop kernel uses the very same path
(climb; enter test; shave) as the projection.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Filter TP Studio Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open FIN

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (T : Zoom A.E) (Q : Bench A p I)

abbrev skyDay (i : ↥Q.J) (n : ℕ) := (((Q.vx i).slot Q.day).X n).H 1

abbrev window (i : ↥Q.J) := T.Obj fun n => skyDay Q i (height p n)

def viaTest (i : ↥Q.J) : vcCable T Q i →ₗ[T.target.R] window T Q i :=
  (T.lin fun n => ((((Q.vx i).up Q.day_le_cold).slot.f (height p n)).H 1)).comp
    ((T.lin fun n => ((Q.rawTest.out i).f (height p n)).H 1).comp (vcClimb T Q i))

def haze (i : ↥Q.J) : Submodule T.target.R (window T Q i) :=
  (vcDrop T Q i).ker.map (viaTest T Q i)

def defog (M : Set ℕ) : T.Obj (fun n => ∀ i, skyDay Q i (height p n)) →ₗ[T.target.R]
    ∀ i : {i : ↥Q.J // i.val ∈ M}, window T Q i.val ⧸ haze T Q i.val :=
  LinearMap.pi fun i => (haze T Q i.val).mkQ.comp (T.lin fun _ => LinearMap.proj i.val)

def detect (M : Set ℕ) := (defog T Q M).comp (T.lin fun n => Q.shave (height p n))

/-- An adequate vertex mask: whenever x has another vertex y of width 1,
we can still find such y in the mask. In particular any mask retaining
two vertices of width 1 is adequate. -/
def Adequate (M : Set ℕ) : Prop :=
  ∀ x ∈ Q.J, (∃ y ∈ Q.J, x ≠ y ∧ A.b y = 1) →
    ∃ y ∈ Q.J, x ≠ y ∧ A.b y = 1 ∧ y ∈ M

theorem adequate_univ : Adequate Q Set.univ := by
  rintro x _ ⟨y,h,n,w⟩
  exact ⟨y,h,n,w,Set.mem_univ _⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
