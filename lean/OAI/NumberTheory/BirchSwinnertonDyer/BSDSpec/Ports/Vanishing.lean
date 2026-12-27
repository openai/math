module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Harmonic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Level


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal


namespace Disk

/-- Existence of the formal simplex complexes, and agreement of all
choices and both cohomologies (taking limits in the base category or
doing so after embedding in Pro). -/
def Completed {P : Plaza} {L : Alphabet P} {B : Board L ℂ}
    {D : Dock B} (Y : Test ⥤ D.Obj)
    {C : Type 1} [LargeCategory C] [Abelian C] (H : D.Obj ⥤ C) : Prop :=
  let J : C ⥤ Pro C := Ind.yoneda.rightOp
  Nonempty (Cube Y H) ∧
    ∃ _ : Abelian (Pro C), Nonempty (Cube Y (H ⋙ J)) ∧
      ∀ (c : Cube Y H) (k : Cube Y (H ⋙ J)) (n : ℤ),
        Nonempty (J.obj (c.chain.homology n) ≅ k.chain.homology n)

variable {X : Machine} (G : Storm X.D) {I : Type} (A : I → Item X)

/-- Disk passes vanishing test for the family. -/
def Pass (d : Closed) : Prop :=
  ∀ (i : Index) (j : I) (c : Cube (A j).system (G.grow i d)) (n : ℤ),
    IsZero (c.chain.homology n)

/-- Regular if every disk of positive radius in some neighborhood passes. -/
def Regular (z : ℂ) : Prop :=
  ∃ U ∈ 𝓝 z, ∀ d : Closed, 0 < d.r → d.set ⊆ U → Pass G A d

def irregular : Set ℂ := {z | ¬ Regular G A z}

/-- Irregular points, their conjugates, and zero. -/
def sigma : Set ℂ :=
  let E := irregular G A
  insert 0 (E ∪ starRingEnd ℂ '' E)

/-- Budgets on the whole plane.

* One positive measure of cubic growth budgets the exception set sigma.
  Also disks of measure below one pass (for positive radius).
* Length bounds in disk cohomology by a measure of quadratic growth per
  entry, independent of ultrafilter. Also uniform degree range.
* The absolute values of the log singularity coefficients in `Sparks`,
  for all models, are bounded by lengths at **point disks**. -/
def Margin (k : ℤ) : Prop :=
  (∃ ν, Budget ν 3 ∧ (∀ z ∈ sigma G A, 1 ≤ ν {z}) ∧
    ∀ d : Closed, 0 < d.r → ν d.set < 1 → Pass G A d) ∧
  (∀ j, ∃ β, Budget β 2 ∧
    ∀ d : Closed, ∀ i, ∀ (c : Cube (A j).system (G.grow i d)),
      (∀ n, n ≤ 0 ∨ k ≤ n → IsZero (c.chain.homology n)) ∧
      ∑' n, lengths (G.W i) c.chain n ≤ β d.set) ∧
  ∀ j e Q, Models (A j).system e Q → ∀ z r v, Central Q.potential z r v →
    ∀ i, ∀ (c : Cube (A j).system (G.grow i ⟨z, 0, le_rfl⟩)),
      ENNReal.ofReal |r| ≤ ∑' n, lengths (G.W i) c.chain n

/-- Family conclusions, with this actual disk exception locus. -/
def Dawn (k : ℤ) : Prop :=
  let E := irregular G A
  Daylight A E ∧ Margin G A k ∧
    ∀ z ∈ domain E, ∃ ε > 0, Metric.closedBall z ε ⊆ domain E ∧
      ∀ d : Closed, 0 < d.r → d.set ⊆ Metric.closedBall z ε → Pass G A d

end Disk

/-- Curvature formula, vanishing and harmonicity on a disk realization. -/
def VanishesOn (X : Machine) (G : Disk.Storm X.D) : Prop :=
  Disk.Records G ∧
    (∀ (a : Disk.Item X) i d, Disk.Completed a.system (G.grow i d)) ∧
    ∃ k, ∀ (I : Type) [Finite I] (A : I → Disk.Item X), Disk.Dawn G A k

/-- Existence version. -/
def DiskVanishing (X : Machine) : Prop := ∃ G, VanishesOn X G

theorem DiskVanishing.harmonicity {X : Machine} (h : DiskVanishing X) :
    Harmonicity X := by
  obtain ⟨G, _, _, _, good⟩ := h
  exact fun I _ A => ⟨_, (good I A).1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
