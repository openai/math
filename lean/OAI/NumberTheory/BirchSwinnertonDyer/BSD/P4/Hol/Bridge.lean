module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Index


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol

open BSD.P2

/-- Four division tables in one geometric pencil. -/
structure Bridge where
  P : Pencil
  w : ℚ
  geom : P.IsGeom
  I : Bool → Log.Shape
  J : Log.Shape
  K : Log.Shape
  A (σ : Bool) : Masks.Table P w (I σ)
  B : Masks.Table P w J
  C : Masks.Table P w K
  eligible (σ : Bool) : Set (I σ)
  select : K → Bool
  kill (σ i) : i ∉ eligible σ →
    ∃ k, C.pt k = (A σ).pt i ∧ C.dep k = (A σ).dep i ∧ select k ≠ σ
  fee : Pole
  admA (σ) : (A σ).Admissible fee
  admB : B.Admissible fee
  admC : C.Admissible fee

def D (n : ℕ) := Real.exp (Real.log n ^ 4)
def N (n : ℕ) : ℕ := ⌈D n⌉₊

/-- Log bound for short data. -/
def shortScale (n : ℕ) : ℝ := Real.log n ^ 5

theorem shortScale_nonneg (n : ℕ) : 0 ≤ shortScale n :=
  pow_nonneg (Real.log_natCast_nonneg _) _

/-- Through this duration we will use the comparison criteria.
Generous to allow harmless offsets. -/
def duration (n : ℕ) : ℝ := 10 * N n + 10

/-- A fixed unit allowance at a finite set of rational places. -/
def gate (F : Finset (Place ℚ)) : Pole := ∑ v ∈ F, Pole.atBase v

abbrev Sec (α : Type*) := LocallyConstant ArchSector α

/-- Absolute place belonging to sector. -/
def Over (x : AbsPlace) (γ : ArchSector) : Prop :=
  ∀ z, x.abs z = ‖γ.emb z‖

namespace Bridge

/-- A slot in simultaneous realization, tagged by any natural number. -/
@[instance_reducible] def slot (L : Bridge) (tag : ℕ) : PencilSlot :=
  ⟨L.P, L.geom.coded, L.w, L.admB.pos, tag⟩

open Classical in
/-- Eligible indices. -/
@[instance_reducible] def E (L : Bridge) (σ : Bool) : Log.Shape :=
  Log.Shape.of (L.eligible σ)

/-- Patch tags and localization criterion for one of the two A–B pairs.
The rank loss pole η permits a better-on-average than worst-case estimate.
-/
structure Cloud (n : ℕ) (L : Bridge) (σ : Bool) where
  tag : Log.Shape
  tagA : L.I σ → Sec tag
  tagB : L.J → Sec tag
  loss : ∃ η : Pole, 0 ≤ η ∧ η.width ≤ ((D n) ^ 3)⁻¹ ∧
    ∀ x γ, Over x γ → ∀ s : Set tag, (L.A σ).Coupled L.B x.abs
      {i | tagA i γ ∈ s} {j | tagB j γ ∈ s}
      (duration n) 1 (η (.inl x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge
