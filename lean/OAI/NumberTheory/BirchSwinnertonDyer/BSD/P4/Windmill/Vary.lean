module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Close


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill

open _root_.CategoryTheory CategoryTheory Category
open Weft Annulus Probe SharedCat Adic P3 Paired Vol

variable {P : Probe.{0}} (p : ℕ) {R : ℤ → P.RAb} (s : Sums R)

abbrev degree (i : ℤ) : ℝ := i

abbrev Chain := ∀ i, (s i).pt ⟶ (s (i+1)).pt

abbrev Lot := ∀ i, Subobject (s i).pt

/-- Price via varying from a unipotent differential to d with fixed
lattices. -/
structure Vary (d : Chain s) (B : Lot s) (price : ℝ) where
  L : Lot s
  scale : ∃ c : ℤ → ℤ, Bound.Poly degree (fun i => c i) ∧ ∀ i, L i = Adic.scale p (c i) (B i)
  D : Ink (fun i => (L i : P.RAb))
  d₀ : Chain s
  sq (i) : d₀ i ≫ d₀ (i+1) = 0
  mild (i) : IsNilpotent ((Blocks.ofD s d₀).p i - 𝟙 _ : End (R i))
  low (i) : D.sat0.d i (i+1) ≫ (L (i+1)).arrow = (L i).arrow ≫ d₀ i
  high (i) : D.sat1.d i (i+1) ≫ (L (i+1)).arrow = (L i).arrow ≫ d i
  killed (i) : ∃ n : ℕ, p^n • 𝟙 (D.sat1.homology i) = 0
  cost : Fined D.sat0 → Fined D.sat1 → ν D.sat1 - ν D.sat0 = price

section

variable {C : Type*} [Category* C] [Preadditive C]
variable {X Y : ℤ → C} (s : Sums X) (t : Sums Y)

def whole (ρ : ∀ i, Retract (Y i) (X i)) (i : ℤ) : Retract (t i).pt (s i).pt where
  i := (t i).map (s i) (ρ _).i (ρ _).i
  r := (s i).map (t i) (ρ _).r (ρ _).r
  retract := by rw [BinSum.map_map, Retract.retract, Retract.retract, BinSum.map_id]

def basic (i : ℤ) : (s i).pt ⟶ (s (i+1)).pt := (s i).snd ≫ echo s i
def reverse (i : ℤ) : (s (i+1)).pt ⟶ (s i).pt := πecho s i ≫ (s i).inr

end

variable {S : ℤ → P.RAb} (t : Sums S)

/-- On the kernel the differential is the basic one (echo). -/
def Echo (ρ : ∀ i, Retract (S i) (R i)) (d : Chain s) : Prop :=
  ∀ i, (𝟙 _ - (whole s t ρ i).r ≫ (whole s t ρ i).i) ≫ (d i - basic s i) = 0

def BoundD (A : Lot s) (d : Chain s) : Prop :=
  Bounded p degree A (fun i => A (i+1)) d

/-- Projection from an intermediate band onto a shallow slot complex.
Paired split quotient, with basic pairing differential on kernel. -/
structure Project (A : Lot s) (B : Lot t) (d : Chain s) (e : Chain t) where
  ρ (i) : Retract (S i) (R i)
  comm (i) : d i ≫ (whole s t ρ (i+1)).r = (whole s t ρ i).r ≫ e i
  echo : Echo s t ρ d
  down : Bounded p degree A B (fun i => (whole s t ρ i).r)
  up : Bounded p degree B A (fun i => (whole s t ρ i).i)
  bound : BoundD p s A d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill
