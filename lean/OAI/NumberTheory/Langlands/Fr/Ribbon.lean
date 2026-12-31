module

public import OAI.NumberTheory.Langlands.Fr.Path
public import OAI.NumberTheory.Langlands.Fr.Degree

/-!
A vertically weighted chain of frame cells. Shared sweep language for
shells with meromorphic weights; cf. `shell:sorted`, `shell:crossing`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open Matrix Digit LatticeModifications.Period

section
variable (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]

/-- One link of the chain. `frame` spans the larger lattice;
to reach the smaller one multiply the selected columns by the tag. -/
@[ext] structure Cell where
  frame : Fr p ι
  pick : Finset ι
  factor : (FrameC p)ˣ

/-- End frames and arbitrary labels for cells. -/
@[ext] structure Ribbon (α : Type) where
  first : Fr p ι
  last : Fr p ι
  steps : List α

end

variable {p : ℕ} [Fact p.Prime] {ι : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "Mod" => Submodule A (ι → R)

open scoped Pointwise in
/-- Shift of a module by nonnegative depth. -/
def lag (d : ℝ) (M : Mod) : Mod :=
  ⨆ q : ℚ, ⨆ (_ : d ≤ q * logP p), boxBracket p q • M

variable [Fintype ι] [DecidableEq ι]

/-- Column lattice in the frame ring. -/
def deck (f : Fr p ι) : Mod := LinearMap.range (cols f.val)

namespace Cell

variable (c : Cell p ι)

def diagFr : (ι → (FrameC p)ˣ) →* Fr p ι :=
  MonoidHom.toHomUnits {
    toFun a := Matrix.diagonal fun i => (a i).val
    map_one' := Matrix.diagonal_one
    map_mul' _ _ := (Matrix.diagonal_mul_diagonal _ _).symm
  }

def lower : Fr p ι :=
  c.frame * diagFr (fun i => if i ∈ c.pick then c.factor else 1)

structure Fit : Prop where
  integral : ∃ a : A, algebraMap A R a = c.factor
  ord : ord c.factor.val = 1

/-- Weighted columns; weights are depths here. -/
def paint (d : ι → ℝ) : Mod :=
  ⨆ i ∈ c.pick, lag (d i) (Submodule.span A {c.frame.val.col i})

end Cell


namespace Ribbon

variable {α : Type} (r : Ribbon p ι α) (c : α → Cell p ι)

/-- Successive cells meet: consecutive lower and upper layers coincide. -/
def Joins : List α → Mod → Mod → Prop
  | [], U, L => U = L
  | a :: l, U, L => U = deck (c a).frame ∧ (c a).Fit ∧ Joins l (deck (c a).lower) L

def Fit : Prop := Joins c r.steps (deck r.first) (deck r.last)

structure Ordered (w : α → ι → ℝ) (T : ℝ) : Prop where
  mem : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, w a i ∈ Set.Icc 0 T
  desc : r.steps.Pairwise fun a b =>
    ∀ i ∈ (c a).pick, ∀ j ∈ (c b).pick, w b j ≤ w a i

def sum (f : α → ι → ℝ) : ℝ :=
  (r.steps.map fun a => ∑ i ∈ (c a).pick, f a i).sum

/-- Heated module, weights in depth units. -/
def melt (d : α → ι → ℝ) : Mod :=
  deck r.last ⊔ ⨆ a ∈ r.steps, (c a).paint (d a)

/-- Heated shell, weights in temperature units. -/
def shell (Rₛ : ℝ → Ribbon p ι α) (C : α → Cell p ι)
    (g b : GL ι ℚ_[p]) (T : ℝ) (w : ℝ → α → ι → ℝ) : DShell p (Rel g b) :=
  fun u => shape g b
    ((Rₛ u).melt C (fun a i => w u a i * Real.exp (-u)) ⊔
      deep p ι (T * Real.exp (-u)))


variable (Rₛ : ℝ → Ribbon p ι α) (C : α → Cell p ι)

structure Based (g b : GL ι ℚ_[p]) (T : ℝ) : Prop where
  step : StepOn Rₛ (slit p)
  fit : ∀ u ∈ slit p, (Rₛ u).Fit C
  le : lat b ≤ lat g
  lower : SubTo T (fun _ => rat b) (fun u => (Rₛ u).last)
  upper : SubTo T (fun u => (Rₛ u).first) (fun _ => rat g)

structure Weights (T : ℝ) (w : ℝ → α → ι → ℝ) : Prop where
  nonneg : 0 ≤ T
  cont : ∀ a i, Continuous (fun u => w u a i)
  ord : ∀ u ∈ slit p, (Rₛ u).Ordered C (w u) T

/-- Integrated sum over picked coordinates. -/
def bill (f : ℝ → α → ι → ℝ) : ℝ :=
  ∫ u in slit p, (Rₛ u).sum C (f u)


variable (g b : GL ι ℚ_[p]) (T : ℝ)
local notation "sh" => shell Rₛ C g b
local notation "y" => rate g (fun u => Ribbon.first (Rₛ u))
local notation "P" => physical p (Rel g b)

structure Calibrated (w : ℝ → α → ι → ℝ) : Prop where
  window : (P).Window 0 T (sh T w)
  lower (u) (hu : u ∈ slit p) :
    path g b (fun v => (Rₛ v).last) T u ≤ sh T w u
  upper (u) (hu : u ∈ slit p) :
    sh T w u ≤ path g b (fun v => (Rₛ v).first) T u
  cost : (P).cost (sh T w) = y*T + bill Rₛ C w
  norm : (P).dSq (sh T w) (P).std = y*T^2 + bill Rₛ C (fun u a i => w u a i ^ 2)

/-- Conclusion to be proved assuming Based T. -/
structure Exact : Prop where
  first : Bounds g b (fun u => (Rₛ u).first) T
  last : Bounds g b (fun u => (Rₛ u).last) T
  cal {w} : Weights Rₛ C T w → Calibrated Rₛ C g b T w
  metric {t s : ℝ} {w w'} (ht : t ≤ T) (hs : s ≤ T)
      (hw : Weights Rₛ C t w) (hw' : Weights Rₛ C s w') :
    (P).dSq (sh t w) (sh s w') =
      y*(t-s)^2 + bill Rₛ C (fun u a i => (w u a i - w' u a i)^2)

end Ribbon


class RibbonAPI (p : ℕ) [Fact p.Prime] : Prop where
  exactness {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}
    {r : ℝ → Ribbon p ι α} {c : α → Cell p ι}
    {g b : GL ι ℚ_[p]} {T : ℝ} (h : Ribbon.Based r c g b T) : Ribbon.Exact r c g b T

end OAI.NumberTheory.Langlands.Fr
