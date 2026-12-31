module

public import OAI.NumberTheory.Langlands.Digit.WideMotion
public import OAI.NumberTheory.Langlands.Digit.DirectPi

/-!
# H1.6 and :T:Jensen input language

Our conventions:
* Fixed slit on log-frequency u. Matrix homs and bases step on slit
  (choose left-continuous boundary convention); depths can be any bounded
  measurable. Bounds and depth measurability are required only
  **after** denominator absorption (as we understand "in the graph
  presentation" for :T:Jensen).
* A common pair of labels throughout slit (pad auxiliaries).
  A fixed list of coordinate slots (typically ordered cyclic decomposition)
  per label; actual coordinate systems can vary by integral analytic iso
  on each step, analyticity of inverse also allowed.
* Analytic integral homs via column regularity, i.e. images given by
  Witt-coordinate-regular coefficient combinations.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit BLine

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

/-- A tuple of coordinate slots (e.g. cyclic). -/
structure Rack (p : ℕ) [Fact p.Prime] where
  index : Type
  [dec : DecidableEq index]
  [size : Finite index]
  slot : index → Type
  [add : ∀ i, AddCommGroup (slot i)]
  [finite : ∀ i, Finite (slot i)]
  [primary : ∀ i, PPower p (slot i)]

attribute [instance] Rack.dec Rack.size Rack.add Rack.finite Rack.primary

abbrev Rack.label (R : Rack p) := ∀ i, R.slot i

/-- Coordinate box of prescribed depths. -/
def Rack.box (R : Rack p) (d : R.index → ℝ) : DRaw p R.label :=
  dPi (fun i => shift (d i) (std p (DA p (R.slot i))))

/-- Matrix analytic-integral per slit piece. -/
structure Painted (S : Study K) (V : Set (BLine K))
    (m : ℝ → K → DA p D →ₗ[A] DA p E) : Prop where
  step : StepOn m (slit p)
  ink : ∀ u ∈ slit p, ∀ x : DA p D, S.MRegOn V (fun z => m u z x)

variable (p D)

/-- Coordinate boxes in a varying basis. -/
structure Pane where
  rack : Rack p
  basis : ℝ → Tilt p (Cp p) → DA p D ≃ₗ[AinfC p] DA p rack.label
  depth : ℝ → rack.index → ℝ

variable {p D}

def Pane.cell (P : Pane p D) (u : ℝ) (z : K) : DRaw p D :=
  (P.rack.box (P.depth u)).comap (locMap (P.basis u z).toLinearMap)

variable (S V)

structure Depth (R : Rack p) (w : ℝ) (d : ℝ → R.index → ℝ) : Prop where
  meas : ∀ i, AEMeasurable (fun u => d u i) (volume.restrict (slit p))
  bound : ∀ u ∈ slit p, ∀ i, |d u i| ≤ w

variable (p D E)

/-- Graph presentation with auxiliary direction unselected. -/
structure Page where
  src : Pane p D
  tar : Pane p E
  m : ℝ → Tilt p (Cp p) → DA p D →ₗ[AinfC p] DA p E
  den : ℝ → ℚ

variable {p D E}

def Page.arrow (P : Page p D E) (u : ℝ) (z : K) : DLoc p D →ₗ[A] DLoc p E :=
  (qmul p _ (-P.den u)).comp (locMap (P.m u z))

/-- A row presentation. -/
structure Rows (U : K → DShell p D) (w : ℝ) (P : Page p D E) : Prop where
  shape : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
    U z u = P.src.cell u z ⊓ (P.tar.cell u z).comap (P.arrow u z)
  paint : Painted S V P.m
  src_basis : Painted S V (fun u z => (P.src.basis u z).toLinearMap)
  tar_basis : Painted S V (fun u z => (P.tar.basis u z).toLinearMap)
  src_depth : Depth P.src.rack w P.src.depth
  tar_depth : Depth P.tar.rack w (fun u i => P.den u * logP p + P.tar.depth u i)

/-- A generator presentation. -/
structure Draws (U : K → DShell p E) (w : ℝ) (P : Page p D E) : Prop where
  shape : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
    U z u = P.tar.cell u z ⊔ (P.src.cell u z).map (P.arrow u z)
  paint : Painted S V P.m
  src_basis : Painted S V (fun u z => (P.src.basis u z).symm.toLinearMap)
  tar_basis : Painted S V (fun u z => (P.tar.basis u z).symm.toLinearMap)
  src_depth : Depth P.src.rack w (fun u i => ((-P.den u : ℚ) : ℝ) * logP p + P.src.depth u i)
  tar_depth : Depth P.tar.rack w P.tar.depth

/-- Graph presentation either direction, with width bound. -/
inductive Printed (U : K → DShell p D) (w : ℝ) : Digit.End → Prop where
  | rows {L : Type} [AddCommGroup L] {P : Page p D L} :
      Rows S V U w P → Printed U w .left
  | draws {L : Type} [AddCommGroup L] {P : Page p L D} :
      Draws S V U w P → Printed U w .right

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
