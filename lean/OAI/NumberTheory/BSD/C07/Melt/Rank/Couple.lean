module

public import OAI.NumberTheory.BSD.C07.Trial.Rig
public import OAI.NumberTheory.BSD.C07.Melt.Fridge

/-!
# Single-trial coupled system
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank
open Trial

/-- Marker scope and frozen widths. -/
structure SetUp (κ η : Type) where
  Y : Scope
  Z : Scope
  J : Scope
  view : View κ Y
  z : η ≃ Z

variable {κ η : Type}

abbrev oneSet (r : Rig) (i : κ) (a₀ : κ → ℚ) : SetUp κ Unit :=
  ⟨{r.y}, {r.z}, r.base, .one r.y i a₀, Equiv.ofUnique _ _⟩

variable [RFClosed] {S : ArithSys} {E : Geo} [Finite κ] [Finite η]

abbrev SetUp.run (f : SetUp κ η) (T : Thermos S E κ) (B : Box) (w : ℝ) :
    Coupled S E E .E .E κ η f.Y f.Z f.J :=
  ⟨T.pkt, T.marks, B, w, f.view, f.z⟩

end OAI.NumberTheory.BSD.C07.Rank

namespace OAI.NumberTheory.BSD.C07.Trial

variable [RFClosed] {S : ArithSys} {E : Geo} {κ : Type} [Finite κ]

/-- The selected pair. For calibration, `a₀` freezes all the
non-selected widths. -/
abbrev Thermos.couple (T : Thermos S E κ)
    (r : Rig) (i : κ) (a₀ : κ → ℚ) (B : Box) (w : ℝ) :
    Coupled S E E .E .E κ Unit {r.y} {r.z} r.base :=
  (Rank.oneSet r i a₀).run T B w

end OAI.NumberTheory.BSD.C07.Trial
