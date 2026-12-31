module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Shimmer

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sync
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps

/-!
# Solid plates of excellent budgets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent

open scoped NNReal
open Pad
variable {P D R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [CommRing R]

variable {B : Budget R (Cost P)} {E : Point} [Module E.R R]
  [B.Resonates E] [B.FiniteLength E]

variable {A : Chart P} {w : Widths} (hx : Excellent A w B E)
include hx

theorem solid_ribbon {I : Band} (hi : I.Pos) (s : Cost P) :
    (Aspect.ribbon A w I s).Solid (E.gauge R) (B.ribbon I s) where
  toValid := Aspect.ribbon_valid A w hi s
  ok := B.ribbon_tidy E hi s
  meet := B.ribbon_inf hx.radial.closed I s
  length p := (hx.mass hi s p).trans (Aspect.ribbon_vol ..).symm

theorem solid_ray {I : Band} (hi : I.Pos) :
    (Aspect.standard A w (I.mass 0)).Solid (E.gauge R) (B.ray I) where
  toValid := Aspect.standard_valid A w (Band.mass_nonneg hi _)
  ok := B.ray_tidy E hi
  meet := B.ray_inf hx.radial.closed I
  length p := (hx.dime_ray hi p).trans (Aspect.standard_vol ..).symm

theorem solid_pulse [IsReduced R] [RadAPI] (G : Type) [AddCommGroup G] [Finite G] :
    (Aspect.standard A w (Real.log (Nat.card G))).Solid (E.gauge _) (B.pulse G) where
  toValid := Aspect.standard_valid A w (Real.log_nonneg (by exact_mod_cast Nat.card_pos))
  ok := hx.radial.pulse_tidy hx.shimmers G
  meet := B.pulse_inf hx.radial.closed G
  length p := by
    refine (hx.radial.pulse_dime hx.shimmers G p).trans ?_
    rw [Aspect.standard_vol, hx.dime_ray Band.high_pos, mul_left_comm, Label.factor_mass]

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent
