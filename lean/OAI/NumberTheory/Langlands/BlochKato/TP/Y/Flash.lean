module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.RadTransfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Plain

/-!
# Pulse reader
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Shape

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable (h : Excellent A w B E)

variable [RadAPI] [IsReduced R]
variable (G : Type) [AddCommGroup G] [Finite G]

include h

lemma screen_slot :
    Screen A w B E (B.slot E G) (Label.factor G * Band.high.mass 0) (slotRead B E G) where
  ex := h
  stone := B.stone_pulse E G
  meet := Budget.slot_inf h.radial.closed
  compact d := (flat_sound h.radial).slot_compact d (0 : ℝ)
  finite d := by
    have a := (h.radial.pulse_tidy h.luminous.shimmers G d).finite
    rw [← Budget.slot_add (E := E) h.radial.closed] at a
    rw [Point.length_submodule]
    exact a
  mass d := by
    rw [size, Point.length_submodule]
    change E.dime (B.slot E G d).toAddSubgroup = _
    rw [Budget.slot_add h.radial.closed, h.radial.pulse_dime h.luminous.shimmers,
      h.dime_ray Band.high_pos, mul_left_comm]
  valid hx := {
    zero d := by rw [slotRead, slot, hx.pulse_nonpos le_rfl]; rfl
    le := hx.slot_le_budget
    mono _ := fun _ _ hd => hx.slot_mono hd le_rfl
    anti _ := fun _ _ hs => hx.slot_mono le_rfl hs
  }
  flat := by
    funext d s
    rw [slotRead, Budget.slot, slot, slot]
    refine congrArg (fun t : AddSubgroup (Pulse B G) =>
      Submodule.span E.R (t : Set (Pulse B G))) (pulse_eq ?_)
    simp only [cone, flat_family]
  unary x hp := by
    funext d s
    rw [slotRead, nick, map_smul, Budget.slot, slot, slot]
    refine congrArg (fun t : AddSubgroup (Pulse B G) =>
      Submodule.span E.R (t : Set (Pulse B G))) (pulse_eq ?_)
    rw [unary_cone h.radial.closed (poi_nonneg.mpr hp), cone, flat_family]
    rfl
  tri hx hy := funext fun d => funext fun s =>
    hx.triangle_slot h.radial hy h.luminous.shimmers G d s

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
