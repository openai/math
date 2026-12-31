module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Ignition
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Flame API

Emitter spindle with marker cartridge and Tell laws on all slots, with
finite pin ignition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections ID

structure Flame (E : Base) [E.Valid] (w : ℝ) {μ : Type} (a : μ → ℝ)
    (s : Mixed.Spindle E.R) (c : Cartridge μ (s.X w).Cutᵒᵈ) : Prop where
  valid : s.Valid E.pal Set.univ 1
  pristine : Pristine c (fun x => (s.X w).Clear x.ofDual)
  tells : c.Tells UFrame.omega.ultra w a (breadth 0 a)⁻¹
  tellsAt (F : GField) (f : Profile F.G) :
    c.TellsAt UFrame.omega.ultra w a (breadth 0 a)⁻¹ (OrderDual.toDual (s.slot w F f)) f.mass
  ignition : Ignition s w c

class FlameAPI : Prop where
  exists_flame (E : Base) [E.Valid] {μ : Type} [Finite μ] [Nonempty μ] {w : ℝ} {a : μ → ℝ}
    (hw : 0 < w) (ha : ∀ i, 0 < a i) (rat : ∀ i, ∃ x : ℚ, (x : ℝ) = a i) :
    ∃ s c, Flame E w a s c

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
