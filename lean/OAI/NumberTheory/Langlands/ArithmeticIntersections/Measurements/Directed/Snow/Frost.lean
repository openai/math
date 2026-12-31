module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cloud
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow.Crisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.PlainAPI

/-! Snow clouds, for horizontal curvature with neutral data. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow

open CategoryTheory.Langlands

open scoped Ac
open Filter Spindle

variable {I : Type} {c : Clock I}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {F : Frame c D} (h : F.Valid)
variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    (M : Motor (kit C) F)

def frost : Cloud (kit C) h where
  engine := M
  pigment _ _ := 0
  obs := obs c

variable [QLinear C]

theorem frost_valid [PairAPI.{0}] [SingAPI D] (l : M.Law) (cr : Crisp M) :
    (frost h M).Valid where
  engine := l
  obs := obs_law
  mass X := by
    have g := cr X X rfl (fun _ ↦ aid _)
    simp only [l.id, Length.rk_aid] at g
    exact tendsto_nhds_unique g X.valid.size_limit
  scan := scan M Vapor.read (Vapor.read_zero h) cr

omit [TensorMeasured D] [QLinear C] in
theorem frost_duels (duel : Junction.PlainTheorem) :
    Pricing.HasDuels c.timer (kit C) (frost h M).obs :=
  duel C (kit C) c.timer (obs c) (fun _ ↦ rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ trivial) obs_law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
