module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.InteriorJetCharges
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload


open OAI.Analysis.AsymptoticField.Entropy OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

variable [p : Params]

abbrev FPath (m : ℕ) := SmTime.ModelPath m (scalePower (p.S 218))

variable {m : ℕ}

def Spare (f : FPath m) : Prop :=
  ∃ g, Represents g f ∧ PolyGrowth (fun i => (g i).order (m + 1))

structure Tucked (a b : Hyper ℝ) (f : FPath m) : Prop where
  span : Span a b
  spare : Spare f
  zero : ∀ t, t ∉ Ico a b → SmTime.trace f t = 0
  warp : Warp a b rateGT widthGT (fun t => SolX.evalLift (SmTime.trace f t))

def locker (m : ℕ) (a b : Hyper ℝ) : Submodule 𝓡 (FPath m) :=
  (Submodule.span 𝓡 {f : FPath m | Tucked a b f}).topologicalClosure

theorem locker_closed (a b : Hyper ℝ) : IsClosed (locker m a b : Set (FPath m)) :=
  isClosed_closure

theorem Tucked.mem {a b} {f : FPath m} (h : Tucked a b f) : f ∈ locker m a b :=
  (Submodule.span 𝓡 _).le_topologicalClosure (Submodule.subset_span h)

/-! ## Views and shelves for the two chambers -/

open CapsuleExposure RegularStages

/-- Minus weather, entry, flash, exit proxies. -/
abbrev PVM := Fog ×ₚ Fax ×ₚ Fax ×ₚ Fax
/-- Main weather, entry, flash proxies. -/
abbrev PVP := Sky ×ₚ Fax ×ₚ Fax

namespace Shelf

def minus : Submodule 𝓡 PVM.X :=
  ((locker _ 0.020 0.055).prod ⊤).prod <|
    (locker _ 0.020 0.030).prod <|
    (locker _ 0.030 0.042).prod (locker _ 0.042 0.055)

def main : Submodule 𝓡 PVP.X :=
  ((locker _ 0.130 0.180).prod ⊤).prod <|
    (locker _ 0.130 0.147).prod (locker _ 0.147 0.153)

end Shelf

/-- Receipt for use in history accounting. -/
class ShelfLaw : Prop where
  minus_closed : IsClosed (Shelf.minus : Set PVM.X)
  main_closed : IsClosed (Shelf.main : Set PVP.X)
  minus_bits : LowBits (p.B 998) (Shelf.minus : Set PVM.X)
  main_bits : LowBits (p.B 998) (Shelf.main : Set PVP.X)

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
