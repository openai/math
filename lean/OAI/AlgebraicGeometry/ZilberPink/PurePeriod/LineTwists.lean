module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveSNCModel
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleFlagLine

/-!
# Twisting the FlagLine
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}

variable (C) (L : FlagLine s)

/-- Section of H^d ⊗ L. -/
def LPlus (d : ℕ) (t : C.T → ℂ) : Prop :=
  ∀ x, C.projModel.Twist d (fun y => t y / C.lineTransition L x y) x

/-- Section of H^d ⊗ L⁻¹. -/
def LMinus (d : ℕ) (t : C.T → ℂ) : Prop :=
  ∀ x, C.projModel.Twist d (fun y => t y * C.lineTransition L x y) x

variable {C L} {u v : C.T → ℂ} {d e : ℕ}

lemma LPlus.mul (hu : C.LPlus L d u) (hv : C.LMinus L e v) :
    (fun y => u y * v y) ∈ C.projModel.H (d+e) :=
  fun x _ hi => ((hu x).mul (hv x) hi).congr <|
    ((C.hl_lineTransition L x).eventually_ne (C.lineTransition_ne L x)).mono fun y hy => by
      dsimp only
      congr 1
      field_simp

lemma LMinus.mul (hu : C.LMinus L d u) (hv : ∀ x, C.HL L v x) :
    (fun y => u y * v y) ∈ C.projModel.H d :=
  fun x _ hi => ((hu x hi).mul ((hv x).ratio (C.hl_lineTransition L x) (C.lineTransition_ne L x))).congr <|
    ((C.hl_lineTransition L x).eventually_ne (C.lineTransition_ne L x)).mono fun y hy => by
      dsimp only
      field_simp

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
