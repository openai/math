module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.EN.EvalGood
public import OAI.NumberTheory.Langlands.GaussianDefs

/-!
# Physical local states

`D : Horizon v F`: At the place `v`, registers `F`,
we have an integrated geometry of *states*, isometrically
embedded via `D.rep` in the local arithmetic system,
and also (via `D.image`) at each evaluation.

*Regular states* are the states with the `reg` property;
or their images with `D.Regular`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence

open Arith EN ProbabilityTheory

variable {K : LabelKit} {R : Arith} [HaveSys]

structure Horizon (v : R.Place) (F : Regs K.groupoid R) where
  loc : Geo K
  fiber (ω : v.Eval) : Geo K
  reg {A} : State loc A → Prop
  eval (ω) {A} : State loc A → State (fiber ω) A
  rep : Print loc v.system F.toSGFun 1
  image (ω : v.Eval) : Print (fiber ω) ω.system F.toSGFun 1

namespace Horizon
variable {v : R.Place} {F : Regs K.groupoid R} (D : Horizon v F)

def Regular {A} (x : v.system (F.row A)) : Prop :=
  ∃ y, D.reg y ∧ D.rep y = x

structure Valid : Prop where
  good : EvalGood D.loc v.law D.fiber D.reg D.eval
  sections {A} (x : State D.loc A) : D.reg x → v.sections.Good (D.rep x)
  eval (ω) {A} (x : State D.loc A) : D.reg x →
    v.sections.rep (D.rep x) ω = D.image ω (D.eval ω x)
  regular {A} (x : State D.loc A) :
    D.reg x ↔ ∃ M, ∀ᵐ ω ∂v.law, dist (v.sections.rep (D.rep x) ω) 0 ≤ M
  law (ω) {A} (x y : State (D.fiber ω) A) :
    displacement (D.image ω x) (D.image ω y) = gaussianReal 0 (dist x y ^ 2).toNNReal

end Horizon
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence

