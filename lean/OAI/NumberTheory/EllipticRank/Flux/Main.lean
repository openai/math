module
public import OAI.NumberTheory.EllipticRank.Flux.Predict
public import OAI.NumberTheory.EllipticRank.Flux.Answer
public import OAI.NumberTheory.EllipticRank.Flux.Delivers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

theorem reduction (pt : Plate.Theorem) (xt : Solver) : Theorem := by
  refine ⟨prediction,?_⟩
  intro z _ m r a ok setup t
  let p : Job m := ⟨a,r,ok,setup.double⟩
  exact Job.Mix.answer (p := p) (fun d => d.delivers pt xt setup t)

end OAI.NumberTheory.EllipticRank.Flux
