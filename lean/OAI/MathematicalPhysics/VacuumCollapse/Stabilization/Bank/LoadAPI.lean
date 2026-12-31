module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.Load
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeviceWorks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank

open Stabilization

/-! # Properties of east field extension -/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching
open SmoothBranching.Stab Stabilization.Branching.Stab Filter Set

class LoadAPI : Prop where
  load_per {E : Type} [AddCommGroup E] [Module ℝ E]
      (P : ℝ) (f : V 4 → E) : Ground.Per (load P f) univ
  load_periodic {E : Type} [AddCommGroup E] [Module ℝ E]
      {P : ℝ} (hp : 0 < P) (f : V 4 → E) : Function.Periodic (load P f) P
  load_congr {E : Type} [AddCommGroup E] [Module ℝ E]
      (P : ℝ) {f g : V 4 → E} :
    EqOn f g eastWindow → load P f = load P g
  load_agree {E : Type} [AddCommGroup E] [Module ℝ E]
      {P : ℝ} {f : V 4 → E} (hf : Function.Periodic f (tx P 0)) :
    EqOn (Ground.uncurry (load P f)) f eastWindow
  load_indep {E : Type} [AddCommGroup E] [Module ℝ E]
      {P Q : ℝ} {f : V 4 → E}
      (hp : Function.Periodic f (tx P 0)) (hq : Function.Periodic f (tx Q 0)) :
    load P f = load Q f
  load_add {E : Type} [AddCommGroup E] [Module ℝ E]
      (P : ℝ) (f g : V 4 → E) : load P (f + g) = load P f + load P g
  load_smul {E : Type} [AddCommGroup E] [Module ℝ E]
      (P c : ℝ) (f : V 4 → E) : load P (c • f) = c • load P f
  load_plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {l : Filter ι} {f : ι → X → V 4 → E} {f₀ : X → V 4 → E} {x : X} {n : ℕ}
      {P : ℝ} (hp : 0 < P)
      (ht : ∀ y ∈ eastWindow, TendsCAt n l
        (fun i z => f i z.1 z.2) (fun z => f₀ z.1 z.2) (x,y))
      (y) :
    TendsCAt n l (fun i z => (load P (f i z.1)).uncurry z.2)
      (fun z => (load P (f₀ z.1)).uncurry z.2) (x,y)
  load_tends {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ι : Type} {l : Filter ι} {f : ι → V 4 → E} {f₀ : V 4 → E} {n : ℕ}
      {P : ℝ} (hp : 0 < P)
      (ht : TendsCOn n l f f₀ eastWindow) :
    TendsCOn n l (fun i => (load P (f i)).uncurry) (load P f₀).uncurry univ

export LoadAPI (load_per load_periodic load_congr load_agree load_indep
  load_add load_smul load_plot load_tends)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank
