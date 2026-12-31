module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.NC.At
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Det
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Derivative

/-!
# Numerical computation with symplectic forms
-/

public section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Symp

variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]

variable {α : Type*} {m : Mode} {C : Ctx α} {p : P}

namespace RunsR

@[nc] theorem symp_pull {σ : α → Bil F} {A : α → Lin E F}
    (hs : RunsR m C σ) (ha : RunsR m C A) :
    RunsR m C (fun a => Symp.pull (σ a) (A a)) :=
  ((hs.clm_comp ha).clm_flip.clm_comp ha).clm_flip

@[nc] theorem antisymmetrize2 {B : α → Bil E} (h : RunsR m C B) :
    RunsR m C (fun a => antisymmetrize2 (B a)) :=
  h.sub h.clm_flip

@[nc] theorem ofPairing {B : α → Lin E (Lin F ℝ)} (h : RunsR m C B) :
    RunsR m C (fun a => ofPairing (B a)) := by
  unfold Symp.ofPairing bilinearComp
  nc

@[nc] theorem prodForm {Ω : α → Bil E} {σ : α → Bil F}
    (ho : RunsR m C Ω) (hs : RunsR m C σ) :
    RunsR m C (fun a => prodForm (Ω a) (σ a)) := by
  unfold Symp.prodForm
  nc

variable (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [Coord Q] [NCInner Q]

@[nc] theorem canon : RunsR m C (fun _ => canon Q) :=
  RunsR.innerL_const.ofPairing

end RunsR

namespace NCConst

theorem prodForm {Ω : Bil E} {σ : Bil F} (ho : NCConst Ω) (hs : NCConst σ) :
    NCConst (prodForm Ω σ) :=
  fun _ C => (ho C).prodForm (hs C)

variable (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [Coord Q] [NCInner Q]

theorem canon : NCConst (canon Q) :=
  fun _ _ => RunsR.canon Q

end NCConst

namespace NCAt

@[nc] theorem symp_pull {σ : P → Bil F} {A : P → Lin E F}
    (hs : NCAt σ p) (ha : NCAt A p) :
    NCAt (fun x => Symp.pull (σ x) (A x)) p :=
  ((hs.clm_comp ha).clm_flip.clm_comp ha).clm_flip

@[nc] theorem antisymmetrize2 {B : P → Bil E} (h : NCAt B p) :
    NCAt (fun x => antisymmetrize2 (B x)) p :=
  h.sub h.clm_flip

@[nc] theorem ofPairing {B : P → Lin E (Lin F ℝ)} (h : NCAt B p) :
    NCAt (fun x => ofPairing (B x)) p := by
  unfold Symp.ofPairing bilinearComp
  nc

@[nc] theorem prodForm {Ω : P → Bil E} {σ : P → Bil F}
    (ho : NCAt Ω p) (hs : NCAt σ p) :
    NCAt (fun x => prodForm (Ω x) (σ x)) p := by
  unfold Symp.prodForm
  nc

@[nc] theorem pull1 {a : E → Lin E ℝ} {f : P → E}
    (ha : NCAt a (f p)) (hf : NCAt f p) :
    NCAt (pull1 a f) p :=
  (ha.fun_comp hf).clm_comp hf.fderiv

@[nc] theorem pull2 {Ω : E → Bil E} {f : P → E}
    (ho : NCAt Ω (f p)) (hf : NCAt f p) :
    NCAt (pull2 Ω f) p :=
  (ho.fun_comp hf).symp_pull hf.fderiv

@[nc] theorem d1 {a : P → Lin P ℝ} (ha : NCAt a p) :
    NCAt (d1 a) p :=
  ha.fderiv.antisymmetrize2

@[nc] theorem ham {Ω : P → Bil P} {H : P → ℝ}
    (ho : NCAt Ω p) (hh : NCAt H p) (hs : IsSymp (Ω p)) :
    NCAt (ham Ω H) p := by
  have := Coord.finiteDimensional P
  exact (ho.inverse hs.isInvertible).clm_apply hh.fderiv

@[nc] theorem poisson {Ω : P → Bil P} {H K : P → ℝ}
    (ho : NCAt Ω p) (hh : NCAt H p) (hk : NCAt K p) (hs : IsSymp (Ω p)) :
    NCAt (poisson Ω H K) p :=
  hh.fderiv.clm_apply (ho.ham hk hs)

end NCAt
end OAI.MathematicalPhysics.NewtonianGravity.NC
