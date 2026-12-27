module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rotor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Plain


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P3.Stars Wafer

public theorem Context.rotor_fast (C : Context) (Y : Primary) (ℓ : ℝ) :
    Fast12 (C.rotor Y) ℓ (fun _ => C.R.b) := by
  refine ⟨C.rotor_timed Y, fun r => ?_⟩
  let t : Aster ℝ Unit := ⟨{r},r,by simp,0⟩
  have h : Pane C (Fixed C.stars.Valid r) ((C.nominal t).betti Y.obj) :=
    ⟨fun a => (C.valid_nominal a.property.1).tag _,
      fun a b _ => a.property.2.trans b.property.2.symm⟩
  have band : Bands (wares h ⋙ casesTri C) ℓ (fun _ => C.R.b) :=
    h.bands (fun i => (C.width_nominal t i).le)
  exact band.fast_test

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
