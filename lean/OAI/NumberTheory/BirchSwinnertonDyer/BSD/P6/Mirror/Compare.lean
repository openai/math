module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PCat.EvalFlag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Weld


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror

open _root_.CategoryTheory CategoryTheory SharedCat P3.Stars P4

theorem spark_iso (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S)
    {s : Finset ℝ} (h : B.Zone s) :
    Nonempty (((B.epoch S hs Y).spark h none 0 ⋙ PCat.evalEntire _ ()) ≅
      ((P3.Stars.restrict h.epoch_le).obj (OpenPort.stars B S hs Y) ⋙ FKar.of _)) := by
  exact spark_weld B S hs Y h

open Invariant

variable {B : Basin}

lemma adheres (d : Datum B) (s : Finset ℝ) (h : B.Zone s) :
    (B.RS s : Set _) ⊆ {f : End _ | d.main.Pres d.main f} :=
  fun _ hf => d.main_pres (B.R.realSupport_mono (physical_mono (B.model.spread_mono h.subset)) hf)

theorem spark_flag_iso (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (Y : Entries S) {s : Finset ℝ} (h : B.Zone s) :
    Nonempty (((B.epoch S hs Y).spark h none 0 ⋙
      PCat.evalFlagEntire d.main _ () (adheres d s h)) ≅
      ((P3.Stars.restrict h.epoch_le).obj (starsLift d S hs Y) ⋙ FKar.of _)) := by
  exact spark_flag_weld d S hs Y h (adheres d s h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
