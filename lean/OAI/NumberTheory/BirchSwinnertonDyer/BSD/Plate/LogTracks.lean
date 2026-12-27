module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHSCompact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.LogF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Print
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Closed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.LogTracksProof

/-!
# Computing the compactification Hodge filtration by smooth forms
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open SNC
open scoped BSD.Common.Analytic

namespace Dia

variable (D : Dia (SNC ℂ))

/-- The smooth-logarithmic subcomplex strictly realizes the Hodge filtration. -/
theorem logF_tracks (p) :
    ((LogF (.id ℂ) p).eval D).Tracks (D.compactMH.F p) (D.map (wind (.id ℂ))).globPer := by
  exact D.smooth_tracks p

/-- For projective vertices there is no growth condition. -/
theorem globF_tracks (h : ∀ i, (D.X i).U.Proj) (p) :
    ((Glob.F p).eval (D.map (airway (.id ℂ)))).Tracks
      (D.compactMH.F p) (D.map (wind (.id ℂ))).globPer := by
  have e : (LogF (.id ℂ) p).eval D = ((Glob.F p).pre (airway (.id ℂ))).eval D :=
    Theory.Sub.eval_eq fun i =>
      congrFun ((D.X i).directF_interior _ ((D.X i).rise_surjective _ (h i))) p
  have t := D.logF_tracks p
  rw [e] at t
  exact t

theorem logF_qi {p} (h : p ≤ 0) : ((LogF (.id ℂ) p).eval D).ι.QI :=
  (D.logF_tracks p).qi (top_unique fun _ _ =>
    D.compactMH_good.f_anti h (show _ ∈ D.compactMH.F 0 by rw [D.compactMH_f_top]; trivial))

end Dia

namespace SNC

variable (K : SNC ℂ)

theorem directF_tracks (p) :
    (K.directF (.id ℂ) p).Tracks ((Dia.of K).compactMH.F p) (K.air (.id ℂ)).per :=
  (Dia.of K).logF_tracks p

theorem coil_qi : (K.coil (.id ℂ)).ι.QI := by
  rw [← K.directF_nonpos _ le_rfl]
  exact (Dia.of K).logF_qi le_rfl

theorem dRF_tracks (h : K.U.Proj) (p) :
    ((K.air (.id ℂ)).dRF p).Tracks ((Dia.of K).compactMH.F p) (K.air (.id ℂ)).per :=
  (Dia.of K).globF_tracks (fun _ => h) p

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
