module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Tuned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Fraction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack

/-!
# Joint tameness of arithmetic panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Lambda P3.Vol Filter P6 P6.SampleFrames
open scoped _root_.Matrix ComplexConjugate

variable [HighOn] (C : Context) (Y : SampleSeed) (n : ℕ)
variable (v : ∀ P : Pool C, Voice (panel P Y n).frame)

variable (i : Y.coeff.ι)

local notation "V" => Y.primary n

lemma col_joint :
    C.R.W.plotAQ.Shows (.basic 0) (fun P => C.R.paletteAQ.live P.supp)
      (fun P => (v P).tuning.col i) := by
  apply Pool.adelic
  · simp only [Voice.arch, panel_arch]
    exact Pool.shows_cCol ..
  · intro p; simp only [Voice.fin, panel_fin]
    exact (Pool.shows_jetD C V p).col _
  · filter_upwards [Pool.integral_jetD C V] with p hp P Q d
    obtain ⟨_,_,_,h⟩ := hp
    simp only [Voice.fin, panel_fin]
    intro h₁
    have t := h₁.comp (Pool.over_map (h P) (h Q))
    rw [Preadditive.nsmul_comp, Columns.col_map] at t
    exact t

lemma row_joint :
    C.R.W.plotAQ.Shows (.basic 0) (fun P => C.R.paletteAQ.live P.supp)
      (fun P => (v P).tuning.row i) := by
  have fin P p : ((v P).tuning.row i).toFinite p = (P.jetD V p).row ((Y.bp n p).coord i) :=
    congrArg (·.row i) ((v P).reads (some p))
  apply Pool.adelic
  · exact (Pool.shows_cRow C V ((Y.bc n)⁻¹ i)).congr fun P =>
      congrArg (·.row i) ((v P).reads none).symm
  · intro p; simp only [fin]
    exact (Pool.shows_jetD C V p).row _
  · filter_upwards [Pool.integral_jetD C V] with p hp P Q d
    obtain ⟨_,_,_,h⟩ := hp
    simp only [fin]
    intro h₁
    have t := (Pool.over_map (h Q) (h P)).comp h₁
    rw [Preadditive.comp_nsmul, Columns.map_row] at t
    exact t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
