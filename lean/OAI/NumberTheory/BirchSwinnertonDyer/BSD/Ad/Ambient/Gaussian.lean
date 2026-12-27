module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CallLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Output


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


namespace Ambient

open H2 ProbabilityTheory

variable (a : Ambient)

theorem disp_ghz (A : Slot) [Live A] (l u r s : ℝ) :
    disp (a.ghz A l u).val (a.ghz A r s).val =
      gaussianReal 0 (dist (a.ghz A l u) (a.ghz A r s) ^ 2).toNNReal := by exact impl_disp_ghz a A l u r s

theorem disp_zero_ghz (A : Slot) [Live A] (l u : ℝ) :
    disp 0 (a.ghz A l u).val =
      gaussianReal 0 (dist 0 (a.ghz A l u) ^ 2).toNNReal := by
  simpa using a.disp_ghz A 0 0 l u

theorem disp_q (A : Slot) [Live A] (t u : ℝ) :
    disp (a.q A t).val (a.q A u).val =
      gaussianReal 0 (dist (a.q A t) (a.q A u) ^ 2).toNNReal :=
  a.disp_ghz A t t u u

theorem disp_zero_q (A : Slot) [Live A] (t : ℝ) :
    disp 0 (a.q A t).val =
      gaussianReal 0 (dist 0 (a.q A t) ^ 2).toNNReal :=
  a.disp_zero_ghz A t t

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
