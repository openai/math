module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
import OAI.NumberTheory.BSD.C05.Energy.Grad.Stability
import OAI.NumberTheory.BSD.C05.Energy.Grad.Translate
import OAI.NumberTheory.BSD.C05.Energy.Grad.Nudge

namespace OAI.NumberTheory.BSD.Paints
open MatrixDegree

public theorem gradeTheory : GradeTheory where
  graded := ei_graded
  pair := ei_pair_graded
  pi_shift := ei_shift_pi
  shift := ei_shift
  stairs := StairAim.criterion

end OAI.NumberTheory.BSD.Paints
