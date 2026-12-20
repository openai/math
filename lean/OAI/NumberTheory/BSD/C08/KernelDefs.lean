module

public import OAI.NumberTheory.BSD.C03.Core
public import OAI.NumberTheory.BSD.C09.Wave.Profile

public section

namespace OAI.NumberTheory.BSD

structure Kernel (A : AC) (G : PhaseGroup) where
  tape : ℝ → A.Bundle
  K (w : ℝ) (P : Profile G) : (tape w).Cut
  rho : ℝ

end OAI.NumberTheory.BSD
