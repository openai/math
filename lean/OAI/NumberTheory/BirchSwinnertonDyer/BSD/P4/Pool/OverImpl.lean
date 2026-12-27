module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OverG

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log Pack P3.Vol

variable (C : Context)
theorem armedArch :
    Armed (archPlot C.R.W.arch) C.R.paletteReal.live
      (fun P : Pool C => P.win.map C.R.W.actArchA) :=
  (kit C).armedArch
theorem armedAQ :
    Armed C.R.W.plotAQ C.R.paletteAQ.live (fun P : Pool C => P.win.map C.R.W.aAQ) :=
  (kit C).armedAQ
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
