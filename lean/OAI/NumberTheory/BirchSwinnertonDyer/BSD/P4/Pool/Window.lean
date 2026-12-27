module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Thin


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Pack Log _root_.CategoryTheory CategoryTheory

variable (C : Context)

def kit : Kit C C.horiz := (coloredKit C C.horiz).toKit

variable {C}

abbrev trial (P : Pool C) (n : ℕ) : Bead C :=
  C.bead (P.root n)

/-- The main packing window. -/
def win (P : Pool C) : Window C.R.A := (kit C).win P

def patchS (P : Pool C) :
    Patch P.win (fun n => (P.trial n).S) (Raw.unit _) :=
  (kit C).patch P

variable (C)

theorem armed : Armed C.R.W.plotA C.R.palette.live (win (C := C)) :=
  (kit C).armed

def creates : Creates C.R.W.plotA C.R.palette.live (win (C := C)) :=
  (coloredKit C C.horiz).creates

theorem alignS : Aligned C.R.W.plotA C.R.palette.live (win (C := C))
    (fun P n => (P.trial n).S) (fun _ => Raw.unit _) patchS :=
  (kit C).align

theorem tight : Tight C.R.W.plotA (C.R.W.logRankA C.R.W_dim)
    (rows (win (C := C))) :=
  (kit C).tight

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
