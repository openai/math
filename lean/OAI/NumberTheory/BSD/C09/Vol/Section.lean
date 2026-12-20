module

public import OAI.NumberTheory.BSD.C09.Vol.Arena
public import OAI.NumberTheory.BSD.C09.Vol.PGraph
public import OAI.NumberTheory.BSD.C08.Diag.Profile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09
open HeckeWeil AR

variable {A : AC} [A.Tensor] {G : PhaseGroup} {ι : Type}

namespace Arena
variable [Finite ι] {T : Kernel A G} (a : Arena T ι)

/-- Restriction imposed at one vertex. -/
def K (i : ι) (p : Profile G) : a.X.Cut :=
  a.cyl i (T.K (a.w i) p)

/-- Diagonal for a profile on edge i→j. -/
def diag (i j : ι) (p : Profile G) : a.X.Cut :=
  ⨅ F, ⨅ H, ⨅ (_ : p.Rect F H), a.K i F ⊔ a.K j H

/-- Section with edge conditions (diagonals). -/
def sec (P : PGraph G ι) : a.X.Cut :=
  ⨅ i, ⨅ j, a.diag i j (P i j)

/-- Vertex conditions (slots). -/
def slots (p : ι → Profile G) : a.X.Cut :=
  ⨅ i, a.K i (p i)

/-- Section with both edges and slots. -/
def opp (P : PGraph G ι) (p : ι → Profile G) : a.X.Cut :=
  a.sec P ⊓ a.slots p

/-- Linking a spectator condition M (on X⊗Q) to one more vertex,
by profiles on edges **from** this vertex to the vertices of X. -/
def web (Q : A.Bundle) (x : ℝ) (p : ι → Profile G)
    (M : (a.X ⊗ᵦ Q).Cut) : ((a.X ⊗ᵦ Q) ⊗ᵦ T.tape x).Cut :=
  (M ⊗ₛ ⊤) ⊓ ⨅ i, ⨅ F, ⨅ H, ⨅ (_ : (p i).Rect F H),
    (a.K i H ⊗ₛ ⊤).cross (T.K x F)

/-- The single-slot section replacing the web's links. -/
def target (Q : A.Bundle) (p : ι → Profile G) (M : (a.X ⊗ᵦ Q).Cut) :
    (a.X ⊗ᵦ Q).Cut :=
  M ⊓ (a.slots p ⊗ₛ ⊤)

end Arena

/-- Ordinary volume as length of a section. Input **effective** widths,
at any profiles and widths. -/
def _root_.OAI.NumberTheory.BSD.Kernel.volume (T : Kernel A G) [Fintype ι] (P : PGraph G ι) (k : ι → ℝ) : ℝ :=
  len ((Arena.std T (P.width k)).sec P)

end OAI.NumberTheory.BSD.C09
