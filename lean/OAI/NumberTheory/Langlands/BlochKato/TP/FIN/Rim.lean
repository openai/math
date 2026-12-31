module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Run
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette

/-! Standard direction of an edge window is from the root's point of view. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP Studio

variable {J : Finset ℕ}

namespace Board

def start (b : Board) (e : Edge J) := -(b.center e + 8*b.τ)
def stop (b : Board) (e : Edge J) := -(b.center e - 8*b.τ)

end Board

variable (K : Type) [Group K] [TopologicalSpace K]

def side (w : Win) : Seam K :=
  (w.run K).flip

def Board.ribbon (b : Board) (e : Edge J) : Seam K :=
  side K (b.win e)

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def Edge.cut (e : Edge J) (w : Win) : Paint K :=
  seam e.x e.y (side K w)

def Board.rim (b : Board) (e : Edge J) : Set (Paint K) :=
  {e.cut K (b.win e)}

lemma Board.rim_eq (b : Board) (e : Edge J) :
    b.rim K e = {seam e.x e.y (b.ribbon K e)} := rfl


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
