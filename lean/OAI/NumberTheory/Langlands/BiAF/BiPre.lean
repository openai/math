module

public import OAI.NumberTheory.Langlands.BiAF

public section

namespace OAI.NumberTheory.Langlands.BiAF

variable {C D E C' D' : Ac} (F : BiAF C D E) (G : AF C' C) (H : AF D' D)

theorem pre_right (Y : D') :
    (F.pre G H).right Y = G.seq (F.right (H Y)) := by
  unfold pre right AF.seq
  dsimp only
  congr 1
  rw [H.map_aid]

theorem pre_left (X : C') :
    (F.pre G H).left X = H.seq (F.left (G X)) :=
  F.flip.pre_right H G X

end OAI.NumberTheory.Langlands.BiAF
