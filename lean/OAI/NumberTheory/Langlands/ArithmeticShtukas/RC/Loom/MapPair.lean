module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Scanner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Thread

/-! Comparing lengths of presentations via a thread. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

namespace Loom

variable {D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]
    {L : Loom D E}

theorem Edge.len_co {X Y : D} {X' Y' : E}
    {t : L.Tag X X'} {u : L.Tag Y Y'} {f : Mor X Y} {g : Mor X' Y'}
    (h : Edge t u f g) : len D (co f) = len E (co g) := by
  rw [RC.len_co,RC.len_co,u.len_eq,h.rk]

variable {A A' : Ac.{0}} {X Y Z : A} {X' Y' Z' : A'}

def Tag.bip (F : AF A D) (G : AF A' E)
    (t : L.Tag (F X) (G X')) (u : L.Tag (F Y) (G Y')) :
    L.Tag (F (bip X Y)) (G (bip X' Y')) :=
  (t.pair u).retag (F.bipIso ..).symm (G.bipIso ..).symm

theorem Edge.map_desc {F : AF A D} {G : AF A' E}
    {t : L.Tag (F X) (G X')} {u : L.Tag (F Y) (G Y')} {v : L.Tag (F Z) (G Z')}
    {f : Mor X Z} {g : Mor Y Z} {f' : Mor X' Z'} {g' : Mor Y' Z'}
    (h : Edge t v (F.map f) (G.map f')) (k : Edge u v (F.map g) (G.map g')) :
    Edge (Tag.bip F G t u) v (F.map (bip.desc f g)) (G.map (bip.desc f' g')) := by
  unfold Tag.bip
  simpa [← AF.bipIso_desc] using
    ((Edge.retag_inv _ (F.bipIso ..).symm (G.bipIso ..).symm).seq (h.desc k))

end Loom
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
