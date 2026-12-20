module

public import OAI.NumberTheory.BSD.C09.Chart.Defs
import OAI.NumberTheory.BSD.C09.Chart.PaletteAPI

noncomputable section

namespace OAI.NumberTheory.BSD.Chart

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open HeckeWeil.AR (len RankLat)

variable {G : Stage} [G.Full] {P : Palette G} (D : Chart P)

private lemma shift_extd {L : Type*} [RankLat L] (d : Degree L) (t : ℝ) (x : L) :
    (d.shift t).extd x = d.extd x + ↑(t * len x) := by
  by_cases h : d.reg x
  · rw [(d.shift t).extd_eq h, d.extd_eq h, d.d_shift h, WithBot.coe_add]
  · rw [(d.shift t).extd_not h, d.extd_not h, WithBot.bot_add]

@[expose] public section

def shift (t : ℝ) : Chart P where
  d x := (D.d x).shift t
  add x y U V := by
    rw [shift_extd, shift_extd, shift_extd, D.add, P.len_pairCut, mul_add, WithBot.coe_add,
      add_add_add_comm]
  diag x := by rw [shift_extd, shift_extd, D.diag, P.len_graph, len_top]
  swap x y U := by rw [shift_extd, shift_extd, D.swap, Iso.len_cut]
  assoc x y z U := by rw [shift_extd, shift_extd, D.assoc, Iso.len_cut]

lemma shift_d (t x) : (D.shift t).d x = (D.d x).shift t := rfl

lemma Closed.shift {D : Chart P} (h : D.Closed) (t) : (D.shift t).Closed :=
  fun x => (h x).shift t

lemma shift_integral_iff (t x y f) : (D.shift t).Integral x y f ↔ D.Integral x y f := by
  change (((D.d _).shift t).extd (P.graph x y f) = ((D.d x).shift t).extd ⊤ ↔ _)
  rw [shift_extd, shift_extd, P.len_graph, len_top, WithBot.add_right_inj WithBot.coe_ne_bot]
  rfl

end
end OAI.NumberTheory.BSD.Chart
