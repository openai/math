module

public import OAI.NumberTheory.BSD.C09.Mask.Hardening
import OAI.NumberTheory.BSD.C03.Slope.TiltFull
import OAI.NumberTheory.BSD.C09.Mask.Step
import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
import OAI.NumberTheory.BSD.C03.Slope.GridLower
import OAI.NumberTheory.BSD.C03.Slope.TiltBasic
import OAI.NumberTheory.BSD.C08.Sections.Conv
import OAI.NumberTheory.BSD.Prob.Degree.Ops
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Degree.Opt

/-!
# Hardening via tilted convolution
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Hardening

open HeckeWeil.AR

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

private lemma bound {T : Rect L M N} {D : Degree L} {E : Degree M} {F : Degree N}
    (d : D.Closed) (e : E.Closed) (f : F.Closed)
    (g : T.Grid D E F) (h : T.CellConv D E F) :
    CellBound T D E F := by
  intro x a b hx ha hb hab s t
  have i := (D.lawBetween ⊥ x).call_mul_add_le (E.lawBetween a b) s t
  rw [d.call_lawBetween D.reg_bot bot_le hx, d.mass_lawBetween D.reg_bot bot_le hx,
      e.call_lawBetween ha hab hb, e.mass_lawBetween ha hab hb, len_bot, sub_zero,
      ← h.whisker g bot_le hab D.reg_bot hx ha hb, T.cross_eq_sup, map_bot, bot_sup_eq,
      f.call_lawBetween (g.reg_right ha) le_sup_left
        (F.reg_sup (g.reg_right ha) (g.reg_box hx hb))] at i
  exact i

public theorem fill : API := by
  constructor
  intro A _ _ X Y U C J c h B t n p hc hy ho hU hC hJ hn hh hs hr hp hd ht
  have d := (X.closed_D.scale hc).penalize p
  have e := Y.closed_D.scale hc
  have f := ((X ⊗ᵦ Y).closed_D.scale hc).penalize (p.push (X.rect Y).left)
  have v := ((X.tilted Y).scale X.closed_D Y.closed_D (X ⊗ᵦ Y).closed_D hc).penalize p 0
  simp only [Rect.penalty, Penalty.zero_push, add_zero, Degree.penalize_zero] at v
  have g := v.grid d e f
  have k := v.cellConv d e f
  have hz : Y.D.call 0 = 0 := (Y.semistable_iff_slopes.mp hy).1
  have hy0 : Y.D.d ⊤ = 0 := Y.price_top.trans (hy.1.trans (zero_mul _))
  exact lattice_step (X:=U) (C:=C) (F:=(X ⊗ᵦ Y).D.scale c) (p:=p)
    (T:=X.rect Y) (D:=X.D.scale c) (E:=Y.D.scale c) (J:=J) (h:=h) (n:=n) (B:=B) (t:=t)
    g (bound d e f g k) (fun x => ((X.D.scale c).penalize p).weakOn U (-x))
    (fun _ => d.opt_weakOn ..)
    (fun _ _ h => d.antitone_weakOn U (neg_le_neg h))
    (by rw [Y.D.d_scale hc.le, hy0, mul_zero])
    (by rw [Y.D.call_scale hc, zero_div, hz, mul_zero])
    ho hU hC hJ hn hh hs hr hp hd ht

end OAI.NumberTheory.BSD.Hardening
