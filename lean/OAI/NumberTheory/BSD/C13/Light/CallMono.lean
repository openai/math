module

public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.C06.LexCut.Length
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.Fewer
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.C06.Lex.SquareChain
import OAI.NumberTheory.BSD.C03.Slope.HNBetween
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# PSD monotonicity for slopes and calls

For BSD. Intervals between compatible cuts, with rational lower endpoint.
-/

public section

namespace OAI.NumberTheory.BSD

lemma Degree.Fewer.fee_le {A : AC} {B C : A.Bundle} {X : B.Cut} {Y : C.Cut}
    (h : B.D.Fewer X ⊤ C.D Y ⊤) (hc : C.SlopesGE 0) :
    B.mass - B.price X ≤ C.mass - C.price Y := by
  have b := B.D.le_callBetween B.good_top (le_top (a := X)) le_rfl 0
  have c := (C.D.putBetween_le_put h.reg_right 0).trans_eq hc.put_eq
  rw [Degree.putBetween] at c
  rw [B.d_D, B.price_top] at b
  rw [C.d_D, C.price_top] at c
  linarith only [h.call_le 0, b, c]

namespace BLex

open RankCircuits.EC (Geo)
open ShaFiniteness Stage HeckeWeil.AR
open scoped ComplexOrder

variable {E : Geo} {J : Scope} {A : AC}
variable {F : BLex (widthChart E J) A}
variable [LexLength] {x y p : Width}

namespace RCut

section pencil

variable (X : F.RCut) {s t : MarkVal}
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : y = x + p)
    (hs : s ∈ marks E p) (ht : t ∈ marks E p) (nb : NoBase s t)
include hx hy h hs ht nb

lemma fewer_of_pencil
    {Y : (F.eval x).Cut} {U V : (F.eval y).Cut}
    (hY : X.eval x ≤ Y) (hU : U ≤ X.eval y) (gU : (F.eval y).Good U) (hV : U ≤ V)
    (hUs : (F.gen.act x y s).map (X.eval x) ≤ U)
    (hUt : (F.gen.act x y t).map (X.eval x) ≤ U)
    (hVs : (F.gen.act x y s).map Y ≤ V)
    (hVt : (F.gen.act x y t).map Y ≤ V) :
    (F.eval x).D.Fewer (X.eval x) Y (F.eval y).D U V :=
  AC.Bundle.fewer_of_gap_le (F.act x y s) (F.act x y t)
    (fun _ _ hPQ => X.gap_le_of_pencil hx hy h hs ht nb
      (Obj.Hom.map_le.mpr fun z hz => (hPQ z hz).1)
      (Obj.Hom.map_le.mpr fun z hz => (hPQ z hz).2))
    (X.rational_eval x) hY gU hV hU
    (fun _ hz => ⟨Obj.Hom.map_le.mp hUs hz, Obj.Hom.map_le.mp hUt hz⟩)
    (fun _ hz => ⟨Obj.Hom.map_le.mp hVs hz, Obj.Hom.map_le.mp hVt hz⟩)

lemma fewer_top_of_pencil
    {U : (F.eval y).Cut}
    (hU : U ≤ X.eval y) (gU : (F.eval y).Good U)
    (hUs : (F.gen.act x y s).map (X.eval x) ≤ U)
    (hUt : (F.gen.act x y t).map (X.eval x) ≤ U) :
    (F.eval x).D.Fewer (X.eval x) ⊤ (F.eval y).D U ⊤ :=
  X.fewer_of_pencil hx hy h hs ht nb le_top hU gU le_top hUs hUt le_top le_top

end pencil
end RCut

variable [MarkAPI]

namespace RCut

lemma fewer_between (X : F.RCut) {Y : F.gen.Cut} (hXY : X.toCut ≤ Y)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y) :
    (F.eval x).D.Fewer (X.eval x) (Y.eval x) (F.eval y).D (X.eval y) (Y.eval y) := by
  refine SquareStep.chain
    (fun u v => (F.eval u).D.Fewer (X.eval u) (Y.eval u) (F.eval v).D (X.eval v) (Y.eval v))
    hx hy h (fun _ _ _ => Degree.Fewer.trans) ?_
  intro u p hu hp
  obtain ⟨s,hs,t,ht,nb⟩ := hp.pencil E
  exact X.fewer_of_pencil hu (hu.add hp.good) rfl hs ht nb
    (hXY _) le_rfl (X.rational_eval _) (hXY _)
    (X.act_map_le ..) (X.act_map_le ..) (Y.act_map_le ..) (Y.act_map_le ..)

section between
variable {X Y : F.RCut} (hXY : X ≤ Y)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y)
include hXY hx hy h

lemma fewer :
    (F.eval x).D.Fewer (X.eval x) (Y.eval x) (F.eval y).D (X.eval y) (Y.eval y) :=
  X.fewer_between hXY hx hy h

lemma callBetween_mono (s : ℝ) :
    (F.eval x).D.callBetween (X.eval x) (Y.eval x) s ≤
      (F.eval y).D.callBetween (X.eval y) (Y.eval y) s :=
  (fewer hXY hx hy h).call_le s

variable (hl : Y.len x - X.len x = Y.len y - X.len y)
include hl

lemma putBetween_anti (s : ℝ) :
    (F.eval y).D.putBetween (X.eval y) (Y.eval y) s ≤
      (F.eval x).D.putBetween (X.eval x) (Y.eval x) s :=
  (fewer hXY hx hy h).put_le (Y.rational_eval x) hl s

lemma degreeBetween_mono :
    Y.degree x - X.degree x ≤ Y.degree y - X.degree y :=
  (fewer hXY hx hy h).d_le (Y.rational_eval x) hl

end between

variable (X : F.RCut)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y)
include hx hy h

lemma callOn_mono (s : ℝ) :
    (F.eval x).D.callOn (X.eval x) s ≤ (F.eval y).D.callOn (X.eval y) s :=
  callBetween_mono (bot_le (a := X)) hx hy h s

lemma putOn_anti (hl : X.len x = X.len y) (s : ℝ) :
    (F.eval y).D.putOn (X.eval y) s ≤ (F.eval x).D.putOn (X.eval x) s :=
  putBetween_anti (bot_le (a := X)) hx hy h (by simp [hl]) s

lemma degree_mono (hl : X.len x = X.len y) :
    X.degree x ≤ X.degree y := by
  simpa using degreeBetween_mono (bot_le (a := X)) hx hy h (by simp [hl])

lemma fee_mono (hn : (F.eval y).SlopesGE 0) :
    (F.eval x).mass - X.degree x ≤ (F.eval y).mass - X.degree y :=
  (fewer (le_top (a := X)) hx hy h).fee_le hn

end RCut

variable (F) (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y)
include hx hy h

lemma call_mono (s : ℝ) :
    (F.eval x).call s ≤ (F.eval y).call s :=
  RCut.callOn_mono (⊤ : F.RCut) hx hy h s

variable (hr : (F.eval x).rank = (F.eval y).rank)
include hr

lemma put_anti (s : ℝ) :
    (F.eval y).put s ≤ (F.eval x).put s :=
  RCut.putOn_anti (⊤ : F.RCut) hx hy h
    (by rw [RCut.len_top, RCut.len_top]; exact hr) s

lemma slopesGE_mono {s : ℝ} (hn : (F.eval x).SlopesGE s) : (F.eval y).SlopesGE s :=
  ((F.put_anti hx hy h hr s).trans_eq hn.put_eq).antisymm ((F.eval y).put_nonneg s)

lemma mass_mono : (F.eval x).mass ≤ (F.eval y).mass := by
  have d := RCut.degree_mono (⊤ : F.RCut) hx hy h
    (by rw [RCut.len_top, RCut.len_top]; exact hr)
  rw [RCut.degree_top, RCut.degree_top] at d
  exact d

end BLex
end OAI.NumberTheory.BSD
