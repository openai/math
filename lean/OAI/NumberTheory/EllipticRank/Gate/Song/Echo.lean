module
public import OAI.NumberTheory.EllipticRank.Gate.Song.Band
public import OAI.NumberTheory.EllipticRank.Arrow.Lyric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}
open Housing Track Arrow Lyric
attribute [local instance] stringMod
abbrev Duet (F : t.Frame r) := F.Track (Duo (t.S r))

namespace Band
variable (o : F.Band) {a b c d : t.stock.Table}

/-- Report query: syndromes and final term from guessed calls. -/
def render (L : Lyric (t.S r)) (x y a b c d : F.Duet) : F.Track (Report (t.S r)) :=
  let sa := a.fst - x.map L.ua
  let sb := b.fst - x.map L.ub
  let sc := c.fst - (x.map L.uc + a.snd.map L.ac)
  let sd := d.fst - b.snd
  let out := x.map L.x + a.snd.map L.a + b.snd.map L.b + c.snd.map L.c + d.snd.map L.d
  ((sa.pair sb).pair (sc.pair sd)).pair (y + out)

lemma render_eq (L : Lyric (t.S r)) (x y a b c d : F.Duet) (u i) :
    (render L x y a b c d).sig u i =
      L.matrix (Col.tuple (x.sig u i) (y.sig u i) (a.sig u i) (b.sig u i) (c.sig u i) (d.sig u i)) :=
  rfl

/-- True response using actual gate calls. -/
def response (L : Lyric (t.S r)) (a b c d : t.stock.Table) (x : F.Duet) : F.Duet :=
  let u := o.play a (x.map L.ua)
  let v := o.play b (x.map L.ub)
  let w := o.play c (x.map L.uc + u.map L.ac)
  let z := o.play d v
  x.map L.x + u.map L.a + v.map L.b + w.map L.c + z.map L.d

/-- Hear report by reading syndrome and y plus response, and
paying to propagate discrepancies. -/
lemma render_cap (L : Lyric (t.S r))
    (ha : Gate t.stock a) (hb : Gate t.stock b) (hc : Gate t.stock c) (hd : Gate t.stock d)
    (x y : F.Duet) (p q m n : F.Line) :
    (render L x y (o.graph a p) (o.graph b q) (o.graph c m) (o.graph d n)).H
      ≤ 4*(t.S r).vol + (y + o.response L a b c d x).H + 6*t.s^5 := by
  let P := o.play a p
  let Q := o.play b q
  let M := o.play c m
  let N := o.play d n
  let u := o.play a (x.map L.ua)
  let v := o.play b (x.map L.ub)
  let w := o.play c (x.map L.uc + u.map L.ac)
  let z := o.play d v
  let sy := ((p-x.map L.ua).pair (q-x.map L.ub)).pair
    ((m-(x.map L.uc + P.map L.ac)).pair (n-Q))
  let ans := y + (x.map L.x + u.map L.a + v.map L.b + w.map L.c + z.map L.d)
  let s := sy.pair ans
  let val := y + (x.map L.x + P.map L.a + Q.map L.b + M.map L.c + N.map L.d)
  change (sy.pair val).H ≤ 4*(t.S r).vol + ans.H + 6*t.s^5
  have pay : s.H ≤ 4*(t.S r).vol + ans.H := by
    refine (sy.pair_cap _).trans (add_le_add (sy.cap.trans ?_) le_rfl)
    simp only [Shape.vol_prod]; exact le_of_eq (by ring)
  suffices h : val.Listen (6*t.s^5) s by
    exact (Listen.self.fst.pair h).entropy.trans (add_le_add pay (zero_add _).le)
  have h : sy.Listen 0 s := Listen.self.fst
  have aa : (P-u).Listen (0+t.s^5) s :=
    h.fst.fst.chain (o.listen_sub ha p (x.map L.ua))
  have bb : (Q-v).Listen (0+t.s^5) s :=
    h.fst.snd.chain (o.listen_sub hb q (x.map L.ub))
  have cc : (M-w).Listen ((0+(0+t.s^5))+t.s^5) s := by
    refine Listen.chain ?_ (o.listen_sub hc m (x.map L.uc + u.map L.ac))
    rw [show m-(x.map L.uc + u.map L.ac) =
        (m-(x.map L.uc + P.map L.ac)) + (P-u).map L.ac by rw [sub_map]; abel]
    exact h.snd.fst.add (aa.map _)
  have dd : (N-z).Listen ((0+(0+t.s^5))+t.s^5) s := by
    refine Listen.chain ?_ (o.listen_sub hd n v)
    rw [← sub_add_sub_cancel n Q v]
    exact h.snd.snd.add bb
  rw [show val = ans + (P-u).map L.a + (Q-v).map L.b + (M-w).map L.c + (N-z).map L.d by
    rw [sub_map,sub_map,sub_map,sub_map]; unfold val ans; abel]
  have hi : ans.Listen 0 s := Listen.self.snd
  exact ((((hi.add (aa.map _)).add (bb.map _)).add (cc.map _)).add (dd.map _)).mono
    (le_of_eq (by ring))
