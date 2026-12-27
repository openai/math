module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Skiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout.HdrTest

/-!
# Native horizontal rows on slot dressings

Row play on a voiced cuff does not depend on window. It yields the
horizontal rule with estimates, via leg passing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 _root_.CategoryTheory CategoryTheory SharedCat Log Filter

attribute [local irreducible] Γ

variable {C : Context}

namespace WX
open scoped ObjLinear

/-- One leg reading window over the indicated dressings. -/
structure Verse (W : WX C) (i : W.α) (V : Primary) (c b : ℝ)
    (X Y : Dress C) where
  ps : List (Cut W.T)
  x : W.I
  d : W.T
  root : W.k i x = b
  ward : W.Ward ps x c
  sx : ((W.shelf ps 1).box d).SeesG (.rat _) i X
  sy : ((W.shelf ps (W.voice V x c)).box d).SeesG (.rat _) i Y


abbrev Lyrics (V : Primary) (X Y : Dress C) :=
  Pool.Native C V (X.rawG (.rat _)) (Y.rawG (.rat _))

namespace Verse

variable {W U : WX C} {i : W.α} {j : U.α}
variable {V : Primary} {c b : ℝ} {X Y : Dress C}
variable (v : W.Verse i V c b X Y)

/-- Local raw native rows. -/
def lyrics : Lyrics V X Y :=
  fun p l => (v.sy.more (Glass.ratTowerPlus _ p)).send (v.sx.more (Glass.ratTowerPlus _ p))
    ((Γmap ((v.ward.jet V p).row l)).app v.d)

theorem lyrics_step (s : W.Step U) (one : Subsingleton U.α)
    (v : W.Verse (s.r j) V c b X Y) (w : U.Verse j V c b X Y) :
    v.lyrics = w.lyrics := by
  obtain ⟨ps,x,d,bx,h,hx,hy⟩ := v
  obtain ⟨qs,y,e,by',k,kx,ky⟩ := w
  have ex : s.e x = y :=
    (U.k j).injective ((s.eq j x).trans (bx.trans by'.symm))
  subst y
  have a := s.matchBox_of_addr j one (hx.addr.trans kx.addr.symm)
  have a' := s.matchBox_of_addr j one (hy.addr.trans ky.addr.symm)
  funext p l
  exact Box.SeesG.send_stepNat s
    (hy.more (Glass.ratTowerPlus _ p)) (hx.more _) (ky.more _) (kx.more _)
    (a := d) (b' := e)
    (f := (h.jet V p).row l) (f' := (k.jet V p).row l)
    a'.toMatchTray a.toMatchTray a.d
    (h.step_rowRear s k a.ps .solo V p l)



theorem lyrics_extends (e : U.Extends j W i)
    (w : U.Verse j V c b X Y) :
    v.lyrics = w.lyrics :=
  lyrics_step e.step e.covers.one v w

end Verse
end WX

namespace Rect

open WX

/-- The leg window can be witnessed cofinally. -/
def Sung (V : Primary) (c b : ℝ) (X Y : Dress C) : Prop :=
  ∃ᶠ z in C.large, Nonempty (z.w.Verse z.i V c b X Y)

namespace Sung

variable {V : Primary} {c b : ℝ} {X Y : Dress C} (h : Sung V c b X Y)
variable {W U : WX C} {i : W.α} {j : U.α}
include h

theorem lyrics_eq (v : W.Verse i V c b X Y) (w : U.Verse j V c b X Y) :
    v.lyrics = w.lyrics :=
  let ⟨_,⟨z⟩,e,f⟩ := (h.and_eventually ((W.large_extends i).and (U.large_extends j))).exists
  (v.lyrics_extends e z).trans (w.lyrics_extends f z).symm

theorem exists_lyrics :
    ∃ a, ∀ {W : WX C} {i : W.α} (v : W.Verse i V c b X Y), v.lyrics = a :=
  let ⟨_,⟨z⟩⟩ := h.exists
  ⟨_,fun v => h.lyrics_eq v z⟩

end Sung

open Classical in
/-- Global native rows. -/
def ballad (V : Primary) (c b : ℝ) (X Y : Dress C) : Lyrics V X Y :=
  if h : Sung V c b X Y then h.exists_lyrics.choose else fun _ _ => 0



variable {V : Primary} {c b : ℝ} {X Y : Dress C} {W : WX C} {i : W.α}

theorem Sung.lyrics (h : Sung V c b X Y) (v : W.Verse i V c b X Y) :
    v.lyrics = ballad V c b X Y := by
  rw [ballad,dite_eq_left h]
  exact h.exists_lyrics.choose_spec v

end Rect

namespace WX

variable {W : WX C} {ps : List (Cut W.T)} {x : W.I} {d : W.T}
variable {V : Primary} {c b : ℝ}
open Rect
open scoped ObjLinear

theorem Ward.send_ballad (w : W.Ward ps x c) {i} {X Y : Dress C}
    (h : Sung V c b X Y) (e : W.k i x = b)
    (sx : ((W.shelf ps 1).box d).SeesG (.rat _) i X)
    (sy : ((W.shelf ps (W.voice V x c)).box d).SeesG (.rat _) i Y)
    (p : Nat.Primes) (l) :
    (sy.more (Glass.ratTowerPlus _ p)).send (sx.more (Glass.ratTowerPlus _ p))
      ((Γmap ((w.jet V p).row l)).app d) =
      ballad V c b X Y p l :=
  congrFun (congrFun (h.lyrics ⟨_,_,_,e,w,sx,sy⟩) p) l



/-- In calibrated representatives, reading a column by
`Box.onRep` agrees with the pointwise recipe. -/
theorem Box.CapturesG.on_send {x y : W.Box} {X Y : W.α → Dress C} {g : Glass C.R}
    (sx : x.CapturesG g X) (sy : y.CapturesG g Y) (k : g.Over)
    (i) (f : x.secG (g.trans k) ⟶ y.secG (g.trans k)) :
    ((Box.onRep sx.rep k).send (Box.onRep sy.rep k) f).raw i =
      ((sx.sees i).more k).send ((sy.sees i).more k) f :=
  have e := (sx.calibrated.more k).rel (sy.calibrated.more k) i
    ((Box.onRep sx.rep k).rel_send (Box.onRep sy.rep k) f)
  (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))

namespace Ward
variable (w : W.Ward ps x c)
variable {X Y : W.α → Dress C}
variable (sx : ((W.shelf ps 1).box d).CapturesG (.rat _) X)
variable (sy : ((W.shelf ps (W.voice V x c)).box d).CapturesG (.rat _) Y)

theorem cue_ballad {i} (h : Sung V c b (X i) (Y i)) (e : W.k i x = b) :
    w.cue V d sx.rep sy.rep i = ballad V c b (X i) (Y i) := by
  funext p l
  exact (sy.on_send sx (Glass.ratTowerPlus _ p) i
    ((Γmap ((w.jet V p).row l)).app d)).trans
    (w.send_ballad h e (sx.sees i) (sy.sees i) p l)


theorem plot_cue (m : W.Tagged ps x c) (P : W.α → Pool C)
    (hd : ∀ i, Disjoint (W.support i) (P i).supp) :
    (W.layout P hd m.light).HdrPlot V sx.vp sy.vp (w.cue V d sx.rep sy.rep) :=
  (w.pass m V d sx.rep sy.rep sx.sound.conc sy.sound.conc P hd).choose_spec.plot

end Ward


namespace Tagged
variable (m : W.Tagged ps x c)
variable {X Y : W.α → Dress C}
variable (sx : ((W.shelf ps 1).box d).CapturesG (.rat _) X)
variable (sy : ((W.shelf ps (W.voice V x c)).box d).CapturesG (.rat _) Y)

theorem plot_ballad (bd : W.b.Bounded)
    (h : ∀ i, Sung V c (W.k i x) (X i) (Y i))
    (P : W.α → Pool C) (hd : ∀ i, Disjoint (W.support i) (P i).supp) :
    (W.layout P hd m.light).HdrPlot V sx.vp sy.vp
      (fun i => ballad V c (W.k i x) (X i) (Y i)) :=
  (funext fun i => (m.ward bd).cue_ballad sx sy (h i) rfl) ▸ (m.ward bd).plot_cue sx sy m P hd


include m

theorem hdr_ballad {i : W.α} (one : Subsingleton W.α)
    {X Y : Dress C} (e : W.k i x = b)
    (sx : ((W.shelf ps 1).box d).SeesG (.rat _) i X)
    (sy : ((W.shelf ps (W.voice V x c)).box d).SeesG (.rat _) i Y)
    (h : Sung V c b X Y) {P : Pool C} (hd : Disjoint (W.support i) P.supp) :
    P.HdrLaw (ballad V c b X Y) (W.support i) := by
  subst b
  exact (m.plot_ballad (.of_sees one sx) (.of_sees one sy)
    (Budget.bounded_finite W.b) (fun j => one.elim i j ▸ h)
    (fun _ => P) (fun j => one.elim i j ▸ hd)).law i


end Tagged
end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
