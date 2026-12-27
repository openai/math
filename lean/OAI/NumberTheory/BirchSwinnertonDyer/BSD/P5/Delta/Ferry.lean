module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Confirmation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UVSwitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Ice

/-!
# Identification of deck arrows

Reading the actual band map: beacon appoints a restriction and then a
dispatch. Includes all comparisons before rationalizing: through entry
at the grown cutoff rather than beat. Thus an integral formula. Uses
the Convoy ferry arguments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4 SharedCat

variable {s : Setting} {X : Scene s} {P : Platform s} {c d : ℝ}


variable {S T : Venue s.k}

namespace Platform

abbrev go (P : Platform s) (S T : Venue s.k) (c d) :=
  (P.pose S).go (P.pose T) (fun _ => S.prim c) (fun _ => T.prim d) P.i

end Platform

namespace Radio

open Platform

variable (r : Radio s) (h : r.P.Has S.face) (j : r.P.Has T.face)

attribute [local irreducible] Γ Γmap Viewer.peer Ribbon.wide Sat.Γ

include h j in
lemma switch
    (sw : (S.prim c).Switch (T.prim d))
    (pin : S.base.star.Buys T.base.star s.v (-(S.rim : ℝ)) (-(T.rim : ℝ)))
    {b} (hb : r.P.Quoted b) (high : ∀ i, S.base.star.cost T.base.star s.Y ≤ b i)
    (al : ((S.res T c d).localMap s.v).Allows (0 : ℤ) (0 : ℤ))
    (ah : ((S.res T c d).localMap s.v).Allows S.rim T.rim) :
    r.Confirms (r.P.go S T c d) b (((S.res T c d).localMap s.v).app al ah) := by
  have away : r.Away b := ⟨hb.nn,hb.get⟩
  have ux := r.P.lays S h c
  have uy := r.P.lays T j d
  have p (i) : S.base.star.Buys T.base.star s.v
      (-(r.P.hi S i - r.P.lo i)) (-(r.P.hi T i - r.P.lo i)) := by
    rw [r.P.lo_zero]; simpa [hi,num] using pin
  have k : r.P.Restr (r.P.rails S) (r.P.rails T) :=
    ux.slate_restr uy r.P.v (fun _ => sw.star) p
  have f := ux.ferry_low uy r.p r.P.v (r.P.hi S) (r.P.hi T)
    r.away_shore.val away.val (fun _ => sw) p r.shore_zero.le high
  apply r.confirm h j k away f.fee
  unfold slip
  apply gives_res_act
  exact f.peer

include h in
lemma tap (a : s.J) :
    r.Confirms (S:=S) (T:=S) (r.P.paint S.root S.root 0 0 a) 0 (S.tap a) := by
  have ux := r.P.lays S h 0
  have g := WX.Pose.Lays.uv_primary (X := fun _ => S.base) (A := s.Y)
    (B := s.Y) (c := fun _ => 0) ux ux r.p r.P.v (r.P.hi S) r.away_shore.val a
  have k : r.P.Restr (r.P.rails S) (r.P.rails S) := r.P.W.station.restr (fun _ => id)
  rw [← r.shore_zero]
  apply r.confirm h h k r.away_shore g.fee
  rw [res_id,Category.id_comp]
  unfold slip
  apply gives_act
  exact g.peer

end Radio


namespace Platform
variable (h : P.Has S.face) (j : P.Has T.face)

private lemma go_same (n : S.root = T.root) :
    P.go S T c d = P.dye S.root T.root c d :=
  WX.Pose.go_primary_same (p := P.pose S) (q := P.pose T)
    (X := fun _ => S.base) (Y := fun _ => T.base) (A := s.Y)
    (c := fun _ => c) (d := fun _ => d) P.i (congrArg P.a n)

abbrev sail (S T : Venue s.k) := T.wind S.root ()

private lemma cost_move (n : S.root ≠ T.root) :
    S.base.star.cost T.base.star s.Y = (monochrome (sail S T)).cost s.Y := by
  rw [Aster.cost_move _ n]
  rfl

include h j in
private lemma go_move (u : S.Strike T) (n : S.root ≠ T.root) :
    P.go S T c d = P.glide S.root T.root c d (sail S T) := by
  have ne : P.a S.root ≠ P.a T.root := fun e =>
    n (j.inj (u.turn.sub S.root_mem) T.root_mem e)
  have g := WX.Pose.Lays.go_primary_move (q := P.pose T)
    (X := fun _ => S.base) (Y := fun _ => T.base) (A := s.Y)
    (c := fun _ => c) (d := fun _ => d) (P.lays S h c) P.i ne u.turn.base_le
  rw [Aster.connector_move n, Aster.cost_move _ n] at g
  exact g


lemma tap_mail (a : s.J) :
    S.tap a = (write (X:=S.scene) h S.root_mem 0 a).mail (S.medal 0) (S.medal 0) := by
  have g := (write (X:=S.scene) h S.root_mem 0 a).confirmed (S:=S) (T:=S)
    (fun n => (P.receiver n).tap h a) (.refl _) (S.medal 0)
  rw [Blank.res_self,Category.id_comp] at g
  exact g

lemma rise_mail (l : c ≤ d) :
    S.rise l = climbed h l (S.medal c) (S.medal d) := by
  have k (n) : (P.receiver n).Confirms (S:=S) (T:=S)
      (P.dye S.root S.root c d) 0 (S.rise l) := by
    rw [← go_same rfl]
    exact (P.receiver n).switch h h (.primary_le _ l _)
      ((Aster.buys_same rfl).mpr le_rfl) (quoted_zero _)
      (by rw [Aster.cost_same _ rfl]; exact fun _ => le_rfl)
      (S.res_allows l _) (S.res_allows l _)
  have g := (climb (X:=S.scene) h S.root_mem l).confirmed k (.refl _) (S.medal c)
  rw [Blank.res_self,Category.id_comp] at g
  exact g

variable (u : S.Strike T) (A : Blank T.scene (.lead S.root 0))

include j in
lemma dye_same (n : S.root = T.root) :
    P.Dispatch T.scene (P.dye S.root T.root 0 u.top) 0 0 := by
  rw [n]
  exact climb j T.root_mem u.nonneg


lemma enter_same (n : S.root = T.root) :
    u.enter = (S.medal 0).res A ≫ (dye_same j u n).mail A (T.medal u.top) := by
  refine (dye_same j u n).confirmed (fun k => ?_) u.inc A
  rw [← go_same n]
  exact (P.receiver k).switch (j.mono u.turn.sub) j u.switch u.buys (quoted_zero _)
    (by rw [Aster.cost_same _ n]; exact fun _ => le_rfl) u.lower u.upper

include u in
lemma route (n : S.root ≠ T.root) : T.scene.Route S.root T.root (sail S T) := by
  have m : T.Leaf S.root := ⟨u.turn.sub S.root_mem,n⟩
  obtain ⟨a,b,l,p⟩ := u.turn.target S.root m
  exact Scene.Edge.route (T.leaf_edge m)
    ⟨a,b,l.trans_le (by linarith [s.k.margin]),fun _ => p ()⟩

lemma trim (n : S.root ≠ T.root) :
    ReadyToFly (sail S T) 0 u.top :=
  u.can.move n

lemma enter_move (n : S.root ≠ T.root) :
    u.enter = (S.medal 0).res A ≫
      (fly j (route u n) (trim u n)).mail A (T.medal u.top) := by
  refine (fly j (route u n) (trim u n)).confirmed (fun k => ?_) u.inc A
  rw [← go_move (j.mono u.turn.sub) j u n]
  exact (P.receiver k).switch (j.mono u.turn.sub) j u.switch u.buys
    (quoted (route u n).short) (by rw [cost_move n]; exact fun _ => le_rfl)
    u.lower u.upper

end Platform
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
