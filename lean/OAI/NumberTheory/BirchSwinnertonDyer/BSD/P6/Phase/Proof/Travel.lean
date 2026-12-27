module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Portable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Res

/-!
# Phase transactions
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

namespace Proof

variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}
  {w : (hs.wx u).α → Wrd (hs.wx u).I} {ps : List (Cut (hs.wx u).T)}
variable {Q : Rail v} {r : J → I}
variable {e₂ : Crossing (hs.wx v)} {f₂ : (hs.wx v).Depth} {F₂ : Flavor J}

lemma along (h : Ready P e f F) (hr : P.Pass Q r) (h₂ : Ready Q e₂ f₂ F₂)
    (seam : e.step (hs.step r hr.param) = e₂)
    (fee : feeStep (hs.step r hr.param) f = f₂) (flavor : F.reindex r = F₂)
    {x : (hs.wx u).Tray} {y : (hs.wx v).Tray}
    (hx : x.Blank) (hy : y.Blank) (m : (hs.step r hr.param).MatchTray x y)
    (l : x.ps = [e.cut]) (l₂ : y.ps = [e₂.cut]) :
    ((hr.along hs).txn hx hy m).Rel ((hr.along hs).txn hx hy m)
      (h.on hx.1 (forced_single _ _ l)) (h₂.on hy.1 (forced_single _ _ l₂)) := by
  subst e₂ f₂
  obtain ⟨x,_⟩ := x
  obtain ⟨y,_⟩ := y
  cases l
  cases l₂
  rw [Ready.on_self,Ready.on_self]
  let k := hs.step r hr.param
  have sx (a) := e.blank_at hx.1 a
  have sy (a) := (e.step k).blank_at hy.1 (Portable.shift k a)
  have sa (a) := e.match_at k m.w a
  refine (portable_along hs hr).transfer h h₂ flavor hx.1 hy.1 (b := (hr.along hs).txn hx hy m)
    (fun a => (hs.inkAlong hr.param).txn (sx a) (sy a) (sa a))
    (fun a => (hr.along hs).txn (sx a) (sy a) (sa a))
    ?_ ?_
  · intro a
    have u := hr.softSquare hs (sx a) (sy a) (sa a)
    have b := u.repSquare
    exact b
  · exact fun a => (hr.along hs).natRel_res hx hy m (sx a) (sy a) (sa a) _ _

open WX.Limb

section Mark
variable {W : WX C} {L M : W.Limb} {x : W.α → Wrd L.I}
  {y : M.wx.Tray} {z : W.α → Wrd W.I} {c : Crossing L.wx}

variable (q : QWeft L M (.clear _) (c.tray x) y ((c.step L.step).tray z))

def ahead (a : Marker L.wx.b.u) : QWeft L M (.clear _) (c.trayAt x a) y
    ((c.step L.step).trayAt z (a.reindex L.step.r L.step.linLe.lin)) :=
  ⟨q.toWeft,c.blank_at q.left _,q.right_blank,(c.step L.step).blank_at q.final _, by
    intro i
    simp only [Crossing.trayAt,WX.Tray.cut,List.mem_cons,List.map_cons]
    rw [q.cuts, or_assoc, a.tm]
    rfl⟩

def behind (q : QWeft M L (.clear _) y (c.tray x) ((c.step L.step).tray z))
    (a : Marker L.wx.b.u) :
    QWeft M L (.clear _) y (c.trayAt x a)
      ((c.step L.step).trayAt z (a.reindex L.step.r L.step.linLe.lin)) :=
  (ahead q.swap a).swap

variable {B D G : Type*} [Category.{0} B] [Category.{0} D] [Category.{0} G]
    [Preadditive B] [Preadditive D] [Preadditive G]
    {pl : L.wx.Paint B} {pm : M.wx.Paint D} {pg : W.Paint G}

lemma ahead_mark {K : BiAdd B D G} (H : WX.Paint.Pair L M pl pm pg K)
    (a : Marker L.wx.b.u) :
    (H.stack q).NatRel (H.stack (ahead q a))
      (mark pl c x a) (𝟙 _)
      (mark pg (c.step L.step) z (a.reindex L.step.r L.step.linLe.lin)) := by
  rw [← QSlot.res_self]
  exact H.natRel_res q (ahead q a) rfl _ _ _
  exact fun _ hp => QSlot.killed _ hp

lemma behind_mark {K : BiAdd D B G} (H : WX.Paint.Pair M L pm pl pg K)
    (q : QWeft M L (.clear _) y (c.tray x) ((c.step L.step).tray z))
    (a : Marker L.wx.b.u) :
    (H.stack q).NatRel (H.stack (behind q a))
      (𝟙 _) (mark pl c x a)
      (mark pg (c.step L.step) z (a.reindex L.step.r L.step.linLe.lin)) := by
  rw [← QSlot.res_self]
  exact H.natRel_res q (behind q a) rfl _ _ _
  exact fun _ hp => QSlot.killed _ hp

end Mark

variable {t z : Finset ℝ} {hz : C.Zone z} {d : SplitZone s t z}
variable {x : ((hz.mono d.sub_left).wx u).Tray}
  {y : ((hz.mono d.sub_right).wx u).Tray} {a : (hz.wx u).Tray}
  {E : Crossing (hz.wx u)} {g : (hz.wx u).Depth}


lemma pair_left {c : Crossing ((hz.mono d.sub_left).wx u)}
    {p : ((hz.mono d.sub_left).wx u).Depth}
    (h : Ready P c p F) (h₂ : Ready P E g F)
    (seam : c.step (d.limbL hz u).step = E)
    (fee : feeStep (d.limbL hz u).step p = g)
    (q : QWeft (d.limbL hz u) (d.limbR hz u) (.clear _) x y a)
    (edge : x.ps = [c.cut]) (_nil : y.ps = []) (final : a.ps = [E.cut]) :
    ((P.pair hz d).stack q).Rel ((P.pair hz d).stack q)
      (h.on q.left (forced_single _ _ edge)) (.id _)
      (h₂.on q.final (forced_single _ _ final)) := by
  subst E g
  obtain ⟨x,_⟩ := x
  obtain ⟨a,_⟩ := a
  cases edge
  cases final
  rw [Ready.on_self,Ready.on_self]
  let ht := hz.mono d.sub_right
  let L := d.limbL hz u
  let R := d.limbR hz u
  refine Stack.test_rightRep (P.softTxn ht y.w y.ps)
    (L.raysLeft R) (L.raysRight R)
    ((P.paint hz).trayPM q.final_blank)
    ((ht.ink u).trayPM q.right_blank)
    ((P.paint ht).trayPM q.right_blank) ?_ ?_
  · rw [Stack.fee_iff,map_zero,add_zero]
    exact (step_charge L.step c p).ge
  intro b₀ Y r conc conc'
  let r' := r.viaTxn (P.softTxn ht y.w y.ps)
  exact (portable_r P hz d Y b₀).transfer h h₂ F.reindex_id q.left q.final
    (b := (((P.pair hz d).stack q).rightRep r' conc'))
    _ _ (fun b => (P.pair_softSquare hz d (ahead q b)).rightRep r conc conc')
    (fun b => (ahead_mark q (P.pair hz d) b).rightRep r' conc')

lemma pair_right {c : Crossing ((hz.mono d.sub_right).wx u)}
    {p : ((hz.mono d.sub_right).wx u).Depth}
    (h : Ready P c p F) (h₂ : Ready P E g F)
    (seam : c.step (d.limbR hz u).step = E)
    (fee : feeStep (d.limbR hz u).step p = g)
    (q : QWeft (d.limbL hz u) (d.limbR hz u) (.clear _) x y a)
    (edge : y.ps = [c.cut]) (_nil : x.ps = []) (final : a.ps = [E.cut]) :
    ((P.pair hz d).stack q).Rel ((P.pair hz d).stack q)
      (.id _) (h.on q.right (forced_single _ _ edge))
      (h₂.on q.final (forced_single _ _ final)) := by
  subst E g
  obtain ⟨y,_⟩ := y
  obtain ⟨a,_⟩ := a
  cases edge
  cases final
  rw [Ready.on_self,Ready.on_self]
  let hs := hz.mono d.sub_left
  let L := d.limbL hz u
  let R := d.limbR hz u
  refine Stack.test_leftRep (P.softTxn hs x.w x.ps)
    (L.raysLeft R) (L.raysRight R)
    ((P.paint hz).trayPM q.final_blank)
    ((hs.ink u).trayPM q.left_blank)
    ((P.paint hs).trayPM q.left_blank) ?_ ?_
  · rw [Stack.fee_iff,map_zero,zero_add]
    exact (step_charge R.step c p).ge
  intro a₀ X r conc conc'
  let r' := r.viaTxn (P.softTxn hs x.w x.ps)
  exact (portable_l P hz d X a₀).transfer h h₂ F.reindex_id q.right q.final
    (b := (((P.pair hz d).stack q).leftRep r' conc'))
    _ _ (fun b => (P.pair_softSquare hz d (behind q b)).leftRep r conc conc')
    (fun b => (behind_mark (P.pair hz d) q b).leftRep r' conc')

end Proof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
