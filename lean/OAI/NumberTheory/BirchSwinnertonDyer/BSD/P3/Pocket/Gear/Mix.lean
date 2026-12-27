module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Bleach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.API

/-!
# Fork detection, and the basic license

Read binary detection for short with-wallet slots at the calibrated
finite depths. Equally applies for dyeing a single spoke; there the
"middle" has one blank spoke.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear

open _root_.CategoryTheory CategoryTheory Limits Common Raw SharedCat FM P4 P2 Stars Cabin

variable {g : Gear} {fee : ℝ} {pool : Set Window}
    {T : Shape} {o : ℝ → Window} {d : ℝ}

abbrev shades (o : ℝ → Window) : Offsets := fun i => white (o i)

theorem safe (fund : g.Funds fee pool) (h : (g.field fee pool).Layer T o d) :
    Safe g.D fee h.toOk.sharp.slot.val (shades o) := by
  have e := g.width T.root (h.sub h.root)
  refine ⟨e.trans_le fund.large, fun i hi => ?_⟩
  have ok (w : Window) (hw : w ∈ pool) :
      g.D.width T.root + T.face.card * (white w).cash 1 (g.D.width i) ≤ fee := by
    rw [e,g.width i (h.sub hi.1),mul_comm]
    refine le_trans ?_ (fund.cash w hw)
    gcongr
    · exact Spoke.cash_nonneg ..
    · exact h.sub
  rintro w (rfl|rfl|z)
  · exact ok _ (h.fits WithTop.coe_ne_top i (Shape.star_leaf.mp hi))
  · exact ok _ (h.fitsO WithTop.coe_ne_top i (Shape.star_leaf.mp hi))
  · rw [Set.mem_singleton_iff.mp z]
    exact ok _ fund.zero

theorem cash_in (fund : g.Funds fee pool) (h : (g.field fee pool).Ok T d) :
    Wide.deg (ticket g.S d) ≤ -fee := by
  have ge : fee ≤ d := WithTop.coe_le_coe.mp h.fee
  have z := zero_le_one.trans (fund.one.trans ge)
  rw [ticket_deg,mul_neg]
  apply neg_le_neg
  refine ge.trans (le_mul_of_one_le_left z ?_)
  exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos (α := SPlace ℚ g.S)))

private abbrev low (g : Gear) (a : Spokes) (q : ℝ) :=
  (g.D.wide a g.M.ab).Low (ticket g.S q)

private theorem low_of (fund : g.Funds fee pool) (h : (g.field fee pool).Ok T d) :
    low g h.sharp.slot.val d :=
  (Sheet.wide_low ..).mpr ((cash_in fund h).trans (safe fund ⟨h,T.over_self,h.fits⟩).floor)

namespace Console

variable (c : g.Console)

private lemma blend {a l r j : g.slot}
    (ha : c.Cased a) (hl : c.Cased l) (hr : c.Cased r) (hj : c.Cased j) {i : ℝ}
    (al : Snip i a.val l.val) (ar : Snip i a.val r.val)
    (lj : Snip i l.val j.val) (rj : Snip i r.val j.val)
    (bal : a.val.spoke i + j.val.spoke i = l.val.spoke i + r.val.spoke i)
    {p q : ℝ} (pq : p ≤ q) (lo : Gear.low g j.val q)
    (fork : Fork g.S (a.val.spoke i) (l.val.spoke i) (r.val.spoke i) p q)

    (L : a.val ≤ l.val) (R : a.val ≤ r.val) (y)
    (zl : pap (c.horn hl q) (relink a l L y) = 0)
    (zr : pap (c.horn hr q) (relink a r R y) = 0) :
    pap (c.horn ha p) y = 0 := by
  have z := detect_h1 g.M.ab ha hl hr hj al ar lj rj
    (fun x t => congrArg (fun w : Spoke => w x t) bal)
    lo (ticket_le _ pq) fork
  rw [c.carries ha hl _ al.root le_rfl (al.upper_le ha hl _)] at zl
  rw [c.carries ha hr _ ar.root le_rfl (ar.upper_le ha hr _)] at zr
  have m := c.carries ha ha le_rfl rfl pq
    (c.B.upper_mono _ _ (ticket_le _ pq)) y
  rw [relink_self] at m
  rw [m]
  have h := asP_le.mpr z
  rw [asP_inf] at h
  exact (asP_ker _ _).mp (h ⟨(asP_ker _ _).mpr zl,(asP_ker _ _).mpr zr⟩)

end Console

namespace Receive
variable (R : g.Receive)

private lemma snip {w l : Spoke} (a : R.dye w) (b : R.dye l) (h : l ≤ w) :
    Snip R.i (R.stained a).val (R.stained b).val where
  root := rfl
  face := rfl
  leaf := R.leaf
  le := by rw [R.mark,R.mark]; exact h
  away j _ n := (R.b.val.setWind_wind_of_ne n _).trans (R.b.val.setWind_wind_of_ne n _).symm

private lemma empty : R.dye 0 :=
  ⟨fun _ => Window.zero_le _,(g.node.base g.C.model.axes).palette.const _⟩

private lemma empty_low (fund : g.Funds fee pool) (h : (g.field fee pool).Ok R.U d) :
    low g (R.stained R.empty).val d := by
  have hi := h.set (i:=R.i) (Window.zero_le _) (fun _ => fund.zero)
  have z := low_of fund hi
  change low g ((R.U.set R.i 0).star _) d at z
  rw [Shape.star_set] at z
  exact z

end Receive

namespace Console

variable (c : g.Console) (fund : g.Funds fee pool)
include fund

lemma fade : c.Fade fee pool := by
  intro R y w l r p q hu dw dl dr eq pq f zl zr _
  have le : l ≤ w := eq ▸ fun _ => le_add_of_nonneg_right (Window.zero_le _)
  have re : r ≤ w := eq ▸ fun _ => le_add_of_nonneg_left (Window.zero_le _)
  apply c.blend (R.cover c dw) (R.cover c dl) (R.cover c dr) (R.cover c R.empty)
    (R.snip _ _ le) (R.snip _ _ re)
    (R.snip _ _ (fun _ => Window.zero_le _)) (R.snip _ _ (fun _ => Window.zero_le _))
    _ pq (R.empty_low fund (hu.grow (WithTop.coe_le_coe.mpr pq))) _
    (R.b.val.setWind_antitone R.i le) (R.b.val.setWind_antitone R.i re)
  · rw [relink_comp]
    exact zl dl
  · rw [relink_comp]
    exact zr dr
  · rw [R.mark,R.mark,R.mark,R.mark,add_zero]
    exact eq
  · rw [R.mark,R.mark,R.mark]
    exact f

omit fund
private lemma mark {r : T.root ∈ T.face} (i) (w) :
    ((T.set i w).star r).spoke i = white w := by
  rw [Shape.star_set]
  exact Aster.setWind_wind_self ..

private lemma snip {r : T.root ∈ T.face} {i} (hi : i ∈ T.leaves)
    {w} (l : w ≤ T.w i) :
    Snip i (T.star r) ((T.set i w).star r) := by
  rw [Shape.star_set]
  exact Snip.setWind (Shape.star_leaf.mpr hi) (fun _ => l)

private lemma snip_twice {r : T.root ∈ T.face} {i} (hi : i ∈ T.leaves)
    {w u} (l : w ≤ u) :
    Snip i ((T.set i u).star r) ((T.set i w).star r) := by
  simpa only [Shape.set_set] using snip (T:=T.set i u) (r:=r) hi
    (show w ≤ (T.set i u).w i by simpa)

include fund

lemma basic : c.A.Basic (g.field fee pool) where
  b_pos := g.bp
  L_pos := zero_lt_one.trans_le g.lp
  one_fee := fund.one
  volume_pos := g.D.volume_pos
  zero_pool := fund.zero
  epi h := c.hear_epi h.sharp _
  coarsen h _ := c.coarse h.sharp
  separate h _ := c.detect h.sharp
  path h k p cost x hx :=
    c.bleach fund (c.fade fund) h.sharp k p cost x fun _ _ _ _ => by rw [hx,map_zero,map_zero]
  split := by
    intro T i d h hi m a b sep eq pa pb base x zl zr
    have la : m+a ≤ T.w i := by rw [eq]; exact le_add_of_nonneg_right (Window.zero_le _)
    have lb : m+b ≤ T.w i := by rw [eq]; gcongr; exact le_add_of_nonneg_right (Window.zero_le _)

    have ma : m ≤ m+a := le_add_of_nonneg_right (Window.zero_le _)
    have mb : m ≤ m+b := le_add_of_nonneg_right (Window.zero_le _)
    have ge : d ≤ d + fee := le_add_of_nonneg_right (zero_le_one.trans fund.one)
    have hl := (h.set la (fun _ => pa)).sharp
    have hr := (h.set lb (fun _ => pb)).sharp
    have hm := (h.set (ma.trans la) (fun _ => base)).grow (WithTop.coe_le_coe.mpr ge)
    let R : g.Receive := ⟨T,h.sharp,i,hi⟩
    obtain ⟨y,w⟩ := c.represent h.sharp x
    rw [c.silent w]
    refine c.blend (c.caseOf h.sharp) (c.caseOf hl) (c.caseOf hr) (c.caseOf hm.sharp)
      (snip hi la) (snip hi lb) (snip_twice hi ma) (snip_twice hi mb)
      ?_ ge (low_of fund hm) ?_
      (Shape.Path.set la).le (Shape.Path.set lb).le y
      ((c.silent (c.slim w (Shape.over_set la) hl)).mp zl)
      ((c.silent (c.slim w (Shape.over_set lb) hr)).mp zr)
    · unfold Gear.Sharp.slot
      rw [mark,mark,mark]
      change white (T.w i) + _ = _
      rw [eq]
      funext
      change (m+a+b)+m = (m+a)+(m+b)
      abel
    unfold Gear.Sharp.slot
    rw [mark,mark]
    have s : ShortWind g.L (white (m+a+b)) := eq ▸ R.short
    have fit := h.fits WithTop.coe_ne_top i hi
    rw [eq] at fit
    change Fork _ (white (T.w i)) _ _ _ _
    rw [eq]
    exact fund.split m a b s fit pa pb sep d

omit fund
abbrev pitch (fund : g.Funds fee pool) : Pitch (Book g.C) (g.field fee pool) :=
  ⟨c.A,c.full _ _,c.basic fund⟩

end Console
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear
