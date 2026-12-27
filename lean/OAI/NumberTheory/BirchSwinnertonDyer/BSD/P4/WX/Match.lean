module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Wrd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid

/-!
# Matching boxes along a reindexing step

The comparison transports all cuts, allowing reordering. For singleton target
windows, matching means precisely agreement of the addresses at the index.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log

namespace WX

variable {C : Context} (W : WX C)

abbrev Valid (w : W.α → Wrd W.I) : Prop :=
  C.model.Valid W.b W.B w

namespace Step

variable {W} {V U : WX C} (s : W.Step V) (t : V.Step U)

/-- Transport a word family. -/
def word (w : W.α → Wrd W.I) : V.α → Wrd V.I :=
  fun j => (w (s.r j)).reaxis s.e

@[simp] theorem refl_word (w : W.α → Wrd W.I) : (refl W).word w = w :=
  funext fun _ => WW.reaxis_id _

theorem trans_word (w : W.α → Wrd W.I) :
    (s.trans t).word w = t.word (s.word w) :=
  funext fun k => (WW.reaxis_reaxis (w (s.r (t.r k))) s.e t.e).symm

theorem valid {w : W.α → Wrd W.I} (h : W.Valid w) :
    V.Valid (s.word w) :=
  (h.reindex s.r s.linLe).reaxis V.allows _

/-- Reindex and passively inflate twists. -/
def tm : TMap W.T V.T :=
  (TMap.ofHom (LegTwist.reindexHom s.r s.linLe)).trans
    (LegTwist.inflateTMap V.ref s.e)

variable (d : W.T) (j : V.α)


@[simp] theorem tm_eval :
    (s.tm d).eval j = (d.eval (s.r j)).inflate C.R.ref s.e := by
  change ((d.reindex s.r s.linLe).inflate V.ref s.e).eval j = _
  rw [LegTwist.eval_inflate]; rfl

@[simp] theorem tm_lin_eval :
    (s.tm.lin d).eval j = (d.eval (s.r j)).extend s.e := by
  change ((d.reindex s.r s.linLe).extend s.e).eval j = _
  rw [LegTwist.eval_extend]; rfl

@[simp] theorem stamp_tm : V.stamp j (s.tm d) = W.stamp (s.r j) d := by
  rw [stamp_apply, stamp_apply, tm_eval, LegTwist.inflate_inflate, e_trans]

theorem tm_stamp : s.tm.trans (V.stamp j) = W.stamp (s.r j) :=
  TMap.ext fun _ => stamp_tm ..

@[simp] theorem stamp_lin_tm :
    (V.stamp j).lin (s.tm.lin d) = (W.stamp (s.r j)).lin d :=
  congrArg (fun f => f.lin d) (s.tm_stamp j)

@[simp] theorem stamp_cut_tm (p : Cut W.T) :
    (V.stamp j).cut (s.tm.cut p) = (W.stamp (s.r j)).cut p :=
  congrArg (fun f => f.cut p) (s.tm_stamp j)

@[simp] theorem refl_tm : (refl W).tm = TMap.id W.T :=
  TMap.ext fun _ => stamp_ext fun _ => stamp_tm ..

theorem trans_tm : (s.trans t).tm = s.tm.trans t.tm :=
  TMap.ext fun _ => stamp_ext fun _ => by simp

/-- Matching trays up to reordering cuts. -/
structure MatchTray (x : W.Tray) (y : V.Tray) : Prop where
  w : s.word x.w = y.w
  ps : (x.ps.map s.tm.cut).Perm y.ps


/-- Matching boxes. -/
structure MatchBox (x : W.Box) (y : V.Box) : Prop extends
    s.MatchTray x.toTray y.toTray where
  d : s.tm x.d = y.d

@[instance_reducible] def tray (x : W.Tray) : V.Tray :=
  ⟨s.word x.w, x.ps.map s.tm.cut⟩

@[instance_reducible] def box (x : W.Box) : V.Box :=
  (s.tray x.toTray).box (s.tm x.d)

theorem match_tray (x : W.Tray) : s.MatchTray x (s.tray x) := ⟨rfl, .refl _⟩

theorem match_box (x : W.Box) : s.MatchBox x (s.box x) := ⟨s.match_tray _, rfl⟩

theorem tray_stampW (x : W.Tray) :
    (s.tray x).stampW j = x.stampW (s.r j) := by
  change ((x.w _).reaxis s.e).reaxis _ = _
  rw [WW.reaxis_reaxis]
  change (x.w _).reaxis (s.e.trans (V.k j)) = _
  rw [e_trans]; rfl

theorem tray_stampCuts (x : W.Tray) :
    (s.tray x).stampCuts j = x.stampCuts (s.r j) := by
  unfold Tray.stampCuts
  simp only [tray, List.map_map]
  rw [← tm_stamp]
  rfl

@[simp] theorem refl_tray (x : W.Tray) : (refl W).tray x = x := by
  simp only [tray, refl_word, refl_tm]
  change Tray.mk _ (x.ps.map id) = _
  rw [List.map_id]


@[simp] theorem refl_box (x : W.Box) : (refl W).box x = x := by
  simp only [box, refl_tray, refl_tm]; rfl

theorem trans_tray (x : W.Tray) :
    (s.trans t).tray x = t.tray (s.tray x) := by
  simp only [tray, List.map_map, trans_word, trans_tm]
  rfl

theorem trans_box (x : W.Box) :
    (s.trans t).box x = t.box (s.box x) := by
  rw [box, trans_tm, trans_tray]; rfl

variable {s t}

namespace MatchTray
variable {x : W.Tray} {y : V.Tray}

theorem refl (x : W.Tray) : (Step.refl W).MatchTray x x := by
  simpa only [refl_tray] using (Step.refl W).match_tray x

theorem trans {z : U.Tray} (h : s.MatchTray x y) (h' : t.MatchTray y z) :
    (s.trans t).MatchTray x z := by
  refine ⟨by rw [trans_word, h.w, h'.w], ?_⟩
  have e := (h.ps.map t.tm.cut).trans h'.ps
  rw [List.map_map] at e
  rw [trans_tm]
  exact e

theorem valid (h : s.MatchTray x y) (hx : W.Valid x.w) : V.Valid y.w := by
  rw [← h.w]; exact s.valid hx

theorem box (h : s.MatchTray x y) {a b} (e : s.tm a = b) :
    s.MatchBox (x.box a) (y.box b) := ⟨h,e⟩

theorem cut (h : s.MatchTray x y) {p q} (e : s.tm.cut p = q) :
    s.MatchTray (x.cut p) (y.cut q) :=
  e ▸ ⟨h.w,h.ps.cons _⟩


theorem stampW (h : s.MatchTray x y) :
    x.stampW (s.r j) = y.stampW j := by
  rw [← tray_stampW]
  unfold Tray.stampW
  rw [← h.w]; rfl

theorem stampCuts (h : s.MatchTray x y) :
    x.stampCuts (s.r j) = y.stampCuts j := by
  rw [← tray_stampCuts]
  exact Multiset.coe_eq_coe.mpr (h.ps.map _)

end MatchTray

namespace MatchBox
variable {x : W.Box} {y : V.Box}

theorem refl (x : W.Box) : (Step.refl W).MatchBox x x := by
  simpa only [refl_box] using (Step.refl W).match_box x

theorem trans {z : U.Box} (h : s.MatchBox x y) (h' : t.MatchBox y z) :
    (s.trans t).MatchBox x z :=
  ⟨h.toMatchTray.trans h'.toMatchTray, by rw [trans_tm, TMap.trans_apply, h.d, h'.d]⟩

theorem cut (h : s.MatchBox x y) {p q} (e : s.tm.cut p = q) :
    s.MatchBox (x.cut p) (y.cut q) :=
  ⟨h.toMatchTray.cut e,h.d⟩

theorem shift (h : s.MatchBox x y) {a b} (e : s.tm.lin a = b) :
    s.MatchBox (x.shift a) (y.shift b) :=
  ⟨h.toMatchTray, by rw [Box.shift_d, Box.shift_d, TMap.add, h.d, e]⟩

theorem addr (h : s.MatchBox x y) : x.addr (s.r j) = y.addr j :=
  TCell.ext (h.stampW j) (h.stampCuts j)
    (by rw [Box.addr_d, Box.addr_d, ← h.d, stamp_tm])

end MatchBox
end Step


section Singleton

variable (i : W.α) (h : Subsingleton W.α)

include h in
theorem valid_singleton (w : W.α → Wrd W.I) : W.Valid w := by
  apply C.model.valid (Budget.light_finite _) W.allows
  cases isEmpty_or_nonempty W.α with
  | inl _ =>
    rw [show w = fun _ => 1 from funext fun j => isEmptyElim j]
    exact .const ..
  | inr hn =>
    let j := hn.some
    rw [show w = fun _ => w j from funext fun k => congrArg w (h.elim k j)]
    exact .const ..

/-- Restrict and make into a constant family. -/
def unstamp (i : W.α) (h : Subsingleton W.α) : TMap (TT ℝ) W.T :=
  TMap.ofHom ((LegTwist.constHom (Budget.light_finite _)).comp
    (LegTwist.restrictHom (W.k i)))

@[simp] theorem unstamp_lin (d : TT ℝ) :
    (W.unstamp i h).lin d = W.unstamp i h d := rfl

@[simp] theorem eval_unstamp (d : TT ℝ) (j : W.α) :
    (W.unstamp i h d).eval j = d.restrict (W.k i) := rfl

@[simp] theorem unstamp_stamp (d : W.T) :
    W.unstamp i h (W.stamp i d) = d := by
  apply LegTwist.ext_eval
  intro j; rw [h.elim j i, eval_unstamp, restrict_stamp]

@[simp] theorem unstamp_stamp_lin (d : W.T) :
    W.unstamp i h ((W.stamp i).lin d) = d := by
  apply LegTwist.ext_eval
  intro j; rw [h.elim j i, eval_unstamp, restrict_stamp_lin]


@[simp] theorem unstamp_stamp_cut (p : Cut W.T) :
    (W.unstamp i h).cut ((W.stamp i).cut p) = p :=
  Subtype.ext (unstamp_stamp_lin _ _ h _)

include h in
theorem stamp_injective : Function.Injective (W.stamp i) :=
  Function.LeftInverse.injective (unstamp_stamp W i h)

include h in
theorem stamp_cut_injective : Function.Injective ((W.stamp i).cut) :=
  Function.LeftInverse.injective (unstamp_stamp_cut W i h)

@[simp] theorem stamp_unstamp (d : TT ℝ) (hd : d.live C.R.ref ⊆ W.range i) :
    W.stamp i (W.unstamp i h d) = d :=
  LegTwist.inflate_restrict _ _ _ hd

@[simp] theorem stamp_unstamp_lin (d : TT ℝ) (hd : d.live 0 ⊆ W.range i) :
    (W.stamp i).lin (W.unstamp i h d) = d :=
  LegTwist.extend_restrict _ _ hd

@[simp] theorem stamp_unstamp_cut (p : Cut (TT ℝ)) (hp : p.val.live 0 ⊆ W.range i) :
    (W.stamp i).cut ((W.unstamp i h).cut p) = p :=
  Subtype.ext (stamp_unstamp_lin _ _ h _ hp)

/-- Chosen box for an address. -/
def pack (i : W.α) (h : Subsingleton W.α) (a : TCell) : W.Box where
  w _ := a.w.unaxis (W.k i)
  ps := a.ps.toList.map (W.unstamp i h).cut
  d := W.unstamp i h a.d

theorem addr_pack (a : TCell) (ha : a.Fits C.R.ref (W.range i)) :
    (W.pack i h a).addr i = a := by
  refine TCell.ext (WW.reaxis_unaxis _ _ ha.w) ?_ (stamp_unstamp _ _ h _ ha.d)

  simp only [Box.addr_ps, Tray.stampCuts, pack, List.map_map]
  rw [← Multiset.map_coe, Multiset.coe_toList]
  refine Eq.trans ?_ (Multiset.map_id _)
  exact Multiset.map_congr rfl (fun p hp => stamp_unstamp_cut W i h p (ha.ps p hp))

end Singleton

namespace Step

variable {W} {V : WX C} (s : W.Step V) (j : V.α)

theorem matchTray_of_stamp (h : Subsingleton V.α) {x : W.Tray} {y : V.Tray}
    (hw : x.stampW (s.r j) = y.stampW j) (hp : x.stampCuts (s.r j) = y.stampCuts j) :
    s.MatchTray x y := by
  rw [← tray_stampW] at hw
  rw [← tray_stampCuts] at hp
  constructor
  · funext k; rw [h.elim k j]; exact WW.reaxis_injective (V.k j) hw
  · exact Multiset.coe_eq_coe.mp (Multiset.map_injective (V.stamp_cut_injective j h) hp)

theorem matchBox_of_addr (h : Subsingleton V.α) {x : W.Box} {y : V.Box}
    (ha : x.addr (s.r j) = y.addr j) :
    s.MatchBox x y := by
  obtain ⟨hw,hp,hd⟩ := TCell.ext_iff.mp ha
  exact ⟨s.matchTray_of_stamp j h hw hp, V.stamp_injective j h ((stamp_tm ..).trans hd)⟩

end Step
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
