module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Glider
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Landing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bench
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TreeWireSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT

/-!
# Local leg projection

In a bench (a light layout), the ribbon restriction along a leg cut
is split epi once high on the coefficient twisted down. Its kernel
is presented by the leg multiplication `mu`.

Also the local cutoff formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX
open P2 SharedCat QSlot _root_.CategoryTheory CategoryTheory

attribute [local irreducible] Γ

variable {C : Context} {W : WX C}

theorem Box.CapturesG.lifts_cut
    {x : W.Box} {p : Cut W.T} {X Y : W.α → Dress C} {g : Glass C.R}
    (hx : x.CapturesG g X) (hy : (x.cut p).CapturesG g Y) :
    hx.Lifts hy ((Γmap (π (x.slotG g) [p])).app x.d) (fun i => g.push.map ((X i).res (Y i))) := by
  have r := (Refines.refl x).cut_right p
  have e : (r.sendsG g).hom = (Γmap (π (x.slotG g) [p])).app x.d := by
    rw [(r.sendsG g).hom_eq_res_same, res_cons_pi]
  exact e ▸ hx.lifts_resG hy r

namespace Bench
variable (k : W.Bench)
variable {x : W.Inkpot} {q r : W.Heat} {a : W.Cap} {Y : W.α → Dress C}

theorem snaps (n : ℕ) (h : q ≤ r) (mx : k.High (minus x q r n) a) (hx : k.High x a)
    (hy : ((k.cellE x a).cut (n • k.cut h)).CapturesG (.rat _) Y) :
    Wide.Splits (k.mu n h mx hx) ((k.ratE hx).lifts_cut hy).hom :=
  (k.lifts_E (strip x n h) mx hx).splits ((k.ratE hx).lifts_cut hy)
    ((k.wraps x n h).sesΓ (k.regular x n h) _ (k.conc mx))


section
open BSD.Bound Ribbon

abbrev temp (W : WX C) (A : Primary) (c) := hot (.plain A) (cold W c)

abbrev cold_le (W : WX C) {c d : ℝ} (h : c ≤ d) : cold W c ≤ cold W d :=
  fun _ => h

/-- The cutoff nib uses the coefficient identity matrix. -/
theorem cutoff_recipe (A : Primary) {c d : ℝ} (h : c ≤ d) :
    k.recipe (charge (.plain A) (cold_le W h)) =
    (fun _ => WOp.cutoff _ k.root c d) := by
  funext i
  exact congrArg (fun m => (WAtom.coeff (.ins (.plus A) k.root c) (.ins (.plus A) k.root d) m).op)
    (align_self A.obj.ι)
end
end Bench
end BSD.P4.WX


namespace BSD.P4
open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot Rect Log

attribute [local irreducible] Γ

variable {C : Context} {W : WX C}

namespace WX

theorem flex_cut {Y : Primary} {ps : List (Cut W.T)} {z : Cut W.T} {c d : ℝ}
    {x : W.I} (l : W.b.Light) (j : W.Orderly ps) (k : W.Orderly (z::ps))
    (e : c ≤ d) (g : Glass C.R) :
    W.flex g ps Y x c d ≫ π (W.stage g ps (W.voice Y x d)) [z] =
      π (W.stage g ps (W.voice Y x c)) [z] ≫ W.flex g (z::ps) Y x c d := by
  have r : W.station.Restr ps (z::ps) :=
    W.station.restr_of_le (fun q h => ⟨q,List.mem_cons_of_mem _ h,le_rfl⟩)
  have sq := k.eval0_drop g r (W.flex_has (x := x) Y l j e)
  rw [Orderly.drop, Orderly.drop, res_cons_pi, res_cons_pi] at sq
  exact sq



open Bench

variable {D : Backdrop C} {s : Scene} (Y : Primary) {p : W.Pose}

namespace Pose.Lays

variable (g : p.Lays (fun _ => D.ribbon s)) [Subsingleton W.α]

/-- Bench of a laid backdrop. -/
abbrev platform : W.Bench := ⟨_,p,g,Budget.light_finite W.b⟩

variable (I : Slab) (i : W.α)

abbrev tempHigh {c a} (h : (D.wide Y s c).High a) :
    g.platform.High (temp W Y c) (Ctrl.const _ a) :=
  fun _ => h

abbrev tempHuge {c a} (h : D.Huge Y s I c a) :
    g.platform.High (minus (temp W Y c) (cold W I.bottom) (cold W I.hi) Y.height) (Ctrl.const _ a) :=
  fun _ => h

abbrev beltCut := Y.height • g.platform.cut (cold_le W I.bottom_hi)

theorem beltAnchor :
    W.Anchor i D Y.height (.step s I) (g.beltCut Y I :: g.platform.cuts) p.root := by
  have z := @legging _ _ _ _ _ 1 g _ i Y.height I
  rw [pants,legBand_eq] at z
  exact z

theorem beltDeck (a) :
    W.Deck i D (.step s I) a (g.platform.twist (Ctrl.const _ a)) :=
  @legging_deck _ _ _ _ _ 1 g i I (Ctrl.const _ a)


include i g
theorem capBelt (c a) :
    ((g.platform.cellE (temp W Y c) (Ctrl.const _ a)).cut
      (g.beltCut Y I)).CapturesG (.rat _)
        (fun _ => D.cuff Y (.step s I) c a) :=
  ⟨((g.beltAnchor Y I i).cuff _ (g.beltDeck I i _) Y c).sound ‹_›,
    fun j => (g.beltAnchor Y I j).cuff _ (g.beltDeck I j _) Y c⟩


variable {c d : ℝ} {a : Rect.Caps}

abbrev twistAt (a : Rect.Caps) := g.platform.twist (Ctrl.const _ a)

theorem seesDeed (h : (D.wide Y s c).High a) :
    ((W.shelf g.platform.cuts (W.voice Y p.root c)).box (g.twistAt a)).SeesG (.rat _) i
      (D.dressE Y s c a) :=
  (g.platform.ratE (g.tempHigh Y h)).sees i


theorem seesBelt (c a) :
    ((W.shelf (g.beltCut Y I :: g.platform.cuts) (W.voice Y p.root c)).box (g.twistAt a)).SeesG
      (.rat _) i (D.cuff Y (.step s I) c a) :=
  (g.capBelt Y I i c a).sees i


variable (hs : Here C s.face)

theorem see_baton (ha : (D.wide Y s c).High a) :
    (g.seesDeed Y i ha).send (g.seesBelt Y I i c a)
      ((Γmap (π (W.stage (.rat _) g.platform.cuts (W.voice Y p.root c))
        [g.beltCut Y I])).app (g.twistAt a)) = D.baton Y s I c a :=
  ((g.platform.ratE (g.tempHigh Y ha)).lifts_cut (g.capBelt Y I i c a)) i


theorem see_summit (e : c ≤ d) (hc : (D.wide Y s c).High a) (hd : (D.wide Y s d).High a) :
    (g.seesDeed Y i hc).send (g.seesDeed Y i hd)
      (W.flexAt (.rat _) g.platform.cuts Y p.root c d (g.twistAt a)) =
    D.summit Y hs e hc hd := by
  have eq := (g.platform.lifts_E (Bench.charge (.plain Y) (cold_le W e))
    (g.tempHigh Y hc) (g.tempHigh Y hd)) i
  rw [slash, g.platform.cutoff_recipe Y e] at eq
  exact eq


theorem split_baton (h : D.Huge Y s I c a) :
    ∃ w : Wide.Splitting (D.mBaton Y hs I h) (D.baton Y s I c a),
      w.Over (C.R.paletteAQ.live (W.support i)) :=
  let ⟨z⟩ := g.platform.snaps Y.height (cold_le W I.bottom_hi)
    (g.tempHuge Y I h) (g.tempHigh Y h.high) (g.capBelt Y I i c a)
  ⟨z.map (VP.eval i), z.r.over i, z.s.over i⟩

theorem sees_ratchet (e : c ≤ d) (a) :
    (g.seesBelt Y I i c a).send (g.seesBelt Y I i d a)
      (W.flexAt (.rat _) (g.beltCut Y I :: g.platform.cuts) Y p.root c d (g.twistAt a)) =
    D.ratchet Y (p := .step s I) hs a e :=
  ((g.beltAnchor Y I i).ratchet_eq Y (g.beltDeck I i _) e).symm

theorem cut_baton (e : c ≤ d) (hc : (D.wide Y s c).High a) (hd : (D.wide Y s d).High a) :
    D.baton Y s I c a ≫ D.ratchet Y (p := .step s I) hs a e =
      D.summit Y hs e hc hd ≫ D.baton Y s I d a := by
  rw [← g.see_baton Y I i hc, ← g.see_baton Y I i hd,
    ← g.sees_ratchet Y I i hs, ← g.see_summit Y i hs,
    ← Box.SeesG.send_comp, ← Box.SeesG.send_comp]
  unfold flexAt
  erw [← NatTrans.comp_app, ← Γmap_comp, ← NatTrans.comp_app, ← Γmap_comp,
    flex_cut g.platform.light (fun _ hu => g.spokes hu) (g.beltAnchor Y I i).orderly e]

end Pose.Lays
end WX


namespace Rect.Backdrop

variable (D : Backdrop C) (Y : Primary) {s : Scene} (hs : Here C s.face)
variable (I : Slab)

theorem glider : D.Glider Y hs I := by
  obtain ⟨W,i,j,f⟩ := (D.ribbon_valid hs).block.exists_exact
  have one := j.one
  obtain ⟨p,g⟩ := j.lays (D.ribbon_valid hs)
  rw [ribbon_axes] at f
  refine ⟨?_,fun {_ _} e {_} hc hd => g.cut_baton Y I i hs e hc hd,?_⟩
  · intro c a ha
    rw [Context.inBlockQ, ← f, ← g.see_baton Y I i ha]
    exact WX.Box.SeesG.send_over _ _ _
  · intro c a h
    rw [Context.inBlockQ, ← f]
    exact g.split_baton Y I i hs h


/-- Winner at a step. -/
def lap : D.Swin Y hs I :=
  (D.glider Y hs I).exists_win.choose


@[reassoc] theorem lap_see {c a} (ha : (D.wide Y s c).High a) :
    D.baton Y s I c a ≫ (D.lap Y hs I).out c a = D.see Y s I c ha :=
  (D.glider Y hs I).exists_win.choose_spec ha

end Rect.Backdrop
end BSD.P4

namespace BSD.P4.Rect.Backdrop

open _root_.CategoryTheory CategoryTheory

theorem glider_see {C : Context} (D : Backdrop C) (Y : Primary)
    {s : Scene} (hs : Here C s.face) (I : Slab) (c) {a}
    (ha : (D.wide Y s c).High a) :
    (D.see Y s I c ha).over (C.inBlockQ (D.foot s.face)) := by
  rw [← D.lap_see Y hs I ha]
  exact ((D.glider Y hs I).over ha).comp ((D.lap Y hs I).over c a)

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
