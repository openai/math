module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Specs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Window

/-!
# Plain rectangles in windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log

variable {C : Context} (W : WX C)

/-- In local axes, cell of a plain rectangle. -/
abbrev rectBox (d : W.I → W.P) : W.Box :=
  W.unitTray.box (LegTwist.rectangle d)

/-- A plain rectangle description. -/
structure PlotsRect (d : W.I → W.P) (D : W.α → C.R.Rect) : Prop where
  width (a) : 0 ≤ mass (d a)
  live (i) : (D i).live ⊆ W.range i
  eq (i a) : D i (W.k i a) = d a i

namespace PlotsRect

variable {W} {d e : W.I → W.P} {D E : W.α → C.R.Rect}
variable (h : W.PlotsRect d D)
include h

lemma plain (i) : C.Plain (D i) where
  live := (h.live i).trans (W.block i).subset
  width x := by
    by_cases hx : x ∈ W.range i
    · obtain ⟨a,rfl⟩ := hx
      rw [h.eq]
      exact h.width a i
    · rw [show D i x = C.R.ref from not_not.mp (fun n => hx (h.live i n))]
      exact (Box.ref_pos C.R.ref).le

lemma stamp (i) :
    W.stamp i (LegTwist.rectangle d) = LegTwist.rectangle (D i) := by
  rw [stamp_eq_iff, LegTwist.live_rectangle, LegTwist.restrict_rectangle,
    LegTwist.eval_rectangle]
  exact ⟨congrArg _ (funext (fun a => (h.eq i a).symm)), h.live i⟩

lemma addr (i) : (W.rectBox d).addr i = C.plainCell (D i) :=
  TCell.ext rfl rfl (h.stamp i)

lemma window (i) :
    Box.window C.R.ref (W.k i) (fun a => d a i) = D i := by
  rw [show (fun a => d a i) = fun a => D i (W.k i a) from funext (fun a => (h.eq i a).symm)]
  exact Box.window_self _ _ (h.live i)

lemma see : Box.see W.k d = D := funext h.window

lemma le_iff (k : W.PlotsRect e E) : d ≤ e ↔ ∀ i, D i ≤ E i := by
  rw [← LegTwist.rectangle_le_rectangle (S:=W.S) (L:=W.L), le_iff_stamp]
  simp only [h.stamp,k.stamp,LegTwist.rectangle_le_rectangle]
  rfl

lemma fast : Box.Fast W.b D := by
  rw [← h.see]
  exact (Box.fits_see (fun _ => Set.Subset.rfl) d).fast

lemma matchesBox {V} (s : W.Step V) {d' : V.I → V.P} {D' : V.α → C.R.Rect}
    (k : V.PlotsRect d' D') (e : ∀ i, D (s.r i) = D' i) :
    s.MatchBox (W.rectBox d) (V.rectBox d') := by
  refine ⟨⟨rfl, .refl _⟩, ?_⟩
  exact stamp_ext (d := s.tm (LegTwist.rectangle d)) (e := LegTwist.rectangle d')
    (fun i => by rw [Step.stamp_tm,h.stamp,k.stamp,e])

end PlotsRect

lemma plots_see (d : W.I → W.P) (h : ∀ a, 0 ≤ mass (d a)) :
    W.PlotsRect d (Box.see W.k d) :=
  ⟨h,fun _ => Box.window_live ..,fun _ _ => Box.window_hit ..⟩

lemma plots_base : W.PlotsRect (fun _ => W.ref) (fun _ => Box.base) :=
  ⟨fun _ _ => (Box.ref_pos C.R.ref).le, by simp, fun _ _ => rfl⟩

lemma plots_of_eq {d : W.I → W.P} {D : W.α → C.R.Rect}
    (p : ∀ i, C.Plain (D i)) (s : ∀ i, (D i).live ⊆ W.range i)
    (e : ∀ i a, D i (W.k i a) = d a i) :
    W.PlotsRect d D :=
  ⟨fun a i => by change 0 ≤ (d a i).width; rw [← e]; exact (p i).width _, s,e⟩

/-- At a singleton window. -/
abbrev rectPole (i : W.α) (D : C.R.Rect) (a : W.I) : W.P :=
  Ctrl.const _ (D (W.k i a))

variable {W}

lemma Covers.plots {i : W.α} {D : C.R.Rect} (h : W.Covers D.live i) (p : C.Plain D) :
    W.PlotsRect (W.rectPole i D) (fun _ => D) :=
  W.plots_of_eq (fun _ => p) (fun j => h.one.elim i j ▸ h.subset)
    (fun j _ => by rw [h.one.elim j i]; rfl)


lemma rectBox_of_addr [Nonempty W.α] {x : W.Box} {D : W.α → C.R.Rect}
    (p : ∀ i, C.Plain (D i)) (e : ∀ i, x.addr i = C.plainCell (D i)) :
    ∃ d, W.PlotsRect d D ∧ x = W.rectBox d := by
  have st (i) : W.stamp i x.d = LegTwist.rectangle (D i) := congrArg TCell.d (e i)
  have ev (i) := (W.stamp_eq_iff ..).mp (st i)
  simp only [LegTwist.restrict_rectangle, LegTwist.live_rectangle] at ev
  have h := W.plots_of_eq (d := x.d.twist.pole) p (fun i => (ev i).2)
    (fun i a => congrArg (fun z => z.twist.pole a) (ev i).1.symm)
  refine ⟨_,h,Box.ext (funext (fun i => ?_)) ?_ ?_⟩
  · exact WW.reaxis_injective (W.k i) (congrArg TCell.w (e i))
  · have m := congrArg (fun z => Multiset.card z.ps) (e (Classical.arbitrary _))
    change x.toTray.ps = []
    simpa [Tray.stampCuts,Context.plainCell] using m
  · exact stamp_ext (fun i => (st i).trans (h.stamp i).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
