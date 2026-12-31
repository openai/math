module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Port

/-!
# Tapes and slots as ports

`y.port r m c` and `y.tapePort r m W`, with yoke y common context,
m overriding number of axes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
open OrdFrame Mixed
open scoped Ac
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ}
local notation "K" => T.K n


namespace Yoke
open Filter
variable (y : Yoke o T n) (r : Seat (T.K n))
variable {c d : Chart (T.K n)} {U V W : o.Width} {m l k : o.Axes}
local notation "F" => y.see r

@[implicit_reducible] def tapePort (m : o.Axes) (U : o.Width) : y.Port r m where
  obj := F (y.bandTape m U)
  asks W := W = U
  point W := (F).map (y.act U W (pause K m))
  zoom := by
    rintro _ _ rfl rfl _
    rw [y.act_id,AF.map_aid,Mor.aid_seq]
  detects := ⟨U,rfl,by rw [y.act_id,AF.map_aid]; exact (IsoA.refl _).hom_monic⟩

abbrev bandSlot (m : o.Axes) (c : Chart K) : y.L.C :=
  (y.atAxes m).slot c

@[implicit_reducible] def port (m : o.Axes) (c : Chart K) : y.Port r m where
  obj := F (y.bandSlot m c)
  asks _ := True
  point W := (y.atAxes m).coord r c W
  zoom _ _ h := by rw [y.act_pause]; exact (y.atAxes m).coord_zoom r c h
  detects := by
    obtain ⟨_,h⟩ := higher o c.p.f.mass
    exact ⟨_,trivial,(y.atAxes m).coord_monic r h⟩

lemma tape_point (m : o.Axes) (U : o.Width) :
    (y.tapePort r m U).point U = aid _ := by
  change (F).map (y.act _ _ _) = _
  rw [y.act_id, AF.map_aid]
  rfl

lemma tape_plays {f : Cue K m l} (h : Fits f W.w U.w) :
    Plays (y.tapePort r m U) (y.tapePort r l W) ((F).map (y.act U W f)) f := by
  intro V hv
  change V = W at hv
  subst V
  refine ⟨U,rfl,h,?_⟩
  rw [tape_point,tape_point,Mor.aid_seq,Mor.seq_aid]

lemma coord_plays (m : o.Axes) (c : Chart K) (W : o.Width) :
    Plays (y.port r m c) (y.tapePort r m W) ((y.atAxes m).coord r c W) (pause K m) := by
  intro V hv
  change V = W at hv
  subst V
  refine ⟨W,trivial,Fits.id le_rfl,?_⟩
  rw [tape_point,Mor.seq_aid,y.act_id,AF.map_aid,Mor.seq_aid]
  rfl

lemma ev_plays (m : o.Axes) (h : W.w = c.w) :
    Plays (y.port r m c) (y.tapePort r m W) ((F).map ((y.atAxes m).ev c W)) (pause K m) := by
  have E : (F).map ((y.atAxes m).ev c W) = (y.atAxes m).coord r c W :=
    ((y.atAxes m).coord_ev r h).symm
  rw [E]
  exact y.coord_plays r m c W

lemma shuttle_plays (m : o.Axes) {i : Ix} (h : Move c d i) :
    Plays (y.port r m c) (y.port r m d)
      ((F).map ((y.atAxes m).shuttle c d i)) (scaleOp (factor i)) := by
  intro W _
  obtain ⟨U,g⟩ := higher o (W.w + i.degree)
  exact ⟨U,trivial,factor_fits K m h.nn g,
    ((y.atAxes m).coord_step r h ⟨h.nn,g⟩).symm⟩

lemma zeroMove_plays (m : o.Axes) (h : Move c d 0) :
    Plays (y.port r m c) (y.port r m d)
      ((F).map ((y.atAxes m).shuttle c d 0)) (pause K m) := by
  have z : (scaleOp (factor 0) : Cue K m m) = pause K m := by
    funext i
    simp [scaleOp,factor_zero,pause]
  rw [← z]
  exact y.shuttle_plays r m h

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
