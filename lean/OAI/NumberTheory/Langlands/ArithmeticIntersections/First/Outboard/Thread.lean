module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Voice

/-!
# Thread the operation through both Koszul legs

The integral map on slots at common offset.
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

/-- Arrow on completed slots at common offset. -/
def thread (c d : Chart K) (f : Cue K m l) :
    Mor (y.bandSlot m c) (y.bandSlot l d) :=
  (y.atAxes m).feed c (fun e =>
    y.taper c.p d.p (c.B o) (d.B o) f ≫ₐ (y.atAxes l).hub d e)

private lemma sweep {X Y Z A B : y.L.C}
    {r : Mor X Y} {s : Mor Y Z} {r' : Mor X A} {s' : Mor A Z}
    (e : y.L.gen.map (r ≫ₐ s) = y.L.gen.map (r' ≫ₐ s')) (t : Mor Z B) :
    y.L.gen.map (r ≫ₐ s ≫ₐ t) = y.L.gen.map r' ≫ₐ y.L.gen.map (s' ≫ₐ t) := by
  rw [← Mor.seq_assoc,AF.map_seq,e,← AF.map_seq,Mor.seq_assoc,AF.map_seq]

namespace Voice
variable {y} {f : Cue (T.K n) m l} {t : ℝ}
variable (j : y.Voice c.p d.p f t) (a : c.a = d.a) (w : d.w+t ≤ c.w)
include a w

lemma bw : (d.B o).w + t ≤ (c.B o).w := by rw [c.bw,d.bw]; linarith

lemma aw : (d.A o).w + t ≤ (c.A o).w := by rw [c.aw,d.aw,c.bw,d.bw]; linarith

include j

lemma leg_square (e : End) :
    y.L.gen.map ((y.atAxes m).leg c e ≫ₐ y.taper c.p d.p (c.B o) (d.B o) f) =
      y.L.gen.map (y.taper c.p d.p (c.A o) (d.A o) f ≫ₐ (y.atAxes l).leg d e) := by
  have g : d.leg e.p = c.leg e.p := by rw [Chart.leg,Chart.leg,a]
  rw [leg,leg,g]
  exact j.taper_square (bw a w) (aw a w) (c.ab ..) (g ▸ d.ab ..)

lemma hub_thread (e : End) :
    (y.atAxes m).hub c e ≫ₐ y.thread c d f =
      y.taper c.p d.p (c.B o) (d.B o) f ≫ₐ (y.atAxes l).hub d e := by
  apply (y.atAxes m).hub_feed c _ _ e
  change y.L.gen.map _ = y.L.gen.map _
  rw [y.sweep (j.leg_square a w .R), y.sweep (j.leg_square a w .L)]
  congr 1
  exact (y.atAxes l).leg_hub d

lemma thread_ev (hu : U.w = c.w) (hv : V.w = d.w) :
    y.L.gen.map (y.thread c d f ≫ₐ (y.atAxes l).ev d V) =
      y.L.gen.map ((y.atAxes m).ev c U ≫ₐ y.act U V f) := by
  have g : c.leg End.L.p = d.leg End.L.p := by rw [Chart.leg,Chart.leg,a]
  apply (y.atAxes m).ext_slot
  congr 1
  rw [← Mor.seq_assoc,j.hub_thread a w, Mor.seq_assoc,(y.atAxes l).hub_ev hv,
    ← Mor.seq_assoc, j.taper_hem (bw a w),Mor.seq_assoc,
    ← Mor.seq_assoc _ _ (y.act U V f),(y.atAxes m).hub_ev hu,
    Mor.seq_assoc _ _ (y.act U V f),g,j.tape_square (by rw [hu,hv]; exact w) (d.base o hv _)]

omit j a w in
private lemma hub_high (z : Yoke o T n) (x : Chart K) {s} (h : x.w ≤ s) (e : End) :
    z.hub (x.high h) e ≫ₐ z.shuttle (x.high h) x 0 =
      z.arm x.p x.p ((x.high h).B o) (x.B o) 0 ≫ₐ z.hub x e := by
  rw [z.hub_shuttle (x.lower h), show diff (x.high h) x e.p = 0 from sub_self _,add_zero]
  rfl

omit j a w in
private lemma rise_high (x : Chart K) {s} (h : x.w ≤ s) :
    Rise ((x.high h).B o).w (x.B o).w 0 :=
  .zero (by rw [Chart.bw,Chart.bw]; exact add_le_add_left h _)

lemma thread_high {x z : ℝ} (h : c.w ≤ x) (g : d.w ≤ z) (w' : z+t ≤ x) :
    y.L.gen.map ((y.atAxes m).shuttle (c.high h) c 0 ≫ₐ y.thread c d f) =
      y.L.gen.map (y.thread (c.high h) (d.high g) f ≫ₐ (y.atAxes l).shuttle (d.high g) d 0) := by
  have k : y.Voice (c.high h).p (d.high g).p f t := j
  apply (y.atAxes m).ext_slot
  change y.L.gen.map _ = y.L.gen.map _
  rw [← Mor.seq_assoc, hub_high, Mor.seq_assoc,j.hub_thread a w,
    ← Mor.seq_assoc _ _ ((y.atAxes l).shuttle ..),k.hub_thread (c:=c.high h) (d:=d.high g) a w',Mor.seq_assoc,hub_high]
  rw [y.sweep (j.taper_square (bw a w) _ (rise_high c h) (rise_high d g)),← AF.map_seq]
  · rfl
  exact bw a w'

lemma thread_plays :
    Plays (y.port r m c) (y.port r l d) ((F).map (y.thread c d f)) f := by
  intro W _
  obtain ⟨V,h⟩ := higher o (max d.w W.w)
  obtain ⟨dv,wv⟩ := max_le_iff.mp h
  obtain ⟨U,h⟩ := higher o (max c.w (V.w+t))
  obtain ⟨cu,w'⟩ := max_le_iff.mp h
  refine ⟨U,trivial,j.fits (by linarith),?_⟩
  change (F).map _ ≫ₐ (y.atAxes l).coord r d W =
      (y.atAxes m).coord r c U ≫ₐ (F).map _
  have k : y.Voice (c.high cu).p (d.high dv).p f t := j
  have high₀ (m : o.Axes) (c : Chart K) {U W : o.Width} (cu : c.w ≤ U.w) (wu : W.w ≤ U.w) :
      (F).map ((y.atAxes m).shuttle (c.high cu) c 0) ≫ₐ (y.atAxes m).coord r c W =
        (F).map ((y.atAxes m).ev (c.high cu) U ≫ₐ (y.atAxes m).rod U W 0) :=
    (y.atAxes m).high r c cu wu

  have iso : ((F).map ((y.atAxes m).shuttle (c.high cu) c 0)).IsIso :=
    (y.atAxes m).drop_iso r c cu
  apply iso.epic.cancel.mp
  rw [← Mor.seq_assoc, ← AF.map_seq,y.see_eq r (j.thread_high a w cu dv w'),AF.map_seq,
    Mor.seq_assoc,high₀ l d dv wv,← Mor.seq_assoc _ _ ((F).map (y.act U W f)),
    high₀ m c cu le_rfl,(y.atAxes m).rod_id,Mor.seq_aid,
    ← AF.map_seq,← Mor.seq_assoc,AF.map_seq,
    y.see_eq r (k.thread_ev (c:=c.high cu) (d:=d.high dv) a w' (U:=U) (V:=V) rfl rfl),
    ← AF.map_seq,Mor.seq_assoc, ← y.act_pause,y.act_seq f (pause K l) (Fits.id wv),AF.map_seq]
  rfl

end Voice

theorem Voice.rig {y : Yoke o T n} {f : Cue K m l} {t : ℝ}
    (j : y.Voice c.p d.p f t) (a : d.a ≤ c.a) (w : d.w+t ≤ c.w) :
    ∃ u : Mor (y.bandSlot m c) (y.bandSlot l d),
      ∀ r, Plays (y.port r m c) (y.port r l d) ((y.see r).map u) f := by
  let b : Chart K := { d with
    a := c.a
    nn := c.nn
    fits := d.fits.trans_le (by gcongr) }
  have h : Move b d 0 := ⟨.zero le_rfl,le_rfl,a⟩
  refine ⟨y.thread c b f ≫ₐ (y.atAxes l).shuttle b d 0,fun r => ?_⟩
  rw [AF.map_seq]
  have e := Voice.thread_plays (y:=y) (c:=c) (d:=b) r j rfl w
  have k := e.seq (y.zeroMove_plays r l h)
  exact k

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
