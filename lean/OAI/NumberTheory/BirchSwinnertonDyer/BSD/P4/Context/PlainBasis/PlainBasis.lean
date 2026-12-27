module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlotsRect.RectStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Ready

/-!
# Construction of plain gauges

Choose them from the local rectangle presentation in a minimal
basis window. The comparison remains the same in larger windows
by compatibility with steps.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.PlainBasis
open WX P2 Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {D : C.R.Rect}

lemma good (p : C.Plain D) : (C.plainCell D).Good C D.live :=
  TCell.good_of_exists p.block fun c => ⟨_,(c.plots p).addr _,(c.plots p).sound⟩

private lemma plots (p : C.Plain D) :
    (basis p.block).PlotsRect ((basis p.block).rectPole () D) (fun _ => D) :=
  (covers_basis p.block).plots p

private lemma recognizes (p : C.Plain D) :
    ((basis p.block).rectBox ((basis p.block).rectPole () D)).Recognizes
      (fun _ => C.plainCell D) (fun _ => D.live) :=
  ⟨(plots p).sound,fun _ => good p,(plots p).live,(plots p).addr,
    fun _ => support_basis p.block⟩

private abbrev canonical (p : C.Plain D) : C.PlainGauge D :=
  let g := (recognizes p).basis (plots p).boardRep ()
  (g.hom,g.inv)

/-- Implementation of `Context.plainGauge`. -/
def gauge (C : Context) (D : C.R.Rect) : C.PlainGauge D := by
  classical
  exact if p : C.Plain D then canonical p else (0,0)

private lemma gauge_eq (p : C.Plain D) : gauge C D = canonical p := dite_eq_left p

abbrev put (a : C.PlainGauge D) := Dress.as (C.plainCell D) D.live a

abbrev dress (C : Context) (D : C.R.Rect) := put (gauge C D)

lemma valid (p : C.Plain D) : (dress C D).Valid := by
  rw [dress,gauge_eq p]
  exact (recognizes p).valid (plots p).boardRep ()

variable {W : WX C} {d : W.I → W.P} {D : W.α → C.R.Rect}
variable (h : W.PlotsRect d D)

lemma cmp {i} {a : C.PlainGauge (D i)} (e : a = gauge C (D i))
    (x : (W.rectBox d).Sees i (put a)) :
    (h.cmp x).hom = 𝟙 (C.specs.obj (D i)) := by
  let p := h.plain i
  rw [gauge_eq p] at e
  subst a
  have c := (recognizes p).captures (plots p).boardRep
  rw [h.cmp_basis p (plots p) x (c.sees ())]
  have t := (recognizes p).calibrated (plots p).boardRep
  exact (c.calibrated_iff t.raw).mp t ()

include h in
lemma sees (i) : (W.rectBox d).Sees i (dress C (D i)) :=
  ⟨h.sound.blank, valid (h.plain i), h.live i, h.addr i⟩

lemma vec (i) (v) :
    (sees h i).vec (h.boardRep.liftVec v) = Vec.push (VP.eval i) v := by
  rw [← h.cmp_vec, cmp h rfl]
  exact Vec.ap_id _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.PlainBasis
