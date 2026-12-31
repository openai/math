module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Division
import OAI.NumberTheory.Langlands.Lease
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard

/-!
# Horizontal residue test

Apply division to whiskered edges (on a live test).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications PIT

lemma horizontalBlur_of_permeates {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {B : Playbill M D ι} {H : I → Heart} {eyes : ∀ i, (M.bench i).Eye (H i)}
    (s : B.Setup) (good : B.edict.guard.Good B.edict.st.U)
    (h : B.reader.Permeates B.edict eyes) :
    HorizontalBlur B eyes := by
  intro a b f g eq d p ha hb
  have pkt : B.edict.loom.OK _ := p.ok
  have lit w (hw : B.roll.live w p) :
      Lit B.edict.st B.edict.head (B.plate w p.val) :=
    (s.context _).lit pkt.toParcel (s.use _ p) hw
  have safe (f : B.grove.edge a b) :
      B.edict.guard.OK B.edict.st.U f.shoot.mx := by
    rw [← s.station, ← s.guard]
    exact f.legal.accepts.mono fun _ e _ _ _ => e
  refine h (lit _ ha) (lit _ hb) ?_ rfl ?_ ?_ ?_
  · rw [← s.station]
    exact f.legal.width.mono fun _ hi =>
      add_le_add (add_le_add le_rfl hi) le_rfl
  · exact ((safe f).wl good _).wr good _
  · exact ((safe g).wl good _).wr good _
  · refine eq.mono fun i e j => ?_
    have blur : (eyes i).Blur (f.shoot.mx.val i j) (g.shoot.mx.val i j) :=
      fun _ _ => e
    exact (blur.wl _).wr _

public lemma divisionKit_open [OpenWater] [HarborCore] : DivisionKit where
  blur manor β u s :=
    horizontalBlur_of_permeates s (manor.roof β).good (manor.permeates β u)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
