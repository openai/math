module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Etching
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pose

/-! # Raw lines out of active seed images -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications Supply PIT Shuttle Emission DG Cache Pane Stand
open Cuisine

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
    {F G : Face} {m : L.Records} {h : Perch x U F G m}

structure Sketch (h : Perch x U F G m) (p : h.tX.Packet) (W : Qty → Prop) : Prop where
  live {v : h.seed} : W v.grain.width → Resin.Live h v p
  fits {v : h.seed} : W v.grain.width →
    Lace.fits U (x.lamp m) h.billX.stamp.batch p.val.box v.grain

namespace Sketch
variable {p : h.tX.Packet} {W : Qty → Prop} (s : Sketch h p W) (r : Read h)
    {D : Gleaner x U m} (e : Draw h.ex U F m D)
    {v w : h.seed}

private theorem tile {v w : (bill x U F m).seeds.Obj} (e : Draw x U F m D)
    (p : (test x U F m).Packet) (f : (bill x U F m).seeds.edge v w)
    (hv : Pane.live x U F m v p) (hw : Pane.live x U F m w p) :
    Tile (see x U F m D p) (gen x U F m) v w f
      (take e v p hv) (take e w p hw)
      (snap U (x.lamp m) D (gesture f p)) :=
  ⟨Pane.line e f hv hw⟩

local notation "E" => see h.ex U F m D p

def etching :
    Etching (H := h.hedgeX) (l := h.ex.lamp m) h.billX.stamp.batch p.val.box D E
      (fun v : h.seed => W v.grain.width) (gen h.ex U F m) (0 : PIT.Idle) where
  fits := s.fits
  take v hv := take e (index v, 0) p (s.live (v := v) hv)
  natural {v w} hv hw f := by
    exact tile (x := h.ex) (D := D) e p
      (v := (index v, 0)) (w := (index w, 0))
      (.horizontal f _) (s.live (v := v) hv) (s.live (v := w) hw)

def panel : Panel (J h) D.metal E (fun v : h.seed => W v.grain.width) :=
  (s.etching e).panel r

lemma panel_line (hv : W v.grain.width) (hw : W w.grain.width) (f) :
    Sandwich E (r.snap v) (r.snap w) ((s.panel r e).line (v := v) (w := w) hv hw f)
      (Resin.printLine h D e p v w (s.live (v := v) hv) (s.live (v := w) hw) f) := by
  exact (s.etching (p := p) e).line r (v := v) (w := w) hv hw f

end Sketch
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
