module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Split

/-!
# Refinement and kernel configurations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat
/-- Elementary refinement for wires, not assuming thresholds comparable. -/
structure TreeWireData.Refines (X Y : TreeWireData) : Prop where
  root : X.root = Y.root
  cell : X.cell.Refines Y.cell

namespace TreeWireData.Refines

variable {X Y Z : TreeWireData}

theorem refl (X : TreeWireData) : X.Refines X :=
  ⟨rfl,.refl _⟩

theorem trans (h : X.Refines Y) (k : Y.Refines Z) : X.Refines Z :=
  ⟨h.root.trans k.root,h.cell.trans k.cell⟩

theorem cellE (h : X.Refines Y) (a) :
    (X.cellE a).Refines (Y.cellE a) := by
  unfold TreeWireData.cellE pole
  rw [h.root]
  exact h.cell.shift _

theorem cellB (h : X.Refines Y) (v k l) :
    (X.cellB v k l).Refines (Y.cellB v k l) := by
  unfold TreeWireData.cellB mark depth
  rw [h.root]
  exact (h.cell.cut _).shift _

end TreeWireData.Refines

namespace WX.WireBox

variable {C : Context} {W V : WX C}

/-- Elementary refinement (in particular the roots must be identical). -/
structure Refines (x y : W.WireBox) : Prop where
  root : x.root = y.root
  base : x.base.Refines y.base

/-- Elementary kernel configuration. -/
structure Segment (x y z : W.WireBox) : Prop where
  root₁ : x.root = y.root
  root₂ : y.root = z.root
  base : x.base.Segment y.base z.base


variable {x y z : W.WireBox} {x' y' z' : V.WireBox} {s : W.Step V}

namespace Refines

theorem refl (x : W.WireBox) : x.Refines x :=
  ⟨rfl,.refl _⟩

theorem trans (h : x.Refines y) (k : y.Refines z) : x.Refines z :=
  ⟨h.root.trans k.root,h.base.trans k.base⟩

theorem boxE (h : x.Refines y) (a) :
    (x.boxE a).Refines (y.boxE a) := by
  unfold WireBox.boxE pole
  rw [h.root]; exact h.base.shift _

theorem boxR (h : x.Refines y) (v a t) :
    (x.boxR v a t).Refines (y.boxR v a t) := by
  unfold WireBox.boxR mark
  rw [h.root]; exact (h.boxE _).cut _

theorem boxB (h : x.Refines y) (v k l) :
    (x.boxB v k l).Refines (y.boxB v k l) := h.boxR ..

theorem step (h : x.Refines y)
    (hx : s.MatchWire x x') (hy : s.MatchWire y y') :
    x'.Refines y' :=
  ⟨by rw [← hx.root,← hy.root,h.root],h.base.step hx.base hy.base⟩


theorem shows (h : x.Refines y) {X Y} (hx : x.Shows X) (hy : y.Shows Y) (i) :
    (X i).Refines (Y i) :=
  ⟨by rw [← hx.root,← hy.root,h.root],
   by rw [← hx.addr,← hy.addr]; exact h.base.addr i⟩

theorem of_shows (h : Subsingleton W.α) {X Y} (hx : x.Shows X) (hy : y.Shows Y)
    {i} (e : (X i).Refines (Y i)) :
    x.Refines y :=
  ⟨(W.k i).injective (by rw [hx.root,hy.root,e.root]),
   .of_addr h (i := i) (by rw [hx.addr,hy.addr]; exact e.cell)⟩

end Refines

namespace Segment

theorem fst (h : x.Segment y z) : x.Refines y := ⟨h.root₁,h.base.fst⟩

theorem snd (h : x.Segment y z) : y.Refines z := ⟨h.root₂,h.base.snd⟩

theorem boxE (h : x.Segment y z) (a) :
    (x.boxE a).Segment (y.boxE a) (z.boxE a) := by
  unfold WireBox.boxE pole
  rw [h.root₁,h.root₂]
  exact h.base.shift _

theorem boxR (h : x.Segment y z) (v a t) :
    (x.boxR v a t).Segment (y.boxR v a t) (z.boxR v a t) := by
  unfold WireBox.boxR mark
  rw [h.root₁,h.root₂]
  exact (h.boxE _).cut _

theorem boxB (h : x.Segment y z) (v k l) :
    (x.boxB v k l).Segment (y.boxB v k l) (z.boxB v k l) :=
  h.boxR ..

theorem step (h : x.Segment y z)
    (hx : s.MatchWire x x') (hy : s.MatchWire y y') (hz : s.MatchWire z z') :
    x'.Segment y' z' :=
  ⟨(h.fst.step hx hy).root,(h.snd.step hy hz).root,
    h.base.step hx.base hy.base hz.base⟩

end Segment
end WX.WireBox
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
