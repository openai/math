module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Rack
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit.CircuitMap

/-!
# Eroding a rack
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {I : Type} [Fintype I]
  {T : Tray K I} {u w : Shape I}

namespace Rack

structure Erosion (R : Rack T u) (R' : Rack T w) (D : u.Slice w)
    extends R.toStage.Slice R'.toStage D

namespace Erosion
variable {R : Rack T u} {R' : Rack T w} {D : u.Slice w}
  (p : R.Erosion R' D)

lemma clean_top : R'.circuit.Clean (p.map ⊤) := by
  rw [p.top]
  exact R'.axis_clean _ _

lemma clean_bot : R'.circuit.Clean (p.map ⊥) := by
  rw [p.bot]
  exact R'.axis_clean _ _

lemma maps : R.circuit.Maps R'.circuit p.map id where
  entry d := Proj.lifts _ _ _ (p.clean_top d).1
    (p.lit (.packet (T.deck.i d) (T.c d) (T.deck.A d)))
    (p.lit (.rail (T.c d) false (T.deck.A d).mass))
  ret d := Proj.lifts _ _ _ (p.clean_top d).2
    (p.lit (.rail (T.c d) true (T.deck.F d).mass))
    (p.lit (.packet (T.deck.j d) (T.c d) (T.deck.F d)))
  fix d h := (h ⟨d,rfl⟩).elim
  top d h := (h ⟨d,rfl⟩).elim

def lift : LatticeHom R.Out R'.Out := p.maps.lift

lemma gap_lift (x y) :
    w.vol * gap (p.lift x) (p.lift y) = u.vol * gap x y := by
  rw [lift, Circuit.Maps.lift, System.From.lift_gap, p.gaps,System.gap_val]

lemma img (d x) :
    p.lift ((R.test d).img x) = p.lift ⊥ ⊔ (R'.test d).img (p.lift x) :=
  p.maps.img d x

lemma bot_cut : p.lift ⊥ = p.clean_bot.cut := rfl
lemma top_cut : p.lift ⊤ = p.clean_top.cut := p.maps.good.lift_top

lemma lift_bot : p.lift ⊥ = R'.ax D.i D.a :=
  System.Stable.ext (congrArg (_ ⊓ ·) p.bot)
lemma lift_top : p.lift ⊤ = R'.ax D.i D.b :=
  p.top_cut.trans (System.Stable.ext (congrArg (_ ⊓ ·) p.top))

lemma cut {x y} (hx : R.circuit.Clean x) (hy : R'.circuit.Clean y)
    (e : p.map x = p.map ⊥ ⊔ (y ⊓ p.map ⊤)) :
    p.lift hx.cut = p.lift ⊥ ⊔ (hy.cut ⊓ p.lift ⊤) := by
  rw [p.bot_cut,p.top_cut, ← hy.inf_cut, ← p.clean_bot.sup_cut]
  exact (p.maps.good.lift_atCut _ hx.fixed).trans
    (System.Stable.ext (congrArg (_ ⊓ ·) e))

lemma axis (i t) :
    p.lift (R.ax i t) = p.lift ⊥ ⊔ (R'.ax i (t + D.shift i) ⊓ p.lift ⊤) :=
  p.cut (R.axis_clean _ _) (R'.axis_clean _ _) (p.lit (.axis i t))

lemma spare {c} (hc : c ∉ Set.range T.c) (i A) :
    p.lift (R.spare hc i A) = p.lift ⊥ ⊔ (R'.spare hc i A ⊓ p.lift ⊤) :=
  p.cut (R.packet_clean hc _ _) (R'.packet_clean hc _ _) (p.lit (.packet i c A))

end Erosion
end Rack

def Engine.erode [SecondCountableTopology K] {S : Site K}
    (E : Engine S) (T : Tray K I) (D : u.Slice w) :
    (E.rack T u).Erosion (E.rack T w) D :=
  ⟨(E.slice w T.v u D).some⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
