module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Press.Hammer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Isle

/-!
Rendering a signal of a tape on stage as the sight of a cameo.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open scoped Ac
open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Cuisine Jewel Filter

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Diagonal.Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {M : Type}

namespace Press
open Cache

abbrev Bell.isle (b : Bell s I) : Isle s := ⟨b.g, b.seed, fun _ => b.V⟩

namespace Hammer

variable {b : Bell s I} (h : Hammer b M)

abbrev game (e : h.jaw.Tape) : Game M where
  t := b.t
  σ := h.σ
  ζ := b.ζ
  ξ := e.v.width + e.p.tag.width
  rX := PIT.rank h.jaw.gear b.U e.v.box * PIT.rank h.jaw.gear b.U e.p.box
  Ω := h.Ω
  z := b.z
  zone := b.zone
  schedule := b.schedule
  r := 1 / 16

variable [GeneralizedBooleanAlgebra M] (e : h.jaw.Tape)

abbrev quay : Quay (b.isle.yard (h.game e)) := b.q

abbrev shell (w : Win) :
    Shell (h.game e) ((h.quay e).lock w).years ((h.quay e).lock w).U ((h.quay e).captain w) :=
  ⟨h.cfg w, h.recipe w⟩

abbrev cameo {w} (p : e.Pull w) : (h.shell e w).Cameo :=
  ⟨e.moon, e.d.seed w, p.reel.px, e.hot, p.reel.row, p.reel.lease⟩

lemma accepts {w} (p : e.Pull w) :
    (h.shell e w).Accept (h.signal e p).sight := by
  apply Shell.Accept.cameo (h.cameo e p) ⟨e.width, rfl, rfl⟩
  change (h.jaw.price w).Icc (-(1 / 16)) (1 / 16) _
  rw [← neg_div]
  exact p.slender

end Hammer

end Press
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
