module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth
public import OAI.NumberTheory.Langlands.BlochKato.Cart
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI

import OAI.NumberTheory.Langlands.BlochKato.World.Bare
import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact

/-!
# Booth and heat give a workshop cart
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open ArithmeticIntersections Packet Section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [Square.Gated W.fresh.space]
  {T : Surface (C.G k)} (b : W.Booth T)

include b in theorem finite_bad : Finite T.Bad := b.finite

theorem sound : b.F.Sound := ⟨b.studio.valid⟩

variable [Fam.BasicAPI]

@[instance_reducible]
def cart (h : Heat W.Ext) : Cart b.F where
  Ext := W.Ext
  ext := b.viewer.ext
  exact := by
    have := b.sound
    exact b.viewer.ext.exact b.studio.loc
  heat := h

theorem valid_cart {h : Heat W.Ext} (hh : h.Law) : (b.cart h).Valid where
  score := b.payload.sound
  finite := b.finite_bad
  valid := b.studio.valid
  localized := b.studio.loc
  swept := b.studio.swept
  bare := W.bare
  ext_gate := b.studio.compatible.ext
  heat := hh

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
