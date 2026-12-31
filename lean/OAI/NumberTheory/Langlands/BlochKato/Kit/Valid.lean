module

public import OAI.NumberTheory.Langlands.BlochKato.Kit
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Valid

/-!
# Workshop kit validity

Adds radar validity to basic assumptions.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F] (K : Kit F)

structure Kit.Valid : Prop extends K.Basic where
  radar : K.radar.Valid

variable {K}

lemma Kit.Valid.cart (h : K.Valid) : K.toCart.Valid := h.toBasic.toValid
lemma Kit.Valid.affine (h : K.Valid) : F.Affine := h.radar.affine

end OAI.NumberTheory.Langlands.BlochKato
