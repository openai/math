module

public import OAI.NumberTheory.BSD.Cat.ScaleDefs
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport

/-!
# Embeddings on rank lattices from scaling functors

We assume the stages are full and use right exactness (automatic
for tensoring).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C D : Stage} [C.Full] [D.Full] {X Y : C.Obj}

theorem Obj.Iso.embed (e : X ≅ₒ Y) : Embed 1 e.hom.map :=
  let g := e.hom.rIso e.bijective
  show Embed 1 g.toOrderIso from {
    nonneg := zero_le_one
    mono := g.toOrderIso.monotone
    top := g.toOrderIso.map_top
    len_eq := fun U => (g.len_eq U).trans (one_mul _).symm
    inf := g.toOrderIso.map_inf
  }

namespace AddFun

variable {F : AddFun C D} [F.RExact] {x : D.Obj} {c : ℝ}

theorem Scales.embed (h : F.Scales c) (X : C.Obj) :
    Embed c (F.cut (X := X)) := by
  have := h.scaling
  have := F.exact_of_scaling
  exact {
    nonneg := h.nonneg
    top := F.cut_top
    mono := F.cut_mono
    len_eq := h.len_cut
    inf := F.cut_inf
  }

theorem Link.embed_of_scales (l : F.Link X x) (h : F.Scales c) :
    Embed c l.cut := by
  have := h.scaling
  have := F.exact_of_scaling
  exact {
    nonneg := h.nonneg
    top := l.cut_top
    mono := l.cut_mono
    len_eq := l.len_cut_of_scales h
    inf := l.cut_inf
  }

theorem exists_embed (F : AddFun C D) [F.RExact] [F.Scaling] (X : C.Obj) :
    ∃ c, Embed c (F.cut (X := X)) :=
  let ⟨_, h⟩ := F.exists_scales
  ⟨_, h.embed X⟩

theorem Link.exists_embed [F.Scaling] (l : F.Link X x) : ∃ c, Embed c l.cut :=
  let ⟨_, h⟩ := F.exists_scales
  ⟨_, l.embed_of_scales h⟩

variable [F.Vol]

theorem Link.embed (l : F.Link X x) : Embed 1 l.cut :=
  l.embed_of_scales F.scales_one

variable (F) in
theorem embed (X : C.Obj) : Embed 1 (F.cut (X := X)) :=
  F.scales_one.embed X

end AddFun

variable [C.Tensor] [C.TensorVol]

theorem Obj.embed_tensLeft (X Y : C.Obj) :
    Embed X.vol (X.tensLeft.cut (X := Y)) :=
  X.scales_tensLeft.embed Y

theorem Obj.embed_tensRight (Y X : C.Obj) :
    Embed Y.vol (Y.tensRight.cut (X := X)) :=
  Y.scales_tensRight.embed X

end OAI.NumberTheory.ShaFiniteness.Stage
