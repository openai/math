module

public import OAI.NumberTheory.BSD.C02.Mosaic.Doctrine
public import OAI.NumberTheory.BSD.C02.Mosaic.Pack
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.GeneratedFull
import OAI.NumberTheory.BSD.Cat.Henkin.Realize
import OAI.NumberTheory.BSD.Cat.Henkin.Strict

/-!
# Realized category and mixed points

After Henkin realization with tensor reconstruction, we get a
`Replica`: an SF stage generated (by intervals) by the image of a
tensor model of our shape seed, whose cuts on the generating objects
are precisely mixed points.

This file provides comparison lemmas on such a category, and proves
existence (using the cylinder reconstruction API).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open HeckeWeil.AR Shape

namespace Tiles
variable {F : Frame}

/-- Bundle hypotheses on generic tiles. -/
class Ready (T : Tiles F) where
  [vol : T.Volume]
  [complete : T.Complete]
  [bounds : T.Bounds]
  [projective : T.Projective]
  [mixing : T.Mixing]
  [mixVol : T.MixVol]
  [standard : T.Standard]
  [tensor : T.Tensor]
  [rectangle : T.Rectangle]
  [mixTensor : T.MixTensor]

attribute [implicit_reducible] Ready.vol Ready.bounds Ready.mixing Ready.tensor
attribute [instance low] Ready.vol Ready.complete Ready.bounds Ready.projective
  Ready.mixing Ready.mixVol Ready.standard Ready.tensor Ready.rectangle Ready.mixTensor

structure Replica (T : Tiles F) [T.Ready] where
  G : ShaFiniteness.Stage
  [full : G.Full]
  [bounded : G.Bounded]
  [generic : G.Generic]
  [tensor : G.Tensor]
  [flat : G.TensorFlat]
  [vol : G.TensorVol]
  R : T.doctrine.Realization G
  [monoidal : R.toModel.Monoidal]
  cyl : T.cylinders.Realizes R

variable (T : Tiles F) [T.Ready] {x y : Shape F}

namespace Replica
attribute [instance] full bounded generic tensor flat vol monoidal
variable {T} (P : T.Replica)

abbrev M := P.R.toModel
abbrev Cut (x : Shape F) := (P.M.obj x).Cut

end Replica

def realizationCut {G : ShaFiniteness.Stage} (R : T.doctrine.Realization G) (x : Shape F) :
    T.Pt x ≃o (R.obj x).Cut where
  __ := Equiv.ofBijective (fun p : T.Pt x => R.cut p)
    ⟨fun _ _ h => le_antisymm_iff.mpr (R.cut_eq.mp h), R.surj x⟩
  map_rel_iff' := R.cut_le

theorem realizationLen {G : ShaFiniteness.Stage} (R : T.doctrine.Realization G) (p : T.Pt x) :
    len (T.realizationCut R x p) = len p := R.len_cut p

theorem realizationIsometry {G : ShaFiniteness.Stage} [G.Strict] (R : T.doctrine.Realization G)
    (x : Shape F) : Isometry (T.realizationCut R x) := by
  apply Isometry.of_dist_eq
  intro p q
  change d1 _ _ = d1 p q
  simp only [d1,gap,← map_inf,T.realizationLen]

namespace Replica
variable {T} (P : T.Replica)

def cut : T.Pt x ≃o P.Cut x := T.realizationCut P.R x

@[simp] theorem len_cut (p : T.Pt x) : len (P.cut p) = len p := P.R.len_cut p

theorem isometry (x : Shape F) : Isometry (P.cut (x:=x)) := T.realizationIsometry _ _

@[simp] theorem mass (x : Shape F) : (P.M.obj x).vol = x.mass :=
  P.R.vol_obj.trans T.len_top

theorem generates : P.M.Generates := P.R.gen

theorem cut_push (f : Hom x y) (p : T.Pt x) :
    P.cut (T.push f p) = (P.M.map f).map (P.cut p) := P.R.cut_push f p

theorem cut_pull (f : Hom x y) (q : T.Pt y) :
    P.cut (T.pull f q) = (P.M.map f).comap (P.cut q) := P.R.cut_pull f q

theorem cut_move {e : Inc x y} (he : e.Onto) (p : T.Pt x) :
    P.cut (T.move he p) = (P.M.map e.hom).map (P.cut p) := by
  rw [← T.push_move he,P.cut_push]

theorem cut_box_top (p : T.Pt x) :
    P.cut (T.box p (⊤ : T.Pt y)) = P.M.rightCut y (P.cut p) :=
  (P.cyl.right y p).symm

theorem cut_top_box (q : T.Pt y) :
    P.cut (T.box (⊤ : T.Pt x) q) = P.M.leftCut x (P.cut q) := by
  rw [← T.push_braid q ⊤]
  exact (P.cyl.left x q).symm

open ShaFiniteness.Stage

private theorem mem_symm_map {G : ShaFiniteness.Stage} {X Y : G.Obj}
    (e : X ≅ₒ Y) (U : Y.Cut) (t : X) :
    t ∈ e.symm.hom.map U ↔ e t ∈ U := by
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨s,h,rfl⟩
    change e (e.symm s) ∈ U
    rwa [Obj.Iso.apply_symm_apply]
  · intro h
    exact ⟨_,h,e.symm_apply_apply _⟩

theorem cut_box (p : T.Pt x) (q : T.Pt y) :
    P.cut (T.box p q) = (P.M.tensIso x y).symm.hom.map (P.cut p ⊗ₛ P.cut q) := by
  rw [← T.intersection,map_inf,P.cut_box_top,P.cut_top_box]
  rw [ShaFiniteness.AddSeed.Model.rightCut,ShaFiniteness.AddSeed.Model.leftCut,Obj.tensRight_cut,Obj.tensLeft_cut,
    Obj.Cut.tens_eq_inf (P.cut p) (P.cut q)]
  ext
  rw [Obj.Cut.mem_inf,mem_symm_map,mem_symm_map,mem_symm_map,Obj.Cut.mem_inf]

theorem cut_pair (p : T.Pt x) (q : T.Pt y) :
    P.cut (T.pair p q) = (P.M.prodIso x y).symm.hom.map ((P.cut p).prod (P.cut q)) := by
  have u : T.pair p q = T.pull (Inc.inl x y).pr p ⊓ T.pull (Inc.inr x y).pr q := by
    apply T.enc_injective
    rw [T.enc_pair,T.enc_inf,T.enc_pull,T.enc_pull]
    rfl
  rw [u,map_inf,P.cut_pull,P.cut_pull]
  ext
  rw [mem_symm_map,Obj.Cut.mem_prod]
  rfl

theorem cut_graph (f : Hom x y) :
    P.cut (T.graph f ⊤) = (P.M.prodIso x y).symm.hom.map (P.M.map f).graph := by
  have u : T.graph f ⊤ = T.pull (seq (Inc.inl x y).pr f - (Inc.inr x y).pr) ⊥ := by
    apply T.enc_injective
    ext w
    simp [T.mem_graph,T.enc_pull,Assign.run_seq,sub_eq_zero,Assign.fst,Assign.snd]
  rw [u,P.cut_pull,map_bot,P.M.map_sub]
  have h : P.M.map (seq (Inc.inl x y).pr f) =
      _ := P.M.map_comp f (Inc.inl x y).pr
  rw [h]
  ext
  rw [Obj.Hom.mem_comap,Obj.Cut.mem_bot,Obj.Hom.sub_apply,sub_eq_zero,
    mem_symm_map,Obj.Hom.mem_graph]
  rfl

theorem mem_pack {ι : Type} [Fintype ι] {a : ι → Shape F} {d : ∀ i, Inc (a i) x}
    (hd : Cover d) (p : ∀ i, T.Pt (a i)) (w : P.M.obj x) :
    w ∈ P.cut (T.pack hd p) ↔ ∀ i, P.M.map (d i).pr w ∈ P.cut (p i) := by
  obtain ⟨q,h⟩ := P.cut.surjective ((P.M.obj x).hull w)
  rw [← Obj.hull_le, ← h, OrderIso.le_iff_le, T.le_pack]
  refine forall_congr' fun i => ?_
  rw [← P.cut.le_iff_le,P.cut_pull,h,Obj.hull_le,Obj.Hom.mem_comap]

end Replica

theorem realizationFull {G : ShaFiniteness.Stage} (R : T.doctrine.Realization G) : G.Full := by
  have hs : G.Strict := by
    apply R.gen.strict
    intro x
    constructor
    intro U V h
    obtain ⟨p,rfl⟩ := (T.realizationCut R x).surjective U
    obtain ⟨q,rfl⟩ := (T.realizationCut R x).surjective V
    rw [T.realizationLen, T.realizationLen]
    exact strictMono_len ((T.realizationCut R x).lt_iff_lt.mp h)
  apply R.gen.full
  intro x
  let e : T.Pt x ≃ᵢ (R.obj x).Cut :=
    ⟨(T.realizationCut R x).toEquiv,T.realizationIsometry R x⟩
  exact e.completeSpace_iff.mp inferInstance

theorem replica [BSD.Cylinders] : Nonempty T.Replica := by
  have hs : (seed F).EssSmall :=
    ⟨Shape F,id, fun x => ⟨x,⟨.refl x⟩⟩⟩
  obtain ⟨G,hb,hg,⟨R⟩⟩ :=
    T.doctrine.realize (T.doctrine.regular_of_strict T.strict) hs T.small
  have hf := T.realizationFull R
  obtain ⟨t,m,hff,hv,h⟩ := T.cylinders.reconstruct R
  exact ⟨{ G := G, R := R, cyl := h }⟩

end Tiles
end OAI.NumberTheory.BSD.C02.Mosaic
