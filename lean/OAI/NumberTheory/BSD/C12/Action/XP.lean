module

public import OAI.NumberTheory.BSD.C12.Action.Slice
public import OAI.NumberTheory.BSD.C06.Split.Defs
public import OAI.NumberTheory.BSD.C06.XP.Base
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import OAI.NumberTheory.BSD.C06.Split.LabelAction
import OAI.NumberTheory.BSD.C12.Action.Link
import OAI.NumberTheory.BSD.C06.XP.Basic
import OAI.NumberTheory.BSD.Prob.Label.Joint

/-!
# Labels on a binary XP

For an XP `x` of F,G into H: cylinders on either side act
if their original labels act. Compatibility at split evaluations:
* `hv.xp_left x d`, `hv.isMap_labelLeft x d hh`, `hv.label_xp_left x d hh`
* right versions
* `hv.xp_pair x d hh hw`, `hv.isMap_labelPair x d hh hw`,
  `hv.label_xp_pair x d hh hw`.

Requires `d : x.EndMaps` (use `x.isMap_map x ...` when geometry
is split dense) and for uniqueness `hh : H.HomRank`.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG

variable {C : Stage} [C.Full] [C.Tensor]
variable {S T Z : LexChart} {p : AG.Hom Z.X S.X} {q : AG.Hom Z.X T.X}
variable {F : LexMod S C} {G : LexMod T C} {H : LexMod Z C}
variable {α : Type*} [MeasurableSpace α]

namespace XP₂

variable (x : XP₂ p q F G H)

/-- Availability of XP morphisms for endomorphisms. -/
abbrev EndMaps : Prop := ∀ f g, x.IsMap x f g (x.map x f g)

def labelLeft (v : Label F.base.Cut α) : Label H.base.Cut α :=
  (v.left G.base).iso x.base.symm

def labelRight (v : Label G.base.Cut α) : Label H.base.Cut α :=
  (v.right F.base).iso x.base.symm

lemma labelLeft_iso (v : Label F.base.Cut α) :
    (x.labelLeft v).iso x.base = v.left G.base :=
  Label.iso_symm_iso ..

lemma labelRight_iso (v : Label G.base.Cut α) :
    (x.labelRight v).iso x.base = v.right F.base :=
  Label.iso_symm_iso ..

variable [C.TensorVol]

lemma comm_labelLeft_labelRight {β : Type*} [MeasurableSpace β]
    (v : Label F.base.Cut α) (w : Label G.base.Cut β) :
    (x.labelLeft v).Comm (x.labelRight w) :=
  ((v.left G.base).rel_iso x.base.symm).comm
    ((w.right F.base).rel_iso x.base.symm) (v.comm_left_right w)

end XP₂

namespace Act

variable (x : XP₂ p q F G H) (d : x.EndMaps)
variable (hh : H.HomRank)

section

variable {z : Label H.base.Cut α}
variable (f : Set α → F.Hom F) (g : Set α → G.Hom G)
variable (h : ∀ s, x.base.hom.comp (z.proj s) =
  ((f s).base ⊗ₕ (g s).base).comp x.base.hom)
include d h

private lemma map_base_eq_proj (s : Set α) :
    (x.map x (f s) (g s)).base = z.proj s := by
  have m := (d (f s) (g s)).base
  exact Obj.Hom.ext fun a =>
    x.base.injective (DFunLike.congr_fun (m.trans (h s).symm) a)

lemma of_xp : H.Act z :=
  fun s => ⟨_, map_base_eq_proj x d f g h s⟩

include hh in
lemma isMap_projector (s : Set α) :
    x.IsMap x (f s) (g s) (H.projector z s) := by
  rw [hh.base_injective (((of_xp x d f g h).projector_base s).trans
    (map_base_eq_proj x d f g h s).symm)]
  exact d _ _

end

variable [C.TensorVol]

section

variable {v : Label F.base.Cut α}

private lemma base_left (hv : F.Act v) (s : Set α) :
    x.base.hom.comp ((x.labelLeft v).proj s) =
      ((F.projector v s).base ⊗ₕ G.id.base).comp x.base.hom := by
  have h := ((Label.iso_eq_iff_intertwines ..).mp (x.labelLeft_iso v)).square s
  rw [Label.proj_left] at h
  rw [hv.projector_base]
  exact h

include d

lemma xp_left (hv : F.Act v) : H.Act (x.labelLeft v) :=
  of_xp x d (F.projector v) (fun _ => G.id) (hv.base_left x)

include hh

lemma isMap_labelLeft (hv : F.Act v) (s : Set α) :
    x.IsMap x (F.projector v s) G.id (H.projector (x.labelLeft v) s) :=
  isMap_projector x d hh (F.projector v) (fun _ => G.id) (hv.base_left x) s

lemma label_xp_left [Nonempty α]
    (hv : F.Act v) (hr : F.HomRank)
    (U : S.Obj) (V : T.Obj) (W : Z.Obj)
    (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (H.label (x.labelLeft v) W).iso (x.via U V W e) =
      (F.label v U).left (G.obj V) := by
  rw [Label.iso_eq_iff_intertwines, Label.intertwines_iff_proj]
  intro s _
  rw [Label.proj_left, ← hv.projector_app hr, ← (hv.xp_left x d).projector_app hh]
  exact (hv.isMap_labelLeft x d hh s).via U V W e

end

section

variable {v : Label G.base.Cut α}

private lemma base_right (hv : G.Act v) (s : Set α) :
    x.base.hom.comp ((x.labelRight v).proj s) =
      (F.id.base ⊗ₕ (G.projector v s).base).comp x.base.hom := by
  have h := ((Label.iso_eq_iff_intertwines ..).mp (x.labelRight_iso v)).square s
  rw [Label.proj_right] at h
  rw [hv.projector_base]
  exact h

include d

lemma xp_right (hv : G.Act v) : H.Act (x.labelRight v) :=
  of_xp x d (fun _ => F.id) (G.projector v) (hv.base_right x)

include hh

lemma isMap_labelRight (hv : G.Act v) (s : Set α) :
    x.IsMap x F.id (G.projector v s) (H.projector (x.labelRight v) s) :=
  isMap_projector x d hh (fun _ => F.id) (G.projector v) (hv.base_right x) s

lemma label_xp_right [Nonempty α]
    (hv : G.Act v) (hr : G.HomRank)
    (U : S.Obj) (V : T.Obj) (W : Z.Obj)
    (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (H.label (x.labelRight v) W).iso (x.via U V W e) =
      (G.label v V).right (F.obj U) := by
  rw [Label.iso_eq_iff_intertwines, Label.intertwines_iff_proj]
  intro s _
  rw [Label.proj_right, ← hv.projector_app hr, ← (hv.xp_right x d).projector_app hh]
  exact (hv.isMap_labelRight x d hh s).via U V W e

end

end Act

variable {β : Type*} [MeasurableSpace β]
variable [StandardBorelSpace α] [StandardBorelSpace β]

omit [C.Tensor] in
lemma Act.projector_pair {u : Label F.base.Cut α} {v : Label F.base.Cut β}
    (hu : F.Act u) (hv : F.Act v) (hr : F.HomRank) (hc : u.Comm v)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    F.projector (u.pair v) (s ×ˢ t) = (F.projector u s).comp (F.projector v t) := by
  apply hr.base_injective
  rw [(hu.pair hv hr hc).projector_base, Label.proj, hc.cell_prod hs ht,
      (hc s t).proj_meet]
  change (u.proj s).comp (v.proj t) = (F.projector u s).base.comp (F.projector v t).base
  rw [hu.projector_base, hv.projector_base]

variable (x : XP₂ p q F G H)

def XP₂.labelPair (v : Label F.base.Cut α) (w : Label G.base.Cut β) :
    Label H.base.Cut (α × β) :=
  (x.labelLeft v).pair (x.labelRight w)

omit [C.Tensor] in
private lemma pair_iso {X Y : C.Obj} {u : Label X.Cut α} {v : Label X.Cut β}
    (hc : u.Comm v) (e : X ≅ₒ Y) :
    (u.pair v).iso e = (u.iso e).pair (v.iso e) := by
  apply Label.eq_pair
  · have h := ((u.pair v).rel_iso e).map measurable_fst
    rw [hc.fst] at h
    exact h.unique (u.rel_iso e)
  · have h := ((u.pair v).rel_iso e).map measurable_snd
    rw [hc.snd] at h
    exact h.unique (v.rel_iso e)

variable [C.TensorVol]

lemma XP₂.labelPair_iso (v : Label F.base.Cut α) (w : Label G.base.Cut β) :
    (x.labelPair v w).iso x.base = (v.left G.base).pair (w.right F.base) := by
  rw [labelPair, pair_iso (x.comm_labelLeft_labelRight v w), labelLeft_iso, labelRight_iso]

variable (d : x.EndMaps) (hh : H.HomRank)
  {v : Label F.base.Cut α} {w : Label G.base.Cut β}

include d hh

lemma Act.xp_pair (hv : F.Act v) (hw : G.Act w) :
    H.Act (x.labelPair v w) :=
  (hv.xp_left x d).pair (hw.xp_right x d) hh (x.comm_labelLeft_labelRight v w)

lemma Act.isMap_labelPair (hv : F.Act v) (hw : G.Act w)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    x.IsMap x (F.projector v s) (G.projector w t) (H.projector (x.labelPair v w) (s ×ˢ t)) := by
  rw [XP₂.labelPair, (hv.xp_left x d).projector_pair (hw.xp_right x d) hh
    (x.comm_labelLeft_labelRight v w) hs ht]
  exact (hv.isMap_labelLeft x d hh s).comp (hw.isMap_labelRight x d hh t)

lemma Act.label_xp_pair [Nonempty α] [Nonempty β] (hv : F.Act v) (hw : G.Act w)
    (hf : F.HomRank) (hg : G.HomRank)
    (U : S.Obj) (V : T.Obj) (W : Z.Obj)
    (e : W.vb ≃ᵥ (U.vb.pull p).tensor (V.vb.pull q)) :
    (H.label (x.labelPair v w) W).iso (x.via U V W e) =
      ((F.label v U).left (G.obj V)).pair ((G.label w V).right (F.obj U)) := by
  have l := hv.xp_left x d
  have r := hw.xp_right x d
  have c := x.comm_labelLeft_labelRight v w
  rw [XP₂.labelPair, l.label_pair r hh c, pair_iso (l.label_comm r hh c W),
      hv.label_xp_left x d hh hf, hw.label_xp_right x d hh hg]

end OAI.NumberTheory.BSD.LexMod
