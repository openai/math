module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Square
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.TableLink

/-!
# Restriction families through an unrestricted ultralimit

For `L : Limit U (fun _ => W) V`, under `[L.RFRegular P]`:

* `L.rf P` exact length-preserving functor from rank ultrapower.
* `l : (L.rf P).UPLink` gives `l.vertex j`, bundle link at vertex.
* `L.rfSquare P j`: linkage compatible with generic vertex functor.
* `L.byCover`: produces a UPLink given a linked diagram.

`RFRegular` available when all prime place lines match and there's
a strong diagonal (or just some Strong Here map, to serve for
transporting a reference family).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Coh

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W V : Coh} [W.Here] [V.Here]
variable (L : Limit U (fun _ => W) V)
variable (P : GoodSet) [W.RRegular P] [V.RRegular P]

namespace Coh.Limit

structure RFPackage where
  functor : (UP U (fun _ => W.R P)).Map (V.R P)
  [total : functor.Total]
  [pp : functor.PP]
  [lp : functor.LengthPreserving]
  cover (l : functor.UPLink) :
    L.Cover (fun i => W.rf (l.src i)) (V.rf l.tgt)
  arr {l m : functor.UPLink} {f g} (h : l.Arr m f g) (j : SlotV) :
    ((cover l).pt j).Arr ((cover m).pt j)
      (fun i => (W.vertex P j).arr (f i)) ((V.vertex P j).arr g)
  surj {X : ι → (W.R P).Ob} {Y : (V.R P).Ob}
      (a : L.Cover (fun i => W.rf (X i)) (V.rf Y)) :
    ∃ b : functor.Bind X Y, cover b.link = a

class RFRegular : Prop where
  pack : Nonempty (L.RFPackage P)

end Coh.Limit

variable [L.RFRegular P]

namespace Coh.Limit

def rfPackage : L.RFPackage P := Classical.choice RFRegular.pack

def rf : (UP U (fun _ => W.R P)).Map (V.R P) :=
  (L.rfPackage P).functor

instance : (L.rf P).Total := (L.rfPackage P).total
instance : (L.rf P).PP := (L.rfPackage P).pp
instance : (L.rf P).LengthPreserving := (L.rfPackage P).lp

abbrev RLink := (L.rf P).UPLink

end Coh.Limit

namespace Sheet.Map.UPLink
variable {L P}

def coverRF (l : (L.rf P).UPLink) :
    L.Cover (fun i => W.rf (l.src i)) (V.rf l.tgt) :=
  (L.rfPackage P).cover l

variable (l : (L.rf P).UPLink)

def vertex (j : SlotV) : L.BLink := l.coverRF.pt j

@[simp] lemma src_vertex (j) :
    (l.vertex j).src = fun i => (W.vertex P j).ob (l.src i) := rfl

@[simp] lemma tgt_vertex (j) :
    (l.vertex j).tgt = (V.vertex P j).ob l.tgt := rfl

@[simp] lemma src_g_vertex (j) :
    (l.vertex j).g.src = fun i => (W.gv P j).ob (l.src i) := rfl

@[simp] lemma tgt_g_vertex (j) :
    (l.vertex j).g.tgt = (V.gv P j).ob l.tgt := rfl

lemma vertex_edge (e : SlotE) :
    (l.vertex e.src).Arr (l.vertex e.tgt)
      (fun i => (W.rf (l.src i)).arr e) ((V.rf l.tgt).arr e) :=
  l.coverRF.arr e

lemma Arr.vertex {l m : (L.rf P).UPLink} {f g} (h : l.Arr m f g) (j : SlotV) :
    (l.vertex j).Arr (m.vertex j)
      (fun i => (W.vertex P j).arr (f i)) ((V.vertex P j).arr g) :=
  (L.rfPackage P).arr h j

end Sheet.Map.UPLink

namespace Coh.Limit

def rfSquare (j : SlotV) :
    UP.Square id (L.rf P) L.g (fun _ => W.gv P j) (V.gv P j) where
  tendsto := Filter.tendsto_id
  bind l := (l.coverRF.bind j).bind
  natural h := (h.vertex j).eta

@[simp] lemma rfSquare_send (j) (l : (L.rf P).UPLink) :
    (L.rfSquare P j).send l = (l.vertex j).g := rfl

variable {P} {X : ι → (W.R P).Ob} {Y : (V.R P).Ob}
  (a : L.Cover (fun i => W.rf (X i)) (V.rf Y))

include a

def byCover : (L.rf P).UPLink := ((L.rfPackage P).surj a).choose.link

@[simp] lemma src_byCover : (L.byCover a).src = X := rfl
@[simp] lemma tgt_byCover : (L.byCover a).tgt = Y := rfl

lemma coverRF_byCover : (L.byCover a).coverRF = a :=
  ((L.rfPackage P).surj a).choose_spec

@[simp] lemma vertex_byCover (j) : (L.byCover a).vertex j = a.pt j :=
  congrArg (fun b => b.pt j) (L.coverRF_byCover a)

end Coh.Limit
end OAI.NumberTheory.BSD.RADCOM
