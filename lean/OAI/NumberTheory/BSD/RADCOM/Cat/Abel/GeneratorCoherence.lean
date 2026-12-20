module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Compare

/-! # Checking split coherence on generators -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

/-- Split data compatible with extension (before coherence). -/
structure Compatible (_h : H.ExtendsAlong j F) (u : E.Arr) (σ : D.Ob → D.Ob → E.Arr) : Prop
    extends Split H σ where
  unit_on : u :ₒ H.ob 1 ⟶ 1
  unit_iso : u.Iso
  unit : u ⊚ H.arr j.unit = F.unit
  eq (X Y) : j.Dom X → j.Dom Y →
    σ (j.ob X) (j.ob Y) ⊚ H.arr (j.split X Y) = F.split X Y

/-- Triangle equation. -/
private structure Path (_h : H.ExtendsAlong j F) (X : C.Ob) (A : D.Ob) (d : D.Arr) (e a : E.Arr) : Prop where
  dom : j.Dom X
  d_on : d :ₒ j.ob X ⟶ A
  iso : d.Iso
  src : a.src = H.ob A
  tri : a ⊚ H.arr d = e

variable {X Y : C.Ob} {A B : D.Ob}

omit [C.Tensor] [D.Tensor] [E.Tensor] [j.Sym] [F.Sym] in
private lemma path_atom (dx : j.Dom X) :
    Path h X (j.ob X) (j.ob X).id (F.ob X).id (H.ob (j.ob X)).id :=
  ⟨dx, on_self _, iso_id _, rfl, by rw [H.arr_idT, comp_id (src_id _), h.ob _ dx]⟩

variable {h}

omit [C.Tensor] [D.Tensor] [E.Tensor] [j.Sym] [F.Sym] in
private lemma Path.unique {d e a b}
    (p : Path h X A d e a) (q : Path h X A d e b) : a = b := by
  have t := (H.arr_on p.d_on).tgt
  exact (H.iso_arrT p.iso).epi.cancel (t.trans p.src.symm) (t.trans q.src.symm)
    (p.tri.trans q.tri.symm)

namespace Compatible

variable {u σ} (k : Compatible h u σ)

include k

omit [H.Total] in
private lemma path_unit : Path h 1 1 j.unit F.unit u :=
  ⟨j.dom_one, j.unit_on, j.iso_unit, k.unit_on.src, k.unit⟩

omit [H.Total] in
private lemma path_pair (dx : j.Dom X) (dy : j.Dom Y) :
    Path h (X*Y) (j.ob X * j.ob Y)
      (j.split X Y) (F.split X Y) (σ (j.ob X) (j.ob Y)) :=
  ⟨j.dom_mul dx dy, j.split_on X Y, j.iso_split dx dy, (k.on ..).src, k.eq X Y dx dy⟩

private lemma mul {d d' e e' a b} (p : Path h X A d e a) (q : Path h Y B d' e' b) :
    Path h (X*Y) (A*B)
      (d*d' ⊚ j.split X Y) (e*e' ⊚ F.split X Y) (a*b ⊚ σ A B) := by
  have dd := p.d_on.mul q.d_on
  have mid := (j.tgt_split X Y).trans dd.src.symm
  refine ⟨j.dom_mul p.dom q.dom, dd.comp (j.split_on X Y),
    (p.iso.mul q.iso).comp (j.iso_split p.dom q.dom) mid,
    (k.on A B).src, ?_⟩
  rw [H.arr_compT mid, comp_assoc, ← comp_assoc (σ A B), ← k.nat p.d_on q.d_on,
    comp_assoc _ (σ _ _), k.eq X Y p.dom q.dom,
    ← comp_assoc, ← comp_mul_comp ((H.arr_on p.d_on).tgt.trans p.src.symm)
      ((H.arr_on q.d_on).tgt.trans q.src.symm), p.tri, q.tri]

lemma gen_left (dx : j.Dom X) :
    u * (H.ob (j.ob X)).id ⊚ σ 1 (j.ob X) = (H.ob (j.ob X)).id := by
  have p := path_atom h dx
  have q := k.mul k.path_unit p
  rw [j.split_one_mul dx, F.split_one_mul (h.dom dx), one_mul, one_mul] at q
  exact q.unique p

lemma gen_right (dx : j.Dom X) :
    (H.ob (j.ob X)).id * u ⊚ σ (j.ob X) 1 = (H.ob (j.ob X)).id := by
  have p := path_atom h dx
  have q := k.mul p k.path_unit
  rw [j.split_mul_one dx, F.split_mul_one (h.dom dx), mul_one, mul_one] at q
  exact q.unique p

lemma gen_assoc {Z} (dx : j.Dom X) (dy : j.Dom Y) (dz : j.Dom Z) :
    σ (j.ob X) (j.ob Y) * (H.ob (j.ob Z)).id ⊚ σ (j.ob X * j.ob Y) (j.ob Z) =
    (H.ob (j.ob X)).id * σ (j.ob Y) (j.ob Z) ⊚ σ (j.ob X) (j.ob Y * j.ob Z) := by
  have l := k.mul (k.path_pair dx dy) (path_atom h dz)
  have r := k.mul (path_atom h dx) (k.path_pair dy dz)
  rw [j.split_assoc dx dy dz, F.split_assoc (h.dom dx) (h.dom dy) (h.dom dz),
    mul_assoc X, mul_assoc (j.ob X)] at l
  exact l.unique r

lemma gen_swap (dx : j.Dom X) (dy : j.Dom Y) :
    (H.ob (j.ob X)).swap (H.ob (j.ob Y)) ⊚ σ (j.ob X) (j.ob Y) =
      σ (j.ob Y) (j.ob X) ⊚ H.arr ((j.ob X).swap (j.ob Y)) := by
  have on := k.on (j.ob X) (j.ob Y)
  apply (H.iso_arrT (j.iso_split dx dy)).epi.cancel (by wt) (by wt)
  rwₒ [comp_assoc, k.eq _ _ dx dy, comp_assoc, ← H.arr_compT,
    j.split_swap dx dy, H.arr_compT, ← comp_assoc, k.eq _ _ dy dx, h.arr,
    h.ob _ dx, h.ob _ dy]
  exact F.split_swap (h.dom dx) (h.dom dy)

end Compatible

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
