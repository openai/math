module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear

/-!
# Unique advance of a Sat arrow along a regular slides identity

`Credit G d`: one has `Slides G d p` with some regular denominator.
Thus an incoming arrow can be implemented at adjusted degree (+ d),
compatible universally with its old-arrow information, and this
determines the new arrow.

`f.advance e`, new arrow of degree e
(unspecified unless `Credit G (e-d)`).

For applications requiring further descent to slot quotients,
advance *before* descending; the resulting Sat still enjoys
`Refines` compatibility for all eligible denominators, but that
need not characterize it after descent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat

open CategoryTheory Limits
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H : T ⥤ C} {x y z d d' e e' : T} {p q : Cut T}
variable {f : Sat F G d} {f' : Sat F G d'}

namespace Clears

variable {a : F.obj x ⟶ G.obj y}

theorem post_eq_of_reg (ha : f.Clears a p) (hp : QSlot.Reg G p)
    (i : y ⟶ z) (h : x + d ≤ z) :
    a ≫ G.map i = f.app x z h :=
  (ha.post i).exact h hp

theorem reset (ha : f.Clears a p) (hp : QSlot.Reg G p)
    (h : x + d ≤ y + q) : f.Clears a q :=
  ⟨h,ha.post_eq_of_reg hp _ h⟩

end Clears

namespace Refines

lemma reset (hf : f.Refines f' p) (hp : QSlot.Reg G p)
    (h : d' ≤ d + q) :
    f.Refines f' q :=
  fun x y e => (hf x y e).reset hp
    ((add_le_add_right h _).trans (by rw [← add_assoc]; exact add_le_add_left e _))

end Refines

/-- Slides with regular denominator. -/
def Credit (G : T ⥤ C) (d : T) : Prop :=
  ∃ p, QSlot.Reg G p ∧ Slides G d p

lemma Slides.credit (h : Slides G d p) (hp : QSlot.Reg G p) : Credit G d :=
  ⟨p,hp,h⟩

namespace Credit

lemma nonneg (G : T ⥤ C) (h : 0 ≤ d) : Credit G d :=
  (Slides.nonneg G h 0).credit (QSlot.reg_zero G)

lemma mono (h : Credit G d) (e : d ≤ d') : Credit G d' :=
  let ⟨_,hp,g⟩ := h
  (g.relax e).credit hp

lemma add (h : Credit G d) (k : Credit G e) : Credit G (d+e) :=
  let ⟨_,hp,g⟩ := h
  let ⟨_,hq,f⟩ := k
  (g.add f).credit (hp.add hq)

lemma sub_trans (h : Credit G (d'-d)) (k : Credit G (e-d')) : Credit G (e-d) := by
  simpa using k.add h

lemma slides (h : Credit G d) (e : 0 ≤ d + p) : Slides G d p :=
  let ⟨_,hp,g⟩ := h
  ⟨_,g.refines.reset hp e⟩

lemma exists_regular (h : Credit G (e-d)) :
    ∃ p : Cut T, QSlot.Reg G p ∧ d ≤ e+p :=
  let ⟨_,hp,g⟩ := h
  ⟨_,hp,by simpa [sub_add_eq_add_sub] using g.le⟩

lemma exists_refines (h : Credit G (e-d)) (f : Sat F G d) :
    ∃ f' : Sat F G e, ∃ p, QSlot.Reg G p ∧ f'.Refines f p :=
  let ⟨_,hp,g⟩ := h
  ⟨_, _,hp, (g.slide_refines f).relax (by simp)⟩

end Credit

variable [HasZeroMorphisms C]

open Classical in
def advance (f : Sat F G d) (e : T) : Sat F G e :=
  if h : Credit G (e-d) then (h.exists_refines f).choose else 0

namespace Credit

lemma witness (h : Credit G (e-d)) (f : Sat F G d) :
    ∃ p, QSlot.Reg G p ∧ (f.advance e).Refines f p := by
  rw [advance,_root_.dite_eq_left h]
  exact (h.exists_refines f).choose_spec

lemma refines (h : Credit G (e-d)) (f : Sat F G d) (he : d ≤ e + p) :
    (f.advance e).Refines f p :=
  let ⟨_,hp,w⟩ := h.witness f
  w.reset hp he

lemma advance_eq (h : Credit G (e-d)) (f : Sat F G d)
    (he : x + e ≤ y) (hd : x + d ≤ y) :
    (f.advance e).app x y he = f.app x y hd :=
  let ⟨_,hp,w⟩ := h.witness f
  (w x y he).exact hd hp

lemma advance_post (h : Credit G (e-d)) (f : Sat F G d)
    (he : x + e ≤ y) (i : y ⟶ z) (hd : x + d ≤ z) :
    (f.advance e).app x y he ≫ G.map i = f.app x z hd := by
  rw [Sat.post,h.advance_eq f _ hd]

lemma clears (h : Credit G (e-d)) (f : Sat F G d)
    (he : x + e ≤ y) (hd : x + d ≤ y + p) :
    f.Clears ((f.advance e).app x y he) p :=
  ⟨hd,h.advance_post f he _ hd⟩

lemma eq_of_refines (h : Credit G (d'-d))
    (hf : f'.Refines f p) (hp : QSlot.Reg G p) :
    f' = f.advance d' :=
  hf.unique (h.refines _ hf.le) hp hp

lemma app_mono (h : Credit G (e-d)) (k : Credit G (e'-d)) (f : Sat F G d)
    (he : x + e ≤ y) (he' : x + e' ≤ y) :
    (f.advance e).app x y he = (f.advance e').app x y he' :=
  let ⟨_,hp,v⟩ := h.witness f
  (v x y he).unique_same (k.clears f he' (v x y he).le) hp

lemma advance_relax (h : Credit G (e-d)) (f : Sat F G d)
    (he : e ≤ e') :
    (f.advance e).relax he = f.advance e' :=
  Sat.ext fun _ _ _ => h.app_mono (h.mono (sub_le_sub_right he _)) f _ _

lemma advance_idem (h : Credit G (e-d)) (k : Credit G (e'-e)) (f : Sat F G d) :
    (f.advance e).advance e' = f.advance e' := by
  obtain ⟨_,hp,v⟩ := h.witness f
  obtain ⟨_,hq,w⟩ := k.witness (f.advance e)
  exact (h.sub_trans k).eq_of_refines (w.trans v) (hq.add hp)

end Credit

lemma advance_of_le (f : Sat F G d) (h : d ≤ e) : f.advance e = f.relax h :=
  Sat.ext fun _ _ _ => (Credit.nonneg G (sub_nonneg.mpr h)).advance_eq f _ _

@[simp] lemma advance_self (f : Sat F G d) : f.advance d = f :=
  advance_of_le _ le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
