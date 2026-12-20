module
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Changing
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow

/-!
# Presentations

In preparing slots to enter word calculus: we keep many slot presentations
of a column at once, related by slices over external coefficients.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

set_option linter.unusedSectionVars false

variable {N G : Sheet} {Φ : N.Map G} {M : G.Ob}
    {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J]

/-- Presentation in a slot power with external coefficient. -/
structure Pr (Φ : N.Map G) (M : G.Ob) (C : Type) where
  y : Φ.Link
  s : G.Slice

namespace Pr
variable [G.Tensor]

structure Good (p : Pr Φ M C) : Prop where
  slice : p.s.Valid
  host : p.s.host = M.letter C p.y.tgt

structure On (p : Pr Φ M C) (X : G.Ob) : Prop extends p.Good where
  obj : p.s.obj = X

def Arrow (p q : Pr Φ M C) (f : G.Arr) : Prop :=
  ∃ g : N.Arr, (g :ₒ p.y.src ⟶ q.y.src) ∧
    p.s.Over q.s (M.withCoeff C (p.y.arr q.y g)) f

structure Isom (p q : Pr Φ M C) (f : G.Arr) : Prop where
  hom : p.Arrow q f
  iso : f.Iso
  inv : q.Arrow p f.inv

def rename (p : Pr Φ M C) (e : C ≃ J) : Pr Φ M J :=
  ⟨p.y, p.s.postHost (M.rename e p.y.tgt).inv⟩

def move (p : Pr Φ M C) (f : G.Arr) : Pr Φ M C :=
  ⟨p.y, p.s.postObj f⟩

section
variable [N.Tensor] [Φ.Sym]
def mix (p : Pr Φ M C) (q : Pr Φ M C') (e : C ⊕ C' ≃ J) : Pr Φ M J :=
  ⟨p.y * q.y, (p.s * q.s).postHost (M.peel e p.y.tgt q.y.tgt).inv⟩

def amp (p : Pr Φ M C) (z : Φ.Link) : Pr Φ M C :=
  ⟨p.y * z, p.s * z.tgt.whole⟩
end

variable {p q r : Pr Φ M C} {f g : G.Arr}

open Arr Ob

theorem Arrow.on (h : p.Arrow q f) : f :ₒ p.s.obj ⟶ q.s.obj := by
  obtain ⟨_, _, h⟩ := h; exact h.obj

theorem Arrow.src (h : p.Arrow q f) : p.Good := by
  obtain ⟨_, _, h⟩ := h; exact ⟨h.src, h.arr.src.symm.trans (by wt)⟩

theorem Arrow.tgt (h : p.Arrow q f) : q.Good := by
  obtain ⟨_, _, h⟩ := h; exact ⟨h.tgt, h.arr.tgt.symm.trans (by wt)⟩

theorem Arrow.comp (k : q.Arrow r g) (h : p.Arrow q f) : p.Arrow r (g ⊚ f) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  refine ⟨b ⊚ a, by wt, ?_⟩
  rwₒ [Map.Link.arr_comp _ _ _ ha hb, withCoeff_comp]
  exact k.comp h

theorem Arrow.add (h : p.Arrow q f) (k : p.Arrow q g) : p.Arrow q (f + g) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  refine ⟨a + b, by wt, ?_⟩
  rwₒ [Map.Link.arr_add _ _ ha hb, withCoeff, mul_add_arr]
  exact h.add k

theorem Good.id (h : p.Good) : p.Arrow p p.s.obj.id := by
  refine ⟨p.y.src.id, by wt, ?_⟩
  rw [Map.Link.arr_id, withCoeff_id, ← h.host]
  exact h.slice.over_id

theorem On.id {X} (h : p.On X) : p.Arrow p X.id :=
  h.obj ▸ h.toGood.id

theorem On.zero {X Y} (h : p.On X) (k : q.On Y) : p.Arrow q (X.zero Y) := by
  refine ⟨p.y.src.zero q.y.src, by wt, ?_⟩
  have H := h.slice.over_zero k.slice
  rw [h.host, k.host, h.obj, k.obj] at H
  rw [Map.Link.arr_zero, withCoeff, mul_zero_arr, src_id, tgt_id]
  exact H

theorem On.sca {X} (h : p.On X) {T : Type*} [Field T] [N.Linear T] [G.Linear T]
    [G.Compatible T] [Φ.Linear T] (a : T) : p.Arrow p (X.sca a) := by
  refine ⟨p.y.src.sca a, by wt, ?_⟩
  rw [Map.Link.arr_sca, withCoeff]
  rw [← sca_tensor', ← letter_def, ← h.host, ← h.obj]
  exact ⟨h.slice, h.slice, by wt, by wt, p.s.mid.sca a, by wt,
    ((G.scalar T a).natural_on h.slice.i).symm, ((G.scalar T a).natural_on h.slice.p).symm⟩

/-! ### Change of presentation

Convenient two-sided Over.
-/

structure Shuttle (s t : G.Slice) (a b : G.Arr) : Prop where
  hom : s.Over t a b
  iso : a.Iso
  isoObj : b.Iso
  inv : t.Over s a.inv b.inv

theorem Shuttle.symm {s t : G.Slice} (h : Shuttle s t f g) : Shuttle t s f.inv g.inv :=
  ⟨h.inv, h.iso.inv, h.isoObj.inv,
    by rw [h.iso.inv_inv, h.isoObj.inv_inv]; exact h.hom⟩

theorem Shuttle.comp {s t u : G.Slice} {a b : G.Arr} (k : Shuttle t u a b) (h : Shuttle s t f g) :
    Shuttle s u (a ⊚ f) (b ⊚ g) := by
  have := h.hom.arr; have := h.hom.obj; have := k.hom.arr; have := k.hom.obj
  exact ⟨k.hom.comp h.hom, k.iso.comp h.iso (by wt), k.isoObj.comp h.isoObj (by wt),
    by rwₒ [inv_comp_eq k.iso h.iso, inv_comp_eq k.isoObj h.isoObj]; exact h.inv.comp k.inv⟩

theorem Shuttle.mul [G.Biexact] {s t u v : G.Slice} {a b : G.Arr} (h : Shuttle s t f g)
    (k : Shuttle u v a b) : Shuttle (s * u) (t * v) (f * a) (g * b) :=
  ⟨h.hom.mul k.hom, h.iso.mul k.iso, h.isoObj.mul k.isoObj,
    by rw [h.iso.inv_mul k.iso, h.isoObj.inv_mul k.isoObj]; exact h.inv.mul k.inv⟩

theorem inv_id (X : G.Ob) : X.id.inv = X.id :=
  (show X.id.Iso by wt).inv_eq_of_left (by wt) (by simp)

theorem hostShuttle {s : G.Slice} (h : s.Valid) (i : f.Iso) (a : f.tgt = s.host) :
    Shuttle (s.postHost f.inv) s f s.obj.id := by
  have k := h.over_postHost (f := f.inv) (by wt) i.inv.mono
  refine ⟨?_, i, by wt, by rw [inv_id]; exact k⟩
  have m := k.tgt.over_postHost (f := f) (by wt) i.mono
  rw [s.postHost_comp, i.comp_inv, a, h.postHost_id, s.obj_postHost] at m
  exact m

theorem objShuttle {s : G.Slice} (h : s.Valid) (i : f.Iso) (a : f.src = s.obj) :
    Shuttle s (s.postObj f) s.host.id f := by
  have k := h.over_postObj a i.epi
  refine ⟨k, by wt, i, ?_⟩
  have m := k.tgt.over_postObj (f := f.inv) (by wt) i.inv.epi
  rw [s.postObj_comp, i.inv_comp, a, h.postObj_id] at m
  rw [inv_id]
  exact m

theorem isom_of_shuttle {a : N.Arr} (ha : a :ₒ p.y.src ⟶ q.y.src) (i : a.Iso)
    (h : Shuttle p.s q.s (M.withCoeff C (p.y.arr q.y a)) f) :
    p.Isom q f := by
  refine ⟨⟨a, ha, h.hom⟩, h.isoObj, a.inv, by wt, ?_⟩
  rw [Map.Link.arr_inv _ _ ha i, ← inv_withCoeff _ _ (Map.Link.iso_arr _ _ ha i)]
  exact h.inv

namespace Shuttle

variable {s t u v : G.Slice} {a b a' b' : G.Arr}

/-- Change hosts by iso. -/
theorem transport (l : Shuttle s t a t.obj.id) (r : Shuttle u v b v.obj.id)
    (h : t.Over v a' f) (hb : b'.tgt = b.src) (sq : b ⊚ b' = a' ⊚ a) :
    s.Over u b' f := by
  have m := r.inv.comp (h.comp l.hom)
  rw [inv_id, comp_id h.obj.src, id_comp h.obj.tgt, ← sq, ← comp_assoc, r.iso.inv_comp,
    id_comp hb] at m
  exact m

theorem transfer (l : Shuttle s t a t.obj.id) (r : Shuttle u v b v.obj.id)
    (h : Shuttle t v a' f) (hb : b'.tgt = b.src) (sq : b ⊚ b' = a' ⊚ a) :
    Shuttle s u b' f := by
  have m := r.symm.comp (h.comp l)
  rw [inv_id, comp_id h.hom.obj.src, id_comp h.hom.obj.tgt, ← sq, ← comp_assoc,
    r.iso.inv_comp, id_comp hb] at m
  exact m

end Shuttle

variable {X Y : G.Ob}

theorem On.move (h : p.On X) (hf : f :ₒ X ⟶ Y) (i : f.Iso) : (p.move f).On Y :=
  ⟨⟨h.slice.postObj (hf.src.trans h.obj.symm) i.epi, h.host⟩, hf.tgt⟩

theorem On.move_isom (h : p.On X) (hf : f :ₒ X ⟶ Y) (i : f.Iso) :
    p.Isom (p.move f) f := by
  change p.Isom ⟨p.y, p.s.postObj f⟩ f
  refine isom_of_shuttle (a := p.y.src.id) ⟨rfl,rfl⟩ (by wt) ?_
  dsimp only
  rw [Map.Link.arr_id, withCoeff_id, ← h.host]
  exact objShuttle h.slice i (hf.src.trans h.obj.symm)

/-! ### Rename -/

theorem Good.rename_shuttle (h : p.Good) (e : C ≃ J) :
    Shuttle (p.rename e).s p.s (M.rename e p.y.tgt) p.s.obj.id :=
  hostShuttle h.slice (by wt) ((tgt_rename ..).trans h.host.symm)

theorem Good.rename (h : p.Good) (e : C ≃ J) : (p.rename e).Good := by
  have k := (h.rename_shuttle e).hom
  exact ⟨k.src, k.arr.src.symm.trans (src_rename ..)⟩

theorem On.rename (h : p.On X) (e : C ≃ J) : (p.rename e).On X :=
  ⟨h.toGood.rename e, h.obj⟩

theorem Arrow.rename (h : p.Arrow q f) (e : C ≃ J) :
    (p.rename e).Arrow (q.rename e) f := by
  have l := h.src.rename_shuttle e
  have r := h.tgt.rename_shuttle e
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  change Slice.Over _ _ (M.withCoeff J (p.y.arr q.y a)) _
  exact l.transport r h (by wt) (rename_withCoeff_on _ _ (Map.Link.arr_on ..))

/-! ### Tensor -/
variable [N.Tensor] [Φ.Sym] [G.Biexact] {p' q' : Pr Φ M C'}

theorem Good.mix_shuttle (h : p.Good) (k : q'.Good) (e : C ⊕ C' ≃ J) :
    Shuttle (p.mix q' e).s (p.s * q'.s) (M.peel e p.y.tgt q'.y.tgt) (p.s * q'.s).obj.id := by
  apply hostShuttle (h.slice.mul k.slice) (by wt)
  rw [tgt_peel, Slice.host_mul, h.host, k.host]

theorem Good.mix (h : p.Good) (k : q'.Good) (e : C ⊕ C' ≃ J) : (p.mix q' e).Good := by
  have v := (h.mix_shuttle k e).hom
  exact ⟨v.src, v.arr.src.symm.trans (src_peel ..)⟩

theorem On.mix (h : p.On X) (k : q'.On Y) (e : C ⊕ C' ≃ J) :
    (p.mix q' e).On (X * Y) :=
  ⟨h.toGood.mix k.toGood e, congrArg₂ _ h.obj k.obj⟩

theorem Arrow.mix (h : p.Arrow q f) (k : p'.Arrow q' g) (e : C ⊕ C' ≃ J) :
    (p.mix p' e).Arrow (q.mix q' e) (f * g) := by
  have l := h.src.mix_shuttle k.src e
  have r := h.tgt.mix_shuttle k.tgt e
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  refine ⟨a * b, ha.mul hb, ?_⟩
  change Slice.Over _ _ (M.withCoeff J ((p.y * p'.y).arr (q.y * q'.y) _)) _
  rw [Map.Link.arr_mul _ _ _ _ ha hb]
  exact l.transport r (h.mul k) (by wt) (peel_withCoeff_on _ _ (by wt) (by wt))

theorem Good.amp (h : p.Good) (z : Φ.Link) : (p.amp z).Good := by
  refine ⟨h.slice.mul (by wt), ?_⟩
  change p.s.host * z.tgt = M.letter C (p.y.tgt * z.tgt)
  rw [h.host, letter_mul]

theorem On.amp (h : p.On X) (z : Φ.Link) : (p.amp z).On (X * z.tgt) :=
  ⟨h.toGood.amp z, congrArg (· * z.tgt) h.obj⟩

theorem amp_one (p : Pr Φ M C) : p.amp 1 = p := by
  have hw : (1 : G.Ob).whole = 1 :=
    Slice.ext rfl rfl rfl id_one id_one
  change mk (p.y * 1) (p.s * (1 : G.Ob).whole) = _
  rw [hw, mul_one, mul_one]

theorem Arrow.amp (h : p.Arrow q f) (z w : Φ.Link) {b : N.Arr} (hb : b :ₒ z.src ⟶ w.src) :
    (p.amp z).Arrow (q.amp w) (f * z.arr w b) := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a * b, ha.mul hb, ?_⟩
  change Slice.Over _ _ (M.withCoeff C ((p.y * z).arr (q.y * w) _)) _
  rw [Map.Link.arr_mul _ _ _ _ ha hb, withCoeff_mul]
  exact h.mul (Slice.over_whole (Map.Link.arr_on ..))

end Pr
end OAI.NumberTheory.BSD.RADCOM.C10
