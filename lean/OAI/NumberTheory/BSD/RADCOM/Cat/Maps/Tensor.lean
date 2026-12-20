module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Link
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Link tensor API

With symmetric monoidal structure on F, the links are themselves a
strict monoid and arrow transport preserves tensor, unit and swap.
Also some API in the absence of source tensor structure (for
bootstrapping it). And tags. See Maps.TensorComp for functor
composition and compatibility with rectangle products.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Arr Ob

variable {C D : Sheet}

namespace Splits
variable [D.Tensor]

section
variable {ι : Type 1} [Monoid ι] {P : ι → Prop} {ob : ι → D.Ob}
    (s : Splits P ob)

@[simp, wt] theorem src_unit : s.unit.src = ob 1 := s.unit_on.src
@[simp, wt] theorem tgt_unit : s.unit.tgt = 1 := s.unit_on.tgt
@[simp, wt] theorem src_split (X Y) : (s.split X Y).src = ob (X * Y) := (s.split_on X Y).src
@[simp, wt] theorem tgt_split (X Y) : (s.split X Y).tgt = ob X * ob Y := (s.split_on X Y).tgt

attribute [wt] unit_iso split_iso

end

variable [Monoid C.Ob] {F : C.Map D} (s : Splits F.Dom F.ob)

def one : F.Link :=
  ⟨1, 1, s.dom_one, s.unit, s.unit_on, s.unit_iso⟩

def mul (l m : F.Link) : F.Link :=
  ⟨l.src * m.src, l.tgt * m.tgt, s.dom_mul l.dom m.dom,
    l.iso * m.iso ⊚ s.split l.src m.src, by wt, by wt⟩

@[simp, wt] theorem src_one : s.one.src = 1 := rfl
@[simp, wt] theorem tgt_one : s.one.tgt = 1 := rfl
@[simp, wt] theorem src_mul (l m : F.Link) : (s.mul l m).src = l.src * m.src := rfl
@[simp, wt] theorem tgt_mul (l m : F.Link) : (s.mul l m).tgt = l.tgt * m.tgt := rfl
theorem iso_one : s.one.iso = s.unit := rfl
theorem iso_mul (l m : F.Link) :
    (s.mul l m).iso = l.iso * m.iso ⊚ s.split l.src m.src := rfl

theorem one_mul (l : F.Link) : s.mul s.one l = l := by
  apply Link.ext (by wt)
  rwₒ [iso_mul, iso_one, src_one, mul_eq_comp', tgt_unit, Link.src_iso,
    comp_assoc, split_one_mul, id_one, _root_.one_mul, comp_id]

theorem mul_one (l : F.Link) : s.mul l s.one = l := by
  apply Link.ext (by wt)
  rwₒ [iso_mul, iso_one, src_one, mul_eq_comp, tgt_unit, Link.src_iso,
    comp_assoc, split_mul_one, id_one, _root_.mul_one, comp_id]

theorem mul_assoc (l m n : F.Link) : s.mul (s.mul l m) n = s.mul l (s.mul m n) := by
  apply Link.ext (by wt)
  rw [iso_mul, iso_mul, s.iso_mul l, iso_mul, src_mul, src_mul]
  calc
    _ = (l.iso * m.iso * n.iso) ⊚
        s.split l.src m.src * (F.ob n.src).id ⊚ s.split (l.src * m.src) n.src := by
          rwₒ [← comp_assoc, ← comp_mul_comp, comp_id]
    _ = _ := by
          rwₒ [split_assoc, _root_.mul_assoc, ← comp_assoc, ← comp_mul_comp, comp_id]

theorem arr_mul_iff (l m n p : F.Link) {f g h : C.Arr}
    (tf : f :ₒ l.src ⟶ n.src) (tg : g :ₒ m.src ⟶ p.src)
    (th : h :ₒ l.src * m.src ⟶ n.src * p.src) :
    (s.mul l m).arr (s.mul n p) h = l.arr n f * m.arr p g ↔
      F.arr f * F.arr g ⊚ s.split l.src m.src = s.split n.src p.src ⊚ F.arr h := by
  rwₒ [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.arr n f * _), ← comp_mul_comp,
    Link.arr_iso, Link.arr_iso, comp_mul_comp, comp_assoc, comp_assoc,
    Mono.cancel_iff, eq_comm]

theorem arr_swap_iff (l m : F.Link) {h : C.Arr} (t : h :ₒ l.src * m.src ⟶ m.src * l.src) :
    (s.mul l m).arr (s.mul m l) h = l.tgt.swap m.tgt ↔
      (F.ob l.src).swap (F.ob m.src) ⊚ s.split l.src m.src = s.split m.src l.src ⊚ F.arr h := by
  rwₒ [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.tgt.swap _), swap_nat_on l.iso_on m.iso_on,
    comp_assoc, comp_assoc, Mono.cancel_iff, eq_comm]

end Splits

/-! ## Symmetric monoidal maps -/

variable [C.Tensor] [D.Tensor] (F : C.Map D)
variable {X Y Z W : C.Ob} {f g : C.Arr}

section
variable [F.Sym]

@[wt] theorem dom_one : F.Dom 1 := F.splits.dom_one
@[wt] theorem dom_mul (d : F.Dom X) (e : F.Dom Y) : F.Dom (X * Y) := F.splits.dom_mul d e

theorem unit_on : F.unit :ₒ F.ob 1 ⟶ 1 := F.splits.unit_on
@[simp, wt] theorem src_unit : F.unit.src = F.ob 1 := F.unit_on.src
@[simp, wt] theorem tgt_unit : F.unit.tgt = 1 := F.unit_on.tgt
@[wt] theorem iso_unit : F.unit.Iso := F.splits.unit_iso

theorem split_on (X Y) : F.split X Y :ₒ F.ob (X * Y) ⟶ F.ob X * F.ob Y :=
  F.splits.split_on X Y
@[simp, wt] theorem src_split (X Y) : (F.split X Y).src = F.ob (X * Y) :=
  (F.split_on X Y).src
@[simp, wt] theorem tgt_split (X Y) : (F.split X Y).tgt = F.ob X * F.ob Y :=
  (F.split_on X Y).tgt
@[wt] theorem iso_split (d : F.Dom X) (e : F.Dom Y) : (F.split X Y).Iso :=
  F.splits.split_iso X Y d e

theorem split_one_mul (d : F.Dom X) :
    F.unit * (F.ob X).id ⊚ F.split 1 X = (F.ob X).id := F.splits.split_one_mul X d
theorem split_mul_one (d : F.Dom X) :
    (F.ob X).id * F.unit ⊚ F.split X 1 = (F.ob X).id := F.splits.split_mul_one X d

theorem split_assoc (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.split X Y * (F.ob Z).id ⊚ F.split (X * Y) Z =
      (F.ob X).id * F.split Y Z ⊚ F.split X (Y * Z) :=
  F.splits.split_assoc X Y Z d e k

theorem split_nat (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    F.arr f * F.arr g ⊚ F.split f.src g.src = F.split f.tgt g.tgt ⊚ F.arr (f * g) :=
  Sym.natural f g d e k v

theorem split_nat_on (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Z ⟶ W)
    (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) (v : F.Dom W) :
    F.arr f * F.arr g ⊚ F.split X Z = F.split Y W ⊚ F.arr (f * g) := by
  rcases hf with ⟨rfl, rfl⟩
  rcases hg with ⟨rfl, rfl⟩
  exact F.split_nat d e k v

theorem split_nat_src (hf : f.src = X) (hg : g.src = Y)
    (d : F.Dom X) (e : F.Dom f.tgt) (k : F.Dom Y) (v : F.Dom g.tgt) :
    F.arr f * F.arr g ⊚ F.split X Y = F.split f.tgt g.tgt ⊚ F.arr (f * g) := by
  subst X Y; exact F.split_nat d e k v

theorem split_nat_tgt (hf : f.tgt = X) (hg : g.tgt = Y)
    (d : F.Dom f.src) (e : F.Dom X) (k : F.Dom g.src) (v : F.Dom Y) :
    F.arr f * F.arr g ⊚ F.split f.src g.src = F.split X Y ⊚ F.arr (f * g) := by
  subst X Y; exact F.split_nat d e k v

theorem split_swap (d : F.Dom X) (e : F.Dom Y) :
    (F.ob X).swap (F.ob Y) ⊚ F.split X Y = F.split Y X ⊚ F.arr (X.swap Y) :=
  Sym.swap X Y d e

namespace Link

instance : Monoid F.Link where
  one := F.splits.one
  mul := F.splits.mul
  one_mul := F.splits.one_mul
  mul_one := F.splits.mul_one
  mul_assoc := F.splits.mul_assoc

@[simp, wt] theorem src_one : (1 : F.Link).src = 1 := rfl
@[simp, wt] theorem tgt_one : (1 : F.Link).tgt = 1 := rfl
theorem iso_one : (1 : F.Link).iso = F.unit := rfl

theorem arr_one : (1 : F.Link).arr 1 1 = 1 := by rwₒ [← id_one, arr_id_of, tgt_one, id_one]

variable {F}

@[simp, wt] theorem src_mul (l m : F.Link) : (l * m).src = l.src * m.src := rfl
@[simp, wt] theorem tgt_mul (l m : F.Link) : (l * m).tgt = l.tgt * m.tgt := rfl
theorem iso_mul (l m : F.Link) :
    (l * m).iso = l.iso * m.iso ⊚ F.split l.src m.src := rfl

theorem arr_mul (l m n p : F.Link) (hf : f :ₒ l.src ⟶ n.src) (hg : g :ₒ m.src ⟶ p.src) :
    (l * m).arr (n * p) (f * g) = l.arr n f * m.arr p g :=
  (F.splits.arr_mul_iff l m n p hf hg (hf.mul hg)).mpr
    (F.split_nat_on hf hg l.dom n.dom m.dom p.dom)

theorem arr_swap (l m : F.Link) :
    (l * m).arr (m * l) (l.src.swap m.src) = l.tgt.swap m.tgt :=
  (F.splits.arr_swap_iff l m (swap_on ..)).mpr (F.split_swap l.dom m.dom)

theorem arr_swap_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    (l * m).arr (m * l) (X.swap Y) = l.tgt.swap m.tgt := by subst X Y; exact arr_swap l m

theorem cmp_mul (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    (l * m).cmp (n * p) = l.cmp n * m.cmp p := by
  rwₒ [← arr_id_cmp _ _ rfl, src_mul, id_mul, arr_mul, arr_id_cmp, arr_id_cmp]

theorem commute_of_apart (l m : F.Link)
    (s : l.src.Apart m.src) (t : l.tgt.Apart m.tgt) : Commute l m := by
  apply eq_of_cmp s.eq
  rwₒ [← arr_id_cmp _ _ rfl, src_mul, ← s.swap, arr_swap, t.swap, tgt_mul]

end Link

theorem iso_mul_link (d : F.Dom X) (e : F.Dom Y) :
    (F.link X * F.link Y).iso = F.split X Y := by
  rwₒ [Link.iso_mul, iso_link, iso_link, src_link, src_link, ← id_mul, id_comp]

section
variable [F.StrictMul]

theorem unit_eq_one : F.unit = 1 := StrictMul.unit_one

theorem split_id (d : F.Dom X) (e : F.Dom Y) :
    F.split X Y = (F.ob X * F.ob Y).id := StrictMul.split_id X Y d e

@[wt] theorem ob_one : F.ob 1 = 1 := by simpa using congrArg Arr.src F.unit_eq_one
@[wt] theorem ob_mul (d : F.Dom X) (e : F.Dom Y) :
    F.ob (X * Y) = F.ob X * F.ob Y := by simpa using congrArg Arr.src (F.split_id d e)

theorem arr_one : F.arr 1 = 1 := by rwₒ [← id_one, arr_id, ob_one, id_one]
theorem arr_mul (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    F.arr (f * g) = F.arr f * F.arr g := by
  have h := F.split_nat d e k v
  rwₒ [split_id, split_id, comp_id, id_comp] at h
  exact h.symm

theorem arr_swap (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) := by
  have h := F.split_swap d e
  rwₒ [split_id, split_id, comp_id, id_comp] at h
  exact h.symm

theorem apart_ob (d : F.Dom X) (e : F.Dom Y) (h : X.Apart Y) :
    (F.ob X).Apart (F.ob Y) := by rwₒ [Apart, ← arr_swap, h.swap, arr_id, ob_mul]

theorem link_one : F.link 1 = 1 := by
  apply Link.ext (by wt); rwₒ [iso_link, ob_one, id_one, Link.iso_one, unit_eq_one]

theorem link_mul (d : F.Dom X) (e : F.Dom Y) :
    F.link (X * Y) = F.link X * F.link Y := by
  apply Link.ext (by wt); rwₒ [iso_link, ob_mul, iso_mul_link, split_id]

end
end

/-! ## Tags -/

omit [D.Tensor] in
@[wt] theorem dom_tag [C.Tag] (d : F.Dom X) (r : ℝ) : F.Dom (X.tag r) := by
  simpa using F.dom_iso (iso_enter X r) (by wt)

variable [C.Tag] [D.Tag]

namespace Link
variable {F}

def tag (l : F.Link) (r : ℝ) : F.Link := l.step (l.src.enter r) (l.tgt.enter r)

@[simp, wt] theorem src_tag (l : F.Link) (r : ℝ) : (l.tag r).src = l.src.tag r := by
  unfold tag; wt
@[simp, wt] theorem tgt_tag (l : F.Link) (r : ℝ) : (l.tag r).tgt = l.tgt.tag r := by
  unfold tag; wt

theorem arr_enter (l : F.Link) (r : ℝ) :
    l.arr (l.tag r) (l.src.enter r) = l.tgt.enter r := by rwₒ [tag, arr_step]
theorem arr_enter_of (l : F.Link) (h : X = l.src) (r : ℝ) :
    l.arr (l.tag r) (X.enter r) = l.tgt.enter r := by subst X; exact arr_enter ..

theorem eq_tag {l m : F.Link} {r : ℝ} (h : m.src = l.src.tag r)
    (e : l.arr m (l.src.enter r) = l.tgt.enter r) : m = l.tag r :=
  ext_epi (by wt) (by wt) (e.trans (arr_enter l r).symm) (by rw [arr_enter]; wt)

theorem tag_commute [F.Sym] (l m : F.Link) {r s : ℝ} (h : r ≠ s) :
    Commute (l.tag r) (m.tag s) := by
  apply commute_of_apart
  · simpa using tag_apart l.src m.src h
  · simpa using tag_apart l.tgt m.tgt h

end Link

variable [F.StrictTag]

theorem arr_enter (d : F.Dom X) (r : ℝ) :
    F.arr (X.enter r) = (F.ob X).enter r := StrictTag.enter X r d
@[wt] theorem ob_tag (d : F.Dom X) (r : ℝ) :
    F.ob (X.tag r) = (F.ob X).tag r := by simpa using congrArg Arr.tgt (F.arr_enter d r)
theorem link_tag (d : F.Dom X) (r : ℝ) :
    F.link (X.tag r) = (F.link X).tag r := by
  apply Link.eq_tag (by wt)
  rwₒ [src_link, link_arr, arr_enter, tgt_link]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
