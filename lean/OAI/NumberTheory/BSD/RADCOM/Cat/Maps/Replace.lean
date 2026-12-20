module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Lift
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reassociate

/-!
# Replacement of a functor using a section of chosen links

`s.replace` is an abbreviation using lift along identity, hence
inherits transfer instances for map classes (PP, Sym, etc.).
If s preserves operations, the replacement is strict for those.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Arr Ob

variable {C D : Sheet}

structure Section (F : C.Map D) where
  l : C.Ob → F.Link
  src {X} : F.Dom X → (l X).src = X

namespace Section

attribute [wt] src

variable {F : C.Map D} (s : F.Section)
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

def liftData : F.LiftData D.idMap where
  l X := ⟨(s.l X).tgt, F.ob (s.l X).src, by wt, (s.l X).iso.inv,
    by wt, by wt⟩
  tgt d := congrArg F.ob (s.src d)

abbrev replace : C.Map D := s.liftData.lift

theorem dom_replace (X) : s.replace.Dom X ↔ F.Dom X := Iff.rfl

theorem ob_replace (X) : s.replace.ob X = (s.l X).tgt := rfl

@[wt] theorem tgt (X) : (s.l X).tgt = s.replace.ob X := rfl

private def back : s.replace.Trans F where
  dom d := d
  app := s.liftData.compare.app
  on X := s.liftData.compare.on X
  natural' f _ _ := s.liftData.compare.natural (by wt) (by wt)

private theorem backIso : s.back.IsIso := fun X _ => s.liftData.isIso_compare X (by wt)

/-- Canonical comparison F → replacement. -/
@[no_expose] def compare : F.Trans s.replace :=
  s.back.inv s.backIso (fun _ d => d)

theorem isIso_compare : s.compare.IsIso :=
  Trans.isIso_inv s.backIso _

theorem compare_app (d : F.Dom X) : s.compare.app X = (s.l X).iso := by
  change (s.liftData.compare.app X).inv = _
  rw [s.liftData.compare_app d]
  exact (s.l X).isIso.inv_inv

theorem compare_link (d : F.Dom X) : s.compare.link X = s.l X := by
  have i := s.isIso_compare
  apply Link.ext (by wt)
  rwₒ [Trans.iso_link, compare_app]

theorem replace_arr (t : f :ₒ X ⟶ Y) (d : F.Dom X) (e : F.Dom Y) :
    s.replace.arr f = (s.l X).arr (s.l Y) f := by
  rw [← s.compare_link d, ← s.compare_link e, s.isIso_compare.link_arr t d e]

section
variable [F.PP]

private theorem backRespects : s.back.Respects :=
  fun X _ U u => s.liftData.respects_compare X (by wt) U u

theorem respects_compare : s.compare.Respects := s.backRespects.inv s.backIso _

theorem replace_cut (d : F.Dom X) (u : U ≤ X.full) :
    s.replace.cut U = (s.l X).cut U := by
  rw [← s.compare_link d, s.isIso_compare.link_cut s.respects_compare d u]

end

section
variable [C.Tensor] [D.Tensor] [F.Sym]

private theorem backMonoidal : s.back.Monoidal where
  unit := by
    have h := s.liftData.monoidal_compare.unit
    rw [inclusion_comp_unit] at h
    exact h
  split X Y _ _ := by
    have h := s.liftData.monoidal_compare.split X Y (by wt) (by wt)
    rw [inclusion_comp_split] at h
    exact h

theorem monoidal_compare : s.compare.Monoidal := s.backMonoidal.inv s.backIso _

theorem replace_unit : s.replace.unit = (s.l 1).cmp 1 := by
  apply (s.l 1).isIso.epi.cancel (by wt) (by wt)
  rwₒ [Link.cmp_iso, ← compare_app, s.monoidal_compare.unit, Link.iso_one]

theorem replace_split (d : F.Dom X) (e : F.Dom Y) :
    s.replace.split X Y = (s.l (X * Y)).cmp (s.l X * s.l Y) := by
  apply (s.l (X * Y)).isIso.epi.cancel (by wt) (by wt)
  rwₒ [Link.cmp_iso, ← compare_app, s.monoidal_compare.split,
    compare_app, compare_app, Link.iso_mul, src, src]

end

theorem strictAdd (zero : s.l 0 = 0)
    (plus : ∀ X Y, F.Dom X → F.Dom Y → s.l (X ⊞ Y) = s.l X ⊞ s.l Y) :
    s.replace.StrictAdd where
  zero := by rw [ob_replace, zero, Link.tgt_zero]
  fst X Y _ _ := by
    rwₒ [s.replace_arr (by wt : X.fst Y :ₒ X ⊞ Y ⟶ X), plus,
      Link.arr_fst_of, tgt, tgt]
  snd X Y _ _ := by
    rwₒ [s.replace_arr (by wt : X.snd Y :ₒ X ⊞ Y ⟶ Y), plus,
      Link.arr_snd_of, tgt, tgt]

theorem strictSub [C.Reg] [D.Reg] [F.PP]
    (sub : ∀ X U, F.Dom X → F.Dom (X.sub U) → U ≤ X.full →
      s.l (X.sub U) = (s.l X).sub U) :
    s.replace.StrictSub where
  incl X U d _ _ := by
    rwₒ [s.replace_arr (by wt : X.incl U :ₒ X.sub U ⟶ X), sub,
      Link.arr_incl_of, tgt, s.replace_cut (show F.Dom X from d)]

theorem strictQuot [C.Coker] [D.Coker] [F.PP]
    (quot : ∀ X U, F.Dom X → F.Dom (X.quot U) → U ≤ X.full →
      s.l (X.quot U) = (s.l X).quot U) :
    s.replace.StrictQuot where
  proj X U d _ _ := by
    rwₒ [s.replace_arr (by wt : X.proj U :ₒ X ⟶ X.quot U), quot,
      Link.arr_proj_of, tgt, s.replace_cut (show F.Dom X from d)]

variable [C.Tensor] [D.Tensor]

theorem strictMul [F.Sym] (one : s.l 1 = 1)
    (mul : ∀ X Y, F.Dom X → F.Dom Y → s.l (X * Y) = s.l X * s.l Y) :
    s.replace.StrictMul where
  unit_one := by rw [replace_unit, one, Link.cmp_self, Link.tgt_one, id_one]
  split_id _ _ _ _ := by
    rwₒ [replace_split, mul, Link.cmp_self, Link.tgt_mul, tgt, tgt]

variable [C.Tag] [D.Tag]

theorem strictTag (tag : ∀ X r, F.Dom X → s.l (X.tag r) = (s.l X).tag r) :
    s.replace.StrictTag where
  enter X r _ := by
    rwₒ [s.replace_arr (by wt : X.enter r :ₒ X ⟶ X.tag r), tag, Link.arr_enter_of, tgt]

variable [C.Ab] [D.Ab] [F.PP] [F.Sym]

structure IsStrict : Prop where
  zero : s.l 0 = 0
  one : s.l 1 = 1
  plus : ∀ X Y, F.Dom X → F.Dom Y → s.l (X ⊞ Y) = s.l X ⊞ s.l Y
  mul : ∀ X Y, F.Dom X → F.Dom Y → s.l (X * Y) = s.l X * s.l Y
  tag : ∀ X r, F.Dom X → s.l (X.tag r) = (s.l X).tag r
  sub : ∀ X U, F.Dom X → F.Dom (X.sub U) → U ≤ X.full → s.l (X.sub U) = (s.l X).sub U
  quot : ∀ X U, F.Dom X → F.Dom (X.quot U) → U ≤ X.full → s.l (X.quot U) = (s.l X).quot U

theorem strict (h : s.IsStrict) : s.replace.Strict where
  toStrictAdd := s.strictAdd h.zero h.plus
  toStrictMul := s.strictMul h.one h.mul
  toStrictTag := s.strictTag h.tag
  toStrictSub := s.strictSub h.sub
  toStrictQuot := s.strictQuot h.quot

end Section

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
