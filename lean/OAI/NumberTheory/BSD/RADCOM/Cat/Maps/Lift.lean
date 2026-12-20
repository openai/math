module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Transfer

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr
variable {C D E : Sheet}

structure LiftData (F : C.Map E) (J : D.Map E) where
  l : C.Ob → J.Link
  tgt {X} : F.Dom X → (l X).tgt = F.ob X

namespace LiftData

variable {F : C.Map E} {J : D.Map E} (s : F.LiftData J)
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

def ofExists (h : ∀ X, F.Dom X → ∃ l : J.Link, l.tgt = F.ob X) :
    F.LiftData J where
  l X := J.liftLink (F.ob X)
  tgt d := J.tgt_liftLink_of_exists (h _ d)

attribute [wt] tgt

def arr (f : C.Arr) : D.Arr :=
  (s.l f.src).liftArr (s.l f.tgt) (F.arr f)

@[wt] theorem src_arr (f : C.Arr) : (s.arr f).src = (s.l f.src).src := by unfold arr; wt
@[wt] theorem tgt_arr (f : C.Arr) : (s.arr f).tgt = (s.l f.tgt).src := by unfold arr; wt

private theorem l_arr_aux [J.Full] (t : f :ₒ X ⟶ Y) (d : F.Dom X) (e : F.Dom Y) :
    (s.l X).arr (s.l Y) (s.arr f) = F.arr f := by
  rwₒ [arr, t.src, t.tgt, Link.arr_liftArr]

variable [J.Full] [J.Faithful]

section
omit [J.Full] [J.Faithful]

private def ob (X) := (s.l X).src

@[local wt] private theorem src_l_aux (X) : (s.l X).src = s.ob X := rfl

def lift : C.Map D where
  Dom := F.Dom
  dom_zero := F.dom_zero
  dom_plus := F.dom_plus
  dom_iso := F.dom_iso
  ob X := (s.l X).src
  arr := s.arr
  src_arr := s.src_arr
  tgt_arr := s.tgt_arr
  arr_id' X _ := by
    rwₒ [← (s.l X).arr_inj (s.l X), l_arr_aux, Link.arr_id, F.arr_id, tgt]
  arr_add' f _ _ _ _ := by
    rwₒ [← (s.l f.src).arr_inj (s.l f.tgt), Link.arr_add,
      l_arr_aux, l_arr_aux, l_arr_aux, F.arr_add]
  arr_comp' g f _ _ _ _ := by
    rwₒ [← (s.l f.src).arr_inj (s.l g.tgt), Link.arr_comp _ (s.l f.tgt),
      l_arr_aux, l_arr_aux, l_arr_aux, F.arr_comp]

end

@[simp, wt] theorem dom_lift (X) : s.lift.Dom X ↔ F.Dom X := Iff.rfl
@[wt] theorem src_l (X) : (s.l X).src = s.lift.ob X := rfl
@[wt] theorem dom_lift_ob (X) : J.Dom (s.lift.ob X) := (s.l X).dom

theorem dom_comp (X) : (J.comp s.lift).Dom X ↔ F.Dom X :=
  ⟨fun d => d.1, fun d => ⟨d, by wt⟩⟩

theorem l_arr (t : f :ₒ X ⟶ Y) (d : F.Dom X) (e : F.Dom Y) :
    (s.l X).arr (s.l Y) (s.lift.arr f) = F.arr f := s.l_arr_aux t d e

/-- Canonical comparison. -/
def compare : (J.comp s.lift).Trans F :=
  Trans.ofApp (fun _ d => d.1) (fun X => (s.l X).iso) (by intros; wt)
    (fun f d e => by rwₒ [← s.l_arr f.on_self d.1 e.1, Link.arr_iso, comp_arr])

theorem compare_app (d : F.Dom X) : s.compare.app X = (s.l X).iso := by
  rwₒ [compare, Trans.ofApp_app]

theorem isIso_compare : s.compare.IsIso := by
  intro X d
  rwₒ [compare_app]
  wt

instance [F.Total] : s.lift.Total := ⟨fun _ => by wt⟩

instance [F.ClosedSub] : s.lift.ClosedSub := ⟨fun m d => F.dom_mono m d⟩
instance [F.ClosedQuot] : s.lift.ClosedQuot := ⟨fun m d => F.dom_epi m d⟩

instance [F.Faithful] : s.lift.Faithful :=
  faithful_of_comp _ J (by intros; wt) s.isIso_compare.faithful

instance [F.Full] : s.lift.Full :=
  full_of_comp _ J (by intros; wt) s.isIso_compare.full

instance [J.Total] [F.EssSurj] : s.lift.EssSurj :=
  essSurj_of_comp _ J (s.isIso_compare.essSurj (by intros; wt))

section
variable [J.PP]

instance [J.Reflects] [F.ExactOn] : s.lift.ExactOn :=
  exactOn_of_comp _ J (by intros; wt) s.isIso_compare.exactOn

instance [J.Reflects] [F.MidExact] : s.lift.MidExact :=
  midExact_of_comp _ J (by intros; wt) s.isIso_compare.midExact

variable [J.Embeds] [F.PP]

def ppData : s.lift.PPData where
  cut X U := (s.l X).liftCut (F.cut U)
  bot {X} _ := by
    rwₒ [← (s.l X).cut_inj, Link.cut_liftCut, cut_bot, Link.cut_bot]
  full {X} _ := by
    rwₒ [← (s.l X).cut_inj, Link.cut_liftCut, cut_full, Link.cut_full_of, tgt]
  sup {X _ _} _ _ _ := by
    rwₒ [← (s.l X).cut_inj, Link.cut_liftCut, Link.cut_sup, Link.cut_liftCut,
      Link.cut_liftCut, cut_sup]
  inf {X _ _} _ _ _ := by
    rwₒ [← (s.l X).cut_inj, Link.cut_liftCut, Link.cut_inf, Link.cut_liftCut,
      Link.cut_liftCut, F.cut_inf (X := X)]
  map {f _} _ _ _ := by
    rwₒ [← (s.l f.tgt).cut_inj, Link.cut_liftCut, Link.cut_map (s.l f.src),
      Link.cut_liftCut, l_arr, cut_map]
  comap {f _} _ _ _ := by
    rwₒ [← (s.l f.src).cut_inj, Link.cut_liftCut, Link.cut_comap _ (s.l f.tgt),
      Link.cut_liftCut, l_arr, cut_comap]

instance : s.lift.PP := s.ppData.pp

theorem l_cut (d : F.Dom X) (u : U ≤ X.full) :
    (s.l X).cut (s.lift.cut U) = F.cut U := by
  have e : s.lift.cut U = (s.l X).liftCut (F.cut U) := s.ppData.cut_eq d u
  rwₒ [e, Link.cut_liftCut]

theorem respects_compare : s.compare.Respects := by
  intro X d U u
  rwₒ [compare_app, comp_cut, ← Link.cut_eq, l_cut]

instance [F.Reflects] : s.lift.Reflects :=
  reflects_of_comp _ J (by intros; wt) (s.isIso_compare.reflects s.respects_compare)

instance [F.CutSurj] : s.lift.CutSurj :=
  cutSurj_of_comp _ J (by intros; wt) (s.isIso_compare.cutSurj s.respects_compare)

instance [F.Embeds] : s.lift.Embeds where
instance [J.Total] [F.IsEquiv] : s.lift.IsEquiv where

end

variable [C.Tensor] [D.Tensor] [E.Tensor] [J.Sym] [F.Sym]

def unit : D.Arr :=
  (s.l 1).liftArr 1 F.unit

def split (X Y : C.Ob) : D.Arr :=
  (s.l (X * Y)).liftArr (s.l X * s.l Y) (F.split X Y)

@[local wt] private theorem src_unit : s.unit.src = s.lift.ob 1 := by unfold unit; wt
omit [J.Full] [J.Faithful] in
@[local wt] private theorem tgt_unit : s.unit.tgt = 1 := by unfold unit; wt
@[local wt] private theorem src_split (X Y) : (s.split X Y).src = s.lift.ob (X * Y) := by
  unfold split
  wt
@[local wt] private theorem tgt_split (X Y) :
    (s.split X Y).tgt = s.lift.ob X * s.lift.ob Y := by unfold split; wt

omit [J.Faithful] in
private theorem l_unit_aux : (s.l 1).arr 1 s.unit = F.unit := by
  rwₒ [unit, Link.arr_liftArr]

omit [J.Faithful] in
private theorem l_split_aux (d : F.Dom X) (e : F.Dom Y) :
    (s.l (X * Y)).arr (s.l X * s.l Y) (s.split X Y) = F.split X Y := by
  rwₒ [split, Link.arr_liftArr]

omit [C.Tensor] [D.Tensor] [E.Tensor] [J.Sym] [F.Sym] in
private theorem l_id (d : F.Dom X) :
    (s.l X).arr (s.l X) (s.lift.ob X).id = (F.ob X).id := by
  rwₒ [Link.arr_id_of, tgt]

instance : s.lift.Sym where
  dom_one := by wt
  dom_mul _ _ := by wt
  unit := s.unit
  split := s.split
  unit_on := by wt
  split_on _ _ := by wt
  unit_iso := by
    rwₒ [← (s.l 1).iso_arr_iff_full 1, l_unit_aux]
    wt
  split_iso X Y _ _ := by
    rwₒ [← (s.l (X * Y)).iso_arr_iff_full (s.l X * s.l Y), l_split_aux]
    wt
  split_one_mul X _ := by
    rwₒ [← (s.l (1 * X)).arr_inj (1 * s.l X),
      Link.arr_comp _ (s.l 1 * s.l X), Link.arr_mul,
      l_split_aux, l_unit_aux, l_id, F.split_one_mul,
      one_mul, one_mul, l_id]
  split_mul_one X _ := by
    rwₒ [← (s.l (X * 1)).arr_inj (s.l X * 1),
      Link.arr_comp _ (s.l X * s.l 1), Link.arr_mul,
      l_split_aux, l_unit_aux, l_id, F.split_mul_one,
      mul_one, mul_one, l_id]
  split_assoc X Y Z _ _ _ := by
    rwₒ [← (s.l (X * Y * Z)).arr_inj (s.l X * s.l Y * s.l Z),
      Link.arr_comp _ (s.l (X * Y) * s.l Z), Link.arr_mul,
      l_split_aux, l_split_aux, l_id,
      mul_assoc, mul_assoc,
      Link.arr_comp _ (s.l X * s.l (Y * Z)), Link.arr_mul,
      l_split_aux, l_split_aux, l_id,
      F.split_assoc]
  natural f g _ _ _ _ := by
    rwₒ [← (s.l (f.src * g.src)).arr_inj (s.l f.tgt * s.l g.tgt),
      Link.arr_comp _ (s.l f.src * s.l g.src), Link.arr_mul,
      l_arr, l_arr, l_split_aux,
      Link.arr_comp _ (s.l (f.tgt * g.tgt)), l_split_aux, l_arr, F.split_nat]
  swap X Y _ _ := by
    rwₒ [← (s.l (X * Y)).arr_inj (s.l Y * s.l X),
      Link.arr_comp _ (s.l X * s.l Y), Link.arr_swap_of, tgt, tgt, l_split_aux,
      Link.arr_comp _ (s.l (Y * X)), l_split_aux, l_arr, F.split_swap]

theorem l_unit : (s.l 1).arr 1 s.lift.unit = F.unit := s.l_unit_aux
theorem l_split (d : F.Dom X) (e : F.Dom Y) :
    (s.l (X * Y)).arr (s.l X * s.l Y) (s.lift.split X Y) = F.split X Y :=
  s.l_split_aux d e

theorem monoidal_compare : s.compare.Monoidal where
  unit := by rwₒ [compare_app, comp_unit, ← s.l_unit, Link.arr_iso, Link.iso_one]
  split _ _ d e := by
    rwₒ [compare_app, compare_app, compare_app, comp_split,
      ← s.l_split d.1 e.1, Link.arr_iso, Link.iso_mul, comp_assoc,
      src_l, src_l]

instance [C.Rectangle] [D.Rectangle] [E.Rectangle] [J.PP] [J.Embeds] [J.Rect]
    [F.PP] [F.Rect] : s.lift.Rect :=
  rect_of_comp _ J (by intros; wt) (s.isIso_compare.rect s.respects_compare s.monoidal_compare)

end LiftData

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
