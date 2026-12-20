module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.RackAPI
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Map

/-!
# Pointwise functors between racks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Rack
open Ob Arr

variable {C D : Sheet} [C.Ab] [D.Ab] {N : Net} {P : C.Table N → Prop} {Q : D.Table N → Prop}
    (R : Rack P) (S : Rack Q) (F : C.Map D)

/-- Pointwise application of F has values in S. -/
def Allows (_ : Rack Q) (F : C.Map D) : Prop :=
  ∀ X, Q (F.table (R.table X))

namespace Allows

variable {R S F} (h : R.Allows S F)
include h

def ob (_ : R.Allows S F) (X : R.cat.Ob) : S.cat.Ob :=
  S.liftOb (F.table (R.table X))

theorem table_ob (X : R.cat.Ob) :
    S.table (ob h X) = F.table (R.table X) :=
  S.table_liftOb (h X)

def arr (f : R.cat.Arr) : S.cat.Arr :=
  S.liftArr (ob h f.src) (ob h f.tgt) fun i => F.arr (R.raw f i)

@[local wt] theorem src (f : R.cat.Arr) :
    (arr h f).src = ob h f.src := S.src_liftArr ..

@[local wt] theorem tgt (f : R.cat.Arr) :
    (arr h f).tgt = ob h f.tgt := S.tgt_liftArr ..

variable [F.Total]

omit [F.Total] in
theorem pt_ob (X : R.cat.Ob) (i) : (S.pt i).ob (h.ob X) = F.ob ((R.pt i).ob X) :=
  congrArg (fun T => T.obj i) (h.table_ob X)

theorem pt_arr (f : R.cat.Arr) (i) : (S.pt i).arr (h.arr f) = F.arr ((R.pt i).arr f) :=
  S.arr_liftArr (f := fun i => F.arr (R.raw f i)) (by
    rw [table_ob, table_ob]; exact (R.isHom_raw f).map F (R.valid _) (R.valid _)) i

def map : R.cat.Map S.cat where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := h.ob
  arr := h.arr
  src_arr := h.src
  tgt_arr := h.tgt
  arr_id' X _ := S.faithful (by wt) fun i => by
    rwₒ [pt_arr, Map.arr_id, Map.arr_id, Map.arr_id, pt_ob]
  arr_add' f g p _ _ := S.faithful (by wt) fun i => by
    rwₒ [Map.arr_add, pt_arr, pt_arr, pt_arr, Map.arr_add, Map.arr_add]
  arr_comp' g f m _ _ _ := S.faithful (by wt) fun i => by
    rwₒ [Map.arr_comp, pt_arr, pt_arr, pt_arr, Map.arr_comp, Map.arr_comp]

instance : h.map.Total := ⟨fun _ => trivial⟩

theorem table_map (X : R.cat.Ob) :
    S.table (h.map.ob X) = F.table (R.table X) := h.table_ob X

theorem pt_map_ob (X : R.cat.Ob) (i) :
    (S.pt i).ob (h.map.ob X) = F.ob ((R.pt i).ob X) := h.pt_ob X i

theorem pt_map_arr (f : R.cat.Arr) (i) :
    (S.pt i).arr (h.map.arr f) = F.arr ((R.pt i).arr f) := h.pt_arr f i

theorem plus [F.StrictAdd] (X Y : R.cat.Ob) :
    h.map.ob (X ⊞ Y) = h.map.ob X ⊞ h.map.ob Y := by
  apply S.table_injective
  rw [table_plus, table_map, table_map, table_map, table_plus, F.table_plus]

attribute [local wt] plus

instance [F.StrictAdd] : h.map.StrictAdd where
  zero := S.table_injective (by rw [table_map, R.table_zero, S.table_zero, F.table_zero])
  fst X Y _ _ := S.faithful (by wt) fun i => by
    rwₒ [pt_map_arr, Map.arr_fst, Map.arr_fst, Map.arr_fst, pt_map_ob, pt_map_ob]
  snd X Y _ _ := S.faithful (by wt) fun i => by
    rwₒ [pt_map_arr, Map.arr_snd, Map.arr_snd, Map.arr_snd, pt_map_ob, pt_map_ob]

def piece (X : R.cat.Ob) (U : R.cat.Cut) : S.cat.Cut :=
  (h.map.arr (X.incl U)).im

@[local wt] theorem piece_le (X : R.cat.Ob) (U : R.cat.Cut) :
    h.piece X U ≤ (h.map.ob X).full := by unfold piece; wt

variable [F.PP]

theorem pt_piece {X : R.cat.Ob} {U} (hu : U ≤ X.full) (i) :
    (S.pt i).cut (h.piece X U) = F.cut ((R.pt i).cut U) := by
  rwₒ [piece, Map.cut_im, pt_map_arr, ← Map.cut_im, ← Map.cut_im, im_incl hu]

def data : h.map.PPData where
  cut := h.piece
  bot _ := S.ext_cut (h.piece_le ..) bot_le fun i => by
    rwₒ [h.pt_piece bot_le, Map.cut_bot, Map.cut_bot, Map.cut_bot]
  full _ := S.ext_cut (h.piece_le ..) le_rfl fun i => by
    rwₒ [h.pt_piece le_rfl, Map.cut_full, Map.cut_full, Map.cut_full, pt_map_ob]
  sup _ _ _ := S.ext_cut (h.piece_le ..) (by wt) fun i => by
    rwₒ [Map.cut_sup, pt_piece, pt_piece, pt_piece, Map.cut_sup, Map.cut_sup]
  inf {X _ _} _ _ _ := S.ext_cut (h.piece_le ..) (by wt) fun i => by
    rwₒ [(S.pt i).cut_inf ((S.pt i).dom_all (h.map.ob X)), pt_piece, pt_piece, pt_piece,
         (R.pt i).cut_inf ((R.pt i).dom_all X), F.cut_inf (F.dom_all ((R.pt i).ob X))]
  map _ _ _ := S.ext_cut (h.piece_le ..) (by wt) fun i => by
    rwₒ [Map.cut_map, pt_piece, pt_piece, pt_map_arr, Map.cut_map, Map.cut_map]
  comap _ _ _ := S.ext_cut (h.piece_le ..) (by wt) fun i => by
    rwₒ [Map.cut_comap, pt_piece, pt_piece, pt_map_arr, Map.cut_comap, Map.cut_comap]

instance : h.map.PP := h.data.pp

theorem pt_map_cut (U : R.cat.Cut) (i) :
    (S.pt i).cut (h.map.cut U) = F.cut ((R.pt i).cut U) := by
  induction U using Cut.induction_sup with
  | single X U hu =>
    have he : h.map.cut U = h.piece X U := h.data.cut_eq (by wt) hu
    rw [he, h.pt_piece hu]
  | sup _ _ p q =>
    rw [Map.cut_sup, Map.cut_sup, p, q, Map.cut_sup, Map.cut_sup]

theorem sub [F.StrictSub] {X : R.cat.Ob} {U} (hu : U ≤ X.full) :
    h.map.ob (X.sub U) = (h.map.ob X).sub (h.map.cut U) := by
  apply S.table_injective
  rw [table_map, R.table_sub hu, F.table_sub (R.valid _) (R.isCut hu),
      S.table_sub (h.map.cut_le_full (by wt) hu), table_map]
  rw [show S.slice (h.map.cut U) = fun i => F.cut (R.slice U i) from funext (h.pt_map_cut U)]

instance [F.StrictSub] : h.map.StrictSub where
  incl X U _ _ hu := by
    have := h.sub hu
    refine S.faithful (by wt) fun i => ?_
    rwₒ [pt_map_arr, Map.StrictSub.incl X U ((R.pt i).dom_all _),
      Map.StrictSub.incl _ _ (F.dom_all _),
      Map.StrictSub.incl _ _ ((S.pt i).dom_all _), pt_map_ob, pt_map_cut]

theorem quot [F.StrictQuot] {X : R.cat.Ob} {U} (hu : U ≤ X.full) :
    h.map.ob (X.quot U) = (h.map.ob X).quot (h.map.cut U) := by
  apply S.table_injective
  rw [table_map, R.table_quot hu, F.table_quot (R.valid _) (R.isCut hu),
      S.table_quot (h.map.cut_le_full (by wt) hu), table_map]
  rw [show S.slice (h.map.cut U) = fun i => F.cut (R.slice U i) from funext (h.pt_map_cut U)]

instance [F.StrictQuot] : h.map.StrictQuot where
  proj X U _ _ hu := by
    have := h.quot hu
    refine S.faithful (by wt) fun i => ?_
    rwₒ [pt_map_arr, Map.StrictQuot.proj X U ((R.pt i).dom_all _),
      Map.StrictQuot.proj _ _ (F.dom_all _),
      Map.StrictQuot.proj _ _ ((S.pt i).dom_all _), pt_map_ob, pt_map_cut]

omit [F.PP] in
instance [F.Faithful] : h.map.Faithful where
  inj p _ _ e := R.faithful p fun i => by
    apply Map.Faithful.inj (by wt) (F.dom_all _) (by wt)
    rw [← pt_map_arr h, ← pt_map_arr h, e]

omit [F.PP] in
instance [F.Full] [F.Faithful] : h.map.Full where
  surj X Y _ _ g hg := by
    have h0 := S.isHom_raw_of_on hg
    rw [table_map, table_map] at h0
    obtain ⟨f, hf, e⟩ := F.exists_isHom (R.valid X) (R.valid Y) h0
    obtain ⟨k, hk, e'⟩ := R.full hf
    exact ⟨k, hk, S.faithful (by wt) fun i => by rw [pt_map_arr, e', e, raw_apply]⟩

end Allows
end OAI.NumberTheory.BSD.RADCOM.Sheet.Rack
