module
public import OAI.NumberTheory.BSD.RADCOM.Cat.ElCopy
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.RawAPI

/-!
# Reindexing a sheet on new object labels

Pull back a sheet along `ob : O → C.Ob` (not necessarily injective),
with specified choices for zero object and biproducts among the labels.
Provides a total PP embedding `F` into C.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob

structure Relabel (C : Sheet) (O : Type 1) where
  ob : O → C.Ob
  zero : O
  plus : O → O → O
  split : O → O → C.Arr
  full_zero : (ob zero).full = ⊥
  on_split (X Y) : split X Y :ₒ ob (plus X Y) ⟶ ob X ⊞ ob Y
  iso_split (X Y) : (split X Y).Iso

namespace Relabel
variable {C : Sheet} {O : Type 1} (r : Relabel C O)

@[wt] theorem src_split (X Y) : (r.split X Y).src = r.ob (r.plus X Y) :=
  (r.on_split X Y).src

@[wt] theorem tgt_split (X Y) : (r.split X Y).tgt = r.ob X ⊞ r.ob Y :=
  (r.on_split X Y).tgt

attribute [wt] iso_split

abbrev E (X : O) : Type 1 := (r.ob X).full.sg

def pair (X Y : O) : r.E X × r.E Y ≃+ r.E (r.plus X Y) where
  toFun z := ⟨(r.split X Y).inv ((r.ob X).zip (r.ob Y) z.1 z.2),
    show _ ∈ (r.ob (r.plus X Y)).full from by wt⟩
  invFun z := (⟨(r.ob X).fst (r.ob Y) (r.split X Y z), fst_mem ..⟩,
               ⟨(r.ob X).snd (r.ob Y) (r.split X Y z), snd_mem ..⟩)
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    change x ∈ (r.ob X).full at hx
    change y ∈ (r.ob Y).full at hy
    dsimp
    rwₒ [(r.iso_split X Y).apply_inv_apply]
    simp [id_apply hx, id_apply hy]
  right_inv z := by
    apply Subtype.ext
    dsimp
    have : z.val ∈ (r.ob (r.plus X Y)).full := z.2
    rwₒ [unzip, (r.iso_split X Y).inv_apply_apply]
  map_add' a b := by
    apply Subtype.ext
    change (r.split X Y).inv ((r.ob X).zip (r.ob Y)
      ((a.1 : C.El) + b.1) ((a.2 : C.El) + b.2)) = _
    rw [zip_add, map_add]
    rfl

def wire (X Y : O) : AddSubgroup (r.E X →+ r.E Y) where
  carrier := {a | ∃ f, (f :ₒ r.ob X ⟶ r.ob Y) ∧ ∀ x : r.E X, f x = (a x : C.El)}

  zero_mem' := ⟨(r.ob X).zero (r.ob Y), by wt, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f+g, by wt, fun x => ?_⟩
    rwₒ [add_apply, ef, eg]
    rfl
  neg_mem' := by
    rintro a ⟨f,hf,e⟩
    refine ⟨-f, by wt, fun x => ?_⟩
    rwₒ [neg_apply, e]
    rfl

def good {X : O} (P : AddSubgroup (r.E X)) : Prop :=
  ∃ U : C.Cut, U ≤ (r.ob X).full ∧ ∀ x : r.E X, x ∈ P ↔ (x : C.El) ∈ U

def raw : Builder.Raw O r.E where
  zero := r.zero
  plus := r.plus
  pair := r.pair
  wire := r.wire
  good := r.good
  zero_subsingleton := by
    have h (x : r.E r.zero) : (x : C.El) = 0 := by
      apply Cut.mem_bot.mp
      rw [← r.full_zero]
      exact x.2
    exact ⟨fun x y => Subtype.ext ((h x).trans (h y).symm)⟩
  wire_id X := ⟨(r.ob X).id, by wt, fun x => id_apply x.2⟩
  wire_comp := by
    rintro _ _ _ _ _ ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f ⊚ g, by wt, fun x => ?_⟩
    rw [comp_apply, eg, ef]
    rfl
  wire_fst X Y :=
    ⟨(r.ob X).fst (r.ob Y) ⊚ r.split X Y, by wt, fun _ => rfl⟩
  wire_snd X Y :=
    ⟨(r.ob X).snd (r.ob Y) ⊚ r.split X Y, by wt, fun _ => rfl⟩
  wire_inl X Y :=
    ⟨(r.split X Y).inv ⊚ (r.ob X).inl (r.ob Y), by wt, fun x => by
      change _ = (r.split X Y).inv ((r.ob X).zip (r.ob Y) x 0)
      rw [comp_apply, zip_zero_right]⟩
  wire_inr X Y :=
    ⟨(r.split X Y).inv ⊚ (r.ob X).inr (r.ob Y), by wt, fun y => by
      change _ = (r.split X Y).inv ((r.ob X).zip (r.ob Y) 0 y)
      rw [comp_apply, zip_zero_left]⟩
  good_top _ := ⟨_,le_rfl, fun x => ⟨fun _ => x.2, fun _ => trivial⟩⟩
  good_bot _ := ⟨⊥,bot_le, fun x => by
    rw [AddSubgroup.mem_bot, Cut.mem_bot, Subtype.ext_iff]
    rfl⟩
  good_inf := by
    rintro X P Q ⟨U,_,e⟩ ⟨V,_,e'⟩
    exact ⟨U ⊓ V, by wt, fun x => and_congr (e x) (e' x)⟩
  good_map := by
    rintro X Y a P ⟨f,hf,ef⟩ ⟨U,hu,e⟩
    refine ⟨f.map U, by wt, fun y => ?_⟩
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,(e x).mp hx,ef x⟩
    · rintro ⟨x,hx,eq⟩
      exact ⟨⟨x, hu hx⟩, (e _).mpr hx, Subtype.ext ((ef _).symm.trans eq)⟩
  good_comap := by
    rintro X Y a Q ⟨f,hf,ef⟩ ⟨V,_,e⟩
    refine ⟨f.comap V, by wt, fun x => ?_⟩
    rw [mem_comap, ef, hf.src, and_iff_right (show (x : C.El) ∈ (r.ob X).full from x.2)]
    exact e _

def sheet : Sheet := r.raw.sheet

def obj (X : O) : r.sheet.Ob := X
def lab (X : r.sheet.Ob) : O := X

@[simp] theorem obj_lab (X : r.sheet.Ob) : r.obj (r.lab X) = X := rfl
@[simp] theorem lab_obj (X : O) : r.lab (r.obj X) = X := rfl
theorem obj_zero : r.obj r.zero = 0 := rfl
theorem obj_plus (X Y) : r.obj (r.plus X Y) = r.obj X ⊞ r.obj Y := rfl
theorem lab_zero : r.lab 0 = r.zero := rfl
theorem lab_plus (X Y) : r.lab (X ⊞ Y) = r.plus (r.lab X) (r.lab Y) := rfl

def el (X : O) : r.sheet.El →+ C.El :=
  (r.ob X).full.sg.subtype.comp (r.raw.eval X)

theorem el_single (X : O) (x : r.E X) :
    r.el X (r.raw.single X x) = x :=
  congrArg Subtype.val (r.raw.eval_single ..)

theorem mem_of_eval (X : O) (U : r.sheet.Cut) {x : r.sheet.El}
    (hx : x ∈ (r.obj X).full) :
    r.raw.eval X x ∈ r.raw.piece X U ↔ x ∈ U := by
  rw [r.raw.mem_piece, r.raw.single_eval_of_mem (A := X) hx]


theorem adm_el (X : O) {U : r.sheet.Cut} (hu : U ≤ (r.obj X).full) :
    C.adm (U.sg.map (r.el X)) := by
  obtain ⟨V,hV,e⟩ := r.raw.piece_good X U
  suffices U.sg.map (r.el X) = V.sg by rw [this]; exact V.adm
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (e _).mp ((r.mem_of_eval X U (hu hx)).mpr hx)
  · intro hy
    let z : r.E X := ⟨y,hV hy⟩
    exact ⟨r.raw.single X z, (r.raw.mem_piece X U z).mp ((e z).mpr hy), r.el_single ..⟩

theorem exists_cut (X : O) (V : C.Cut) (hv : V ≤ (r.ob X).full) :
    ∃ U : r.sheet.Cut, U ≤ (r.obj X).full ∧
      ∀ x ∈ (r.obj X).full, x ∈ U ↔ r.el X x ∈ V := by
  let P := V.sg.comap (r.ob X).full.sg.subtype
  have h : r.raw.good (A := X) P := ⟨V,hv,fun _ => Iff.rfl⟩
  refine ⟨r.raw.cut P h, r.raw.cut_le h, fun x hx => ?_⟩
  exact (r.mem_of_eval X _ hx).symm.trans (by rw [r.raw.piece_cut]; rfl)

theorem el_zip (X Y : O) (x y : r.sheet.El) :
    r.split X Y (r.el (r.plus X Y) ((r.obj X).zip (r.obj Y) x y)) =
      (r.ob X).zip (r.ob Y) (r.el X x) (r.el Y y) := by
  have h : (r.obj X).zip (r.obj Y) x y =
      r.raw.single (r.plus X Y) (r.pair X Y (r.raw.eval X x, r.raw.eval Y y)) :=
    r.raw.obj_zip X Y x y
  rw [h, r.el_single]
  exact (r.iso_split X Y).apply_inv_apply (y := (r.ob X).zip (r.ob Y) ..) (by wt)

def copy : ElCopy r.sheet C where
  ob := r.ob
  el := r.el
  split := r.split
  el_mem {X x} _ := (r.raw.eval X x).2
  inj {X x y} hx hy e := by
    have h : r.raw.eval X x = r.raw.eval X y := Subtype.ext e
    exact (r.raw.single_eval_of_mem (A := X) hx).symm.trans
      ((congrArg (r.raw.single X) h).trans (r.raw.single_eval_of_mem (A := X) hy))
  surj {X y} hy :=
    ⟨r.raw.single X ⟨y,hy⟩, r.raw.single_mem .., r.el_single ..⟩
  adm hu := r.adm_el _ hu
  on_split := r.on_split
  iso_split := r.iso_split
  zip _ _ := r.el_zip ..

def F : r.sheet.Map C := r.copy.F

instance : r.F.Total := inferInstanceAs r.copy.F.Total
instance : r.F.PP := inferInstanceAs r.copy.F.PP
instance : r.F.Embeds := r.copy.embeds r.exists_cut

theorem F_ob (X : r.sheet.Ob) : r.F.ob X = r.ob (r.lab X) := rfl
theorem F_ob_obj (X : O) : r.F.ob (r.obj X) = r.ob X := rfl

theorem F_fst (X Y : r.sheet.Ob) :
    r.F.arr (X.fst Y) =
      (r.F.ob X).fst (r.F.ob Y) ⊚ r.split (r.lab X) (r.lab Y) :=
  r.copy.F_fst ..

theorem F_snd (X Y : r.sheet.Ob) :
    r.F.arr (X.snd Y) =
      (r.F.ob X).snd (r.F.ob Y) ⊚ r.split (r.lab X) (r.lab Y) :=
  r.copy.F_snd ..

theorem isEquiv
    (h : ∀ Y : C.Ob, ∃ (X : O) (f : C.Arr), (f :ₒ r.ob X ⟶ Y) ∧ f.Iso) :
    r.F.IsEquiv where
  ess_surj Y := by
    obtain ⟨X,f,hf,hi⟩ := h Y
    exact ⟨⟨r.obj X, Y, trivial, f, hf, hi⟩, rfl⟩

theorem isEquiv_of_surjective (h : Function.Surjective r.ob) :
    r.F.IsEquiv := by
  apply r.isEquiv
  intro Y
  obtain ⟨X,rfl⟩ := h Y
  exact ⟨X,(r.ob X).id, by wt, by wt⟩

theorem strictAdd (h₀ : r.ob r.zero = 0)
    (hs : ∀ X Y, r.split X Y = (r.ob X ⊞ r.ob Y).id) :
    r.F.StrictAdd :=
  r.copy.strictAdd h₀ hs

end Relabel
end OAI.NumberTheory.BSD.RADCOM.Sheet
