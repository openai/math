module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Map constructor: copying fibers

Suppose objects of C are identified on the element level with objects
of D; images of cuts are cuts; and pairing corresponds across split isos
in D. Derive a reflecting PP map `F`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob

structure ElCopy (C D : Sheet) where
  ob : C.Ob → D.Ob
  el : C.Ob → C.El →+ D.El
  split : C.Ob → C.Ob → D.Arr
  el_mem {X x} : x ∈ Ob.full X → el X x ∈ (ob X).full
  inj {X x y} : x ∈ Ob.full X → y ∈ X.full → el X x = el X y → x = y
  surj {X y} : y ∈ (ob X).full → ∃ x ∈ X.full, el X x = y
  adm {X U} : U ≤ Ob.full X → D.adm (U.sg.map (el X))
  on_split (X Y) : split X Y :ₒ ob (X ⊞ Y) ⟶ ob X ⊞ ob Y
  iso_split (X Y) : (split X Y).Iso
  zip {X Y x y} : x ∈ Ob.full X → y ∈ Ob.full Y →
    split X Y (el (X ⊞ Y) (X.zip Y x y)) = (ob X).zip (ob Y) (el X x) (el Y y)

namespace ElCopy
variable {C D : Sheet} (r : ElCopy C D)
  {X Y : C.Ob} {U V : C.Cut} {x : C.El} {y : D.El}

def piece (X : C.Ob) (U : C.Cut) : D.Cut :=
  ⟨_, r.adm (inf_le_right (a := U) (b := X.full))⟩

theorem sg_piece (hu : U ≤ X.full) :
    (r.piece X U).sg = U.sg.map (r.el X) :=
  (congrArg (fun V => (Cut.sg V).map (r.el X)) (inf_of_le_left hu))

theorem mem_piece (hu : U ≤ X.full) :
    y ∈ r.piece X U ↔ ∃ x ∈ U, r.el X x = y := by
  change y ∈ (r.piece X U).sg ↔ _
  rw [r.sg_piece hu]
  rfl

theorem el_mem_piece (hx : x ∈ X.full) :
    r.el X x ∈ r.piece X U ↔ x ∈ U := by
  refine ⟨?_, fun h => ⟨x,⟨h,hx⟩,rfl⟩⟩
  rintro ⟨x', ⟨h₁,h₂⟩, e⟩
  exact r.inj h₂ hx e ▸ h₁

theorem piece_le (X U) : r.piece X U ≤ (r.ob X).full := by
  rintro _ ⟨x,hx,rfl⟩
  exact r.el_mem hx.2

theorem piece_bot (X) : r.piece X ⊥ = ⊥ :=
  Cut.sg_injective ((r.sg_piece (X := X) bot_le).trans (AddSubgroup.map_bot _))

def cut : C.Cut → D.Cut := Cut.extend r.piece

theorem cut_piece (hu : U ≤ X.full) :
    r.cut U = r.piece X U :=
  Cut.extend_single _ r.piece_bot hu

theorem cut_le (hu : U ≤ X.full) : r.cut U ≤ (r.ob X).full := by
  rw [r.cut_piece hu]; exact r.piece_le ..

theorem mem_cut (hu : U ≤ X.full) :
    y ∈ r.cut U ↔ ∃ x ∈ U, r.el X x = y := by
  rw [r.cut_piece hu, r.mem_piece hu]

theorem el_mem_cut (hu : U ≤ X.full) (hx : x ∈ X.full) :
    r.el X x ∈ r.cut U ↔ x ∈ U := by rw [r.cut_piece hu, r.el_mem_piece hx]

theorem cut_ext {P Q : D.Cut} (hp : P ≤ (r.ob X).full) (hq : Q ≤ (r.ob X).full)
    (h : ∀ x ∈ X.full, r.el X x ∈ P ↔ r.el X x ∈ Q) : P = Q := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := r.surj (hp hy)
    exact (h x hx).mp hy
  · intro hy
    obtain ⟨x,hx,rfl⟩ := r.surj (hq hy)
    exact (h x hx).mpr hy

theorem exists_arr {f : C.Arr} (hf : f :ₒ X ⟶ Y) :
    ∃ g, (g :ₒ r.ob X ⟶ r.ob Y) ∧ ∀ x ∈ X.full, g (r.el X x) = r.el Y (f x) := by
  let P := (r.split X Y).map (r.cut f.graph)
  have hP {x y} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
      (r.ob X).zip (r.ob Y) (r.el X x) (r.el Y y) ∈ P ↔ f x = y := by
    have hz : r.el (X ⊞ Y) (X.zip Y x y) ∈ (r.split X Y).src.full := by
      rw [(r.on_split X Y).src]; exact r.el_mem (zip_mem ..)
    rw [← r.zip hx hy, (r.iso_split X Y).mono.apply_mem_map_iff hz,
        r.el_mem_cut hf.graph_le_full (zip_mem ..), hf.zip_mem_graph hy]

  have hle : P ≤ (r.ob X ⊞ r.ob Y).full := by
    rw [← (r.on_split X Y).tgt]
    exact map_le_full ..
  obtain ⟨g,hg,eg⟩ := Ob.exists_arr _ _ hle (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := r.surj hz
    have hfx := hf.apply_mem x
    refine ⟨r.el Y (f x), ⟨r.el_mem hfx, (hP hx hfx).mpr rfl⟩, ?_⟩
    rintro z ⟨hz,he⟩
    obtain ⟨y,hy,rfl⟩ := r.surj hz
    rw [(hP hx hy).mp he])
  refine ⟨g,hg, fun x hx => ?_⟩
  have hfx := hf.apply_mem x
  rw [← hg.zip_mem_graph (r.el_mem hfx), eg, hP hx hfx]

def arr (f : C.Arr) : D.Arr := (r.exists_arr f.on_self).choose

theorem arr_on {f : C.Arr} (hf : f :ₒ X ⟶ Y) :
    r.arr f :ₒ r.ob X ⟶ r.ob Y := by
  rw [← hf.src, ← hf.tgt]
  exact (r.exists_arr f.on_self).choose_spec.1

@[wt] theorem src_arr (f) : (r.arr f).src = r.ob f.src := (r.arr_on f.on_self).src
@[wt] theorem tgt_arr (f) : (r.arr f).tgt = r.ob f.tgt := (r.arr_on f.on_self).tgt

theorem arr_el {f : C.Arr} (hf : f :ₒ X ⟶ Y) (hx : x ∈ X.full) :
    r.arr f (r.el X x) = r.el Y (f x) := by
  rcases hf with ⟨rfl,rfl⟩
  exact (r.exists_arr f.on_self).choose_spec.2 _ hx

theorem arr_eq {f : C.Arr} (hf : f :ₒ X ⟶ Y) {g : D.Arr}
    (hg : g :ₒ r.ob X ⟶ r.ob Y)
    (h : ∀ x ∈ X.full, g (r.el X x) = r.el Y (f x)) : r.arr f = g := by
  refine (r.arr_on hf).ext hg fun y hy => ?_
  obtain ⟨x,hx,rfl⟩ := r.surj hy
  rw [r.arr_el hf hx, h x hx]

def F : C.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := r.ob
  arr := r.arr
  src_arr := r.src_arr
  tgt_arr := r.tgt_arr
  arr_id' X _ := by
    refine r.arr_eq (X := X) (Y := X) (by wt) (by wt) fun x hx => ?_
    rw [id_apply hx, id_apply (r.el_mem hx)]
  arr_add' f g hp _ _ := by
    refine r.arr_eq (X := g.src) (Y := g.tgt) (by wt) (by wt) fun x hx => ?_
    rwₒ [add_apply, r.arr_el hp hx, r.arr_el g.on_self hx, add_apply, map_add]

  arr_comp' g f mid _ _ _ := by
    have hf : f :ₒ f.src ⟶ g.src := by wt
    refine r.arr_eq (X := f.src) (Y := g.tgt) (by wt) (by wt) fun x hx => ?_
    rw [comp_apply, r.arr_el hf hx, r.arr_el g.on_self (hf.apply_mem _), comp_apply]

instance : r.F.Total where all _ := trivial

theorem cut_sup (U V) : r.cut (U ⊔ V) = r.cut U ⊔ r.cut V := by
  refine Cut.extend_sup _ r.piece_bot (fun X U V hu hv => Cut.sg_injective ?_) _ _
  rw [r.sg_piece (sup_le hu hv)]
  change (U.sg ⊔ V.sg).map (r.el X) = (r.piece X U).sg ⊔ (r.piece X V).sg
  rw [r.sg_piece hu, r.sg_piece hv, AddSubgroup.map_sup]

theorem cut_inf (hu : U ≤ X.full) (hv : V ≤ X.full) :
    r.cut (U ⊓ V) = r.cut U ⊓ r.cut V := by
  have h := (inf_le_left (b := V)).trans hu
  refine r.cut_ext (r.cut_le h) (inf_le_left.trans (r.cut_le hu)) fun x hx => ?_
  rw [r.el_mem_cut h hx, Cut.mem_inf, Cut.mem_inf,
      r.el_mem_cut hu hx, r.el_mem_cut hv hx]

theorem cut_map (f : C.Arr) (hu : U ≤ f.src.full) :
    r.cut (f.map U) = (r.arr f).map (r.cut U) := by
  ext y
  rw [r.mem_cut (map_le_full f U)]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_, (r.el_mem_cut hu (hu hx)).mpr hx, r.arr_el f.on_self (hu hx)⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (r.mem_cut hu).mp hz
    exact ⟨_, f.mem_map_of_mem hx, (r.arr_el f.on_self (hu hx)).symm⟩

theorem cut_comap (f : C.Arr) (hu : U ≤ f.tgt.full) :
    r.cut (f.comap U) = (r.arr f).comap (r.cut U) := by
  refine r.cut_ext (r.cut_le (comap_le_full f U)) (by wt) fun x hx => ?_
  rw [r.el_mem_cut (comap_le_full f U) hx, mem_comap, mem_comap, r.src_arr,
      r.arr_el f.on_self hx, r.el_mem_cut hu (apply_mem ..),
      and_iff_right hx, and_iff_right (r.el_mem hx)]

instance : r.F.PP where
  cut := r.cut
  bot := Cut.extend_bot _
  sup := r.cut_sup
  full _ _ := le_antisymm (r.cut_le le_rfl)
    (fun _ hy => (r.mem_cut le_rfl).mpr (r.surj hy))
  inf _ _ _ _ := r.cut_inf
  map f _ _ _ := r.cut_map f
  comap f _ _ _ := r.cut_comap f

instance : r.F.Reflects where
  le_of := by
    intro X d U V hu hv h x hx
    exact
      (r.el_mem_cut hv (hu hx)).mp (h ((r.el_mem_cut hu (hu hx)).mpr hx))

theorem embeds (h : ∀ X V, V ≤ (r.ob X).full →
    ∃ U, U ≤ X.full ∧ ∀ x ∈ X.full, x ∈ U ↔ r.el X x ∈ V) :
    r.F.Embeds where
  cut_surj X _ V hv := by
    obtain ⟨U,hu,e⟩ := h X V hv
    exact ⟨U,hu, r.cut_ext (r.cut_le hu) hv fun x hx =>
      (r.el_mem_cut hu hx).trans (e x hx)⟩

theorem F_fst (X Y) :
    r.F.arr (X.fst Y) = (r.ob X).fst (r.ob Y) ⊚ r.split X Y := by
  have := r.on_split X Y
  refine r.arr_eq (X := X ⊞ Y) (Y := X) (by wt) (by wt) fun z hz => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hz
  rw [comp_apply, r.zip hx hy, fst_zip, fst_zip, id_apply hx, id_apply (r.el_mem hx)]

theorem F_snd (X Y) :
    r.F.arr (X.snd Y) = (r.ob X).snd (r.ob Y) ⊚ r.split X Y := by
  have := r.on_split X Y
  refine r.arr_eq (X := X ⊞ Y) (Y := Y) (by wt) (by wt) fun z hz => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hz
  rw [comp_apply, r.zip hx hy, snd_zip, snd_zip, id_apply hy, id_apply (r.el_mem hy)]

theorem strictAdd (h₀ : r.ob 0 = 0)
    (hs : ∀ X Y, r.split X Y = (r.ob X ⊞ r.ob Y).id) :
    r.F.StrictAdd where
  zero := h₀
  fst X Y _ _ := by rw [F_fst, hs, comp_id (by wt)]; rfl
  snd X Y _ _ := by rw [F_snd, hs, comp_id (by wt)]; rfl

theorem F_arr_el {f : C.Arr} (hf : f :ₒ X ⟶ Y) (hx : x ∈ X.full) :
    r.F.arr f (r.el X x) = r.el Y (f x) := r.arr_el hf hx

theorem F_mem_cut (hu : U ≤ X.full) :
    y ∈ r.F.cut U ↔ ∃ x ∈ U, r.el X x = y := r.mem_cut hu

end ElCopy
end OAI.NumberTheory.BSD.RADCOM.Sheet
