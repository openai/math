module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Structural arrows for plus

Swapping and associating a biproduct. We use right-associated tuples
unless otherwise indicated.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C : Sheet}

section
variable {X Y Z : C.Ob} {f g : C.Arr}

theorem Arr.ext_zip (hf : f :ₒ X ⊞ Y ⟶ Z) (hg : g :ₒ X ⊞ Y ⟶ Z)
    (he : ∀ x ∈ X.full, ∀ y ∈ Y.full, f (X.zip Y x y) = g (X.zip Y x y)) : f = g := by
  refine ext (by wt) (by wt) fun x => ?_
  rw [← apply_id hf.src x, ← apply_id hg.src x, ← zip_fst_snd]
  exact he _ (by wt) _ (by wt)

theorem Ob.zip_eq_zero_iff {x y} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip Y x y = 0 ↔ x = 0 ∧ y = 0 := by
  simpa [zip_zero_zero] using zip_eq_iff hx hy (X.full.zero_mem) (Y.full.zero_mem)

end

namespace Ob

variable (X Y Z : C.Ob)

@[simp, wt] theorem src_plusSwap : (X.plusSwap Y).src = X ⊞ Y := rfl
@[simp, wt] theorem tgt_plusSwap : (X.plusSwap Y).tgt = Y ⊞ X := rfl

@[simp] theorem fst_plusSwap : Y.fst X ⊚ X.plusSwap Y = X.snd Y :=
  fst_comp_pair rfl rfl

@[simp] theorem snd_plusSwap : Y.snd X ⊚ X.plusSwap Y = X.fst Y :=
  snd_comp_pair rfl rfl rfl

@[simp] theorem plusSwap_zip (x y : C.El) :
    X.plusSwap Y (X.zip Y x y) = Y.zip X y x := by
  simp [plusSwap, pair_apply]

@[simp] theorem plusSwap_inl : X.plusSwap Y ⊚ X.inl Y = Y.inr X := by
  refine Arr.ext rfl rfl fun x => ?_
  simpa [comp_apply] using X.plusSwap_zip Y x 0

@[simp] theorem plusSwap_inr : X.plusSwap Y ⊚ X.inr Y = Y.inl X := by
  refine Arr.ext rfl rfl fun y => ?_
  simpa [comp_apply] using X.plusSwap_zip Y 0 y

@[simp] theorem plusSwap_plusSwap : Y.plusSwap X ⊚ X.plusSwap Y = (X ⊞ Y).id := by
  refine Arr.ext_zip ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ?_
  intros
  rw [comp_apply, plusSwap_zip, plusSwap_zip, id_zip]

@[simp, wt] theorem iso_plusSwap : (X.plusSwap Y).Iso :=
  ⟨mono_of_left_inv (X.plusSwap_plusSwap Y), epi_of_right_inv (Y.plusSwap_plusSwap X)⟩

@[simp] theorem inv_plusSwap : (X.plusSwap Y).inv = Y.plusSwap X :=
  (X.iso_plusSwap Y).inv_eq_of_right rfl (Y.plusSwap_plusSwap X)

@[simp] theorem map_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).map (X.box Y U V) = Y.box X V U := by
  simp only [box, map_sup, ← map_comp, plusSwap_inl, plusSwap_inr]
  exact sup_comm ..

@[simp] theorem comap_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).comap (Y.box X V U) = X.box Y U V := by
  rw [← (iso_plusSwap ..).map_inv, inv_plusSwap, map_plusSwap_box]

@[simp, wt] theorem src_plusAssoc : (X.plusAssoc Y Z).src = (X ⊞ Y) ⊞ Z := rfl
@[simp, wt] theorem tgt_plusAssoc : (X.plusAssoc Y Z).tgt = X ⊞ Y ⊞ Z := rfl

@[simp] theorem plusAssoc_zip (x y z : C.El) :
    X.plusAssoc Y Z ((X ⊞ Y).zip Z (X.zip Y x y) z) =
      X.zip (Y ⊞ Z) x (Y.zip Z y z) := by
  simp [plusAssoc, pair_apply]

@[simp, wt] theorem iso_plusAssoc : (X.plusAssoc Y Z).Iso := by
  constructor
  · rw [mono_iff, src_plusAssoc]
    intro a ha e
    obtain ⟨b,hb,z,hz,rfl⟩ := exists_zip ha
    obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hb
    rw [plusAssoc_zip, zip_eq_zero_iff hx (zip_mem ..), zip_eq_zero_iff hy hz] at e
    rw [e.1, e.2.1, e.2.2, zip_zero_zero, zip_zero_zero]
  · rw [epi_iff, src_plusAssoc, tgt_plusAssoc]
    intro a ha
    obtain ⟨x,-,b,hb,rfl⟩ := exists_zip ha
    obtain ⟨y,-,z,-,rfl⟩ := exists_zip hb
    exact ⟨_, zip_mem .., plusAssoc_zip ..⟩

@[simp] theorem inv_plusAssoc_zip (x y z : C.El) :
    (X.plusAssoc Y Z).inv (X.zip (Y ⊞ Z) x (Y.zip Z y z)) =
      (X ⊞ Y).zip Z (X.zip Y x y) z := by
  rw [← plusAssoc_zip, (iso_plusAssoc ..).inv_apply_apply (zip_mem ..)]

@[simp] theorem map_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).map ((X ⊞ Y).box Z (X.box Y U V) W) =
      X.box (Y ⊞ Z) U (Y.box Z V W) := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,z,hz,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_box_iff_exists.mp hb
    rw [plusAssoc_zip]
    exact zip_mem_box_of_mem _ _ hx (zip_mem_box_of_mem _ _ hy hz)
  · intro a ha
    obtain ⟨x,hx,b,hb,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_box_iff_exists.mp hb
    exact ⟨_, zip_mem_box_of_mem _ _ (zip_mem_box_of_mem _ _ hx hy) hz, plusAssoc_zip ..⟩

@[simp] theorem comap_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).comap (X.box (Y ⊞ Z) U (Y.box Z V W)) =
      (X ⊞ Y).box Z (X.box Y U V) W := by
  rw [← map_plusAssoc_box, comap_map_of_le]
  · rw [(iso_plusAssoc ..).mono.ker]; exact bot_le
  · exact box_le_full ..

end Ob

namespace Arr.On

variable {X Y Z X' Y' Z' : C.Ob} {f g h : C.Arr}

theorem plusSwap_nat (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') :
    X'.plusSwap Y' ⊚ (f ⊞ g) = (g ⊞ f) ⊚ X.plusSwap Y := by
  refine Arr.ext_zip (X := X) (Y := Y) (Z := Y' ⊞ X') (by wt) (by wt)
    (fun x _ y _ => ?_)
  rw [comp_apply, hf.plus_zip hg, plusSwap_zip, comp_apply, plusSwap_zip, hg.plus_zip hf]

theorem plusAssoc_nat
    (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') (hh : h :ₒ Z ⟶ Z') :
    X'.plusAssoc Y' Z' ⊚ ((f ⊞ g) ⊞ h) = (f ⊞ g ⊞ h) ⊚ X.plusAssoc Y Z := by
  refine Arr.ext_zip (X := X ⊞ Y) (Y := Z) (Z := X' ⊞ Y' ⊞ Z')
    (by wt) (by wt) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  rw [comp_apply, (hf.plus hg).plus_zip hh, hf.plus_zip hg, plusAssoc_zip, comp_apply,
    plusAssoc_zip, hf.plus_zip (hg.plus hh), hg.plus_zip hh]

theorem plusSwap_pair (hf : f :ₒ Z ⟶ X) (hg : g :ₒ Z ⟶ Y) :
    X.plusSwap Y ⊚ f.pair g = g.pair f := by
  refine Arr.ext (by wt) (by wt) (fun z => ?_)
  rw [comp_apply, hf.pair_apply hg, plusSwap_zip, hg.pair_apply hf]

theorem plusAssoc_pair (hf : f :ₒ X' ⟶ X) (hg : g :ₒ X' ⟶ Y) (hh : h :ₒ X' ⟶ Z) :
    X.plusAssoc Y Z ⊚ (f.pair g).pair h = f.pair (g.pair h) := by
  refine Arr.ext (by wt) (by wt) (fun w => ?_)
  rw [comp_apply, (hf.pair hg).pair_apply hh, hf.pair_apply hg, plusAssoc_zip,
    hf.pair_apply (hg.pair hh), hg.pair_apply hh]

theorem copair_plusSwap (hf : f :ₒ X ⟶ Z) (hg : g :ₒ Y ⟶ Z) :
    f.copair g ⊚ Y.plusSwap X = g.copair f := by
  refine Arr.ext_zip (by wt) (hg.copair hf) (fun y _ x _ => ?_)
  rwₒ [comp_apply, plusSwap_zip, copair_zip, copair_zip, add_comm]

theorem copair_plusAssoc (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ X') (hh : h :ₒ Z ⟶ X') :
    f.copair (g.copair h) ⊚ X.plusAssoc Y Z = (f.copair g).copair h := by
  refine Arr.ext_zip (by wt) ((hf.copair hg).copair hh) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  rwₒ [comp_apply, plusAssoc_zip, copair_zip, copair_zip, copair_zip, copair_zip, add_assoc]

theorem map_plusSwap_graph (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    (X.plusSwap Y).map f.graph = f.inv.graph := by
  obtain ⟨rfl, rfl⟩ := hf
  have e : f.pair f.src.id = f.tgt.id.pair f.inv ⊚ f := by
    rwₒ [pair_comp, id_comp, hi.inv_comp]
  have hid : f.src.id :ₒ f.src ⟶ f.src := by wt
  rw [graph, ← im_comp, plusSwap_pair hid (on_self f), e, im_comp,
    hi.epi.im, map_full (by wt), graph, src_inv]

end Arr.On
end OAI.NumberTheory.BSD.RADCOM.Sheet
