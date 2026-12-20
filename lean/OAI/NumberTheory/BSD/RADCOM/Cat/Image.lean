module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Arr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Cut

/-! Image, preimage, and exactness API. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

theorem map_comp (g f : C.Arr) (U : C.Cut) :
    (g ⊚ f).map U = g.map (f.map U) := by
  ext y
  simp only [mem_map,comp_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩; exact ⟨x,hx,rfl⟩

theorem comap_comp (mid : f.tgt = g.src) (U : C.Cut) :
    (g ⊚ f).comap U = f.comap (g.comap U) := by
  ext x
  rw [mem_comap, mem_comap, mem_comap, ← mid]
  exact ⟨fun h => ⟨h.1, f.apply_mem x, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem map_le_iff_inf_le_comap :
    f.map U ≤ V ↔ U ⊓ f.src.full ≤ f.comap V := by
  constructor
  · intro h x hx
    exact ⟨hx.2,h (mem_map_of_mem f hx.1)⟩
  · intro h y hy
    obtain ⟨x,hx,hx',rfl⟩ := mem_map'.mp hy
    exact (h (x := x) ⟨hx',hx⟩).2

theorem map_inf_src (f : C.Arr) (U : C.Cut) :
    f.map (U ⊓ f.src.full) = f.map U :=
  le_antisymm (map_mono f inf_le_left)
    (map_le_iff_inf_le_comap.mpr ((map_le_iff_le_comap inf_le_right).mp le_rfl))

theorem comap_inf_tgt (f : C.Arr) (U : C.Cut) :
    f.comap (U ⊓ f.tgt.full) = f.comap U :=
  le_antisymm (comap_mono f inf_le_left)
    (fun x hx => ⟨hx.1,hx.2,f.apply_mem x⟩)

theorem im_comp (g f : C.Arr) : (g ⊚ f).im = g.map f.im := map_comp ..
theorem ker_comp (mid : f.tgt = g.src) : (g ⊚ f).ker = f.comap g.ker :=
  comap_comp mid ⊥

@[simp] theorem map_bot (f : C.Arr) : f.map ⊥ = ⊥ :=
  bot_unique ((map_le_iff_le_comap bot_le).mpr bot_le)

@[simp] theorem comap_bot (f : C.Arr) : f.comap ⊥ = f.ker := rfl

@[simp] theorem map_full (h : f.src = X) : f.map X.full = f.im := h ▸ rfl

@[simp] theorem comap_full (h : f.tgt = X) : f.comap X.full = f.src.full :=
  le_antisymm (f.comap_le_full _) (fun x hx => ⟨hx,h ▸ f.apply_mem x⟩)

theorem map_eq_bot_iff (h : U ≤ f.src.full) :
    f.map U = ⊥ ↔ U ≤ f.ker :=
  (le_bot_iff.symm.trans (map_le_iff_le_comap h))

@[simp] theorem map_ker (f : C.Arr) : f.map f.ker = ⊥ :=
  (map_eq_bot_iff f.ker_le_full).mpr le_rfl

@[simp] theorem comap_im (f : C.Arr) : f.comap f.im = f.src.full :=
  le_antisymm (f.comap_le_full _) (fun x hx => ⟨hx,f.apply_mem_im x⟩)

theorem ker_le_comap (f : C.Arr) (V : C.Cut) : f.ker ≤ f.comap V :=
  f.comap_mono bot_le

theorem map_sup (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊔ V) = f.map U ⊔ f.map V := by
  apply eq_of_forall_ge_iff; intro W
  rw [sup_le_iff, map_le_iff_inf_le_comap, map_le_iff_inf_le_comap,
    map_le_iff_inf_le_comap, sup_inf_full_distrib, sup_le_iff]

theorem comap_inf (f : C.Arr) (U V : C.Cut) :
    f.comap (U ⊓ V) = f.comap U ⊓ f.comap V :=
  le_antisymm (le_inf (f.comap_mono inf_le_left) (f.comap_mono inf_le_right))
    (fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩)

theorem map_finset_sup {ι : Type*} (f : C.Arr) (s : Finset ι) (U : ι → C.Cut) :
    f.map (s.sup U) = s.sup (fun i => f.map (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, map_sup, ih, Finset.sup_insert]

theorem map_inf_comap (f : C.Arr) (U V : C.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  ext y
  rw [mem_map,mem_inf,mem_map']
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨⟨x,hx'.1,hx,rfl⟩,hx'.2⟩
  · rintro ⟨⟨x,hx,hx',rfl⟩,hy⟩
    exact ⟨x,⟨hx',hx,hy⟩,rfl⟩

theorem map_comap (f : C.Arr) (V : C.Cut) :
    f.map (f.comap V) = f.im ⊓ V := by
  rw [← map_full (f := f) rfl, ← map_inf_comap, inf_eq_right.mpr (f.comap_le_full _)]

theorem map_comap_of_le (h : V ≤ f.im) :
    f.map (f.comap V) = V := by rw [map_comap, inf_eq_right.mpr h]

theorem comap_sup_map (f : C.Arr) (V U : C.Cut) :
    f.comap (V ⊔ f.map U) = f.comap V ⊔ (U ⊓ f.src.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,z,hz,h⟩ := mem_sup.mp hx.2
    obtain ⟨w,hw,hw',rfl⟩ := mem_map'.mp hz
    refine mem_sup.mpr ⟨x - w, ⟨Cut.sub_mem _ hx.1 hw, ?_⟩, w, ⟨hw',hw⟩, sub_add_cancel ..⟩
    change f (x - w) ∈ V
    rw [map_sub, ← h, add_sub_cancel_right]
    exact hy
  · exact sup_le (f.comap_mono le_sup_left)
      (map_le_iff_inf_le_comap.mp le_sup_right)

theorem comap_map (f : C.Arr) (U : C.Cut) :
    f.comap (f.map U) = f.ker ⊔ (U ⊓ f.src.full) :=
  by simpa only [bot_sup_eq,comap_bot] using comap_sup_map f ⊥ U

theorem comap_map_of_le (hl : f.ker ≤ U) (hu : U ≤ f.src.full) :
    f.comap (f.map U) = U := by
  rw [comap_map, inf_eq_left.mpr hu, sup_eq_right.mpr hl]

theorem map_inf (h : f.ker ≤ V) (U : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  rw [← map_inf_comap, comap_map, sup_eq_right.mpr (le_inf h f.ker_le_full),
      ← inf_assoc, map_inf_src]

theorem comap_sup (h : V ≤ f.im) (U : C.Cut) :
    f.comap (U ⊔ V) = f.comap U ⊔ f.comap V := by
  calc
    _ = f.comap (U ⊔ f.map (f.comap V)) := by rw [map_comap_of_le h]
    _ = _ := by rw [comap_sup_map, inf_eq_left.mpr (f.comap_le_full V)]

end Arr

namespace Ob
open Cut Arr

theorem map_id (X : C.Ob) (U : C.Cut) : X.id.map U = U ⊓ X.full := by
  apply le_antisymm
  · exact map_le_iff.mpr fun x hx => ⟨X.id_mem_of_mem hx,X.id_mem x⟩
  · intro x hx; exact mem_map.mpr ⟨x,hx.1,id_apply hx.2⟩

theorem comap_id (X : C.Ob) (U : C.Cut) : X.id.comap U = U ⊓ X.full := by
  ext x
  rw [mem_comap,mem_inf,src_id,and_comm (a := x ∈ U)]
  exact and_congr_right fun hx => by rw [id_apply hx]

@[simp] theorem ker_id (X : C.Ob) : X.id.ker = ⊥ := by
  rw [ker, comap_id, bot_inf_eq]

@[simp] theorem im_id (X : C.Ob) : X.id.im = X.full := by
  rw [im,map_id,src_id,inf_idem]

@[simp] theorem map_zero_arr (X Y : C.Ob) (U : C.Cut) : (X.zero Y).map U = ⊥ :=
  bot_unique (map_le_iff.mpr fun _ _ => mem_bot.mpr rfl)

@[simp] theorem comap_zero_arr (X Y : C.Ob) (U : C.Cut) : (X.zero Y).comap U = X.full :=
  le_antisymm (comap_le_full ..) (fun _ hx => ⟨hx,U.zero_mem⟩)

@[simp] theorem ker_zero (X Y : C.Ob) : (X.zero Y).ker = X.full := comap_zero_arr ..
@[simp] theorem im_zero (X Y : C.Ob) : (X.zero Y).im = ⊥ := map_zero_arr ..

end Ob

namespace Arr
open Cut

theorem eq_zero_iff_im (hf : f :ₒ X ⟶ Y) :
    f = X.zero Y ↔ f.im = ⊥ := by
  constructor
  · rintro rfl; exact Ob.im_zero ..
  · intro h
    exact ext hf.src hf.tgt fun x => mem_bot.mp (h ▸ f.apply_mem_im x)

theorem eq_zero_iff_ker (hf : f :ₒ X ⟶ Y) :
    f = X.zero Y ↔ f.ker = X.full := by
  rw [eq_zero_iff_im hf, im, map_eq_bot_iff le_rfl, ← hf.src]
  exact ⟨le_antisymm f.ker_le_full, fun h => h.ge⟩

theorem comp_eq_zero_iff (mid : f.tgt = g.src) :
    g ⊚ f = f.src.zero g.tgt ↔ f.im ≤ g.ker := by
  rw [eq_zero_iff_im (by exact ⟨rfl,rfl⟩), im_comp,
      map_eq_bot_iff (by rw [← mid]; exact f.im_le_full)]

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
