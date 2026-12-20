module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box

/-! # Images and inverse images under negated arrows and sums -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr

variable {C : Sheet} {f g : C.Arr}

theorem map_neg_arr (f : C.Arr) (U : C.Cut) : (-f).map U = f.map U := by
  apply le_antisymm
  · exact map_le_iff.mpr fun _ hx => (f.map U).neg_mem (f.mem_map_of_mem hx)
  · exact map_le_iff.mpr fun _ hx => Cut.neg_mem_iff.mp ((-f).mem_map_of_mem hx)

theorem comap_neg_arr (f : C.Arr) (U : C.Cut) : (-f).comap U = f.comap U := by
  ext; simp [mem_comap]

theorem im_neg (f : C.Arr) : (-f).im = f.im := map_neg_arr ..
theorem ker_neg (f : C.Arr) : (-f).ker = f.ker := comap_neg_arr ..

theorem map_add_le (f g : C.Arr) (U : C.Cut) :
    (f + g).map U ≤ f.map U ⊔ g.map U :=
  map_le_iff.mpr fun _ hx =>
    Cut.add_mem_sup (f.mem_map_of_mem hx) (f.tgt.id_mem_of_mem
      (g.mem_map_of_mem (f.src.id_mem_of_mem hx)))

theorem map_sub_le (f g : C.Arr) (U : C.Cut) :
    (f - g).map U ≤ f.map U ⊔ g.map U := by
  rw [← map_neg_arr g]
  exact map_add_le ..

theorem im_add_le (f g : C.Arr) : (f + g).im ≤ f.im ⊔ g.im :=
  (map_add_le f g _).trans (sup_le_sup le_rfl (map_le_im ..))

theorem im_sub_le (f g : C.Arr) : (f - g).im ≤ f.im ⊔ g.im := by
  rw [← im_neg g]
  exact im_add_le ..

theorem le_comap_add (f g : C.Arr) (U : C.Cut) :
    f.comap U ⊓ g.comap U ≤ (f + g).comap U := by
  refine (map_le_iff_le_comap (f := f + g) (by rw [src_add]; exact inf_le_left.trans (comap_le_full ..))).mp ?_
  exact (map_add_le ..).trans <| sup_le
    ((map_le_iff_le_comap (inf_le_left.trans (comap_le_full ..))).mpr inf_le_left)
    ((map_le_iff_le_comap (inf_le_right.trans (comap_le_full ..))).mpr inf_le_right)

theorem le_comap_sub (f g : C.Arr) (U : C.Cut) :
    f.comap U ⊓ g.comap U ≤ (f - g).comap U := by
  rw [← comap_neg_arr g]
  exact le_comap_add ..

theorem le_ker_add (f g : C.Arr) : f.ker ⊓ g.ker ≤ (f + g).ker :=
  le_comap_add ..

theorem le_ker_sub (f g : C.Arr) : f.ker ⊓ g.ker ≤ (f - g).ker :=
  le_comap_sub ..

theorem ker_sub_eq (p : f.Par g) :
    (f - g).ker = (f.src.id.pair f).comap g.graph := by
  ext x
  rw [mem_ker, mem_comap, src_sub, src_pair, Ob.src_id, pair_apply (f := f.src.id) (g := f) rfl,
    Ob.tgt_id, On.zip_mem_graph p.symm (f.apply_mem x),
    apply_id p.symm.src, sub_apply p, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
