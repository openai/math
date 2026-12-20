module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.Cat.Graph

/-! Factorization through monos and epis; inverse to an iso. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut Ob

section
variable {i : C.Arr}

/-- Factor through a mono on the left, provided the image fits. -/
theorem comp_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    i ⊚ f.into i = f := by
  apply pick_spec (P := fun g => i ⊚ g = f)
  -- The relation f x = i y is total and functional.
  let R := (f.copair (-i)).ker
  have mem {x y} : f.src.zip i.src x y ∈ R ↔ f x = i y := by
    simp [R,mem_ker,t, ← sub_eq_add_neg,sub_eq_zero]
  have total (x : C.El) :
      ∃! y, y ∈ i.src.full ∧ f.src.zip i.src x y ∈ R := by
    obtain ⟨y,hy,e⟩ := mem_im.mp (h (f.apply_mem_im x))
    exact ⟨y,⟨hy,mem.mpr e.symm⟩,
      fun _ hy' => m.inj hy'.1 hy ((mem.mp hy'.2).symm.trans e.symm)⟩
  obtain ⟨g,hg,he⟩ := f.src.exists_arr i.src (U := R)
    (by simpa [R] using ker_le_full (f.copair (-i))) (fun x _ => total x)
  have eq : i ⊚ g = f := by
    refine ext hg.src t.symm (fun x => ?_)
    exact (mem.mp (he ▸ hg.mem_graph_apply x)).symm
  exact ⟨g,⟨hg,eq⟩,fun _ h => m.cancel h.1.tgt hg.tgt (h.2.trans eq.symm)⟩

theorem apply_into_apply (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) (x : C.El) :
    i (f.into i x) = f x := congr_apply (comp_into m t h) x

theorem into_eq (m : i.Mono) (mid : g.tgt = i.src) (e : i ⊚ g = f) : f.into i = g := by
  subst f
  exact m.cancel (tgt_into ..) mid (comp_into m rfl (im_comp_le_im ..))

theorem exists_comp_eq_iff (m : i.Mono) (t : f.tgt = i.tgt) :
    (∃ g, (g :ₒ f.src ⟶ i.src) ∧ i ⊚ g = f) ↔ f.im ≤ i.im := by
  constructor
  · rintro ⟨g,_,rfl⟩; exact im_comp_le_im ..
  · intro h; exact ⟨_,by simp,comp_into m t h⟩

end
section
variable {p : C.Arr}

/-- Factor through an epi on the right, provided kernel containment. -/
theorem outOf_comp (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    f.outOf p ⊚ p = f := by
  apply pick_spec (P := fun g => g ⊚ p = f)
  let R := (p.pair f).im
  have mem (x : C.El) : p.tgt.zip f.tgt (p x) (f x) ∈ R := by
    simpa only [pair_apply s.symm] using (p.pair f).apply_mem_im x
  have total (y : C.El) (hy : y ∈ p.tgt.full) :
      ∃! z, z ∈ f.tgt.full ∧ p.tgt.zip f.tgt y z ∈ R := by
    obtain ⟨x,hx,rfl⟩ := e.surj hy
    refine ⟨f x, ⟨f.apply_mem x,mem x⟩, ?_⟩
    rintro z ⟨hz,hz'⟩
    obtain ⟨x',hx',eq⟩ := mem_im.mp hz'
    rw [pair_apply s.symm, zip_eq_iff (p.apply_mem x') (f.apply_mem x') hy hz] at eq
    have hk : x' - x ∈ p.ker :=
      mem_ker.mpr ⟨Cut.sub_mem _ hx' hx, by rw [map_sub,eq.1,sub_self]⟩
    simpa only [map_sub,eq.2,sub_eq_zero] using (mem_ker.mp (h hk)).2
  obtain ⟨g,hg,he⟩ := p.tgt.exists_arr f.tgt (U := R)
    (im_le_full (p.pair f)) total
  have eq : g ⊚ p = f :=
    ext s.symm hg.tgt fun x =>
      (hg.zip_mem_graph (f.apply_mem x)).mp (he.symm ▸ mem x)
  exact ⟨g,⟨hg,eq⟩,fun _ h => e.cancel h.1.src.symm hg.src.symm (h.2.trans eq.symm)⟩

theorem outOf_apply_apply (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) (x : C.El) :
    f.outOf p (p x) = f x := congr_apply (outOf_comp e s h) x

theorem outOf_eq (e : p.Epi) (mid : p.tgt = g.src) (he : g ⊚ p = f) : f.outOf p = g := by
  subst f
  exact e.cancel (src_outOf ..).symm mid (outOf_comp e rfl (ker_le_ker_comp ..))

theorem exists_eq_comp_iff (e : p.Epi) (s : f.src = p.src) :
    (∃ g, (g :ₒ p.tgt ⟶ f.tgt) ∧ g ⊚ p = f) ↔ p.ker ≤ f.ker := by
  constructor
  · rintro ⟨g,_,rfl⟩; exact ker_le_ker_comp ..
  · intro h; exact ⟨_,by simp,outOf_comp e s h⟩
end

theorem Iso.comp_inv (i : f.Iso) : f ⊚ f.inv = f.tgt.id :=
  comp_into i.mono rfl (by rw [i.epi.im,im_id])

theorem Iso.inv_comp (i : f.Iso) : f.inv ⊚ f = f.src.id := by
  apply i.mono.cancel (by simp) (by simp)
  rw [← comp_assoc,i.comp_inv]
  simp

theorem Iso.inv (i : f.Iso) : f.inv.Iso := by
  refine ⟨mono_of_left_inv (g := f) ?_, epi_of_right_inv (g := f) ?_⟩
  · rw [i.comp_inv,src_inv]
  · rw [i.inv_comp,tgt_inv]

theorem Iso.inv_eq_of_right (i : f.Iso) (mid : g.tgt = f.src)
    (e : f ⊚ g = f.tgt.id) : f.inv = g := into_eq i.mono mid e

theorem Iso.inv_eq_of_left (i : f.Iso) (mid : f.tgt = g.src)
    (e : g ⊚ f = f.src.id) : f.inv = g :=
  i.epi.cancel (by simp) mid (i.inv_comp.trans e.symm)

theorem Iso.inv_inv (i : f.Iso) : f.inv.inv = f :=
  i.inv.inv_eq_of_right (by simp) (by rw [i.inv_comp,tgt_inv])

theorem Iso.inv_comp_apply (i : f.Iso) (x : C.El) : f.inv (f x) = f.src.id x :=
  congr_apply i.inv_comp x

theorem Iso.comp_inv_apply (i : f.Iso) (y : C.El) : f (f.inv y) = f.tgt.id y :=
  congr_apply i.comp_inv y

theorem Iso.inv_apply_apply (i : f.Iso) (hx : x ∈ f.src.full) : f.inv (f x) = x :=
  (i.inv_comp_apply x).trans (Ob.id_apply hx)

theorem Iso.apply_inv_apply (i : f.Iso) (hy : y ∈ f.tgt.full) : f (f.inv y) = y :=
  (i.comp_inv_apply y).trans (Ob.id_apply hy)

theorem inv_comp_eq (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).inv = f.inv ⊚ g.inv := by
  apply (ig.comp i mid).inv_eq_of_right (by simp)
  rw [comp_assoc,← comp_assoc f,i.comp_inv,mid,id_comp (tgt_inv _),ig.comp_inv]
  rfl

theorem Iso.map_inv (i : f.Iso) (V : C.Cut) : f.inv.map V = f.comap V := by
  have hu : f.inv.map V ≤ f.src.full := by rw [← tgt_inv f]; exact map_le_full ..
  apply (i.mono.map_inj hu (comap_le_full ..)).mp
  rw [← map_comp,i.comp_inv,map_id,map_comap,i.epi.im,inf_comm]

theorem Iso.comap_inv (i : f.Iso) (U : C.Cut) : f.inv.comap U = f.map U := by
  rw [← i.inv.map_inv,i.inv_inv]

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
