module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Basic

/-! Addition of arrows, elementary image and preimage API. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

@[simp] theorem src_neg (f : C.Arr) : (-f).src = f.src := rfl
@[simp] theorem tgt_neg (f : C.Arr) : (-f).tgt = f.tgt := rfl
@[simp] theorem src_add (f g : C.Arr) : (f + g).src = f.src := rfl
@[simp] theorem tgt_add (f g : C.Arr) : (f + g).tgt = f.tgt := rfl
@[simp] theorem src_sub (f g : C.Arr) : (f - g).src = f.src := rfl
@[simp] theorem tgt_sub (f g : C.Arr) : (f - g).tgt = f.tgt := rfl

@[simp] theorem neg_apply (f : C.Arr) (x : C.El) : (-f) x = -(f x) := rfl

@[simp] theorem add_apply (p : f.Par g) (x : C.El) :
    (f + g) x = f x + g x := by
  change f x + f.tgt.id (g (f.src.id x)) = _
  rw [apply_id p.symm.src, id_apply_apply p.symm.tgt]

@[simp] theorem sub_apply (p : f.Par g) (x : C.El) :
    (f - g) x = f x - g x := by
  change (f + -g) x = _
  rw [add_apply (show f.Par (-g) from p), neg_apply, sub_eq_add_neg]

theorem On.neg (hf : f :ₒ X ⟶ Y) : -f :ₒ X ⟶ Y := ⟨hf.src,hf.tgt⟩

theorem add_comm_of (p : f.Par g) : f + g = g + f :=
  ext p.src p.tgt fun x => by rw [add_apply p, add_apply p.symm, _root_.add_comm]

theorem add_assoc_of (p : f.Par g) (q : g.Par h) :
    f + g + h = f + (g + h) :=
  ext rfl rfl fun x => by
    simp [p.src,p.tgt,q.src,q.tgt,_root_.add_assoc]

theorem add_zero_arr (f : C.Arr) (X Y : C.Ob) : f + X.zero Y = f := by
  refine ext rfl rfl fun x => ?_
  change f x + f.tgt.id ((X.zero Y) _) = _
  simp

theorem add_neg_arr (f : C.Arr) : f + -f = f.src.zero f.tgt :=
  ext rfl rfl fun _ => by simp

@[simp] theorem neg_comp (f g : C.Arr) : (-f) ⊚ g = -(f ⊚ g) := rfl

@[simp] theorem comp_neg (f g : C.Arr) : f ⊚ (-g) = -(f ⊚ g) :=
  ext rfl rfl fun x => map_neg f.run (g x)

theorem comp_add (h : C.Arr) (p : f.Par g) :
    h ⊚ (f + g) = h ⊚ f + h ⊚ g := by
  refine ext rfl rfl fun x => ?_
  simp [p.src,p.tgt]

theorem add_comp (p : f.Par g) (h : C.Arr) :
    (f + g) ⊚ h = f ⊚ h + g ⊚ h := by
  refine ext rfl rfl fun x => ?_
  simp [p.src,p.tgt]

theorem mem_map :
    y ∈ f.map U ↔ ∃ x ∈ U, f x = y := Iff.rfl

theorem mem_map_of_mem (f : C.Arr) (hx : x ∈ U) :
    f x ∈ f.map U := mem_map.mpr ⟨x,hx,rfl⟩

theorem mem_map' :
    y ∈ f.map U ↔ ∃ x ∈ f.src.full, x ∈ U ∧ f x = y := by
  rw [mem_map]
  refine ⟨?_, by rintro ⟨x,_,hu,e⟩; exact ⟨x,hu,e⟩⟩
  rintro ⟨x,hu,rfl⟩
  exact ⟨_, f.src.id_mem x, f.src.id_mem_of_mem hu, f.apply_id rfl _⟩

theorem mem_comap :
    x ∈ f.comap U ↔ x ∈ f.src.full ∧ f x ∈ U := Iff.rfl

theorem map_le_iff :
    f.map U ≤ V ↔ ∀ x ∈ U, f x ∈ V :=
  ⟨fun h _ hx => h (f.mem_map_of_mem hx), by
   intro h y hy; obtain ⟨x,hx,rfl⟩ := mem_map.mp hy; exact h _ hx⟩

theorem map_le_full (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full :=
  map_le_iff.mpr fun x _ => f.apply_mem x

theorem comap_le_full (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => hx.1

theorem map_mono (f : C.Arr) (h : U ≤ V) : f.map U ≤ f.map V :=
  map_le_iff.mpr fun _ hx => f.mem_map_of_mem (h hx)

theorem comap_mono (f : C.Arr) (h : U ≤ V) : f.comap U ≤ f.comap V :=
  fun _ hx => ⟨hx.1,h hx.2⟩

theorem map_le_iff_le_comap (hu : U ≤ f.src.full) :
    f.map U ≤ V ↔ U ≤ f.comap V := by
  rw [map_le_iff]
  exact ⟨fun h _ hx => ⟨hu hx,h _ hx⟩, fun h _ hx => (h hx).2⟩

theorem mem_ker :
    x ∈ f.ker ↔ x ∈ f.src.full ∧ f x = 0 := Iff.rfl

theorem mem_im :
    y ∈ f.im ↔ ∃ x ∈ f.src.full, f x = y := Iff.rfl

theorem ker_le_full (f : C.Arr) : f.ker ≤ f.src.full := f.comap_le_full _
theorem im_le_full (f : C.Arr) : f.im ≤ f.tgt.full := f.map_le_full _

theorem apply_mem_im (f : C.Arr) (x : C.El) : f x ∈ f.im :=
  mem_im.mpr ⟨_, f.src.id_mem x, f.apply_id rfl _⟩

theorem map_le_im (f : C.Arr) (U : C.Cut) : f.map U ≤ f.im :=
  map_le_iff.mpr fun x _ => f.apply_mem_im x

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
