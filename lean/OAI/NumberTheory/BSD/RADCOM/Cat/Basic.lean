module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

/-! Common lightweight core lemmas. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Cut

@[simp] theorem mem_sg : x ∈ U.sg ↔ x ∈ U := Iff.rfl

theorem le_def : U ≤ V ↔ ∀ ⦃x : C.El⦄, x ∈ U → x ∈ V := Iff.rfl

theorem mem_of_le (h : U ≤ V) (hx : x ∈ U) : x ∈ V := h hx

@[ext] theorem ext (h : ∀ x : C.El, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (AddSubgroup.ext h)

@[simp] theorem zero_mem (U : C.Cut) : (0:C.El) ∈ U := U.sg.zero_mem

theorem add_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U := U.sg.add_mem hx hy

theorem neg_mem (U : C.Cut) (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx

theorem sub_mem (U : C.Cut) (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U := U.sg.sub_mem hx hy

@[simp] theorem neg_mem_iff : -x ∈ U ↔ x ∈ U :=
  ⟨fun h => by simpa only [neg_neg] using U.neg_mem h, U.neg_mem⟩

@[simp] theorem mem_bot : x ∈ (⊥ : C.Cut) ↔ x = 0 := Iff.rfl

@[simp] theorem mem_inf : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

theorem mem_sup : x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x :=
  AddSubgroup.mem_sup

theorem mem_sup_left (hx : x ∈ U) : x ∈ U ⊔ V := mem_of_le le_sup_left hx

theorem mem_sup_right (hx : x ∈ V) : x ∈ U ⊔ V := mem_of_le le_sup_right hx

theorem add_mem_sup (hx : x ∈ U) (hy : y ∈ V) : x + y ∈ U ⊔ V :=
  mem_sup.mpr ⟨_, hx, _, hy, rfl⟩

end Cut

namespace Arr

@[simp] theorem on_iff : (f :ₒ X ⟶ Y) ↔ f.src = X ∧ f.tgt = Y :=
  ⟨fun h => ⟨h.src, h.tgt⟩, fun h => ⟨h.1, h.2⟩⟩

theorem on_self (f : C.Arr) : f :ₒ f.src ⟶ f.tgt := ⟨rfl, rfl⟩

@[simp] theorem par_iff : f.Par g ↔ f.src = g.src ∧ f.tgt = g.tgt := on_iff

theorem On.par (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Y) : f.Par g :=
  ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩

@[refl] theorem Par.refl (f : C.Arr) : f.Par f := f.on_self
@[symm] theorem Par.symm (h : f.Par g) : g.Par f := ⟨h.src.symm, h.tgt.symm⟩
theorem Par.trans (h₁ : f.Par g) (h₂ : g.Par h) : f.Par h :=
  ⟨h₁.src.trans h₂.src, h₁.tgt.trans h₂.tgt⟩

@[ext] theorem ext (src : f.src = g.src) (tgt : f.tgt = g.tgt)
    (he : ∀ x : C.El, f x = g x) : f = g := by
  have eq : f.run = g.run := AddMonoidHom.ext he
  cases f; cases g
  cases src; cases tgt; cases eq; rfl

theorem congr_apply (h : f = g) (x : C.El) : f x = g x := h ▸ rfl

theorem apply_mem (f : C.Arr) (x : C.El) : f x ∈ f.tgt.full := C.tgt_rule f.good x

theorem On.apply_mem (h : f :ₒ X ⟶ Y) (x : C.El) : f x ∈ Y.full := h.tgt ▸ f.apply_mem x

theorem ext_mem (par : f.Par g)
    (he : ∀ x ∈ f.src.full, f x = g x) : f = g := by
  apply ext par.src par.tgt
  intro x
  rw [← C.src_rule f.good x, he _ (C.pr_mem _ _), par.src, C.src_rule g.good x]

theorem On.ext (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Y)
    (he : ∀ x ∈ X.full, f x = g x) : f = g := by
  apply ext_mem (hf.par hg)
  rwa [hf.src]

end Arr

namespace Ob

@[simp] theorem full_zero : (0 : C.Ob).full = ⊥ :=
  Cut.sg_injective C.fiber_zero

@[simp] theorem src_id (X : C.Ob) : X.id.src = X := rfl
@[simp] theorem tgt_id (X : C.Ob) : X.id.tgt = X := rfl
@[simp] theorem src_zero (X Y : C.Ob) : (X.zero Y).src = X := rfl
@[simp] theorem tgt_zero (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl
@[simp] theorem zero_apply (X Y : C.Ob) (x : C.El) : X.zero Y x = 0 := rfl

theorem id_mem (X : C.Ob) (x : C.El) : X.id x ∈ X.full := X.id.apply_mem x

theorem id_apply (hx : x ∈ X.full) : X.id x = x := C.pr_self X hx

theorem id_apply_iff : X.id x = x ↔ x ∈ X.full :=
  ⟨fun e => e ▸ X.id_mem x, id_apply⟩

theorem id_mem_of_mem (X : C.Ob) (hx : x ∈ U) : X.id x ∈ U :=
  C.adm_closed U.adm X x hx

theorem id_apply_of_ne (h : X ≠ Y) (hx : x ∈ Y.full) : X.id x = 0 :=
  C.pr_ne h hx

theorem full_disjoint (h : X ≠ Y) : Disjoint X.full Y.full := by
  intro T hX hY x hx
  rw [← id_apply (hX hx), id_apply_of_ne h (hY hx)]
  exact Cut.zero_mem _

end Ob

namespace Arr

@[simp] theorem src_comp (g f : C.Arr) : (g ⊚ f).src = f.src := rfl
@[simp] theorem tgt_comp (g f : C.Arr) : (g ⊚ f).tgt = g.tgt := rfl
@[simp] theorem comp_apply (g f : C.Arr) (x : C.El) : (g ⊚ f) x = g (f x) := rfl

theorem comp_assoc (h g f : C.Arr) : (h ⊚ g) ⊚ f = h ⊚ g ⊚ f := rfl

theorem On.comp (hg : g :ₒ Y ⟶ Z) (hf : f :ₒ X ⟶ Y) : g ⊚ f :ₒ X ⟶ Z :=
  ⟨hf.src, hg.tgt⟩

@[simp] theorem apply_id (h : f.src = X) (x : C.El) : f (X.id x) = f x :=
  h ▸ C.src_rule f.good x

@[simp] theorem id_apply_apply (h : f.tgt = X) (x : C.El) : X.id (f x) = f x :=
  h ▸ Ob.id_apply (f.apply_mem x)

@[simp] theorem comp_id (h : f.src = X) : f ⊚ X.id = f := ext h.symm rfl (apply_id h)
@[simp] theorem id_comp (h : f.tgt = X) : X.id ⊚ f = f := ext rfl h.symm (id_apply_apply h)

@[simp] theorem comp_zero (f : C.Arr) (X Y : C.Ob) : f ⊚ X.zero Y = X.zero f.tgt :=
  ext rfl rfl fun _ => map_zero f.run

@[simp] theorem zero_comp (X Y : C.Ob) (f : C.Arr) : X.zero Y ⊚ f = f.src.zero Y :=
  ext rfl rfl fun _ => rfl

theorem apply_eq_zero_of_ne (h : f.src ≠ X) (hx : x ∈ X.full) : f x = 0 := by
  rw [← apply_id (f := f) rfl x, Ob.id_apply_of_ne h hx, map_zero]

theorem comp_of_ne (h : g.src ≠ f.tgt) : g ⊚ f = f.src.zero g.tgt :=
  ext rfl rfl fun x => g.apply_eq_zero_of_ne h (f.apply_mem x)

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
