module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Display
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedPlus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Arr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Plus

/-!
# Display calculus

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Seed.Display
open Sheet

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {A B K : O}

@[simp] theorem src_arr (f : Hom A B) : (F.arr f).src = F.obj A := (F.arr_on f).src
@[simp] theorem tgt_arr (f : Hom A B) : (F.arr f).tgt = F.obj B := (F.arr_on f).tgt

theorem arr_par (f g : Hom A B) : (F.arr f).Par (F.arr g) :=
  (F.arr_on f).par (F.arr_on g)

def run (A B) : Hom A B →+ (C.El →+ C.El) :=
  AddMonoidHom.mk' (fun f => (F.arr f).run) fun f g => by
    apply AddMonoidHom.ext
    intro x
    change F.arr (f + g) x = _
    rw [F.arr_add]
    exact Arr.add_apply (F.arr_par ..) x

@[simp] theorem arr_zero (A B) :
    F.arr (0 : Hom A B) = (F.obj A).zero (F.obj B) :=
  Arr.ext (F.src_arr _) (F.tgt_arr _) (DFunLike.congr_fun (F.run A B).map_zero)

theorem arr_neg (f : Hom A B) : F.arr (-f) = -F.arr f :=
  Arr.ext (F.arr_par (-f) f).src (F.arr_par (-f) f).tgt
    (DFunLike.congr_fun ((F.run A B).map_neg f))

theorem arr_sub (f g : Hom A B) : F.arr (f - g) = F.arr f - F.arr g := by
  rw [sub_eq_add_neg, arr_add, arr_neg]; rfl

attribute [simp] arr_id cut_top cut_bot

theorem cut_mono : Monotone (F.cut (A := A)) :=
  fun _ _ h => inf_eq_left.mp (by rw [← cut_inf, inf_eq_left.mpr h])

theorem cut_full (u : Cut A) : F.cut u ≤ (F.obj A).full := by
  rw [← F.cut_top]
  exact F.cut_mono le_top

theorem cut_sup (u v : Cut A) : F.cut (u ⊔ v) = F.cut u ⊔ F.cut v := by
  refine le_antisymm ?_ (sup_le (F.cut_mono le_sup_left) (F.cut_mono le_sup_right))
  rw [s.sup_eq_map, cut_map, Seed.box, cut_inf, cut_comap, cut_comap]
  rw [Preadd.copair, P.id_comp, P.id_comp, F.arr_add]
  rintro _ ⟨x,hx,rfl⟩
  rw [Arr.add_apply (F.arr_par ..)]
  exact Sheet.Cut.add_mem_sup hx.1.2 hx.2.2

theorem im_arr (f : Hom A B) : (F.arr f).im = F.cut (s.map f ⊤) := by
  rw [Arr.im, src_arr, cut_map, cut_top]

theorem ker_arr (f : Hom A B) : (F.arr f).ker = F.cut (s.comap f ⊥) := by
  rw [Arr.ker, cut_comap, cut_bot]

theorem arr_eq (f g : Hom A B) : F.arr f = F.arr g ↔ F.cut (s.map (f - g) ⊤) = ⊥ := by
  rw [cut_map, arr_sub, ← le_bot_iff, Arr.map_le_iff, cut_top]
  constructor
  · intro h x _
    simp [h]
  · intro h
    exact (F.arr_on f).ext (F.arr_on g) fun x hx => by simpa [sub_eq_zero] using h x hx

variable {F}

namespace Strict
variable (h : F.Strict)
include h

theorem arr_pair (f : Hom K A) (g : Hom K B) :
    F.arr (P.pair f g) = (F.arr f).pair (F.arr g) := by
  simp [Preadd.pair, arr_add, arr_comp, h.arr_inl, h.arr_inr, Arr.pair]

theorem arr_copair (f : Hom A K) (g : Hom B K) :
    F.arr (P.copair f g) = (F.arr f).copair (F.arr g) := by
  simp [Preadd.copair, arr_add, arr_comp, h.arr_fst, h.arr_snd, Arr.copair]

theorem cut_box (u : Cut A) (v : Cut B) :
    F.cut (s.box u v) = (F.obj A).box (F.obj B) (F.cut u) (F.cut v) := by
  rw [s.box_eq, cut_sup, cut_map, cut_map, h.arr_inl, h.arr_inr, Ob.box]

theorem cut_graph (f : Hom A B) :
    F.cut (s.map (P.pair (P.id A) f) ⊤) = (F.arr f).graph := by
  rw [← im_arr, h.arr_pair, arr_id, Arr.graph, src_arr]

end Strict

namespace ExactCopy
variable (h : F.ExactCopy)
include h

theorem cut_inj (u v : Cut A) : F.cut u = F.cut v ↔ u = v := by
  simp [le_antisymm_iff, h.cut_le]

theorem arr_eq (f g : Hom A B) :
    F.arr f = F.arr g ↔ s.map (f - g) ⊤ = ⊥ := by
  rw [F.arr_eq, ← F.cut_bot B, h.cut_inj]

theorem arr_eq_of (G : Display s D) {f g : Hom A B} (e : F.arr f = F.arr g) :
    G.arr f = G.arr g := by rw [G.arr_eq, (h.arr_eq ..).mp e, cut_bot]

theorem mono_arr (f : Hom A B) :
    (F.arr f).Mono ↔ s.comap f ⊥ = ⊥ := by
  rw [Arr.Mono, ker_arr, ← h.cut_inj _ (⊥ : Cut A), cut_bot]

theorem epi_arr (f : Hom A B) :
    (F.arr f).Epi ↔ s.map f ⊤ = ⊤ := by
  rw [Arr.Epi, im_arr, tgt_arr, ← F.cut_top, h.cut_inj]

/-- Inverse cut, clamped. -/
def back (h : F.ExactCopy) (A) (U : C.Cut) : Cut A :=
  (h.cut_surj (show U ⊓ (F.obj A).full ≤ _ from inf_le_right)).choose

theorem cut_back (A U) : F.cut (h.back A U) = U ⊓ (F.obj A).full :=
  (h.cut_surj inf_le_right).choose_spec

theorem cut_back_of_le {U} (hu : U ≤ (F.obj A).full) : F.cut (h.back A U) = U := by
  rw [h.cut_back, inf_eq_left.mpr hu]

@[simp] theorem back_cut (u : Cut A) : h.back A (F.cut u) = u := by
  rw [← h.cut_inj, h.cut_back_of_le (F.cut_full _)]

def cutIso (h : F.ExactCopy) (A) : Cut A ≃o Set.Iic (F.obj A).full where
  toFun u := ⟨F.cut u, F.cut_full u⟩
  invFun U := h.back A U.1
  left_inv := h.back_cut
  right_inv U := Subtype.ext (h.cut_back_of_le U.2)
  map_rel_iff' := h.cut_le ..

@[simp] theorem cutIso_apply (u : Cut A) : (h.cutIso A u).val = F.cut u := rfl

theorem cutIso_symm_apply (U) : (h.cutIso A).symm U = h.back A U.val := rfl

end ExactCopy

namespace Simulation

def label (h : F.Simulation) (X : C.Ob) : O := (h.obj_bij.2 X).choose

@[simp] theorem obj_label (h : F.Simulation) (X) : F.obj (h.label X) = X :=
  (h.obj_bij.2 X).choose_spec

@[simp] theorem label_obj (h : F.Simulation) (A) : h.label (F.obj A) = A :=
  h.obj_bij.1 (h.obj_label _)

end Simulation
end Seed.Display

end OAI.NumberTheory.BSD.RADCOM.Builder
