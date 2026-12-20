module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Wires
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayAPI

/-!
# The wires of a simulation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet
namespace Seed.Display
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {A B K : O} {a b : C.Arr}

/-- The arrow is a displayed seed wire. -/
def Wire (a : C.Arr) : Prop :=
  ∃ (A B : O) (f : Hom A B), F.arr f = a

theorem wire (f : Hom A B) : F.Wire (F.arr f) := ⟨_,_,_,rfl⟩

namespace Simulation
variable {F} (h : F.Simulation)
include h

theorem lift_wire (on : a :ₒ F.obj A ⟶ F.obj B) (wa : F.Wire a) :
    ∃ f : Hom A B, F.arr f = a := by
  obtain ⟨A',B',f,rfl⟩ := wa
  obtain rfl : A' = A := h.obj_bij.1 (by simpa using on.src)
  obtain rfl : B' = B := h.obj_bij.1 (by simpa using on.tgt)
  exact ⟨f,rfl⟩

theorem wire_par (p : a.Par b) (wa : F.Wire a) (wb : F.Wire b) :
    ∃ (A B : O) (f g : Hom A B), F.arr f = a ∧ F.arr g = b := by
  obtain ⟨A,B,f,rfl⟩ := wa
  obtain ⟨g,rfl⟩ := h.lift_wire
    (show b :ₒ F.obj A ⟶ F.obj B by simpa using p.symm) wb
  exact ⟨_,_,f,g,rfl,rfl⟩

theorem wire_mid (m : a.tgt = b.src) (wb : F.Wire b) (wa : F.Wire a) :
    ∃ (A B K : O) (f : Hom A B) (g : Hom B K), F.arr f = a ∧ F.arr g = b := by
  obtain ⟨A,B,f,rfl⟩ := wa
  obtain ⟨B',K,g,rfl⟩ := wb
  obtain rfl : B = B' := h.obj_bij.1 (by simpa using m)
  exact ⟨_,_,_,f,g,rfl,rfl⟩

def wires (h : F.Simulation) : Wires C where
  Has := F.Wire
  id X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    exact ⟨_,_,_,F.arr_id A⟩
  zero X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,F.arr_zero A B⟩
  neg := by
    rintro _ ⟨A,B,f,rfl⟩
    exact ⟨_,_,_,F.arr_neg f⟩
  add p wa wb := by
    obtain ⟨A,B,f,g,rfl,rfl⟩ := h.wire_par p wa wb
    exact ⟨_,_,_,F.arr_add f g⟩
  comp m wb wa := by
    obtain ⟨A,B,K,f,g,rfl,rfl⟩ := h.wire_mid m wb wa
    exact ⟨_,_,_,F.arr_comp g f⟩
  inl X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_inl A B⟩
  inr X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_inr A B⟩
  fst X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_fst A B⟩
  snd X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_snd A B⟩

variable (G : Display s D)

open Classical in
/-- Arrow action on wires, arbitrary elsewhere. -/
def push (_h : F.Simulation) (G : Display s D) (a : C.Arr) : D.Arr :=
  if w : F.Wire a then G.arr w.choose_spec.choose_spec.choose
  else (0 : D.Ob).id

theorem push_arr (f : Hom A B) : h.push G (F.arr f) = G.arr f := by
  have aux (A' B') (g : Hom A' B') (e : F.arr g = F.arr f) : G.arr g = G.arr f := by
    obtain rfl : A' = A := h.obj_bij.1 (by simpa using congrArg Arr.src e)
    obtain rfl : B' = B := h.obj_bij.1 (by simpa using congrArg Arr.tgt e)
    exact h.arr_eq_of G e
  rw [push, dite_eq_left (F.wire f)]
  exact aux _ _ _ (F.wire f).choose_spec.choose_spec.choose_spec

def carry (h : F.Simulation) (G : Display s D) (X : C.Ob) (U : C.Cut) : D.Cut :=
  G.cut (h.back (h.label X) U)

theorem carry_cut (u : Cut A) : h.carry G (F.obj A) (F.cut u) = G.cut u := by
  rw [carry, label_obj, ExactCopy.back_cut]

theorem laws : h.wires.Laws (fun X => G.obj (h.label X)) (h.push G) (h.carry G) where
  arr_on := by
    rintro _ ⟨A,B,f,rfl⟩
    simp [push_arr]
  arr_id X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.arr_id, push_arr, G.arr_id, label_obj]
  arr_add p wa wb := by
    obtain ⟨A,B,f,g,rfl,rfl⟩ := h.wire_par p wa wb
    rw [← F.arr_add, push_arr, push_arr, push_arr, G.arr_add]
  arr_comp m wb wa := by
    obtain ⟨A,B,K,f,g,rfl,rfl⟩ := h.wire_mid m wb wa
    rw [← F.arr_comp, push_arr, push_arr, push_arr, G.arr_comp]
  cut_bot X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.cut_bot A, carry_cut, G.cut_bot]
  cut_full X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.cut_top, carry_cut, G.cut_top, label_obj]
  cut_inf {X _ _} hu hv := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    obtain ⟨v,rfl⟩ := h.cut_surj hv
    rw [← F.cut_inf, carry_cut, carry_cut, carry_cut, G.cut_inf]
  cut_map := by
    rintro _ _ ⟨A,B,f,rfl⟩ hu
    rw [src_arr] at hu
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [src_arr, tgt_arr, ← F.cut_map, carry_cut, carry_cut, push_arr, G.cut_map]
  cut_comap := by
    rintro _ _ ⟨A,B,f,rfl⟩ hu
    rw [tgt_arr] at hu
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [src_arr, tgt_arr, ← F.cut_comap, carry_cut, carry_cut, push_arr, G.cut_comap]

def action (h : F.Simulation) (G : Display s D) : h.wires.Action D where
  ob X := G.obj (h.label X)
  arr := h.push G
  cut := h.carry G
  laws := h.laws G

end Simulation
end Seed.Display

end OAI.NumberTheory.BSD.RADCOM.Builder
