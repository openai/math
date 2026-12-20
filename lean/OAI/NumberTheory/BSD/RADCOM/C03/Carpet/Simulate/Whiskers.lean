module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Spec
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Cylinder
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayWires
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Whiskering

/-!
# The symbolic operations give a whiskering
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}

namespace Operations

section
variable (F)

theorem arr_shift_after {Z} (f : S.Hom A B) (e : B = Z) :
    F.arr (S.comp (S.transport e) f) = F.arr f := by
  subst Z
  change F.arr (S.comp (S.id _) f) = _
  rw [S.id_comp]

theorem arr_shift_before {Z} (e : Z = A) (f : S.Hom A B) :
    F.arr (S.comp f (S.transport e)) = F.arr f := by
  subst Z
  change F.arr (S.comp f (S.id _)) = _
  rw [S.comp_id]

theorem cut_shift (x : P.Cut A) (e : A = B) :
    F.cut (P.map (S.transport e) x) = F.cut x := by
  subst B
  change F.cut (P.map (S.id _) x) = _
  rw [P.map_id]

/-- Display after multiplying on the left by a symbol. -/
def translate (A : S.Obj) : P.toSeed.Display C where
  obj B := F.obj (A * B)
  arr f := F.arr (S.whisker A f)
  cut x := F.cut (P.left A x)
  arr_on f := F.arr_on (S.whisker A f)
  arr_id B := by rw [S.whisker_id, F.arr_id]
  arr_comp g f := by rw [S.whisker_comp, F.arr_comp]
  arr_add f g := by rw [S.whisker_add, F.arr_add]
  cut_top B := by rw [P.left_top, F.cut_top]
  cut_bot B := by rw [P.left_bot, F.cut_bot]
  cut_inf x y := by rw [P.left_inf, F.cut_inf]
  cut_map f x := by rw [P.left_map, F.cut_map]
  cut_comap f x := by rw [P.left_comap, F.cut_comap]

end

def ops (h : F.Simulation) : Whiskering C where
  unit := F.obj 1
  prod X Y := F.obj (h.label X * h.label Y)
  braid X Y := F.arr (S.braid (h.label X) (h.label Y))
  left X := h.push (translate F (h.label X))
  cyl X := h.carry (translate F (h.label X))

variable (h : F.Simulation)

theorem prod (A B) :
    (ops h).prod (F.obj A) (F.obj B) = F.obj (A*B) := by simp [ops]

theorem braid (A B) :
    (ops h).braid (F.obj A) (F.obj B) = F.arr (S.braid A B) := by
  dsimp only [ops]
  rw [h.label_obj, h.label_obj]

theorem left (A) (f : S.Hom B Z) :
    (ops h).left (F.obj A) (F.arr f) = F.arr (S.whisker A f) := by
  dsimp only [ops]
  rw [h.label_obj, h.push_arr]; rfl

theorem cyl (A) (x : P.Cut B) :
    (ops h).cyl (F.obj A) (F.obj B) (F.cut x) = F.cut (P.left A x) := by
  dsimp only [ops]
  rw [h.label_obj, h.carry_cut]; rfl

theorem right (f : S.Hom A Z) (B) :
    (ops h).right (F.arr f) (F.obj B) = F.arr (S.tensor f (S.id B)) := by
  rw [Whiskering.right, left, F.src_arr, F.tgt_arr, braid, braid,
    ← F.arr_comp, ← F.arr_comp, ← S.comp_assoc, Studio.whisker,
    S.braid_nat, S.comp_assoc, S.braid_braid, S.comp_id]

theorem cylR (x : P.Cut A) (B) :
    (ops h).cylR (F.obj A) (F.obj B) (F.cut x) = F.cut (P.right x B) := by
  rw [Whiskering.cylR, cyl, braid, ← F.cut_map, P.braid_left]

theorem rect (x : P.Cut A) (y : P.Cut B) :
    (ops h).rect (F.obj A) (F.obj B) (F.cut x) (F.cut y) = F.cut (P.box x y) := by
  rw [Whiskering.rect, cyl, cylR, box, F.cut_inf]

theorem unit : (ops h).unit = F.obj 1 := rfl

theorem laws : (ops h).Laws h.wires where
  unit_prod X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [unit, prod, one_mul]
  prod_unit X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [unit, prod, mul_one]
  prod_assoc X Y Z := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Z
    rw [prod h A B, prod h B D, prod, prod, mul_assoc]
  act X := h.laws (translate F (h.label X))
  left_wire := by
    rintro X _ ⟨B,D,f,rfl⟩
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [left]
    exact F.wire _
  left_unit := by
    rintro _ ⟨A,B,f,rfl⟩
    rw [unit, left, ← arr_shift_after F _ (one_mul B), S.whisker_one,
      arr_shift_before]
  left_prod := by
    rintro X Y _ ⟨D,E,f,rfl⟩
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    rw [prod, left, left, left,
      ← arr_shift_after F _ (mul_assoc A B E), S.whisker_assoc, arr_shift_before]
  cyl_unit := by
    intro X U hu
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [unit, cyl, ← cut_shift F _ (one_mul A), P.one_left]
  cyl_prod := by
    intro X Y Z U hu
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Z
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [prod, prod, cyl, cyl, cyl, ← cut_shift F _ (mul_assoc A B D), P.mul_left]
  braid_on X Y := F.arr_on (S.braid (h.label X) (h.label Y))
  braid_wire X Y := F.wire (S.braid (h.label X) (h.label Y))
  braid_braid X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    rw [braid, braid, ← F.arr_comp, S.braid_braid, F.arr_id, prod]
  braid_prod X Y Z := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Z
    rw [prod, braid, braid, braid, right, left, S.braid_mul,
      arr_shift_after, F.arr_comp, arr_shift_after, arr_shift_before]
    rfl
  interchange := by
    rintro _ _ ⟨A,B,f,rfl⟩ ⟨D,E,g,rfl⟩
    rw [F.src_arr, F.tgt_arr, F.src_arr, F.tgt_arr, left, left, right, right,
      Studio.whisker, Studio.whisker, ← F.arr_comp, ← F.arr_comp,
      S.id_comp_tensor, S.tensor_comp_id]
  slide := by
    rintro _ Y V ⟨A,B,f,rfl⟩ hv
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [F.src_arr, F.tgt_arr, right, cyl, cyl, ← F.cut_map]
    exact F.cut_mono (P.map_tensor_left_le ..)

theorem rankTest [C.Length] (p : P.Pure) (v : P.PreservesLen F) :
    (ops h).RankTest OAI.NumberTheory.HeckeWeil.AR.len := by
  intro X Y U V hu hv
  obtain ⟨A,rfl⟩ := h.obj_bij.2 X
  obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
  obtain ⟨x,rfl⟩ := h.cut_surj hu
  obtain ⟨y,rfl⟩ := h.cut_surj hv
  rw [rect, v, v, v, p.len_box]

end Operations

end OAI.NumberTheory.BSD.RADCOM.Carpet
