module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel

/-!
# Basic calculations in Sheet tensors

`open Ob Arr`. Endpoint lemmas such as `src_mul` marked simp.
`id_one`, `id_mul` explicitly expand identity of a tensor (not simp).
`comp_mul_comp` for interchange. `swap_nat` swap naturality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C : Sheet} [C.Tensor]
variable {X X' Y Y' Z : C.Ob} {f g h k : C.Arr}

theorem Ob.id_one : (1 : C.Ob).id = 1 := Tensor.id_one
theorem Ob.id_mul (X Y : C.Ob) : (X*Y).id = X.id * Y.id := Tensor.id_mul ..

namespace Arr

@[simp] theorem src_one : (1 : C.Arr).src = 1 := by rw [← id_one, src_id]
@[simp] theorem tgt_one : (1 : C.Arr).tgt = 1 := by rw [← id_one, tgt_id]

theorem one_on : (1 : C.Arr) :ₒ 1 ⟶ 1 := ⟨src_one, tgt_one⟩

@[simp] theorem iso_one : (1 : C.Arr).Iso := by rw [← id_one]; exact iso_id _
@[simp] theorem epi_one : (1 : C.Arr).Epi := iso_one.epi
@[simp] theorem mono_one : (1 : C.Arr).Mono := iso_one.mono

@[simp] theorem src_mul (f g : C.Arr) : (f*g).src = f.src * g.src := Tensor.src_mul ..
@[simp] theorem tgt_mul (f g : C.Arr) : (f*g).tgt = f.tgt * g.tgt := Tensor.tgt_mul ..

theorem On.mul (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') :
    f * g :ₒ X*Y ⟶ X'*Y' := by
  simp [hf.src,hg.src,hf.tgt,hg.tgt]

theorem Par.mul (hf : f.Par h) (hg : g.Par k) : (f*g).Par (h*k) := by
  simp [hf.src,hg.src,hf.tgt,hg.tgt]

@[simp] theorem comp_one (e : f.src = 1) : f ⊚ 1 = f := by
  rw [← id_one, comp_id e]

@[simp] theorem one_comp (e : f.tgt = 1) : 1 ⊚ f = f := by
  rw [← id_one, id_comp e]

theorem comp_mul_comp (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    (f ⊚ g) * (h ⊚ k) = f * h ⊚ g * k :=
  Tensor.comp_mul_comp e e'

theorem comp_mul_id (e : g.tgt = f.src) (X : C.Ob) :
    (f ⊚ g) * X.id = f * X.id ⊚ g * X.id := by
  rw [← comp_mul_comp e rfl, comp_id (src_id X)]

theorem id_mul_comp (X : C.Ob) (e : g.tgt = f.src) :
    X.id * (f ⊚ g) = X.id * f ⊚ X.id * g := by
  rw [← comp_mul_comp rfl e, comp_id (src_id X)]

theorem mul_eq_comp (f g : C.Arr) :
    f * g = f * g.tgt.id ⊚ f.src.id * g := by
  rw [← comp_mul_comp rfl rfl, comp_id rfl, id_comp rfl]

theorem mul_eq_comp' (f g : C.Arr) :
    f * g = f.tgt.id * g ⊚ f * g.src.id := by
  rw [← comp_mul_comp rfl rfl, id_comp rfl, comp_id rfl]

end Arr

namespace Ob

theorem swap_on (X Y : C.Ob) : X.swap Y :ₒ X*Y ⟶ Y*X :=
  Tensor.braid_on ..

@[simp] theorem src_swap (X Y : C.Ob) : (X.swap Y).src = X*Y := (swap_on ..).src
@[simp] theorem tgt_swap (X Y : C.Ob) : (X.swap Y).tgt = Y*X := (swap_on ..).tgt

@[simp] theorem swap_swap (X Y : C.Ob) : X.swap Y ⊚ Y.swap X = (Y*X).id :=
  Tensor.braid_braid ..

@[simp] theorem mono_swap (X Y : C.Ob) : (X.swap Y).Mono :=
  mono_of_left_inv (g := Y.swap X) (by rw [swap_swap, src_swap])

@[simp] theorem epi_swap (X Y : C.Ob) : (X.swap Y).Epi :=
  epi_of_right_inv (g := Y.swap X) (by rw [swap_swap, tgt_swap])

@[simp] theorem iso_swap (X Y : C.Ob) : (X.swap Y).Iso := ⟨mono_swap .., epi_swap ..⟩

theorem swap_nat (f g : C.Arr) :
    f.tgt.swap g.tgt ⊚ f * g = g * f ⊚ f.src.swap g.src :=
  Tensor.braid_nat ..

theorem swap_nat_on (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') :
    X'.swap Y' ⊚ f * g = g * f ⊚ X.swap Y := by
  rw [← hf.tgt, ← hg.tgt, swap_nat, hf.src, hg.src]

theorem swap_nat_of_tgt (hf : f.tgt = X) (hg : g.tgt = Y) :
    X.swap Y ⊚ f * g = g * f ⊚ f.src.swap g.src := by
  rw [← hf, ← hg, swap_nat]

theorem swap_nat_of_src (hf : f.src = X) (hg : g.src = Y) :
    f.tgt.swap g.tgt ⊚ f * g = g * f ⊚ X.swap Y := by
  rw [swap_nat, hf, hg]

theorem swap_conj (f g : C.Arr) :
    f.tgt.swap g.tgt ⊚ f * g ⊚ g.src.swap f.src = g * f := by
  rw [← comp_assoc, swap_nat, comp_assoc, swap_swap, comp_id (src_mul ..)]

theorem swap_mul_left (X Y Z : C.Ob) :
    (X*Y).swap Z = X.swap Z * Y.id ⊚ X.id * Y.swap Z :=
  Tensor.braid_mul ..

theorem swap_mul_right (X Y Z : C.Ob) :
    X.swap (Y*Z) = Y.id * X.swap Z ⊚ X.swap Y * Z.id := by
  apply (epi_swap (Y*Z) X).cancel (by simp) (by simp [mul_assoc])
  rw [swap_swap, swap_mul_left, comp_assoc,
      ← comp_assoc (X.swap Y * Z.id), ← comp_mul_id, swap_swap, ← id_mul,
      id_comp, ← id_mul_comp, swap_swap, ← id_mul, mul_assoc]
  all_goals simp [mul_assoc]

@[simp] theorem swap_one_left (X : C.Ob) :
    (1 : C.Ob).swap X = X.id := by
  apply (epi_swap 1 X).cancel (by simp) (by simp)
  rw [id_comp (by simp)]
  simpa only [one_mul,id_one,mul_one] using (swap_mul_left 1 1 X).symm

@[simp] theorem swap_one_right (X : C.Ob) :
    X.swap 1 = X.id := by
  simpa only [swap_one_left,comp_id (show (X.swap 1).src = X from by simp),one_mul]
    using swap_swap X 1

theorem swap_braid (X Y Z : C.Ob) :
    Y.swap Z * X.id ⊚ Y.id * X.swap Z ⊚ X.swap Y * Z.id =
      Z.id * X.swap Y ⊚ X.swap Z * Y.id ⊚ X.id * Y.swap Z := by
  rw [← comp_assoc, ← swap_mul_left, swap_nat_of_tgt (by simp) (by simp)]
  rw [src_swap, src_id, swap_mul_left]

theorem Apart.swap (p : X.Apart Y) : X.swap Y = (X*Y).id := p

theorem Apart.eq (p : X.Apart Y) : X*Y = Y*X := by
  simpa using congrArg Arr.tgt p.swap.symm

theorem Apart.commute (p : X.Apart Y) : Commute X Y := p.eq

@[symm] theorem Apart.symm (p : X.Apart Y) : Y.Apart X := by
  have h := swap_swap X Y
  rwa [p.swap, id_comp (tgt_swap ..)] at h

theorem apart_comm : X.Apart Y ↔ Y.Apart X := ⟨Apart.symm,Apart.symm⟩

@[simp] theorem one_apart (X : C.Ob) : (1 : C.Ob).Apart X := by simp [Apart]
@[simp] theorem apart_one (X : C.Ob) : X.Apart 1 := by simp [Apart]

theorem Apart.mul_left (p : X.Apart Z) (q : Y.Apart Z) : (X*Y).Apart Z := by
  unfold Apart
  rw [swap_mul_left, p.swap, q.swap, ← id_mul, ← id_mul,
      mul_assoc, ← q.eq, id_comp (tgt_id _), mul_assoc]

theorem Apart.mul_right (p : X.Apart Y) (q : X.Apart Z) : X.Apart (Y*Z) :=
  (p.symm.mul_left q.symm).symm

/-- Apart from everything. -/
def Central (X : C.Ob) : Prop := ∀ Y, X.Apart Y

@[simp] theorem central_one : (1 : C.Ob).Central := one_apart

theorem Central.mul (p : X.Central) (q : Y.Central) : (X*Y).Central :=
  fun Z => (p Z).mul_left (q Z)

end Ob

namespace Arr

theorem commute_of_apart (s : f.src.Apart g.src) (t : f.tgt.Apart g.tgt) :
    Commute f g := by
  have h := swap_nat f g
  rwa [s.swap,t.swap,id_comp (tgt_mul ..),s.eq,comp_id (src_mul ..)] at h

/-! ### Additivity -/

theorem add_mul_arr (p : f.Par g) (h : C.Arr) :
    (f + g) * h = f * h + g * h := Tensor.add_mul p h

theorem mul_add_arr (h : C.Arr) (p : f.Par g) :
    h * (f + g) = h * f + h * g := by
  apply (mono_swap h.tgt f.tgt).cancel (by simp) (by simp)
  rw [comp_add _ ((Par.refl h).mul p), swap_nat h f,
      swap_nat_of_tgt (f := h) rfl p.symm.tgt,
      swap_nat_of_tgt (g := f+g) rfl (tgt_add ..),
      add_mul_arr p, add_comp (p.mul (Par.refl h)), src_add, p.src]

@[simp] theorem zero_mul_arr (X Y : C.Ob) (f : C.Arr) :
    X.zero Y * f = (X*f.src).zero (Y*f.tgt) := by
  have e := add_mul_arr (Par.refl (X.zero Y)) f
  rw [add_zero_arr] at e
  refine ext (by simp) (by simp) fun x => ?_
  have h := congr_apply e x
  rw [add_apply (Par.refl _)] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

@[simp] theorem mul_zero_arr (f : C.Arr) (X Y : C.Ob) :
    f * X.zero Y = (f.src*X).zero (f.tgt*Y) := by
  rw [← swap_conj, zero_mul_arr]
  simp

@[simp] theorem neg_mul_arr (f g : C.Arr) :
    -f * g = -(f * g) := by
  have p : f.Par (-f) := ⟨rfl,rfl⟩
  have e := add_mul_arr p g
  rw [add_neg_arr, zero_mul_arr] at e
  refine ext (by simp) (by simp) fun x => ?_
  have h := congr_apply e.symm x
  rw [add_apply (p.mul (Par.refl g)), zero_apply] at h
  exact add_left_cancel (h.trans (add_neg_cancel _).symm)

@[simp] theorem mul_neg_arr (f g : C.Arr) :
    f * -g = -(f * g) := by
  rw [← swap_conj, neg_mul_arr, neg_comp, comp_neg, src_neg, tgt_neg, swap_conj]

theorem sub_mul_arr (p : f.Par g) (h : C.Arr) :
    (f - g) * h = f * h - g * h := by
  change (f + -g) * h = f * h + -(g * h)
  rw [add_mul_arr (show f.Par (-g) from p), neg_mul_arr]

theorem mul_sub_arr (h : C.Arr) (p : f.Par g) :
    h * (f - g) = h * f - h * g := by
  change h * (f + -g) = h * f + -(h * g)
  rw [mul_add_arr _ (show f.Par (-g) from p), mul_neg_arr]

end Arr

namespace Ob

theorem full_mul_of_bot_left (h : X.full = ⊥) (Y : C.Ob) :
    (X*Y).full = ⊥ := by
  have hx : X.id = X.zero X := (eq_zero_iff_im (by simp)).mpr (by rw [im_id,h])
  rw [← im_id, id_mul, hx, zero_mul_arr, im_zero]

theorem full_mul_of_bot_right (X : C.Ob) (h : Y.full = ⊥) :
    (X*Y).full = ⊥ := by
  have hy : Y.id = Y.zero Y := (eq_zero_iff_im (by simp)).mpr (by rw [im_id,h])
  rw [← im_id, id_mul, hy, mul_zero_arr, im_zero]

@[simp] theorem full_zero_mul (Y : C.Ob) : (0*Y).full = ⊥ :=
  full_mul_of_bot_left full_zero _

@[simp] theorem full_mul_zero (X : C.Ob) : (X*0).full = ⊥ :=
  full_mul_of_bot_right _ full_zero

section
variable [C.Ab] [C.StrictZero]

instance : MonoidWithZero C.Ob where
  zero_mul Y := StrictZero.eq_zero _ (full_zero_mul Y)
  mul_zero X := StrictZero.eq_zero _ (full_mul_zero X)

@[simp] theorem zero_apart (X : C.Ob) : (0 : C.Ob).Apart X := by
  unfold Apart
  refine On.ext (swap_on ..) (by simp) ?_
  intro x hx
  simp at hx
  subst x
  simp

@[simp] theorem apart_zero (X : C.Ob) : X.Apart 0 := (zero_apart X).symm

@[simp] theorem central_zero : (0 : C.Ob).Central := zero_apart

end

section
variable [C.Tag]

theorem enter_on (X : C.Ob) (r : ℝ) : X.enter r :ₒ X ⟶ X.tag r :=
  Tag.enter_on ..

@[simp] theorem src_enter (X : C.Ob) (r : ℝ) : (X.enter r).src = X :=
  (enter_on ..).src

@[simp] theorem tgt_enter (X : C.Ob) (r : ℝ) : (X.enter r).tgt = X.tag r :=
  (enter_on ..).tgt

@[simp] theorem iso_enter (X : C.Ob) (r : ℝ) : (X.enter r).Iso := Tag.enter_iso ..
@[simp] theorem epi_enter (X : C.Ob) (r : ℝ) : (X.enter r).Epi := (iso_enter ..).epi
@[simp] theorem mono_enter (X : C.Ob) (r : ℝ) : (X.enter r).Mono := (iso_enter ..).mono

theorem tag_apart (X Y : C.Ob) {r s : ℝ} (h : r ≠ s) :
    (X.tag r).Apart (Y.tag s) := Tag.apart X Y h

end
end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
