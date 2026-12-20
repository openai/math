module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Grow
public import OAI.NumberTheory.BSD.RADCOM.Cat.ForkTensor

/-!
# Doubling a pack

At left site i, the biproduct presentation is `(P.l i).twice`; at pair (i,j),
`P.fork i j`. The arrows are also called `P.in0 i`, etc. and `P.i0 i j`, etc.

Amplifying by the bit doubles arrows diagonally and cuts by box.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP.Pack
open OAI.NumberTheory.HeckeWeil.AR Sheet Sheet.Arr Sheet.Ob

universe u
variable {C : Sheet} [C.Tensor] {I J : Type u}
section
variable (P : Pack C I J) (i : I) (j : J)

def fork : C.Fork :=
  ((P.l i).twice.mulRight (P.r j)).relabel
    (P.obj i j) (P.obj i j) ((P*bit).obj i j) (by wt) (by wt) (by wt)

theorem fork_eq : P.fork i j = (P.l i).twice.mulRight (P.r j) := Fork.relabel_eq ..

@[simp, wt] theorem fork_left : (P.fork i j).left = P.obj i j := rfl
@[simp, wt] theorem fork_right : (P.fork i j).right = P.obj i j := rfl
@[simp, wt] theorem fork_total : (P.fork i j).total = (P*bit).obj i j := rfl

@[wt] theorem in0_eq : P.in0 i = (P.l i).twice.i0 := rfl
@[wt] theorem i0_eq : P.i0 i j = (P.fork i j).i0 := rfl
@[wt] theorem out0_eq : P.out0 i = (P.l i).twice.p0 := rfl
@[wt] theorem p0_eq : P.p0 i j = (P.fork i j).p0 := rfl
@[wt] theorem in1_eq : P.in1 i = (P.l i).twice.i1 := rfl
@[wt] theorem i1_eq : P.i1 i j = (P.fork i j).i1 := rfl
@[wt] theorem out1_eq : P.out1 i = (P.l i).twice.p1 := rfl
@[wt] theorem p1_eq : P.p1 i j = (P.fork i j).p1 := rfl

theorem link_emb {f : C.Arr} (hf : f :ₒ 1 ⟶ 1 ⊞ 1) :
    P.link bit i j ⊚ (P.obj i j).id * f = (P.l i).id * f * (P.r j).id := by
  have h := link_nat P 1 P bit i j (f := (P.l i).id) (g := (P.r j).id) (k := 1)
    (by wt) (by wt) hf (by wt)
  rw [mul_one, mul_one, link_one, ← id_mul] at h
  rwₒ [comp_id] at h
  exact h

theorem link_bit :
    P.link bit i j =
      (P.obj i j).twice.diag (P.fork i j) (P.obj i j).id (P.obj i j).id := by
  apply (P.obj i j).twice.arr_ext (by wt) (by wt)
  · rwₒ [Fork.diag_i0, comp_id, twice_i0, link_emb]
    rfl
  · rwₒ [Fork.diag_i1, comp_id, twice_i1, link_emb]
    rfl

theorem amp_bit [C.Rectangle] (U : I → J → C.Cut) (h : U i j ≤ (P.obj i j).full) :
    P.amp bit U i j = (P.fork i j).box (U i j) (U i j) := by
  rwₒ [amp, link_bit, obj_bit, ← twice_box h, Fork.map_diag_box, map_id, inf_of_le_left h]

theorem grow_bit {P R : Pack C I J} {i : I} {j : J} {f : C.Arr}
    (hf : f :ₒ P.obj i j ⟶ R.obj i j) :
    P.grow R bit i j f = (P.fork i j).diag (R.fork i j) f f := by
  apply (P.iso_link bit i j).epi.cancel (by wt) (by wt)
  rwₒ [grow_link bit hf, link_bit, obj_bit, ← twice_diag hf, link_bit,
    Fork.diag_comp, Fork.diag_comp, comp_id, id_comp]


end

/-! Changing the order of doubling and amplification. -/

variable (P Q : Pack C I J) (i : I) (j : J)

def passL : C.Arr := (P.l i).id * (1 ⊞ 1 : C.Ob).swap (Q.l i)
def passR : C.Arr := ((P*Q).r j).id
def pass : C.Arr := P.passL Q i * P.passR Q j

@[wt] theorem src_passL : (P.passL Q i).src = (P*bit*Q).l i := by unfold passL; wt
@[wt] theorem tgt_passL : (P.passL Q i).tgt = (P*Q*bit).l i := by unfold passL; wt
@[wt] theorem iso_passL : (P.passL Q i).Iso := by unfold passL; wt

@[wt] theorem src_passR : (P.passR Q j).src = (P*bit*Q).r j := by unfold passR; wt
@[wt] theorem tgt_passR : (P.passR Q j).tgt = (P*Q*bit).r j := by unfold passR; wt
@[wt] theorem iso_passR : (P.passR Q j).Iso := by unfold passR; wt

@[wt] theorem src_pass : (P.pass Q i j).src = (P*bit*Q).obj i j := by unfold pass; wt
@[wt] theorem tgt_pass : (P.pass Q i j).tgt = (P*Q*bit).obj i j := by unfold pass; wt
@[wt] theorem iso_pass : (P.pass Q i j).Iso := by unfold pass; wt

private theorem pass_I {f : C.Arr} (h : f :ₒ 1 ⟶ 1 ⊞ 1) :
    P.pass Q i j ⊚ P.grow (P*bit) Q i j ((P.l i).id * f * (P.r j).id) =
      ((P*Q).l i).id * f * ((P*Q).r j).id := by
  have k : (Q.l i).id :ₒ Q.l i ⟶ Q.l i := by wt
  rwₒ [grow_mul, pass, ← comp_mul_comp, passR, id_comp, ← id_mul (P.r j), r_mul,
    passL, mul_assoc (P.l i).id f, ← id_mul_comp,
    swap_nat_on h k, swap_one_left, comp_id, l_mul, id_mul (P.l i),
    mul_assoc (P.l i).id (Q.l i).id f]

private theorem pass_P {f : C.Arr} (h : f :ₒ 1 ⊞ 1 ⟶ 1) :
    ((P*Q).l i).id * f * ((P*Q).r j).id ⊚ P.pass Q i j =
      (P*bit).grow P Q i j ((P.l i).id * f * (P.r j).id) := by
  have k : (Q.l i).id :ₒ Q.l i ⟶ Q.l i := by wt
  rwₒ [grow_mul, pass, ← comp_mul_comp, passR, id_comp, ← id_mul (P.r j), r_mul,
    passL, l_mul, id_mul (P.l i), mul_assoc (P.l i).id (Q.l i).id, ← id_mul_comp,
    ← swap_nat_on h k, swap_one_left, id_comp, mul_assoc (P.l i).id f]

theorem pass_i0 :
    P.pass Q i j ⊚ P.grow (P*bit) Q i j (P.fork i j).i0 =
      ((P*Q).fork i j).i0 :=
  pass_I P Q i j (f := (1 : C.Ob).inl 1) (by wt)

theorem p0_pass :
    ((P*Q).fork i j).p0 ⊚ P.pass Q i j =
      (P*bit).grow P Q i j (P.fork i j).p0 :=
  pass_P P Q i j (f := (1 : C.Ob).fst 1) (by wt)

theorem pass_i1 :
    P.pass Q i j ⊚ P.grow (P*bit) Q i j (P.fork i j).i1 =
      ((P*Q).fork i j).i1 :=
  pass_I P Q i j (f := (1 : C.Ob).inr 1) (by wt)

theorem p1_pass :
    ((P*Q).fork i j).p1 ⊚ P.pass Q i j =
      (P*bit).grow P Q i j (P.fork i j).p1 :=
  pass_P P Q i j (f := (1 : C.Ob).snd 1) (by wt)

/-- Doubled matrix after amplifying versus amplification of doubled matrix. -/
theorem pass_mat {a b c d : C.Arr} (h : (P.fork i j).Fits (P.fork i j) a b c d) :
    ((P*Q).fork i j).mat ((P*Q).fork i j)
      (P.grow P Q i j a) (P.grow P Q i j b) (P.grow P Q i j c) (P.grow P Q i j d) ⊚
      P.pass Q i j =
        P.pass Q i j ⊚ (P*bit).grow (P*bit) Q i j
          ((P.fork i j).mat (P.fork i j) a b c d) := by
  apply ((P*Q).fork i j).arr_ext' (by wt) (by wt)
  · rwₒ [← comp_assoc, ← comp_assoc _ (P.pass ..), p0_pass, ← grow_comp,
      Fork.p0_mat, Fork.p0_mat, add_comp, comp_assoc, comp_assoc,
      p0_pass, p1_pass, ← grow_comp, ← grow_comp, grow_add]
  · rwₒ [← comp_assoc, ← comp_assoc _ (P.pass ..), p1_pass, ← grow_comp,
      Fork.p1_mat, Fork.p1_mat, add_comp, comp_assoc, comp_assoc,
      p0_pass, p1_pass, ← grow_comp, ← grow_comp, grow_add]

end OAI.NumberTheory.BSD.RADCOM.MRP.Pack
