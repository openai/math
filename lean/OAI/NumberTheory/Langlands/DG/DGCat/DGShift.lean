module

public import OAI.NumberTheory.Langlands.DG.DGCat.Twist

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

variable {C : DGCat}

namespace Shift

variable {X Y Z : C.Obj} {n : ℤ}
  (s : C.Shift X n) (t : C.Shift Y n) (u : C.Shift Z n)

theorem d_from : (C.hom _ _).d s.from_ = 0 := by
  have e := C.d_comp s.to_ s.from_deg
  rw [s.left_inv,C.d_id,s.d_to,map_zero,smul_zero,add_zero] at e
  rw [← C.comp_id ((C.hom _ _).d s.from_), ← s.right_inv, ← C.assoc, ← e,map_zero]
  rfl

def moveLin : C.hom X Y →ₗ[ℚ] C.hom s.obj t.obj :=
  C.comp t.to_ ∘ₗ C.comp.flip s.from_ ∘ₗ (C.hom X Y).signs n

theorem moveLin_formula {m} {x : C.hom X Y} (hx : Deg m x) :
    s.moveLin t x = sign (n*m) • C.comp t.to_ (C.comp x s.from_) := by
  rw [moveLin,LinearMap.comp_apply,LinearMap.comp_apply,
    Gr.signs_apply _ hx,map_smul,map_smul]
  rfl

def move : Chain (C.hom X Y) (C.hom s.obj t.obj) where
  val := s.moveLin t
  deg := by
    intro m x hx
    have h := C.comp_deg t.to_deg (C.comp_deg hx s.from_deg)
    rw [show -n+(m+n)=m by omega] at h
    rw [moveLin_formula _ _ hx]
    exact h.smul _
  d x := by
    induction x using Gr.induction with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

    | pure _ _ hx =>
      rw [moveLin_formula _ _ hx,moveLin_formula _ _ hx.d,map_smul,
        C.d_comp _ t.to_deg,t.d_to,C.d_comp _ hx,s.d_from]
      simp [smul_smul,mul_add,sign_add]

theorem move_id : s.move s (C.id X) = C.id _ := by
  change s.moveLin s (C.id X) = _
  rw [moveLin_formula _ _ (C.id_deg _), C.id_comp,s.right_inv,mul_zero,sign_zero,one_smul]

theorem move_comp (y : C.hom Y Z) (x : C.hom X Y) :
    s.move u (C.comp y x) = C.comp (t.move u y) (s.move t x) := by
  change s.moveLin u (C.comp y x) = C.comp (t.moveLin u y) (s.moveLin t x)
  induction y using Gr.induction with
  | add _ _ h k => rw [map_add,LinearMap.add_apply,map_add,h,k,map_add,map_add,LinearMap.add_apply]
  | pure _ _ hy =>
    induction x using Gr.induction with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | pure _ _ hx =>
      rw [moveLin_formula _ _ (C.comp_deg hy hx),moveLin_formula _ _ hy,
        moveLin_formula _ _ hx,mul_add,sign_add]
      simp only [map_smul,LinearMap.smul_apply,C.assoc]
      rw [← C.assoc t.from_ t.to_,t.left_inv,C.id_comp,smul_smul]
      ring_nf

end Shift

/-- Chosen strict shift functor. -/
@[instance_reducible]
def shiftF (C : DGCat) [Stable C] (n : ℤ) : Strict C C where
  obj X := (C.shift X n).obj
  map := (C.shift _ n).move (C.shift _ n)
  map_id _ := Shift.move_id _
  map_comp _ _ := Shift.move_comp ..

end DGCat
end OAI.NumberTheory.Langlands.DG
