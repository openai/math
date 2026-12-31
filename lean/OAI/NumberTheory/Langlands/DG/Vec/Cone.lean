module

public import OAI.NumberTheory.Langlands.DG.Vec.Shift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open _root_.CategoryTheory Limits

variable {X Y Z : vec.Obj}

namespace Cone

@[instance_reducible] def product (G H : Gr) : Gr where
  carrier := G × H
  wt := G.wt.prodMap H.wt
  ind P pure add := by
    rintro ⟨x,y⟩
    rw [show (x,y) = (x,0)+(0,y) by simp]
    apply add
    · induction x using Gr.induction with
      | pure i x d => exact pure i _ (Prod.ext d (Deg.zero ..))
      | add a b p q => simpa using add _ _ p q
    · induction y using Gr.induction with
      | pure i y d => exact pure i _ (Prod.ext (Deg.zero ..) d)
      | add a b p q => simpa using add _ _ p q

variable (f : vec.Z X Y)

@[instance_reducible] def gr (X Y : vec.Obj) : Gr :=
  product Y.toGr (shiftedGr X 1)

theorem deg (n : ℤ) (y : Y) (x : X) :
    @Deg (gr X Y) n (y,x) ↔ Deg n y ∧ Deg (1+n) x := by
  rw [← shiftedGr_deg,Deg]
  exact Prod.ext_iff

def d : (Y × X) →ₗ[ℚ] (Y × X) :=
  ((Y.d ∘ₗ LinearMap.fst _ _ _) + (chain f).val ∘ₗ LinearMap.snd _ _ _).prod
    (-X.d ∘ₗ LinearMap.snd _ _ _)

theorem d_apply (y : Y) (x : X) :
    d f (y,x) = (Y.d y + chain f x, -X.d x) := rfl

@[instance_reducible] def obj : vec.Obj := {
  toGr := gr X Y
  d := d f
  d_deg := by
    rintro n ⟨y,x⟩ h
    obtain ⟨dy,dx⟩ := (deg n y x).mp h
    rw [d_apply,deg]
    refine ⟨dy.d.add ?_, ?_⟩
    · rw [add_comm]; exact (chain f).deg dx
    · rw [← add_assoc]; exact dx.d.neg
  dd := by
    rintro ⟨y,x⟩
    rw [d_apply,d_apply,map_add,Y.dd,(chain f).d,map_neg,map_neg,X.dd,
      zero_add,add_neg_cancel,neg_neg]
    rfl
}

def i : Chain Y (obj f) where
  val := LinearMap.inl ℚ Y X
  deg h := (deg _ _ 0).mpr ⟨h,.zero ..⟩
  d y := by
    change d f (y,0) = _
    rw [d_apply,map_zero,map_zero,neg_zero,add_zero]
    rfl

def p : vec.hom (obj f) Y :=
  lift (LinearMap.fst ℚ Y X) 0 (by
    rintro n ⟨y,x⟩ h
    rw [zero_add]
    exact ((deg n y x).mp h).1)

def j : vec.hom X (obj f) :=
  lift (LinearMap.inr ℚ Y X) (-1) (by
    intro n x h
    refine (deg _ _ x).mpr ⟨.zero ..,?_⟩
    rwa [← add_assoc,add_neg_cancel,zero_add])

def q : vec.hom (obj f) X :=
  lift (LinearMap.snd ℚ Y X) 1 (by
    rintro n ⟨y,x⟩ h; exact ((deg n y x).mp h).2)

theorem j_deg : Deg (-1) (j f) := lift_deg ..

def out : vec.Cone f where
  obj := obj f
  i := cycle (i f)
  p := p f
  j := j f
  q := q f
  p_deg := lift_deg ..
  j_deg := j_deg f
  q_deg := lift_deg ..
  d_j := by
    apply ext
    intro x
    rw [act_d (j_deg f),sign_neg,sign_one,neg_smul,one_smul,sub_neg_eq_add]
    change d f (0,x) + (0,X.d x) = (chain f x,0)
    rw [d_apply,Prod.mk_add_mk,map_zero,zero_add,add_zero,neg_add_cancel]
  pi := rfl
  qj := rfl
  pj := rfl
  qi := rfl
  total := ext (by
    rintro ⟨y,x⟩
    change (y,(0:X)) + (0,x) = (y,x)
    simp)

end Cone

instance : Stable vec where
  zero := by
    let X : vec.Obj := Ch.pure 0 (Empty → ℚ)
    have : Subsingleton X := inferInstanceAs (Subsingleton (Empty → ℚ))
    exact ⟨X,ext (fun _ => Subsingleton.elim ..)⟩
  cone f := ⟨Cone.out f⟩
  shift X n := ⟨Vec.shift X n⟩

end Vec
end OAI.NumberTheory.Langlands.DG
