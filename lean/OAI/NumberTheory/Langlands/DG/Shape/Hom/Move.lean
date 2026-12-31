module

public import OAI.NumberTheory.Langlands.DG.ReDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open CategoryTheory

namespace Shape

/-- Shape map. The image of a marked arrow is required to be invertible in
every diagram (it needn't be marked itself). -/
structure Hom (K L : Shape) extends PreShape.Hom K.toPreShape L.toPreShape where
  inv {i j} (a : K.edge i j) (h : K.marked a) {D : DGCat.{0}} (g : Diag L D) :
    IsIso (g.arm (toHom.arrow (K.arrow h)))

namespace Hom

variable {K L : Shape}

abbrev raw (r : K.Hom L) : K.RawHom L := r.toHom

theorem inv_large (r : K.Hom L) {i j} (a : K.edge i j) (h : K.marked a)
    {D : DGCat} (g : Diag L D) :
    IsIso (g.arm (r.arrow (K.arrow h))) :=
  Diag.liftIso _ _ (r.inv a h _)

theorem raw_injective : Function.Injective (raw (K := K) (L := L)) := by
  rintro ⟨r,_⟩ ⟨s,_⟩ h
  cases show r = s from h
  rfl

theorem ext {r s : K.Hom L} (o : ∀ i, r.obj i = s.obj i)
    (m : ∀ {i j} (a : K.edge i j), r.map a ≍ s.map a) : r = s :=
  raw_injective (PreShape.Hom.ext o @m)

abbrev ofMarked (r : K.RawHom L)
    (h : ∀ {i j} (a : K.edge i j), K.marked a → L.marked (r.map a)) :
    K.Hom L where
  toHom := r
  inv a e _ g := g.arm_isIso (h a e)

abbrev id (K : Shape) : K.Hom K := ofMarked K.rid fun _ h => h


variable {C : DGCat.{u}} {D : DGCat.{v}} (r : K.Hom L) (F : Strict C D)

theorem both_equation {f : L.Obj → C.Obj} (x : L.Co C f f) (h : Equation x) :
    Equation (coBoth r.raw F x) := by
  unfold Equation at *
  have e : (K.Co D _ _).d (coBoth r.raw F x) = coBoth r.raw F ((L.Co C _ _).d x) :=
    (bothMap r.raw F).d x
  rw [e, ← both_conv, ← map_add, h, map_zero]

abbrev moveObj (f : Diag L C) : Diag K D where
  obj := reassign r.raw F f.ob
  tau := coBoth r.raw F f.tau
  deg := (bothMap r.raw F).deg f.deg
  eqn := r.both_equation F f.tau f.equation
  point i := by rw [val_both,r.raw.map_point,f.point,map_zero]
  mark a h := by
    have e := r.inv_large a h f
    refine ⟨F.zmap (f.armZ (r.arrow (K.arrow h))), ?_, ?_⟩
    · rw [val_both]; rfl
    · exact inferInstanceAs (IsIso (F.h.map (f.arm (r.arrow (K.arrow h)))))

open Diag

variable {f g : Diag L C}

theorem moveTau : (r.moveObj F f).tau = coBoth r.raw F f.tau := rfl

def moveLin : (L ⤇ C).hom f g →ₗ[ℚ] (K ⤇ D).hom (r.moveObj F f) (r.moveObj F g) :=
  co.symm.toLinearMap ∘ₗ coBoth r.raw F ∘ₗ co.toLinearMap

theorem co_move (x : (L ⤇ C).hom f g) :
    co (r.moveLin F x) = coBoth r.raw F (co x) :=
  co.apply_symm_apply _

theorem deg_move {n} {x : (L ⤇ C).hom f g} (hx : Deg n x) :
    Deg n (r.moveLin F x) := by
  rw [← deg_co_iff,co_move]
  exact (bothMap r.raw F).deg (deg_co_iff.mpr hx)

def moveMap : Chain ((L ⤇ C).hom f g) ((K ⤇ D).hom (r.moveObj F f) (r.moveObj F g)) where
  val := r.moveLin F
  deg := r.deg_move F
  d x := by
    induction x using Gr.induction with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | pure n x hx =>
      apply co.injective
      rw [co_d (r.deg_move F hx),co_move,co_move,co_d hx,map_sub,map_add,map_smul,
        both_conv,both_conv,moveTau,moveTau]
      have e : (K.Co D _ _).d (coBoth r.raw F (co x)) =
          coBoth r.raw F ((L.Co C _ _).d (co x)) :=
        (bothMap r.raw F).d _
      rw [e]

/-- Simultaneous restriction of shape and postcomposition. -/
abbrev move : Strict (L ⤇ C) (K ⤇ D) where
  obj := r.moveObj F
  map := r.moveMap F
  map_id f := by
    apply co.injective
    change co (r.moveLin F ((L ⤇ C).id f)) = _
    rw [co_move,co_id,both_unit,co_id]
  map_comp y x := by
    apply co.injective
    change co (r.moveLin F ((L ⤇ C).comp y x)) =
      co ((K ⤇ D).comp (r.moveLin F y) (r.moveLin F x))
    rw [co_move,co_comp,co_comp,co_move,co_move,both_conv]

theorem move_on (f : Diag L C) {i j} (a : K.edge i j) :
    ((r.move F).obj f).on a = F.map (f.on (r.map a)) :=
  val_both r.raw F f.tau a

theorem eval_move (x : (L ⤇ C).hom f g) {i j} (a : K.edge i j) :
    eval ((r.move F).map x) a = F.map (eval x (r.map a)) := by
  change eval (r.moveLin F x) a = _
  rw [eval_eq,co_move,val_both]
  rfl

end Hom
end Shape
end OAI.NumberTheory.Langlands.DG
