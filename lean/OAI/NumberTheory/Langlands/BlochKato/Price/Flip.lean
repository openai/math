module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Opposite
public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueSite

/-! # Opposite site -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac
open MulOpposite

section
variable {A T : Type} [Mul A] [Mul T] {F G f g : T → A}
    (h : Between F G f g)
include h

lemma Between.reverse {S : Type} [Mul S] (v : S → T)
    (hv : ∀ x y, v (x*y) = v y * v x) :
    Between (fun x => op (F (v x))) (fun x => op (G (v x)))
      (fun x => op (g (v x))) (fun x => op (f (v x))) where
  fr x y := by rw [hv, ← op_mul, h.gl]
  fl x y := by rw [hv, ← op_mul, h.gr]
  gr x y := by rw [hv, ← op_mul, h.fl]
  gl x y := by rw [hv, ← op_mul, h.fr]
  fg x y := by rw [hv, ← op_mul, h.fg]
  gf x y := by rw [hv, ← op_mul, h.gf]

lemma Between.inverse (x : T) (e : A) (hx : x*x = x)
    (hF : F x = e) (hG : G x = e) (hf : f x = e) :
    g x = e := by
  have k := h.gf x x
  rw [hx, hF, hf, ← hG, h.gr, hx, hG] at k
  exact k

end

variable {O : Type} [CommRing O] (D : Site O)

namespace FlipSite

abbrev flip0 : D.R ≃ₗ[O] D.Rᵐᵒᵖ := opLinearEquiv O

def flip1 : (D.R →ₗ[O] D.R) ≃ₗ[O]
    (D.Rᵐᵒᵖ →ₗ[O] D.Rᵐᵒᵖ) :=
  LinearEquiv.arrowCongr (flip0 D) (flip0 D)

def flip2 : (D.R →ₗ[O] D.R →ₗ[O] D.R) ≃ₗ[O]
    (D.Rᵐᵒᵖ →ₗ[O] D.Rᵐᵒᵖ →ₗ[O] D.Rᵐᵒᵖ) :=
  LinearEquiv.arrowCongr (flip0 D) (flip1 D)

def flip3 : (D.R →ₗ[O] D.R →ₗ[O] D.R →ₗ[O] D.R) ≃ₗ[O]
    (D.Rᵐᵒᵖ →ₗ[O] D.Rᵐᵒᵖ →ₗ[O] D.Rᵐᵒᵖ →ₗ[O] D.Rᵐᵒᵖ) :=
  LinearEquiv.arrowCongr (flip0 D) (flip2 D)

def draft : Draft O where
  R := D.Rᵐᵒᵖ
  Obj x := D.Obj x.unop
  obj_zero := D.obj_zero
  idem h := unop_injective (D.idem h)
  obj_add h k s t := D.obj_add h k (congrArg unop t) (congrArg unop s)
  units x y := by
    obtain ⟨e, h, ⟨a, b⟩, c, d⟩ := D.units x.unop y.unop
    exact ⟨op e, h, ⟨unop_injective b, unop_injective a⟩,
      unop_injective d, unop_injective c⟩
  e := op D.e
  t := flip2 D D.t
  tt a b x y := unop_injective (D.tt x.unop y.unop a.unop b.unop)
  obj_e := D.obj_e
  obj_t h k := D.obj_t h k
  te := unop_injective D.te

/-- Object of opposite-category from unflipped idempotent. -/
def atOp (u : D.Frame) {x : (draft D).R} (h : (draft D).Obj x) :
    (D.venue u).ac.op := (show D.venue u from ⟨unop x, h⟩).op

end FlipSite

open FlipSite

/-- Opposite site. Frame only needed for a proof of coherence
via corner Venue. -/
def Site.op (u : D.Frame) : Site O where
  toDraft := draft D
  L := flip1 D D.Linv
  Linv := flip1 D D.L
  Rho := flip1 D D.Rinv
  Rinv := flip1 D D.Rho
  B := flip2 D D.B.flip
  A := flip3 D D.Ainv
  Ainv := flip3 D D.A
  left := D.left.reverse unop (by intros; rfl)
  right := D.right.reverse unop (by intros; rfl)
  braid := D.braid.reverse (fun x : D.Rᵐᵒᵖ × D.Rᵐᵒᵖ => (x.1.unop, x.2.unop))
    (by intros; rfl)
  assoc := D.assoc.reverse (fun x : D.Rᵐᵒᵖ × D.Rᵐᵒᵖ × D.Rᵐᵒᵖ =>
    (x.1.unop, x.2.1.unop, x.2.2.unop)) (by intros; rfl)
  pentagon hx hy hz hw := unop_injective <|
    congrArg (fun f => stamp (Mor.unop f))
      (tPentagon (atOp D u hx) (atOp D u hy) (atOp D u hz) (atOp D u hw))
  hexagon hx hy hz := unop_injective <|
    congrArg (fun f => stamp (Mor.unop f))
      (tHexagon (atOp D u hx) (atOp D u hy) (atOp D u hz))
  triangle hx hy := unop_injective <|
    congrArg (fun f => stamp (Mor.unop f))
      (tTriangle (atOp D u hx) (atOp D u hy))
  Le := unop_injective
    (D.left.inverse _ _ (D.idem D.obj_e) D.te rfl D.Le)
  Re := unop_injective
    (D.right.inverse _ _ (D.idem D.obj_e) D.te rfl D.Re)
  Be := unop_injective D.Be
  Ae := unop_injective (D.assoc.inverse (D.e, D.e, D.e) D.e
    (by simp [Prod.mk_mul_mk, D.idem D.obj_e]) (by simp [D.te])
    (by simp [D.te]) D.Ae)

def Site.opFrame (u : D.Frame) : (D.op u).Frame where
  c j := MulOpposite.op (u.r j)
  r j := MulOpposite.op (u.c j)
  ce _ := unop_injective (u.er _)
  er _ := unop_injective (u.ce _)
  rc i j := by
    have k := u.rc j i
    split
    · rw [ite_eq_left ‹i = j›.symm] at k
      exact unop_injective k
    · rw [ite_eq_right (Ne.symm ‹i ≠ j›)] at k
      exact unop_injective k
  cr _ := u.cr _
  c0 := unop_injective u.r0
  r0 := unop_injective u.c0

namespace Site

def toOpScript (u : D.Frame) : Script (D.venue u).ac.op (D.op u) where
  map f := MulOpposite.op (stamp f.unop)
  obj x := spot_obj x.unop
  add _ _ := rfl
  seq _ _ := rfl
  unit := rfl
  t _ _ := rfl
  L _ := rfl
  R _ := rfl
  B _ _ := rfl
  A _ _ _ := rfl

def toOp (u : D.Frame) :
    TFun (D.venue u).ac.op ((D.op u).venue (D.opFrame u)) :=
  (D.toOpScript u).tfun _

variable (u : D.Frame)

theorem toOp_linear :
    VLinear (C := (D.venue u).op) (D.toOp u) := fun _ _ _ _ => rfl

theorem spot_toOp (x) :
    spot (D.toOp u x) = MulOpposite.op (spot x.unop) := rfl

theorem stamp_toOp {x y} (f : Mor x y) :
    stamp ((D.toOp u).map f) = MulOpposite.op (stamp f.unop) := rfl

theorem toOp_clear_unit : Clear (D.toOp u).unit.hom := ⟨rfl, rfl⟩

theorem toOp_clear_mul (x y) : Clear ((D.toOp u).mul x y).hom := ⟨rfl, rfl⟩

end Site
end OAI.NumberTheory.Langlands.BlochKato.Price
