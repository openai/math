module

public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.C03.LocalTensor
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C04.LocalEval.Midpoint
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Point at a place and positive duration

We use `K`, the fixed-duration slice with ordinary weight divided by duration.
Volume multiplicativity for specializing cuts (and their quotients) is from
midpoint flatness at evaluations.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC.Place

variable {A : AC} [A.Tensor] (v : A.Place) {t : ℝ}

private theorem mul_aux (x y : (v.K t).Obj) {c : ℝ}
    (h : v.ord.wt (((v.ordK t).forget.obj x) ⊗ₒ ((v.ordK t).forget.obj y)) =
         c * v.ord.wt ((v.ordK t).forget.obj y))
    (hc : x.vol = c) :
    (x ⊗ₒ y).vol = x.vol * y.vol := by
  rw [hc, ← (v.ordK t).wt_forget, ← (v.ordK t).wt_forget y, v.ordK_wt, v.ordK_wt,
    ← mul_div_assoc]
  exact congrArg (· / t) h

public theorem point_tens_link {C D : Stage} [C.Tensor] [D.Tensor]
    (F : AddFun C D) [F.Monoidal] (X Y : C.Obj) :
    (Iso.refl _).trans (F.tensIso X Y) =
      (F.tensIso X Y).trans ((Iso.refl _).tens (.refl _)) := by
  rw [Iso.refl_tens_refl]
  rfl

@[expose] public section
variable [BarePlace.EvalGap]

theorem vol_RK_tens (ht : 0 < t) (B : A.Bundle) (Z : (v.K t).Obj) :
    (v.RK t B ⊗ₒ Z).vol = (v.RK t B).vol * Z.vol :=
  v.mul_aux (v.RK t B) Z
    (v.ord_wt_R_tens_eval ht B (v.killed_forget Z))
    (v.vol_RK ht B)

theorem vol_specK_quot_tens (ht : 0 < t) (B : A.Bundle) (X : B.Cut) (Z : (v.K t).Obj) :
    ((v.specK t B X).quot ⊗ₒ Z).vol = ((v.specK t B X).quot).vol * Z.vol :=
  v.mul_aux (v.specK t B X).quot Z
    (v.ord_wt_spec_quot_tens ht B X (v.killed_forget Z))
    (by rw [Cut.vol_quot, v.vol_RK ht, v.len_specK ht])

theorem vol_specK_sub_tens (ht : 0 < t) (B : A.Bundle) (X : B.Cut) (Z : (v.K t).Obj) :
    ((v.specK t B X).sub ⊗ₒ Z).vol = ((v.specK t B X).sub).vol * Z.vol :=
  v.mul_aux (v.specK t B X).sub Z
    (v.ord_wt_spec_sub_tens ht B X (v.killed_forget Z))
    (by rw [Cut.vol_sub, v.len_specK ht])

variable [A.TorsionComplete]

/-- Ordinary point of the reduction. -/
@[implicit_reducible] def point (t : ℝ) (ht : 0 < t) : A.Point where
  D := v.K t
  F := v.redK t
  obj := v.RK t
  link B := (v.redK t).root B.obj
  map f := (v.redK t).map f.obj
  rel_map f := (v.redK t).root_map f.obj
  tensIso := v.tensK t
  tensIso_link B B' := point_tens_link (v.redK t) B.obj B'.obj
  spec := v.specK t
  vol_obj := v.vol_RK ht
  len_spec := v.len_specK ht
  respect f _ _ := v.map_specK_le t f
  vol_obj_tens := v.vol_RK_tens ht
  vol_quot_tens := v.vol_specK_quot_tens ht
  vol_sub_tens := v.vol_specK_sub_tens ht
  map_spec_cyl := v.map_tensK_specK t

theorem point_rigid_iff (t : ℝ) (ht : 0 < t) (B : A.Bundle) (X Y : B.Cut) :
    (v.point t ht).Rigid B X Y ↔
      v.spec t B X ⊔ v.spec t B Y = v.spec t B (X ⊔ Y) := by
  rw [← (v.wrapRK t B).injective.eq_iff, map_sup]
  rfl

theorem point_good {ι : Type*} (vs : ι → A.Place) (i : ι) (t : ℝ) (ht : 0 < t) :
    ((vs i).point t ht).Good vs :=
  fun B X Y h => ((vs i).point_rigid_iff t ht B X Y).mpr (h i t ht)

theorem point_cyl (t : ℝ) (ht : 0 < t) (B D : A.Bundle) (X : (v.R t B).Cut) :
    ((v.point t ht).tensIso B D).hom.map
      (v.wrapRK t (B ⊗ᵦ D) (v.cyl t B D X)) =
    ((v.point t ht).obj D).tensRight.cut (v.wrapRK t B X) :=
  v.map_tensK_cyl t B D X

theorem point_cyl' (t : ℝ) (ht : 0 < t) (B D : A.Bundle) (Y : (v.R t D).Cut) :
    ((v.point t ht).tensIso B D).hom.map
      (v.wrapRK t (B ⊗ᵦ D) (v.cyl' t B D Y)) =
    ((v.point t ht).obj B).tensLeft.cut (v.wrapRK t D Y) :=
  v.map_tensK_cyl' t B D Y

end
end OAI.NumberTheory.BSD.AC.Place
