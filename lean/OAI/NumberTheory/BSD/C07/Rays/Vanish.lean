module

public import OAI.NumberTheory.BSD.C07.Rays.Scene
public import OAI.NumberTheory.BSD.C07.Rays.DualEuler
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Vanishing from the gathering estimate
-/

noncomputable section
open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD.C07.Rays.Scene
open ShaFiniteness HeckeWeil.AR OrderDual EP AG Filter
open scoped HeckeWeil.AR.DualLen ComplexOrder

public section
variable [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.PDDAPI] [_root_.OAI.NumberTheory.BSD.LexSiteAPI]
  [_root_.OAI.NumberTheory.BSD.EP.EulerAPI]
variable {C : Stage} {E : Geo} {Y Z J : Scope} {F : LexMod (widthChart E J) C}
variable {B : Box} {η : Type} {cv ch : Color}

lemma vanish (R : Scene B Y η) (z : η ≃ Z)
    (hy : Uniform Y cv) (hz : Uniform Z ch) (hJ : Y ∪ Z = J) (X : F.Cut)
    (hf : F.Good (diag Y Z R.small))
    (hx : X.Good (diag Y Z R.small))
    (bound : ∀ t, R.D.Large t →
      len (toDual (X.eval (R.path z t))) ≤ (F.eval (R.path z t)).vol * (R.D.K / t)) :
    (u R.v * u (R.w z)) • X.dualEuler = 0 := by
  subst J
  have nonneg : ((u R.v * u (R.w z)) • X.dualEuler).Nonneg (diag Y Z R.small) := by
    rw [mul_smul]
    exact ((X.dualEuler_nonneg hf hx).u _).u _
  have margin := R.margin z hy hz (le_refl 0)
  refine nonneg.eq_zero (X.dualEuler_on.op _) margin (le_antisymm ?_ ?_)
  · have hv : SqRow R.v := .inl ⟨_, (R.v_good hy).1.toRealRow⟩
    have hw : SqRow (R.w z) := .inl ⟨_, (R.w_good z hz).1.toRealRow⟩
    refine coefficient_nonpos _ F.volEuler _ hv hw R.D.K ?_
    filter_upwards [R.D.eventually_large] with t ht
    dsimp only
    have good := R.path_good z hy hz t
    have m := R.margin z hy hz ht.pos.le
    rw [← R.path_increment z, LexMod.Cut.dualEuler_eval (hf.of_pd good m) (hx.of_pd good m),
      F.volEuler_eval (hf.of_pd good m)]
    exact bound t ht
  · exact nonneg.eval (sub_nonneg.mp margin.nonneg)

end
end OAI.NumberTheory.BSD.C07.Rays.Scene
