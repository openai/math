module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark.Circle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FiniteType
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Kunneth

/-!
Betti of a product with a circle.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : Type} [CommRing R]

namespace CircleMark
variable (c : CircleMark Y)
variable (X R)

/-- The coordinates for Betti of a product with a marked circle. -/
public lemma bijective_product :
    Bijective fun xy : Betti X R × Betti X R ↦
      bOuter X Y R xy.1 (bOne Y R) + bOuter X Y R xy.2 (c.winding R) := by
  have := c.free ℤ
  have h := c.finiteType.kunneth_free X R
  let f : Betti X R →ₗ[R] Betti Y R →ₗ[R] Betti X R × Betti X R :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (bAtPt c.base y • x, evalLoop c.loop y • x)
          map_add' := by intros; simp [add_smul]
          map_smul' := by intros; simp [mul_smul] }
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp <;> exact smul_comm .. }
  have eqn (x y) : h.lift f (bOuter X Y R x y) =
      (bAtPt c.base y • x, evalLoop c.loop y • x) := h.lift_pair ..
  refine bijective_iff_has_inverse.mpr ⟨h.lift f,?_,?_⟩
  · intro xy
    simp [eqn,bAtPt_winding,evalLoop_winding]
  · intro z
    dsimp only
    induction z using h.induction with
    | pair x y =>
      change bOuter X Y R (h.lift f (bOuter X Y R x y)).1 _ +
        bOuter X Y R (h.lift f (bOuter X Y R x y)).2 _ = bOuter X Y R x y
      rw [eqn]; dsimp only
      rw [(bOuter_bilinear ..).smul_left, (bOuter_bilinear ..).smul_left,
        ← (bOuter_bilinear ..).smul_right, ← (bOuter_bilinear ..).smul_right,
        ← map_add,c.decomp_smul]
    | add z w hz hw =>
      rw [map_add, Prod.fst_add,Prod.snd_add,map_add,map_add,
        AddMonoidHom.add_apply,AddMonoidHom.add_apply,add_add_add_comm,hz,hw]

end CircleMark

/-- Power pull killing the circle summand. -/
public theorem Sing.bPull_prod_circle_pow (m : ℕ) (hm : (m:R) = 0) (z : Circle)
    (a : Betti (X × Circle) R) :
    bPull (continuous_fst.prodMk (continuous_snd.pow m)) R a =
      bPull (f := fun p : X × Circle ↦ (p.1,z)) (continuous_fst.prodMk continuous_const) R a := by
  have := CircleMark.circle.free ℤ
  have h := CircleMark.circle.finiteType.kunneth_free X R
  induction a using h.induction with
  | pair x y =>
    exact (bPull_prod_bOuter continuous_id (continuous_id'.pow m) x y).trans <|
      (congrArg _ (CircleMark.bPull_circle_pow m hm z y)).trans
        (bPull_prod_bOuter continuous_id continuous_const x y).symm
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
