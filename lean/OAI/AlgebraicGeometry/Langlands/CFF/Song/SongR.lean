module

public import OAI.AlgebraicGeometry.Langlands.CFF.Song
public import OAI.NumberTheory.Langlands.AG.VDivReal

/-! # Song degrees with real coefficients -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space QC

namespace OAI.AlgebraicGeometry.Langlands.CFF.Song

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k}
  {X Y : Space k} {G : GD X} {H : GD Y}

variable (x : Song D G)

def degreeR : EPicR G →ₗ[ℝ] ℝ :=
  RealCoeff.lift ((Rat.castHom ℝ).toAddMonoidHom.comp x.deg)

theorem degreeR_of (a) : x.degreeR (RealCoeff.of a) = x.deg a := by
  rw [degreeR, RealCoeff.lift_of]
  rfl

theorem degreeR_cls (L : ELine G) : x.degreeR (EPicR.cls L) = x.deg L.cls :=
  x.degreeR_of _

theorem degreeR_cls_sum (L : ELine G) {v} (hv : v ≠ 0)
    (S : Finset D.Places) (h : ∀ w ∉ S, x.order L w v = 0) :
    x.degreeR (EPicR.cls L) = ∑ w ∈ S, (x.order L w v : ℝ) := by
  rw [x.degreeR_cls, x.deg_cls_sum L hv S h, Rat.cast_sum]

theorem degreeR_pull {f : X ⟶ Y} (u : GD.Map G H f) (a : EPicR H) :
    x.degreeR (EPicR.pull u a) = (x.map u).degreeR a := by
  induction a using RealCoeff.inductionOn with
  | of' a => rw [EPicR.pull_of, degreeR_of, degreeR_of, deg_pull]
  | add _ _ h i => rw [map_add,map_add,map_add,h,i]
  | smul _ _ h => rw [map_smul,map_smul,map_smul,h]

end OAI.AlgebraicGeometry.Langlands.CFF.Song
