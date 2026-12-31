module

public import OAI.NumberTheory.Langlands.DG.ReDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable {K : Shape} {D : DGCat} {f : K.Obj → D.Obj}

theorem Equation.val_cycle {p : K.Co D f f} (e : Equation p) (hp : Deg 1 p)
    (pt : ∀ i, val p (K.point i) = 0) {i j} {a : K.edge i j} (ha : K.Arrow a) :
    ∃ z : D.Z (f i) (f j), z.1 = val p a := by
  refine ⟨⟨_, hp.val ha.deg, ?_⟩,rfl⟩
  have t := congrArg (fun q => val q a) e
  dsimp only at t
  rw [map_add,LinearMap.add_apply,val_d hp,val_conv _ hp,ha.d,ha.delta,map_add,cross_join,
    cross_join,Gr.signs_apply _ (K.deg_point j),mul_zero,sign_zero,one_smul,pt,pt] at t
  simpa using t

end Shape
end OAI.NumberTheory.Langlands.DG
