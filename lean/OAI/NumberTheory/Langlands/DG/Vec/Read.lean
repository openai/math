module

public import OAI.NumberTheory.Langlands.DG.Vec.Action
public import OAI.NumberTheory.Langlands.DG.Linear
public import OAI.NumberTheory.Langlands.DG.Chain.Homology
public import OAI.NumberTheory.Langlands.DG.Quasi

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open CategoryTheory Limits

variable {X Y Z : vec.Obj}

theorem hsur (X : vec.Obj) (n) : Function.Surjective (X.π n) :=
  Submodule.mkQ_surjective _

def onCycles (n : ℤ) : vec.Z X Y →ₗ[ℚ] (X.H n →ₗ[ℚ] Y.H n) where
  toFun f := (chain f).homology n
  map_add' f g := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := hsur X n x
    rw [LinearMap.add_apply,Chain.homology_π,Chain.homology_π,Chain.homology_π,
      ← map_add]
    refine congrArg (Y.π n) (Subtype.ext ?_)
    change act (f.1 + g.1) x.1 = _
    rw [map_add]
    rfl
  map_smul' r f := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := hsur X n x
    rw [LinearMap.smul_apply,Chain.homology_π,Chain.homology_π,← map_smul]
    refine congrArg (Y.π n) (Subtype.ext ?_)
    change act (r • f.1) x.1 = _
    rw [map_smul]
    rfl

def H (n : ℤ) : (X ⟶ Y) →ₗ[ℚ] (X.H n →ₗ[ℚ] Y.H n) :=
  Submodule.liftQ _ (onCycles n) (by
    rintro f ⟨t,dt,e⟩
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := hsur X n x
    change Y.π n ((chain f).cycles n x) = 0
    rw [Y.π_eq_zero_iff]
    refine ⟨act t x.1,?_,?_⟩

    · rw [sub_eq_add_neg,add_comm]
      exact act_deg.mp dt x.2.1
    · change _ = act f.1 x.1
      change _ = f.1 at e
      rw [← e,act_d dt,x.2.2,map_zero,smul_zero,sub_zero])

theorem H_π (n) (f : vec.Z X Y) :
    H n (vec.π f) = (chain f).homology n := rfl

theorem H_cycle (n) (f : Chain X Y) :
    H n (vec.π (cycle f)) = f.homology n := rfl

theorem H_id (n) (X : vec.Obj) : H n (𝟙 X) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := hsur X n x
  rfl

theorem H_comp (n) (f : X ⟶ Y) (g : Y ⟶ Z) :
    H n (f ≫ g) = H n g ∘ₗ H n f := by
  obtain ⟨f,rfl⟩ := vec.π_surjective f
  obtain ⟨g,rfl⟩ := vec.π_surjective g
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := hsur X n x
  rfl

end Vec
end OAI.NumberTheory.Langlands.DG
