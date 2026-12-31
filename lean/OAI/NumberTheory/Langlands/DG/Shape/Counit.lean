module

public import OAI.NumberTheory.Langlands.DG.Shape.Edge

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Shape

variable (K : Shape)

/-- Left counit rule, continuation style: if all terms with left component
in the augmentation ideal vanish, then one can substitute point ⊗ input. -/
theorem eval_delta_left {i k} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (u : K.duo i k →ₗ[ℚ] V)
    (h : ∀ j (x : K.edge j k) (y : K.edge i j), K.eps x = 0 → u (K.join x y) = 0)
    (a : K.edge i k) :
    u (K.delta a) = u (K.join (K.point k) a) := by
  by_cases he : i = k
  · subst k
    rw [← sub_add_cancel a (K.eps a • K.point i)]
    let b := a - K.eps a • K.point i
    have hb : K.eps b = 0 := by simp [b]
    rw [map_add,map_add,map_add,map_add,K.eval_delta u (fun _ _ _ _ _ _ _ p _ => h _ _ _ p) b hb,
      h _ _ _ hb,add_zero,map_smul,K.delta_point,map_smul (K.join _)]
  have ha := K.eps_off he a
  rw [K.eval_delta u (fun _ _ _ _ _ _ _ p _ => h _ _ _ p) a ha,h _ _ _ ha,add_zero]

/-- Project to augmentation ideal. -/
def redProj {i j} : K.edge i j →ₗ[ℚ] K.edge i j := by
  classical
  exact if h : i = j then
    LinearMap.id - (K.eps.smulRight (h ▸ K.point i : K.edge i j))
  else LinearMap.id

@[simp] theorem redProj_point (i) : K.redProj (K.point i) = 0 := by simp [redProj]
theorem redProj_ker {i j} (x : K.edge i j) (h : K.eps x = 0) : K.redProj x = x := by
  unfold redProj
  split <;> simp [h]

end Shape
end OAI.NumberTheory.Langlands.DG
