module

public import OAI.NumberTheory.BSD.C13.Layout
public import OAI.NumberTheory.BSD.C13.Light.Lamp
public import OAI.NumberTheory.BSD.C15.Mixed.Energy

/-!
# Layout energy
-/

@[expose] public noncomputable section
open scoped Quaternion
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Layout

variable {X : Case} {d : ℕ} (L : Layout X d)

/-- The unrestricted coordinates on a layout, with their labels. -/
def lamp : Lamp where
  lam := lam X
  refs := L.refs
  lam_notMem :=
    Finset.disjoint_left.mp L.parts_free.disj (Finset.mem_singleton_self _)
  mark := tag X
  surj q := ⟨L.extra q, L.parts_refs.right (L.extra_mem q), L.tag_extra q⟩

theorem lamp_lam : L.lamp.lam = lam X := rfl
theorem lamp_refs : L.lamp.refs = L.refs := rfl
theorem lamp_scope : L.lamp.scope = L.free := rfl
theorem lamp_mark : L.lamp.mark = tag X := rfl

theorem lamp_mu_mem (i : Fin d) : L.mu i ∈ L.lamp.refs :=
  L.parts_refs.left (L.mu_mem i)

theorem lamp_mu (i : Fin d) : L.lamp.mark (L.mu i) = 0 := L.tag_mu i

theorem lamp_vec_lam (s : ℍ) : L.lamp.vec s (lam X) = s := L.lamp.vec_lam s

theorem lamp_vec_mu (s : ℍ) (i : Fin d) : L.lamp.vec s (L.mu i) = 1 := by
  rw [L.lamp.vec_ref _ (L.lamp_mu_mem i), L.lamp_mu, qb_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Energy compatibility on horizontal references. -/
theorem lamp_g_refs (s : ℍ) {w : Width} (hw : w.In L.refs) :
    L.lamp.g s w = BSD.Mixed.energy X w := by
  apply gram_congr_inner hw
  intro i hi j hj
  rw [L.lamp.vec_ref _ hi, L.lamp.vec_ref _ hj, qb.inner_eq_ite,
    BSD.Mixed.inner_vec, L.label_ref hi, L.label_ref hj]
  simp [lamp_mark]

end OAI.NumberTheory.BSD.C13.Layout
