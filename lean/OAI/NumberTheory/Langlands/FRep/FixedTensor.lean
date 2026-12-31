module

public import OAI.NumberTheory.Langlands.FRep.FixedEmbeds
import OAI.NumberTheory.Langlands.FRep.FixedHom
import OAI.NumberTheory.Langlands.FRep.FRepExact
import OAI.NumberTheory.Langlands.FRep.FRepHom

/-!
# Fixed spaces of tensor products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G] (X Y : FRep k G) (S : Subgroup G)

theorem le_ker_tensor (hx : S ≤ X.ρ.ker) (hy : S ≤ Y.ρ.ker) :
    S ≤ (X.tensor Y).ρ.ker := by
  intro g hg
  change (X.tensor Y).ρ g = 1
  rw [ρ_tensor, show X.ρ g = 1 from hx hg, show Y.ρ g = 1 from hy hg]
  exact TensorProduct.map_id

theorem iso_copies_one_of_trivial (h : ∀ g, X.ρ g = 1) :
    X.Iso ((1 : FRep k G).copies X.dim) := by
  refine ⟨.mk (LinearEquiv.ofFinrankEq _ _ ?_) ?_⟩
  · change X.dim = dim _
    simp
  · intro g
    rw [h]
    rfl

theorem fixedDim_tensor_trivial (hx : S ≤ X.ρ.ker) :
    (X.tensor Y).fixedDim S = X.dim * Y.fixedDim S := by
  have e := (X.comp S.subtype).dual.iso_copies_one_of_trivial (by
    intro g
    rw [ρ_dual, show (X.comp S.subtype).ρ g⁻¹ = 1 from hx (g⁻¹).2]
    rfl)
  rw [fixedDim_eq_homDim, comp_tensor, homDim_tensor_right,
    (one_tensor _).homDim (.refl _), e.homDim (.refl _), homDim_copies_left,
    fixedDim_eq_homDim, dim_dual, dim_comp]

theorem fixed_tensor_trivial [S.Normal] (hx : S ≤ X.ρ.ker) :
    ((X.tensor Y).fixed S).Iso (X.tensor (Y.fixed S)) :=
  fixed_iso S ((Embeds.refl X).tensor (Y.embeds_fixed S))
    (le_ker_tensor _ _ S hx (Y.le_ker_fixed S)) (by rw [dim_tensor, dim_fixed,
      fixedDim_tensor_trivial X Y S hx])

theorem embeds_fixed_tensor [S.Normal] :
    ((X.fixed S).tensor (Y.fixed S)).Embeds ((X.tensor Y).fixed S) :=
  ((X.embeds_fixed S).tensor (Y.embeds_fixed S)).into_fixed S
    (le_ker_tensor _ _ S (X.le_ker_fixed S) (Y.le_ker_fixed S))

theorem mul_fixedDim_le [S.Normal] :
    X.fixedDim S * Y.fixedDim S ≤ (X.tensor Y).fixedDim S := by
  simpa using (X.embeds_fixed_tensor Y S).dim_le

theorem le_ker_line (χ : G →* k) (h : S ≤ χ.ker) : S ≤ (line χ).ρ.ker :=
  fun g hg => show (line χ).ρ g = 1 from LinearMap.ext fun a =>
    show χ g * a = a from (show χ g = 1 from h hg) ▸ one_mul _

theorem fixedDim_twist (χ : G →* k) (h : S ≤ χ.ker) :
    (X.twist χ).fixedDim S = X.fixedDim S := by
  have hk := le_ker_line S χ h
  rw [← (line_tensor ..).fixedDim, fixedDim_tensor_trivial _ _ S hk, dim_line, one_mul]

theorem fixed_twist [S.Normal] (χ : G →* k) (h : S ≤ χ.ker) :
    ((X.twist χ).fixed S).Iso ((X.fixed S).twist χ) := by
  have hk := le_ker_line S χ h
  exact ((line_tensor ..).symm.fixed S).trans
    ((fixed_tensor_trivial _ _ S hk).trans (line_tensor ..))

end OAI.NumberTheory.Langlands.FRep
