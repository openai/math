module

public import OAI.NumberTheory.Langlands.FRep.Unique
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Tensor generation descends through a subgroup meeting each continuation coset
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k G H : Type} [Field k] [Group G] [TopologicalSpace G] [Group H]
variable {X : FRep k G} {U : Set G} (φ : H →* G)

theorem CoeffUnique.stable (h : X.CoeffUnique U) (ho : IsOpen (Set.range φ))
    (ha : ∀ g, ∃ x, (φ x)⁻¹ * g ∈ U) (S : (X.comp φ).Subrep)
    (g : G) {v : X} (hv : v ∈ S) : X.ρ g v ∈ S := by
  obtain ⟨x, hx⟩ := ha g
  let W : Submodule k X := S.toSubmodule
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp ?_
  intro l hl
  refine h (X.coeff_mem v l) ?_ hx
  filter_upwards [ho.mem_nhds (Set.mem_range_self x)]
  rintro _ ⟨y, rfl⟩
  exact (Submodule.mem_dualAnnihilator l).mp hl _ (S.apply_mem_toSubmodule y hv)

theorem CoeffUnique.descend (h : X.CoeffUnique U) (ho : IsOpen (Set.range φ))
    (ha : ∀ g, ∃ x, (φ x)⁻¹ * g ∈ U) {Y : FRep k H}
    (hy : (X.comp φ).TensorGenerated Y) :
    ∃ Z, X.TensorGenerated Z ∧ Y.Iso (Z.comp φ) := by
  induction hy with
  | self => exact ⟨_, .self, .refl _⟩
  | one => exact ⟨_, .one, .refl _⟩
  | prod _ _ hy hz =>
      obtain ⟨_, hy, e⟩ := hy
      obtain ⟨_, hz, f⟩ := hz
      exact ⟨_, hy.prod hz, by rw [comp_prod]; exact e.prod f⟩
  | tensor _ _ hy hz =>
      obtain ⟨_, hy, e⟩ := hy
      obtain ⟨_, hz, f⟩ := hz
      exact ⟨_, hy.tensor hz, by rw [comp_tensor]; exact e.tensor f⟩
  | dual _ hy =>
      obtain ⟨_, hy, e⟩ := hy
      exact ⟨_, hy.dual, by rw [comp_dual]; exact e.dual⟩
  | sub _ he hz =>
      obtain ⟨Z, hz, e⟩ := hz
      obtain ⟨S, hf⟩ := (he.trans e.embeds).exists_sub
      let W : Z.Subrep := ⟨S.toSubmodule, (h.tensorGenerated hz).stable φ ho ha S⟩
      exact ⟨_, hz.sub (Z.embeds_sub W), hf⟩

end OAI.NumberTheory.Langlands.FRep
