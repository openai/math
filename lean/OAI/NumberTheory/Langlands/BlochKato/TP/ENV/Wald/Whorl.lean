module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Prints

/-!
# Restricting a fan to one finite color on one leaf
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald


open Studio CMP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  (X : Fan) (y : ℕ) (g : Labels) (F : GField)

/-- Assign g-compatible finite labels (on every leaf for simplicity). -/
def whorl : Test := ⟨X,fun j => F.rgb {(F.proj (g X.root * (g j)⁻¹))⁻¹}⟩

lemma whorl_le : whorl X g F ≤ X.test := ⟨le_rfl,by rw [X.test_labels]; exact Set.subset_univ _⟩

lemma whorl_contains : g ∈ (whorl X g F).labels := by
  intro j _
  change F.proj (g j * (g X.root)⁻¹) = _
  rw [← map_inv,mul_inv_rev,inv_inv]

variable {X y g F}

lemma whorl_label (hy : y ∈ X.leaves) {h} (hh : h ∈ (whorl X g F).labels) :
    F.proj (h X.root * (h y)⁻¹) = F.proj (g X.root * (g y)⁻¹) := by
  apply inv_injective
  rw [← map_inv,mul_inv_rev,inv_inv]
  exact hh y hy

omit [MeasurableSpace K] [BorelSpace K] in
lemma whorl_edge :
    turn ((whorl X g F).edge K y) =
      (turn ((X.win y).run K)).piece F (F.proj (g X.root * (g y)⁻¹)) := by
  simpa only [inv_inv] using!
    (Seam.flip_piece ((X.win y).run K) F (F.proj (g X.root * (g y)⁻¹))⁻¹)

lemma whorl_mem (hy : y ∈ X.leaves) :
    seam X.root y ((turn ((X.win y).run K)).piece F (F.proj (g X.root * (g y)⁻¹))) ∈
      (whorl X g F).cut K := by
  rw [← whorl_edge, seam_turn]
  exact ⟨y,hy,rfl⟩

lemma whorl_cut (hy : X.leaves = {y}) :
    (whorl X g F).cut K =
      {seam X.root y ((turn ((X.win y).run K)).piece F (F.proj (g X.root * (g y)⁻¹)))} := by
  rw [← whorl_edge]
  exact Test.edge_cut _ hy

/-- Fine enough finite level gives monochrome pieces. -/
lemma choose_print_level {p : ℕ} [Fact p.Prime] {I : Type} [Finite I]
    {ρ : AbsGal ℚ → Matrix I I ℤ_[p]} (hr : Continuous ρ) (m : ℕ) (τ : AbsGal ℚ) :
    ∃ F : GField, ∀ σ, F.proj σ = F.proj τ → Prints m (shot m (ρ τ)) (ρ σ) := by
  have lc := (locallyConstant_shot m).comp_continuous hr
  let U : TopologicalSpace.Clopens (AbsGal ℚ) :=
    ⟨{σ | shot m (ρ σ) = shot m (ρ τ)}, lc.isClopen_fiber _⟩
  obtain ⟨F,R,e⟩ := (GField.eventually_rgb U).exists
  refine ⟨F,fun σ q => ?_⟩
  have : σ ∈ U := by rw [← e,GField.mem_rgb,q,← GField.mem_rgb,e]; exact rfl
  rw [← show shot m (ρ σ) = shot m (ρ τ) from this]
  exact prints_shot _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
