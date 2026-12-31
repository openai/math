module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dais
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Board.Clip

/-!
# Restrict Y finite theorem to an ambient submodule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {T T' : Type} [AddCommGroup T] [Module E.R T] [AddCommGroup T'] [Module E.R T']
  {d : Type} [Fintype d]

private theorem pull_sup (A B C : Submodule E.R X) (h : B ≤ A) (g : C ≤ A) :
    (B ⊔ C).comap A.subtype = B.comap A.subtype ⊔ C.comap A.subtype := by
  refine le_antisymm ?_ (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))
  intro x hx
  obtain ⟨u,hu,v,hv,hx⟩ := Submodule.mem_sup.mp (show x.val ∈ _ from hx)
  exact Submodule.mem_sup.mpr ⟨⟨_,h hu⟩,hu,⟨_,g hv⟩,hv,Subtype.ext hx⟩

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem pull_grate (A : Submodule E.R X) {X₀ : (ℕ →₀ Pole K) → Submodule E.R X}
    (h : ∀ D, X₀ D ≤ A) (e x y D) :
    grate (fun D => (X₀ D).comap A.subtype) e x y D = (grate X₀ e x y D).comap A.subtype := by
  simp only [grate,Submodule.comap_inf,Submodule.comap_iInf,pull_sup _ _ _ (h _) (h _)]

theorem pull_dais (A : Submodule E.R X) {X₀ : (ℕ →₀ Pole K) → Submodule E.R X}
    (h : ∀ D, X₀ D ≤ A) (f : T' →ₗ[E.R] T)
    {sm : ℝ → Set T} {lo : (ℕ →₀ Pole K) → ℝ → Set X}
    {χ : Chime K d} {R : Rates K} {b : ℕ → ℝ} {z m : ℕ} :
    dais χ R b z m (fun D => (X₀ D).comap A.subtype)
      (fun r => f ⁻¹' sm r) (fun D r => A.subtype ⁻¹' lo D r) =
      (dais χ R b z m X₀ sm lo).clip f A := by
  simp only [dais,Board.clip, pull_grate A h]
  rfl

theorem restrict_dais (A : Submodule E.R X) {X₀ : (ℕ →₀ Pole K) → Submodule E.R X}
    (h : ∀ D, X₀ D ≤ A) (f : T' →ₗ[E.R] T)
    {sm : ℝ → Set T} {lo : (ℕ →₀ Pole K) → ℝ → Set X}
    {χ : Chime K d} {R : Rates K} {b : ℕ → ℝ} {z m : ℕ} {k : Knobs}
    (ok : ∃ Z, (dais χ R b z m X₀ sm lo).Laws k Z) :
    ∃ Z, (dais χ R b z m (fun D => (X₀ D).comap A.subtype)
      (fun r => f ⁻¹' sm r) (fun D r => A.subtype ⁻¹' lo D r)).Laws k Z := by
  rw [pull_dais A h f]
  exact Board.clip_laws _ f A (fun D => h D.1) ok

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
