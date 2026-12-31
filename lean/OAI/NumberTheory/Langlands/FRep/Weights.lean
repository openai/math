module

public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.QpBar

/-!
# Geometric weights (definition)

Uses one coefficient comparison and almost every geometric Frobenius;
matches Paper 9 introduction's definition at **integer** weights
(the only ones used). No semisimplicity required. The sign is opposite
to Paper 7's arithmetic weight.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ)

/-- At almost all finite places, all geometric Frobenius eigenvalues have
absolute value `q^(w/2)` under `ι`. Meaningful primarily for finitely ramified
representations (so that the Frobenius choice is immaterial). -/
def HasWeight (w : ℤ) : Prop :=
  ∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ X.gFrobRoots v,
    ‖ι z‖ = (v.q : ℝ) ^ ((w : ℝ) / 2)

/-- Weight constraint allowing several weights (for mixed representations). -/
def WeightsIn (s : Set ℤ) : Prop :=
  ∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ X.gFrobRoots v,
    ∃ w ∈ s, ‖ι z‖ = (v.q : ℝ) ^ ((w : ℝ) / 2)

variable {X ι} {w : ℤ} {s t : Set ℤ}

lemma WeightsIn.mono (h : X.WeightsIn ι s) (hst : s ⊆ t) : X.WeightsIn ι t := by
  filter_upwards [h] with v hv z hz
  obtain ⟨n, hn, e⟩ := hv z hz
  exact ⟨n, hst hn, e⟩

lemma weightsIn_singleton : X.WeightsIn ι {w} ↔ X.HasWeight ι w := by
  simp [HasWeight, WeightsIn]

lemma HasWeight.weightsIn_singleton (h : X.HasWeight ι w) : X.WeightsIn ι {w} :=
  FRep.weightsIn_singleton.mpr h

lemma HasWeight.weightsIn (h : X.HasWeight ι w) (hw : w ∈ s) : X.WeightsIn ι s :=
  h.weightsIn_singleton.mono (Set.singleton_subset_iff.mpr hw)

lemma WeightsIn.hasWeight (h : X.WeightsIn ι {w}) : X.HasWeight ι w :=
  weightsIn_singleton.mp h

end OAI.NumberTheory.Langlands.FRep
