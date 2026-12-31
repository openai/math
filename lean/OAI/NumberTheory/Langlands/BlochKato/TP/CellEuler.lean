module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Filtration
public import OAI.NumberTheory.Langlands.BlochKato.TP.Euler

/-!
# Entropy Betti and Euler on cubes
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {E : Point}

namespace DC

theorem betti_rule (i) :
    ExtensionRule (fun (X : DC E.R) a ↦ X.betti i ≤ a) {i} where
  van h := (betti_zero (h i rfl)).le
  quasi _ hf := by rw [hf.betti]
  short s hx hz := (s.betti_mid i).trans (add_le_add hx hz)

theorem euler_rule :
    ExtensionRule (fun (X : DC E.R) a ↦ X.EulerFinite ∧ X.euler = a) Set.univ where
  van h := ⟨.of_van (fun i ↦ h i trivial), euler_zero (fun i ↦ h i trivial)⟩
  quasi _ hf := by rw [hf.eulerFinite, hf.euler]
  short s hx hz := ⟨s.eulerFinite_mid hx.1 hz.1, by rw [s.euler hx.1 hz.1, hx.2, hz.2]⟩

end DC

namespace Cell

open DC Finset

variable {ι : Type} (C : Cell E.R ι)

theorem full_betti (s) (hs : C.live s) (i) : (C.full s).betti i = (C.X s hs).betti i :=
  ((padEval _ hs).quasi_of_bijective (padEval_bijective _ _)).betti i

theorem full_euler (s) (hs : C.live s) : (C.full s).euler = (C.X s hs).euler :=
  ((padEval _ hs).quasi_of_bijective (padEval_bijective _ _)).euler

theorem full_eulerFinite (s) (hs : C.live s) :
    (C.full s).EulerFinite ↔ (C.X s hs).EulerFinite :=
  ((padEval _ hs).quasi_of_bijective (padEval_bijective _ _)).eulerFinite

theorem full_eulerFinite_iff (s) : (C.full s).EulerFinite ↔ ∀ hs, (C.X s hs).EulerFinite := by
  constructor
  · exact fun h hs ↦ (C.full_eulerFinite s hs).mp h
  · intro h
    by_cases hs : C.live s
    · exact (C.full_eulerFinite s hs).mpr (h hs)
    · exact .of_van (van_of_subsingleton _ (C.dead hs))

variable [LinearOrder ι]

theorem betti_total (i) (s : Finset (Finset ι))
    (h : ∀ t ∉ s, (C.full t).Van (i - #t)) :
    C.total.betti i ≤ ∑ t ∈ s, (C.full t).betti (i - #t) :=
  C.P_total (betti_rule i) s _ (fun t _ ↦ (betti_shift ..).le) (by
    rintro t ht _ rfl; exact (shift_van ..).mpr (h t ht))

theorem euler_total (s : Finset (Finset ι))
    (h : ∀ t ∉ s, ∀ i, (C.full t).Van i)
    (hf : ∀ t ∈ s, (C.full t).EulerFinite) :
    C.total.EulerFinite ∧ C.total.euler = ∑ t ∈ s, (alt #t : ℝ) * (C.full t).euler :=
  C.P_total euler_rule s _
    (fun t ht ↦ ⟨(hf t ht).shift _, by rw [piece, euler_shift, alt_neg]⟩)
    (fun t ht i _ ↦ (shift_van ..).mpr (h t ht _))

theorem betti_total_row (a : Set ι) (i) (s : Finset (Finset ι))
    (hs : ∀ σ ∈ s, (σ : Set ι) ⊆ aᶜ)
    (h : ∀ σ ∉ s, (σ : Set ι) ⊆ aᶜ → (C.row σ a).total.Van (i - #σ)) :
    C.total.betti i ≤ ∑ σ ∈ s, (C.row σ a).total.betti (i - #σ) :=
  C.P_total_of_row (betti_rule i) a s _ hs (fun σ _ ↦ (betti_shift ..).le)
    (by rintro σ hσ k _ rfl; exact h σ hσ k)

theorem euler_total_row (a : Set ι) (s : Finset (Finset ι))
    (hs : ∀ σ ∈ s, (σ : Set ι) ⊆ aᶜ)
    (h : ∀ σ ∉ s, (σ : Set ι) ⊆ aᶜ → ∀ i, (C.row σ a).total.Van i)
    (hf : ∀ σ ∈ s, (C.row σ a).total.EulerFinite) :
    C.total.EulerFinite ∧ C.total.euler = ∑ σ ∈ s, (alt #σ : ℝ) * (C.row σ a).total.euler :=
  C.P_total_of_row euler_rule a s _ hs
    (fun σ hσ ↦ ⟨(hf σ hσ).shift _, by rw [euler_shift, alt_neg]⟩)
    (fun σ hσ k _ _ ↦ h σ hσ k _)

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP
