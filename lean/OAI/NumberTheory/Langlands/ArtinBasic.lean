module

public import OAI.NumberTheory.Langlands.ExplicitArtinDefs
public import OAI.NumberTheory.Langlands.ExplicitData.Add
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.ContactBasic

/-!
# Uniqueness and basic properties of Artin explicit data
-/

@[expose] public section
noncomputable section

open NumberField Filter

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {χ : Gal(K/ℚ) → ℂ} {D D' : ExplicitData}

lemma exists_complexConj (φ : K →+* ℂ) :
    ∃ c : Gal(K/ℚ), ComplexEmbedding.IsConj φ c := by
  let := φ.toAlgebra
  let f := (ComplexEmbedding.conjugate φ).toRatAlgHom
  exact ⟨f.restrictNormal' K, (RingHom.ext <| f.restrictNormal_commutes K).symm⟩

lemma IsArtinExplicit.unique (h : IsArtinExplicit χ D) (h' : IsArtinExplicit χ D') :
    D = D' := by
  choose w hw using (FinPlace.p_surjective (K := K))
  let φ := (Classical.choice inferInstance : K →+* ℂ)
  obtain ⟨c,hc⟩ := exists_complexConj φ
  have hn := h.neg.trans h'.neg.symm
  refine ExplicitData.ext ?_ ?_ (ExplicitData.pos_eq_of_shiftSum
    (funext fun f ↦ (h.shiftSum hc f).trans (h'.shiftSum hc f).symm) hn) hn
  · funext ⟨p,j⟩
    rw [h.coeff _ (hw p), h'.coeff _ (hw p)]
  · exact Complex.ofReal_injective <| (h.logQ w hw).unique (h'.logQ w hw)

lemma IsArtinExplicit.artinExplicit_eq (h : IsArtinExplicit χ D) :
    artinExplicit χ = D :=
  h.unique (Classical.epsilon_spec ⟨_, h⟩) |>.symm

lemma IsArtinExplicit.mem_pos (h : IsArtinExplicit χ D) {x : ℂ} (hx : x ∈ D.pos) :
    x = 0 ∨ x = 1 := by
  by_contra! hn
  obtain ⟨c,hc⟩ := exists_complexConj (Classical.choice inferInstance : K →+* ℂ)
  have he := D.shiftSum_eq_count x
  rw [h.shiftSum hc, h.neg] at he
  simp [Ne.symm hn.1, Ne.symm hn.2] at he
  exact (Multiset.count_pos.mpr hx).ne' (by exact_mod_cast he.symm)

variable (χ) {w : FinPlace K}

lemma artinCharge_unramified (hu : w.ramIdx ℚ = 1) :
    artinCharge χ w = 0 := by
  have hb : w.inertia ℚ = ⊥ := Subgroup.card_eq_one.mp ((w.card_inertia ℚ).trans hu)
  apply Finset.sum_eq_zero
  intro g _
  by_cases hg : g = 1
  · simp [hg]
  rw [w.contact_eq_zero (by simpa [hb] using hg), Complex.ofReal_zero, zero_mul]

lemma artinCoeff_unramified (hu : w.ramIdx ℚ = 1) (j : ℕ) :
    artinCoeff χ w j = χ (w.arFrob ℚ ^ j) := by
  have hb : w.inertia ℚ = ⊥ := Subgroup.card_eq_one.mp ((w.card_inertia ℚ).trans hu)
  rw [artinCoeff, w.card_inertia ℚ, hu, hb, finsum_eq_single _ 1]
  · simp
  · exact fun _ h ↦ (h (Subsingleton.elim _ _)).elim

lemma norm_artinCoeff_le (w : FinPlace K) (j : ℕ) {C : ℝ} (h : ∀ g, ‖χ g‖ ≤ C) :
    ‖artinCoeff χ w j‖ ≤ C := by
  classical
  let := Fintype.ofFinite (w.inertia ℚ)
  rw [artinCoeff, norm_div, Complex.norm_natCast, Nat.card_eq_fintype_card,
    div_le_iff₀ (by positivity), finsum_eq_sum_of_fintype, mul_comm]
  simpa using norm_sum_le_of_le (Finset.univ (α := w.inertia ℚ)) (fun σ _ ↦
    h ((σ : Gal(K/ℚ)) * w.arFrob ℚ ^ j))

variable {χ}

lemma IsArtinExplicit.coeff_unramified (h : IsArtinExplicit χ D) {p}
    (hp : w.p = p) (hu : w.ramIdx ℚ = 1) (j : ℕ+) :
    D.coeff (p,j) = χ (w.arFrob ℚ ^ (j:ℕ)) := by
  rw [h.coeff _ hp, artinCoeff_unramified χ hu]

lemma IsArtinExplicit.norm_coeff_le (h : IsArtinExplicit χ D)
    {C : ℝ} (hb : ∀ g, ‖χ g‖ ≤ C) (m) : ‖D.coeff m‖ ≤ C := by
  obtain ⟨w, hw⟩ := FinPlace.p_surjective (K := K) m.1
  simpa only [← h.coeff _ hw m.2] using norm_artinCoeff_le χ w m.2 hb

lemma IsArtinExplicit.zero : IsArtinExplicit (0 : Gal(K/ℚ) → ℂ) 0 where
  coeff _ _ _ := by simp [artinCoeff]
  shiftSum _ _ := by simp
  neg := rfl
  logQ _ _ := by simp [artinCharge]

lemma IsArtinExplicit.add {ψ} (h : IsArtinExplicit χ D) (h' : IsArtinExplicit ψ D') :
    IsArtinExplicit (χ + ψ) (D + D') where
  coeff w hp j := by
    simp [h.coeff w hp, h'.coeff w hp, artinCoeff,
      finsum_add_distrib (Set.toFinite _) (Set.toFinite _), add_div]
  shiftSum hc _ := by
    simp [h.shiftSum hc, h'.shiftSum hc]
    ring
  neg := by simp [h.neg, h'.neg]
  logQ w hw := by
    simpa [artinCharge, add_sub_add_comm, mul_add, Finset.sum_add_distrib] using
      (h.logQ w hw).add (h'.logQ w hw)

end OAI.NumberTheory.Langlands
