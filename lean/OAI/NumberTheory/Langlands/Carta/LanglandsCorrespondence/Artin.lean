module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Surface
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Matrices
import OAI.NumberTheory.Langlands.PlacesFrobenius
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-!
# Artin as a corollary of Sound

Pull back along the projection to a finite Galois group. The unramified
criterion and exact Satake matching then follow from compatibility in the
World and ordinary facts about inertia and Frobenius.
-/

public noncomputable section

set_option autoImplicit false

open NumberField

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {v : FinPlace F} {w w' : FinPlace E} {n : ℕ}

private lemma geometric_iff (h : Above w v) (σ : Gal(E/F)) :
    Geometric v w σ ↔ IsArithFrobAt (𝓞 F) σ⁻¹ w.asIdeal := by
  rw [← FinPlace.liesOver_iff.mp h]
  unfold Geometric
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

private lemma kills [IsGalois F E] (h : Above w v) (h' : Above w' v) (r : Gal(E/F) →* GLC n)
    (k : ∀ σ, Inertia w σ → r σ = 1) :
    ∀ σ, Inertia w' σ → r σ = 1 := by
  obtain ⟨g, rfl⟩ := FinPlace.exists_smul_eq
    ((FinPlace.liesOver_iff.mp h').trans (FinPlace.liesOver_iff.mp h).symm)
  intro σ i
  have j : Inertia (g • w') (g * σ * g⁻¹) := by
    intro x
    rw [FinPlace.asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub,
      smul_smul, ← mul_assoc, inv_mul_cancel_left, mul_smul]
    exact i _
  have eq := k _ j
  rwa [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at eq

private lemma same_roots [IsGalois F E] (h : Above w v) (h' : Above w' v)
    {r : Gal(E/F) →* GLC n} (k : ∀ σ, Inertia w σ → r σ = 1)
    {σ σ' : Gal(E/F)} (s : Geometric v w σ) (s' : Geometric v w' σ') :
    roots (r σ) = roots (r σ') := by
  obtain ⟨g, rfl⟩ := FinPlace.exists_smul_eq
    ((FinPlace.liesOver_iff.mp h').trans (FinPlace.liesOver_iff.mp h).symm)
  rw [geometric_iff h] at s
  rw [geometric_iff h'] at s'
  have t : IsArithFrobAt (𝓞 F) (g * σ' * g⁻¹)⁻¹ (g • w').asIdeal := by
    rw [FinPlace.asIdeal_smul, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact s'.conj _
  have eq := k _ (s.mul_inv_mem_inertia t)
  rw [map_mul, map_inv, inv_inv, inv_mul_eq_one] at eq
  rw [eq, map_mul, map_mul, map_inv, roots, Units.val_mul, Matrix.charpoly_mul_comm,
    Units.val_mul, Units.inv_mul_cancel_left]
  rfl

lemma artin (W : World F) (h : Sound W) : Artin W.atlas := by
  intro L _ _ _ _
  obtain ⟨_, gsurj, _, gal⟩ := h.2.1
  obtain ⟨_, f, fsurj, _, loc⟩ := gal L
  refine ⟨?_, ?_, ?_⟩
  · intro v
    obtain ⟨w, hw, _⟩ := loc v
    exact ⟨w, hw⟩
  · intro v w hw
    exact ⟨(w.arFrob F)⁻¹, (geometric_iff hw _).mpr (by
      rw [inv_inv]; exact w.isArithFrobAt F)⟩
  intro n hn r ir
  let rc : Gal(L/F) →ₜ* GLC n := ⟨r, continuous_of_discreteTopology⟩
  let ρ := rc.comp (f.comp W.gal)
  have e : Eligible ρ := by
    obtain ⟨p, hp⟩ := unitary_matrix r (continuous_asRep rc).unitary
    refine ⟨fun V hV => ir V ?_, p, fun x => hp _⟩
    intro σ
    obtain ⟨y, rfl⟩ := (fsurj.comp gsurj) σ
    exact hV y
  have c := h.2.2 n hn
  obtain ⟨π, m⟩ := c.toCusp ρ e
  refine ⟨π, m.1, ?_⟩
  intro v w hw
  obtain ⟨w', hw', s', i⟩ := loc v
  obtain ⟨u, match'⟩ := c.unramified π ρ m v
  have eq : Unramified (W.atlas n) π v ↔ ∀ σ, Inertia w σ → r σ = 1 := by
    rw [u]
    constructor
    · intro k
      apply kills hw' hw
      intro σ hσ
      obtain ⟨x, hx, rfl⟩ := (i σ).mp hσ
      exact k x hx
    · exact fun k x hx => kills hw hw' r k _ ((i _).mpr ⟨x, hx, rfl⟩)
  refine ⟨eq, fun hv σ s => ?_⟩
  rw [same_roots hw hw' (eq.mp hv) s s']
  exact match' hv

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
