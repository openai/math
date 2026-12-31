module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.NumberTheory.Langlands.PlacesRational

/-! Restriction to standard local models for rational adèles. -/

@[expose] public section

noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands

namespace Place

variable (v : Place ℚ)
variable (L : Type) [NormedField L] [CompleteSpace L] [NormedAlgebra L v.Comp]

/-- Standard completion for a rational place. -/
def standardRat : v.Comp ≃+* L :=
  (RingEquiv.ofBijective (algebraMap L v.Comp) (by
    refine ⟨(algebraMap L v.Comp).injective, fun y => ?_⟩
    refine closure_minimal ?_ ((isometry_algebraMap L v.Comp).isClosedEmbedding.isClosed_range)
      (v.denseRange y)
    rintro _ ⟨q, rfl⟩
    exact ⟨q, by simp⟩)).symm

lemma standardRat_symm (x : L) : (v.standardRat L).symm x = algebraMap L v.Comp x := rfl

lemma standardRat_isometry : Isometry (v.standardRat L) := by
  intro x y
  rw [← (isometry_algebraMap L v.Comp).edist_eq, ← standardRat_symm, ← standardRat_symm]
  simp

end Place

namespace Adele

open Langlands

def real : Adele ℚ →+* ℝ :=
  let v := (default : InfinitePlace ℚ).toPlace
  (v.standardRat ℝ).toRingHom.comp (Adele.eval v).toRingHom

@[fun_prop] lemma continuous_real : Continuous real :=
  (Place.standardRat_isometry _ ℝ).continuous.comp (Adele.continuous_eval _)

end Adele

namespace FinPlace

/-- Standard place at a rational prime. -/
def rat (p : ℕ) [Fact p.Prime] : FinPlace ℚ :=
  ratEquiv.symm ⟨p, Fact.out⟩

@[simp] lemma rat_p (p : ℕ) [Fact p.Prime] : (rat p).p = ⟨p, Fact.out⟩ :=
  ratEquiv.apply_symm_apply _

instance (p : ℕ) [Fact p.Prime] : Fact ((rat p).p.val = p) := ⟨by rw [rat_p]⟩

lemma eq_rat (v : FinPlace ℚ) : v = rat v.p.val := (ratEquiv.symm_apply_apply _).symm

end FinPlace

namespace Adele

def padic (p : ℕ) [Fact p.Prime] : Adele ℚ →+* ℚ_[p] :=
  let v := (FinPlace.rat p).toPlace
  (v.standardRat ℚ_[p]).toRingHom.comp (Adele.eval v).toRingHom

@[fun_prop] lemma continuous_padic (p : ℕ) [Fact p.Prime] : Continuous (padic p) :=
  (Place.standardRat_isometry _ ℚ_[p]).continuous.comp (Adele.continuous_eval _)

variable {p : ℕ} [Fact p.Prime]

lemma algebraMap_padic (x : Adele ℚ) :
    algebraMap ℚ_[p] _ (padic p x) = x (FinPlace.rat p).toPlace :=
  ((FinPlace.rat p).toPlace.standardRat ℚ_[p]).symm_apply_apply _

lemma norm_padic (x : Adele ℚ) : ‖padic p x‖ = ‖x (FinPlace.rat p).toPlace‖ :=
  (Place.standardRat_isometry _ ℚ_[p]).norm_map_of_map_zero (map_zero _) _

end Adele
open Filter in
lemma Place.eventually_rat {P : Place ℚ → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p : ℕ in cofinite, ∀ [Fact p.Prime], P (FinPlace.rat p).toPlace := by
  change (Set.ofPred P)ᶜ.Finite at h
  let f : Place ℚ → ℕ
    | .finite v => v.p
    | .infinite _ => 0
  apply (h.image f).subset
  intro p hp
  obtain ⟨hp,h⟩ := not_forall.mp hp
  exact ⟨_, h, show (FinPlace.rat p).p.val = p by simp⟩

open Filter in
lemma Adele.eventually_padic (x : Adele ℚ) :
    ∀ᶠ p : ℕ in cofinite, ∀ [Fact p.Prime], ‖padic p x‖ ≤ 1 := by
  simp_rw [norm_padic]
  exact Place.eventually_rat x.eventually

end OAI.NumberTheory.Langlands
