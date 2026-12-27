module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Coefficient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction


set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
open BSD BSD.Common Abelian

open _root_.Representation Representation in
lemma expansion_iff {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    (χ : G → ℂ) (b : Subgroup G → ℚ) :
    Expansion χ b ↔ BSD.P8.Rational.Expansion χ b := by
  simp only [Expansion, BSD.P8.Rational.Expansion, character_perm, permCount,
    finsum_eq_sum_of_fintype]

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

lemma leadingRatio [Places K] (D E : Euler (FPlace K)) (n : ℤ) (c : ℂ)
    (h : HasLead (D.L / E.L) n c) :
    LeadingRatio (ofCovariant D) (ofCovariant E) n c := by
  obtain ⟨u,hu,he,rfl⟩ := h
  refine ⟨fun s => u (s-1), by simp, ?_, ?_⟩
  · intro s hs
    obtain ⟨ha,hn⟩ := hu (s-1) (by simpa [sub_eq_zero] using hs)
    exact ⟨ha.comp (f := fun s => s-1) (analyticAt_id.fun_sub analyticAt_const), hn⟩
  · intro s hs
    rw [L_ofCovariant, L_ofCovariant]
    exact he _ (by simp; linarith)

open IntermediateField
open BSD.P8.Rational (artinValue over coefficient)

lemma value_eq (A : AV K) [Fintype (Subgroup Gal(F/K))]
    [∀ H : Subgroup Gal(F/K), Places (fixedField H)]
    (b : Subgroup Gal(F/K) → ℚ) (a) :
    value A.spec b a = artinValue A b := by
  rw [value, finprod_eq_prod_of_fintype, artinValue]
  refine Finset.prod_congr rfl (fun H _ => ?_)
  rw [Arithmetic.B_eq (over A H) (a H)]

public theorem rational : Rational := by
  intro K F _ _ _ _ _ _ X hX
  let := Places.canonical K
  let : ∀ H : Subgroup Gal(F/K), Places (fixedField H) := fun _ => Places.canonical _
  let := Fintype.ofFinite (Subgroup Gal(F/K))
  let A := hX.av
  constructor
  · intro H
    have h : (X.over (fixedField H)).IsAV := (over A H).spec_isAV
    exact ⟨h,h.nonempty_arithmetic⟩
  · intro T V _ _ _ _ _ _ τ σ χ h
    let i : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    simp only [expansion_iff]
    obtain ⟨hex,hb⟩ := coefficient A i (.of τ) (.of σ) h
    refine ⟨hex, fun b hb' a => ?_⟩
    rw [show value X b a = _ from value_eq A b a]
    refine ⟨(hb b hb').1, fun D E hD hE => ?_⟩
    rw [(isArtin_iff A 1 τ i .one _).mp hD, (isArtin_iff A 1 σ i .one _).mp hE]
    change LeadingRatio _ _ ((multiplicity A.spec 1 τ : ℤ) - multiplicity A.spec 1 σ) _
    rw [multiplicity_eq, multiplicity_eq, map_one]
    exact leadingRatio _ _ _ _ (hb b hb').2

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
