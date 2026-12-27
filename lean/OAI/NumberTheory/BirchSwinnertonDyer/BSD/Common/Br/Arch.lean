module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AdeleGlobal

/-!
# Local invariant at infinity and uniform notation

At real places the Galois group is of order two, so the symbol for the
nontrivial character identifies Br with the two-element sign group. For
existence of a nontrivial character we use a global auxiliary character
that is nontrivial locally (could equally do this directly).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
open Function

open scoped Classical in
/-- Local invariant for any place. -/
def invariant (F : Type) [NontriviallyNormedField F] : Br F →+ QModZ :=
  if _ : LocalFld F then (localInv F).toAddMonoidHom
  else Classical.epsilon (fun f : Br F →+ QModZ => Injective f)

lemma invariant_local (F : Type) [NontriviallyNormedField F] [LocalFld F] :
    invariant F = (localInv F).toAddMonoidHom := by
  unfold invariant
  rw [_root_.dite_eq_left (inferInstance : LocalFld F)]

variable {K : Type} [Field K] [NumberField K] [Places K] (v : IPlace K)


private lemma trivial (F : Type) [Field F] [CharZero F] [Subsingleton (GalAbs F)] :
    Subsingleton (Br F) :=
  (unitsRep F).subsingleton_H_of_subsingleton (by decide)

private lemma gal_trivial (F : Type) [Field F] [IsAlgClosed F] :
    Subsingleton (GalAbs F) := by
  constructor
  intro σ τ
  ext x
  let i : AlgebraicClosure F →ₐ[F] F := IsAlgClosed.lift
  obtain ⟨x,rfl⟩ : ∃ y, algebraMap F _ y = x :=
    ⟨i x, i.injective (i.commutes _)⟩
  rw [AlgEquiv.commutes, AlgEquiv.commutes]

private lemma norm_real (hv : v.IsReal) (x : AlgebraicClosure v.Completion) :
    algebraMap v.Completion _ (Algebra.norm v.Completion x) = x * v.localConj x := by
  classical
  have h : (1 : GalAbs v.Completion) ≠ v.localConj :=
    fun e => v.localConj_eq_one_iff.mp e.symm hv
  rw [Algebra.norm_eq_prod_automorphisms]
  exact Fintype.prod_eq_mul 1 v.localConj h fun g hg =>
    False.elim (hg.2 ((v.local_eq_or g).resolve_left hg.1))

private lemma not_norm_real (hv : v.IsReal) (x : AlgebraicClosure v.Completion) :
    Algebra.norm v.Completion x ≠ -1 := by
  intro h
  have he := norm_real v hv x
  rw [h,map_neg,map_one] at he
  have h' := congrArg v.toComplex he
  rw [map_neg,map_one,map_mul,v.localConj_spec hv] at h'
  have hh := congrArg Complex.re (h'.trans (Complex.mul_conj _))
  rw [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hh
  exact (show (-1 : ℝ) < 0 by norm_num).not_ge (hh ▸ Complex.normSq_nonneg _)

private lemma sign_norm (hv : v.IsReal) (x : v.Completionˣ) :
    ∃ y : (AlgebraicClosure v.Completion)ˣ,
      Units.map (Algebra.norm v.Completion) y = x ∨
      Units.map (Algebra.norm v.Completion) y = (-1) * x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap v.Completion (AlgebraicClosure v.Completion) x) (by decide : 0 < 2)
  have h0 : z ≠ 0 := by
    rintro rfl
    rw [sq,zero_mul] at hz
    exact (Units.map (algebraMap v.Completion (AlgebraicClosure v.Completion)).toMonoidHom x).ne_zero hz.symm
  have h : (Algebra.norm v.Completion z) ^ 2 = (x : v.Completion)^2 := by
    rw [← map_pow,hz, Algebra.norm_algebraMap,
      ← IsGalois.card_aut_eq_finrank, v.card_two hv]
  refine ⟨Units.mk0 z h0, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact .inl (Units.ext e)
  · exact .inr (Units.ext (e.trans (neg_one_mul _).symm))
private lemma real_case (hv : v.IsReal)
    (χ : Char v.Completion) (hχ : χ.hom ≠ 1) :
    χ.val v.localConj ≠ 0 ∧
    χ.symbol (-1) ≠ 0 ∧ ∀ b, b = 0 ∨ b = χ.symbol (-1) := by
  have hn : χ.val v.localConj ≠ 0 := by
    intro h
    apply hχ
    ext g
    rcases v.local_eq_or g with rfl|rfl
    · exact map_one χ.hom
    · exact h
  let E := AlgebraicClosure v.Completion
  let i := GalAbs.lift v.Completion E
  have : Subsingleton (GalAbs E) := gal_trivial _
  have he : (GalAbs.restrict i).range = χ.hom.ker := by
    ext g
    constructor
    · rintro ⟨u,rfl⟩
      rw [Subsingleton.elim u 1, map_one]
      exact χ.hom.ker.one_mem
    · intro hg
      rcases v.local_eq_or g with rfl|rfl
      · exact ⟨1,map_one _⟩
      · exact (hn hg).elim
  refine ⟨hn, ?_, ?_⟩
  · intro h
    obtain ⟨y,hy⟩ := (χ.symbol_eq_zero_iff_norm i he _).mp h
    exact not_norm_real v hv y (congrArg Units.val hy)
  · intro b
    have := trivial E
    obtain ⟨x,rfl⟩ := (χ.res_eq_zero_iff_symbol i he b).mp (Subsingleton.elim ..)
    obtain ⟨y,hy|hy⟩ := sign_norm v hv x
    · exact .inl ((χ.symbol_eq_zero_iff_norm i he _).mpr ⟨y,hy⟩)
    · right
      apply add_left_cancel (a := χ.symbol (-1))
      have hsq : (-1 : v.Completionˣ) * -1 = 1 := Units.ext (by
        change (-1 : v.Completion) * -1 = 1; simp)
      rw [← χ.symbol_mul, ← χ.symbol_mul, hsq, χ.symbol_one]
      exact (χ.symbol_eq_zero_iff_norm i he _).mpr ⟨y,hy⟩

private lemma real_char (hv : v.IsReal) : ∃ χ : Char v.Completion, χ.hom ≠ 1 := by
  obtain ⟨a⟩ := exists_cyclicAux (K := K) ∅ (by decide : 0 < 1)
  exact ⟨Char.restrict ⟨a.char, a.open_ker⟩ v.prolong,
    a.char_real v (v.localDegree_eq_one_iff.mpr hv)⟩

private lemma real_invariant (hv : v.IsReal) :
    Injective (invariant v.Completion) ∧
      ∀ t, (∃ b, invariant v.Completion b = t) ↔ 2 • t = 0 := by
  obtain ⟨χ,hχ⟩ := real_char v hv
  obtain ⟨-,hn,h⟩ := real_case v hv χ hχ
  have hi : Injective (invariant v.Completion) := by
    unfold invariant
    split
    · exact (localInv _).injective
    · refine Classical.epsilon_spec (show ∃ f : Br v.Completion →+ QModZ, Injective f from ?_)
      have hex : ∃ f : QModZ.Dual (Br v.Completion), f (χ.symbol (-1)) ≠ 0 := by
        by_contra! hno
        exact hn (QModZ.eq_zero hno)
      obtain ⟨f,hf⟩ := hex
      exact ⟨f, (injective_iff_map_eq_zero _).mpr fun b hb =>
        (h b).resolve_right (fun e => hf (e ▸ hb))⟩
  refine ⟨hi,fun t => ?_⟩
  have hc : Nat.card (Br v.Completion) = 2 :=
    Nat.card_eq_two_iff.mpr ⟨_,_,hn.symm,Set.eq_univ_of_forall h⟩
  have hc' := (Nat.card_congr (AddMonoidHom.ofInjective hi).symm.toEquiv).trans hc
  have : Finite (invariant v.Completion).range :=
    Nat.finite_of_card_ne_zero (by rw [hc']; decide)
  change t ∈ (invariant v.Completion).range ↔ _
  rw [eq_torsion (invariant v.Completion).range, hc', QModZ.mem_torsion]


lemma invariant_arch :
    Injective (invariant v.Completion) ∧
      ∀ t, (∃ b, invariant v.Completion b = t) ↔
        (if v.localDegree = 1 then 2 • t = 0 else t = 0) := by
  by_cases h : v.localDegree = 1
  · simp only [_root_.ite_eq_left h]
    exact real_invariant v (v.localDegree_eq_one_iff.mp h)
  · simp only [_root_.ite_eq_right h]
    have := v.subsingleton_gal (v.localDegree_eq_one_iff.not.mp h)
    have := trivial v.Completion
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun t =>
      ⟨by rintro ⟨b,rfl⟩; rw [Subsingleton.elim b 0,map_zero],
       by rintro rfl; exact ⟨0,map_zero _⟩⟩⟩

lemma invariant_injective (v : Place K) : Injective (invariant v.Completion) := by
  cases v with
  | finite v =>
    change Injective (invariant v.Completion)
    rw [invariant_local]
    exact (localInv _).injective
  | infinite v => exact (invariant_arch v).1

private lemma invariant_real_sign (hv : v.IsReal) (χ : Char v.Completion)
    (hχ : χ.hom ≠ 1)
    (t : QModZ) (ht : 2 • t = 0) (hne : t ≠ 0) :
    t = invariant v.Completion (χ.symbol (-1)) := by
  obtain ⟨b,rfl⟩ := ((real_invariant v hv).2 _).mpr ht
  rcases (real_case v hv χ hχ).2.2 b with rfl|rfl
  · exact (hne (map_zero _)).elim
  · rfl

/-- Matching local data at infinity. Any character on the units
nontrivial on `-1` suffices here; the representatives are ±1. -/
lemma represent_arch (χ : Char v.Completion)
    (f : v.Completionˣ →* Multiplicative QModZ)
    (hχ : v.localDegree = 1 → χ.hom ≠ 1)
    (hf : v.localDegree = 1 → f (-1) ≠ 1)
    (b : Br v.Completion) :
    ∃ x, χ.symbol x = b ∧ (f x).toAdd = invariant v.Completion b := by
  by_cases hb : b = 0
  · exact ⟨1, by rw [hb,χ.symbol_one], by rw [hb,map_zero,map_one]; rfl⟩
  have hv : v.IsReal := by
    by_contra h
    have := v.subsingleton_gal h
    have := trivial v.Completion
    exact hb (Subsingleton.elim ..)
  have h := v.localDegree_eq_one_iff.mpr hv
  obtain rfl := ((real_case v hv χ (hχ h)).2.2 b).resolve_left hb
  refine ⟨_,rfl, invariant_real_sign v hv χ (hχ h) _ ?_ (hf h)⟩
  change f (-1) ^ 2 = 1
  rw [← map_pow]
  simp

private lemma invariant_symbol_arch (χ : Char v.Completion) :
    invariant v.Completion (χ.symbol (-1)) = χ.val v.localConj ∧
    ∀ t : QModZ, (∃ x, invariant v.Completion (χ.symbol x) = t) ↔ ∃ g, χ.val g = t := by
  by_cases hχ : χ.hom = 1
  · have hz (g) : χ.val g = 0 := by unfold Char.val; rw [hχ]; rfl
    simp [χ.symbol_trivial hz, hz]
  have hv : v.IsReal := by
    by_contra h
    have := v.subsingleton_gal h
    exact hχ (DFunLike.ext _ _ fun g => by rw [Subsingleton.elim g 1,map_one,map_one])
  obtain ⟨hne,-,he⟩ := real_case v hv χ hχ
  have ht : 2 • χ.val v.localConj = 0 := by
    change χ.hom v.localConj ^ 2 = 1
    rw [← map_pow, v.localConj_sq, map_one]
  have h := invariant_real_sign v hv χ hχ _ ht hne
  refine ⟨h.symm, fun t => ?_⟩
  constructor
  · rintro ⟨x,rfl⟩
    rcases he (χ.symbol x) with hx|hx
    · exact ⟨1,by rw [hx,map_zero,χ.val_one]⟩
    · exact ⟨_, by rw [h,hx]⟩
  · rintro ⟨g,rfl⟩
    rcases v.local_eq_or g with rfl|rfl
    · exact ⟨1,by rw [χ.symbol_one,map_zero,χ.val_one]⟩
    · exact ⟨_,h.symm⟩

lemma invariant_symbol_range (v : Place K) (χ : Char v.Completion) (t : QModZ) :
    (∃ x, invariant v.Completion (χ.symbol x) = t) ↔ ∃ g, χ.val g = t := by
  cases v with
  | finite v =>
    change (∃ x, invariant v.Completion (χ.symbol x) = t) ↔ _
    rw [invariant_local]
    exact localInv_symbol_range χ t
  | infinite v => exact (invariant_symbol_arch v χ).2 t

lemma invariant_symbol_sign (χ : Char v.Completion) (t : QModZ) :
    invariant v.Completion (χ.symbol (-1)) = t ↔
    (∃ g, χ.val g = t) ∧ ∀ g, g ≠ 1 → χ.val g = t := by
  rw [(invariant_symbol_arch v χ).1]
  constructor
  · rintro rfl
    exact ⟨⟨_,rfl⟩,fun g hg => congrArg _ ((v.local_eq_or g).resolve_left hg)⟩
  · rintro ⟨⟨g,rfl⟩,h⟩
    by_cases e : v.localConj = 1
    · congr 1; rcases v.local_eq_or g with rfl|rfl <;> simp [e]
    exact h _ e

lemma exists_symbol_sign (b : Br v.Completion) :
    ∃ χ : Char v.Completion, χ.symbol (-1) = b := by
  by_cases hb : b = 0
  · have h : IsOpen ((1 : GalAbs v.Completion →* Multiplicative QModZ).ker :
        Set (GalAbs v.Completion)) := by
      simp
    exact ⟨⟨1,h⟩, by rw [Char.symbol_trivial _ (fun _ => rfl), hb]⟩
  have hv : v.IsReal := by
    by_contra h
    have := v.subsingleton_gal h
    have := trivial v.Completion
    exact hb (Subsingleton.elim ..)
  obtain ⟨χ,hχ⟩ := real_char v hv
  exact ⟨χ, (((real_case v hv χ hχ).2.2 b).resolve_left hb).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
