module

public import OAI.NumberTheory.Langlands.Param.ArchWeights
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap

/-!
# Change of base at archimedean places
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Param ArchBlock LocalWeil

theorem Param.goodInd_localWeil_map
    {K L : Type} [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L]
    (f : ClosureHom K L) (hf : Continuous f.base) :
    GoodInd (LocalWeil.map f hf) :=
  ⟨isOpenEmbedding_map f hf, inferInstance⟩

theorem ArchBlock.complexChar_star (b : ArchBlock) (z : ℂˣ) :
    b.complexChar (star z) = b.mirror.complexChar z := by
  simp [complexChar, weightChar_star]

theorem ArchBlock.jChar_star (b : ArchBlock) (z : ℂˣ) :
    b.jChar (star z) = b.mirror.jChar z := by
  cases b <;> simp [jChar, complexChar_star, mirror]

namespace Param

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsArch L]
  (P : Param (LocalWeil K)) (Q : Param (LocalWeil L))
  (f : ClosureHom K L) (hf : Continuous f.base)
  (d : absDegree K = absDegree L)

theorem map_id_ofComplex (he : f.archTwist = RingHom.id ℂ) (z : ℂˣ) :
    LocalWeil.map f hf (ofComplex L z) = ofComplex K z := by
  rw [map_ofComplex, show f.archTwistUnits z = z from Units.ext (by simp [he])]

theorem map_star_ofComplex (he : f.archTwist = starRingEnd ℂ) (z : ℂˣ) :
    LocalWeil.map f hf (ofComplex L z) = ofComplex K (star z) := by
  rw [map_ofComplex, show f.archTwistUnits z = star z from Units.ext (by simp [he])]

private theorem weights_comp_map_archEmb :
    (P.comp (LocalWeil.map f hf)).weights (archEmb L) =
      P.weights ((archEmb L).comp f.base) := by
  rw [weights_eq_iff_char, complexIn_archEmb]
  intro z
  change P.char (LocalWeil.map f hf (ofComplex L z)) = _
  have ha : (archEmb L).comp f.base = f.archTwist.comp (archEmb K) :=
    RingHom.ext (fun x => (f.archTwist_archEmb x).symm)
  have hp (w) := P.char_complexIn (archEmb K) w
  simp only [complexIn_archEmb] at hp
  rw [ha]
  rcases f.archTwist_or hf with he | he
  · rw [map_id_ofComplex f hf he, hp, he, RingHom.id_comp]
  · rw [map_star_ofComplex f hf he, hp, he, weights_conj_archEmb]
    simp [weightChar_star]

theorem weights_comp_map (σ : L →+* ℂ) (hσ : Continuous σ) :
    (P.comp (LocalWeil.map f hf)).weights σ = P.weights (σ.comp f.base) := by
  rcases eq_archEmb_or_conj σ hσ with rfl | rfl
  · exact weights_comp_map_archEmb ..
  · rw [weights_conj_archEmb, weights_comp_map_archEmb]
    exact (P.weights_conj _ ((continuous_archEmb L).comp hf)).symm

include hf in
theorem arch_case_map :
    absDegree K = absDegree L ∨ (absDegree K = 1 ∧ absDegree L = 2) := by
  rcases absDegree_arch K with hk | hk <;> rcases absDegree_arch L with hl | hl <;> try omega
  exfalso
  have hj : j L = 1 := by
    apply (goodInd_localWeil_map f hf).injective
    rw [map_j f hf hl, j_of_complex hk, map_one]
  exact AbsGal.archConj_ne_one hl (by rw [← toGalois_j, hj, map_one])

include d

theorem surjective_arch_map : Function.Surjective (LocalWeil.map f hf) := by
  have hex (z) : ∃ w, LocalWeil.map f hf w = ofComplex K z :=
    ⟨ofComplex L (f.archTwistUnits z), by rw [map_ofComplex, f.archTwistUnits_involutive hf z]⟩
  intro w
  induction w using arch_cases with
  | pos z => exact hex z
  | neg hk z =>
    obtain ⟨v, hv⟩ := hex z
    exact ⟨v * j L, by rw [map_mul, hv, map_j f hf (d.symm.trans hk)]⟩

theorem map_arch_j : LocalWeil.map f hf (j L) = j K := by
  rcases absDegree_arch L with hr | hc
  · exact map_j f hf hr
  · rw [j_of_complex hc, j_of_complex (d.trans hc), map_one]

variable {b : ArchBlock}

theorem comp_map_id (he : f.archTwist = RingHom.id ℂ) (hd : b.degree = absDegree K) :
    (b.param K).comp (LocalWeil.map f hf) = b.param L := by
  apply (matches_iff_eq (hd.trans d)).mp
  constructor
  · intro z
    change (b.param K).char _ = _
    rw [map_id_ofComplex f hf he, char_param_ofComplex hd]
  · intro z
    change (b.param K).char _ = _
    rw [map_mul, map_id_ofComplex f hf he, map_arch_j f hf d, char_param_neg hd]

theorem comp_map_star (he : f.archTwist = starRingEnd ℂ) (hd : b.degree = absDegree K) :
    (b.param K).comp (LocalWeil.map f hf) = b.mirror.param L := by
  have hd' : b.mirror.degree = absDegree L := by rw [degree_mirror, hd, d]
  apply (matches_iff_eq hd').mp
  constructor
  · intro z
    change (b.param K).char _ = _
    rw [map_star_ofComplex f hf he, char_param_ofComplex hd, complexChar_star]
  · intro z
    change (b.param K).char _ = _
    rw [map_mul, map_star_ofComplex f hf he, map_arch_j f hf d, char_param_neg hd, jChar_star]

theorem archBlocks_comp_map_id (he : f.archTwist = RingHom.id ℂ) :
    (P.comp (LocalWeil.map f hf)).archBlocks = P.archBlocks := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block _ hd =>
    rw [comp_map_id f hf d he hd, archBlocks_param hd, archBlocks_param (hd.trans d)]

theorem archBlocks_comp_map_star (he : f.archTwist = starRingEnd ℂ) :
    (P.comp (LocalWeil.map f hf)).archBlocks = P.archBlocks.map ArchBlock.mirror := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block _ hd =>
    rw [comp_map_star f hf d he hd, archBlocks_param hd, archBlocks_param,
      Multiset.map_singleton]
    rw [degree_mirror, hd, d]

theorem shifts_comp_map_same :
    (P.comp (LocalWeil.map f hf)).shifts = P.shifts := by
  unfold shifts
  rcases f.archTwist_or hf with he | he
  · rw [archBlocks_comp_map_id P f hf d he]
  · rw [archBlocks_comp_map_star P f hf d he]
    simp [Multiset.bind_map]

theorem archEps_comp_map_same :
    (P.comp (LocalWeil.map f hf)).archEps = P.archEps := by
  unfold archEps
  rcases f.archTwist_or hf with he | he
  · rw [archBlocks_comp_map_id P f hf d he]
  · rw [archBlocks_comp_map_star P f hf d he]
    simp

omit d

theorem archBlocks_eq_weights_complex (hc : absDegree K = 2) :
    P.archBlocks = (P.weights (archEmb K)).map fun a => complex a.1 a.2 := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd =>
    rw [archBlocks_param hd, weights_param_archEmb hd]
    cases b
    · simp [ArchBlock.degree, hc] at hd
    · simp [ArchBlock.degree, hc] at hd
    · simp [ArchBlock.weights]

theorem archBlocks_comp_map_complex (hc : absDegree L = 2) :
    (P.comp (LocalWeil.map f hf)).archBlocks =
      (P.weights ((archEmb L).comp f.base)).map fun a => complex a.1 a.2 := by
  rw [archBlocks_eq_weights_complex _ hc, weights_comp_map_archEmb]

end Param
end OAI.NumberTheory.Langlands
