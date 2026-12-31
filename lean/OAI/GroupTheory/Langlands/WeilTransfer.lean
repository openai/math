module

public import OAI.RepresentationTheory.Langlands.InductionCosetSection
public import Mathlib.GroupTheory.Index

import OAI.RepresentationTheory.Langlands.CosetSection.CosetSection

/-!
# Transfer

A version of transfer adapted to the `CosetSection` API (group homomorphisms,
left cosets).
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands

open RepresentationTheory.Langlands

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]
    (f : H →* G) (χ : H →* A)

section Finite

variable [Fintype (G ⧸ f.range)]

private lemma prod_smul_coset (u : G ⧸ f.range → A) (g : G) :
    ∏ i, u (g • i) = ∏ i, u i :=
  Equiv.prod_comp (MulAction.toPerm g) u

private def verAux (hf : Function.Injective f) : G →* A where
  toFun g := ∏ i, χ ((default : CosetSection f).cocycle g i)
  map_one' := by simp [CosetSection.cocycle_one _ hf]
  map_mul' x y := by
    simp only [CosetSection.cocycle_mul _ hf, map_mul, Finset.prod_mul_distrib]
    exact congrArg (· * _) (prod_smul_coset f (fun i => χ ((default : CosetSection f).cocycle x i)) y)

private theorem verAux_eq (hf : Function.Injective f) (s : CosetSection f) (g : G) :
    verAux f χ hf g = ∏ i, χ (s.cocycle g i) := by
  let t : CosetSection f := default
  apply mul_right_cancel (b := ∏ i, χ (t.tail (s i)))
  change (∏ i, χ (t.cocycle g i)) * _ = _
  rw [← Finset.prod_mul_distrib]
  simp_rw [← map_mul, t.cocycle_change hf s, map_mul]
  rw [Finset.prod_mul_distrib, prod_smul_coset f (fun i => χ (t.tail (s i))), mul_comm]

end Finite

open scoped Classical in
/-- The transfer of an abelian character from an injective finite-index subgroup.
(Default trivial outside these hypotheses.) -/
def ver : G →* A :=
  if h : Function.Injective f ∧ f.range.FiniteIndex then
    have := h.2
    letI := Fintype.ofFinite (G ⧸ f.range)
    verAux f χ h.1
  else 1

theorem ver_eq_prod (hf : Function.Injective f) [inst : Fintype (G ⧸ f.range)]
    (s : CosetSection f) (g : G) :
    ver f χ g = ∏ i, χ (s.cocycle g i) := by
  have h : Function.Injective f ∧ f.range.FiniteIndex :=
    ⟨hf, Subgroup.finiteIndex_of_finite_quotient⟩
  have : ver f χ = verAux f χ hf := by
    unfold ver
    rw [dite_eq_left h]
    exact congrArg (fun i => @verAux _ _ _ _ _ _ f χ i hf) (Subsingleton.elim _ _)
  rw [this]
  exact verAux_eq f χ hf s g

theorem ver_of_not (h : ¬ (Function.Injective f ∧ f.range.FiniteIndex)) :
    ver f χ = 1 :=
  dite_eq_right h

/-- Compute transfer using any complete transversal `r`. The factors are obtained
by decomposing each product `g * r i` into representative times subgroup-part. -/
theorem ver_eval (hf : Function.Injective f) (g : G)
    {I : Type*} [Fintype I] (r : I → G)
    (hr : Function.Bijective (fun i => (r i : G ⧸ f.range))) (b : I → H)
    (hb : ∀ i, ∃ j, r j * f (b i) = g * r i) :
    ver f χ g = ∏ i, χ (b i) := by
  let e := Equiv.ofBijective _ hr
  let := Fintype.ofEquiv I e
  let s : CosetSection f := ⟨fun x => r (e.symm x), e.apply_symm_apply⟩
  have hs (i) : s (e i) = r i := congrArg r (e.symm_apply_apply i)
  rw [ver_eq_prod f χ hf s, ← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => congrArg χ ?_
  obtain ⟨j, hj⟩ := hb i
  refine s.tail_eq hf (x := e j) ?_
  rw [hs, hs, hj]

variable {B : Type*} [CommGroup B]

theorem map_ver (φ : A →* B) (g : G) :
    φ (ver f χ g) = ver f (φ.comp χ) g := by
  by_cases h : Function.Injective f ∧ f.range.FiniteIndex
  · have := h.2
    let := Fintype.ofFinite (G ⧸ f.range)
    rw [ver_eq_prod f _ h.1 default, ver_eq_prod f _ h.1 default, map_prod]
    rfl
  · rw [ver_of_not f _ h, ver_of_not f _ h]
    exact map_one φ

/-- Transfer of the restriction. -/
theorem ver_res (hf : Function.Injective f) [f.range.FiniteIndex]
    (ψ : G →* A) (g : G) :
    ver f (ψ.comp f) g = ψ g ^ f.range.index := by
  let := Fintype.ofFinite (G ⧸ f.range)
  let s : CosetSection f := default
  rw [ver_eq_prod f _ hf s, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.prod_const]
  apply mul_left_cancel (a := ∏ i, ψ (s (g • i)))
  rw [← Finset.prod_mul_distrib, prod_smul_coset f (fun i => ψ (s i))]
  simp_rw [MonoidHom.comp_apply, ← map_mul, s.mul_cocycle, map_mul]
  rw [Finset.prod_mul_distrib, mul_comm]

/-- Naturality in pullback squares of finite-index embeddings, with same index. -/
theorem ver_natural {G' H' : Type*} [Group G'] [Group H'] (f' : H' →* G')
    (φ : G' →* G) (ψ : H' →* H)
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (hcomm : ∀ x, φ (f' x) = f (ψ x))
    (hpull : ∀ x, φ x ∈ f.range → x ∈ f'.range)
    (hidx : f'.range.index = f.range.index) (g : G') :
    ver f χ (φ g) = ver f' (χ.comp ψ) g := by
  by_cases h : f.range.FiniteIndex
  · let s : CosetSection f' := default
    have hbij : Function.Bijective (fun i => (φ (s i) : G ⧸ f.range)) := by
      apply Function.Injective.bijective_of_nat_card_le _ hidx.ge
      intro x y hxy
      have hm : (φ (s x))⁻¹ * φ (s y) ∈ f.range := QuotientGroup.eq.mp hxy
      rw [← map_inv, ← map_mul] at hm
      exact (s.mk_apply x).symm.trans ((QuotientGroup.eq.mpr (hpull _ hm)).trans (s.mk_apply y))
    have := Finite.of_injective _ hbij.injective
    let := Fintype.ofFinite (G' ⧸ f'.range)
    rw [ver_eq_prod f' _ hf' s]
    refine ver_eval f χ hf _ (fun i => φ (s i)) hbij (fun i => ψ (s.cocycle g i))
      fun i => ⟨g • i, ?_⟩
    rw [← hcomm, ← map_mul, s.mul_cocycle, map_mul]
  · have h' : ¬ f'.range.FiniteIndex := by
      rwa [Subgroup.finiteIndex_iff, hidx, ← Subgroup.finiteIndex_iff]
    rw [ver_of_not f _ (fun hh => h hh.2), ver_of_not f' _ (fun hh => h' hh.2)]
    rfl

/-- For surjective `f`, transfer is inverse to restriction. -/
theorem ver_bijective (hf : Function.Bijective f) (x : H) :
    ver f χ (f x) = χ x := by
  have hr : Function.Bijective (fun _ : Unit => ((1 : G) : G ⧸ f.range)) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun q => ⟨(), ?_⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.mpr (hf.2 _)
  rw [ver_eval f χ hf.1 (f x) _ hr (fun _ => x) (fun _ => ⟨(), by simp⟩)]
  simp

/-- Transitivity of transfer. -/
theorem ver_comp {K : Type*} [Group K] (e : K →* H) (ψ : K →* A)
    (hf : Function.Injective f) (he : Function.Injective e)
    [f.range.FiniteIndex] [e.range.FiniteIndex] :
    ver (f.comp e) ψ = ver f (ver e ψ) := by
  let := Fintype.ofFinite (G ⧸ f.range)
  let := Fintype.ofFinite (H ⧸ e.range)
  let s : CosetSection f := default
  let t : CosetSection e := default
  refine MonoidHom.ext fun g => ?_
  rw [ver_eval _ ψ (hf.comp he) g _ (s.bijective_prod t hf)
        (fun ij => t.cocycle (s.cocycle g ij.1) ij.2) ?_,
      Fintype.prod_prod_type, ver_eq_prod f _ hf s]
  · simp_rw [ver_eq_prod e ψ he t]
  · rintro ⟨i, j⟩
    refine ⟨⟨g • i, s.cocycle g i • j⟩, ?_⟩
    dsimp only
    rw [mul_assoc, MonoidHom.comp_apply, ← map_mul, t.mul_cocycle,
      map_mul, ← mul_assoc, s.mul_cocycle, mul_assoc]

end OAI.GroupTheory.Langlands
