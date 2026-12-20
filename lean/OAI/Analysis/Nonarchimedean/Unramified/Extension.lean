module

public import OAI.Analysis.Nonarchimedean.Unramified.Basic
public import OAI.RingTheory.CompletedClosure
public import OAI.Analysis.Nonarchimedean.ContractiveHom
public import Mathlib.RingTheory.Trace.Basic

/-!
# Finite unramified levels in one ambient field

`transport_pair` moves two embeddings into a common algebraically closed field.
`exists_level_of_separation` produces a level via separation on residues. A flexible
version `InLevel.extend` handles separation relative to another field,
also giving enlargement and base change (`IsLevel.enlarge`).
`exists_level_split` produces a level from a separable polynomial with
integral roots that are distinct after reduction.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.Analysis.Nonarchimedean.Unramified

section Transport
variable {D W Z : Type*} [NormedField D] [NormedField W] [NormedField Z]

theorem isometry_of_isometry_comp
    (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra K D] [Algebra.IsAlgebraic K D] (f : D →+* W)
    (h : Isometry (f.comp (algebraMap K D))) : Isometry f := by
  let := (ContractiveHom.ofIsometry _ h).toNormedAlgebra
  exact CompletedClosure.isometry (K := K) ⟨f, fun _ => rfl⟩

/-- Transport two embeddings agreeing over C back to the standard ambient
field, normalizing the first one. -/
theorem transport_pair (C : Type*) [Field C] [Algebra C D] [Algebra.IsAlgebraic C D]
    [IsUltrametricDist D] [CompleteSpace D] [IsAlgClosed Z]
    (u v : D →+* W) (i : D →+* Z) (hu : Isometry u) (hi : Isometry i)
    (h : ∀ x, u (algebraMap C D x) = v (algebraMap C D x)) :
    ∃ M : Subfield W, ∃ a b : D →+* M, ∃ r : M →+* Z,
      Isometry r ∧ (∀ x, ↑(a x) = u x) ∧ (∀ x, ↑(b x) = v x) ∧ (∀ x, r (a x) = i x) := by
  let := (ContractiveHom.ofIsometry _ hu).toNormedAlgebra
  let := (ContractiveHom.ofIsometry _ hi).toNormedAlgebra
  let := (u.comp (algebraMap C D)).toAlgebra
  have : IsScalarTower C D W := .of_algebraMap_eq fun _ => rfl
  let v' : D →ₐ[C] W := ⟨v, fun x => (h x).symm⟩
  let M := algebraicClosure D W
  have hv (x : D) : v x ∈ M := mem_algebraicClosure_iff.mpr
    ((IsAlgebraic.algHom v' (Algebra.IsAlgebraic.isAlgebraic x)).tower_top D)
  let r : M →ₐ[D] Z := IsAlgClosed.lift
  have hr := @CompletedClosure.isometry D M Z _ _ _ _ _ _ _
    (inferInstanceAs (Algebra.IsAlgebraic D M)) r
  exact ⟨M.toSubfield, algebraMap D M, v.codRestrict M hv, r.toRingHom,
    hr, fun _ => rfl, fun _ => rfl, fun x => r.commutes x⟩

end Transport

open IntermediateField

section Normal
variable {K L Z : Type*} [Field K] [Field L] [Field Z] [Algebra K L] [Algebra K Z]

private def equalizer (f g : L →ₐ[K] Z) : IntermediateField K L :=
  (f.equalizer g).toIntermediateField fun _ h =>
    (map_inv₀ _ _).trans ((congrArg Inv.inv h).trans (map_inv₀ _ _).symm)

private theorem normal_ext [Algebra.IsAlgebraic K L] [h : IsNormalClosure K L Z]
    (σ : Gal(Z/K)) (hσ : ∀ (f : L →ₐ[K] Z) (x), σ (f x) = f x) : σ = 1 := by
  have hfix : ⊤ ≤ equalizer σ.toAlgHom (.id K Z) := by
    rw [← (Algebra.IsAlgebraic.isNormalClosure_iff.mp h).2, normalClosure_le_iff]
    rintro f _ ⟨x, rfl⟩
    exact hσ f x
  exact AlgEquiv.ext fun _ => hfix trivial

private theorem normalClosure_separable [Algebra.IsSeparable K L] :
    Algebra.IsSeparable K (normalClosure K L Z) :=
  (le_separableClosure_iff _ _ _).mp (normalClosure_le_iff.mpr (by
    rintro f _ ⟨x, rfl⟩
    apply mem_separableClosure_iff.mpr
    change (minpoly K (f x)).Separable
    rw [minpoly.algHom_eq f f.injective]
    exact Algebra.IsSeparable.isSeparable K x))

end Normal

variable {Z : Type*} [NormedField Z]
variable {D L M : Subfield Z}

private theorem separates_pair [IsUltrametricDist Z] [IsAlgClosed Z]
    [CompleteSpace D] [Fact (D ≤ L)] [FiniteDimensional D L]
    (h : ∀ f : L →ₐ[D] Z, (∀ x, ‖x‖ ≤ 1 → ‖f x - x‖ ≠ 1) → ∀ x, f x = x)
    {W : Type*} [NormedField W] [NormedAlgebra D W]
    (f g : L →ₐ[D] W) (he : ∀ x, ‖x‖ ≤ 1 → ‖g x - f x‖ ≠ 1) (x) : g x = f x := by
  have := CompletedClosure.completeSpace_of_finiteDimensional D L
  obtain ⟨M, a, b, r, hir, ha, hb, hr⟩ :=
    transport_pair D f.toRingHom g.toRingHom L.subtype (CompletedClosure.isometry f)
      isometry_subtype_coe (fun _ => (f.commutes _).trans (g.commutes _).symm)
  change ∀ x, (a x : W) = f x at ha
  change ∀ x, (b x : W) = g x at hb
  let j : L →ₐ[D] Z := ⟨r.comp b, fun y => by
    have e : b (algebraMap D L y) = a (algebraMap D L y) :=
      Subtype.ext (by rw [hb, ha, g.commutes, f.commutes])
    exact (congrArg r e).trans (hr _)⟩
  rw [← hb, ← ha]
  apply congrArg Subtype.val
  apply r.injective
  rw [hr]
  refine h j (fun y hy => ?_) x
  change ‖r (b y) - L.subtype y‖ ≠ 1
  rw [← hr, ← dist_eq_norm_sub, hir.dist_eq, Subtype.dist_eq, ha, hb, dist_eq_norm_sub]
  exact he y hy

/-- Enlarge to unramified level, given separation on residues for conjugate
embeddings. We pass to the normal closure; separation holds among all
pairs of embeddings, forcing inertia there to be trivial too. -/
theorem exists_level_of_separation [IsUltrametricDist Z] [IsAlgClosed Z]
    [CompleteSpace D] [Fact (D ≤ L)] [FiniteDimensional D L]
    [Algebra.IsSeparable D L]
    (h : ∀ f : L →ₐ[D] Z, (∀ x, ‖x‖ ≤ 1 → ‖f x - x‖ ≠ 1) → ∀ x, f x = x) :
    ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ L ≤ N := by
  let P := normalClosure D L Z
  let N := P.toSubfield
  have : Fact (D ≤ N) := ⟨fun _ hx => P.algebraMap_mem ⟨_, hx⟩⟩
  have hn : L ≤ N := fun _ hx =>
    (IsScalarTower.toAlgHom D L Z).fieldRange_le_normalClosure ⟨⟨_, hx⟩, rfl⟩
  have hnorm : IsNormalClosure D L N :=
    show IsNormalClosure D L P from
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hs : Algebra.IsSeparable D N := show Algebra.IsSeparable D P from normalClosure_separable
  refine ⟨N, inferInstance,
    ⟨inferInstanceAs (FiniteDimensional D P), @IsGalois.mk _ _ _ _ _ hs hnorm.normal,
      fun σ hσ => ?_⟩, hn⟩
  by_contra! he
  apply hσ
  refine normal_ext (L := L) σ (fun f x => ?_)
  apply separates_pair h f (σ.toAlgHom.comp f) _ x
  intro y hy
  exact he (f y) (le_trans (CompletedClosure.norm_map f (Algebra.IsAlgebraic.isAlgebraic y)).le hy)

theorem IsLevel.separates_embedding [Fact (D ≤ M)]
    (hM : IsLevel D M) (f : M →ₐ[D] Z)
    (hne : f.toRingHom ≠ M.subtype) : ∃ x, ‖x‖ ≤ 1 ∧ ‖f x - x‖ = 1 := by
  have := hM.galois
  let σ := f.restrictNormal' M
  have hσ (x : M) : f x = σ x := (f.restrictNormal_commutes M x).symm
  have hne' : σ ≠ 1 := fun h => hne (RingHom.ext fun x => (hσ x).trans (by rw [h]; rfl))
  obtain ⟨x, hx, hx'⟩ := hM.faithful_on_residue σ hne'
  exact ⟨x, hx, by rw [hσ]; exact hx'⟩

variable {C E : Type*} [Field C] [Field E]

private theorem adjoin_image [Algebra C E] [FiniteDimensional C E] [Algebra.IsSeparable C E]
    {σ : C →+* Z} (hm : ∀ x, σ x ∈ M)
    {τ : E →+* Z} (hτ : ∀ x, τ (algebraMap C E x) = σ x) :
    FiniteDimensional M (adjoin M (Set.range τ)) ∧
    Algebra.IsSeparable M (adjoin M (Set.range τ)) := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element C E
  let := σ.toAlgebra
  let := (σ.codRestrict M hm).toAlgebra
  have : IsScalarTower C M Z := .of_algebraMap_eq fun _ => rfl
  let τ' : E →ₐ[C] Z := ⟨τ, hτ⟩
  have eq : adjoin M (Set.range τ) = M⟮τ a⟯ := by
    refine le_antisymm (adjoin_le_iff.mpr ?_)
      (adjoin_simple_le_iff.mpr (subset_adjoin _ _ ⟨a, rfl⟩))
    have h : ⊤ ≤ comap τ' (M⟮τ a⟯.restrictScalars C) := by
      rw [← ha, adjoin_simple_le_iff]
      exact mem_adjoin_simple_self _ _
    rintro _ ⟨x, rfl⟩
    exact h (show x ∈ (⊤ : IntermediateField C E) from trivial)
  have hs : IsSeparable M (τ a) :=
    ((Algebra.IsSeparable.isSeparable C a).map τ' τ'.injective).tower_top M
  rw [eq]
  exact ⟨adjoin.finiteDimensional hs.isIntegral,
    (isSeparable_adjoin_simple_iff_isSeparable _ _).mpr hs⟩

variable [IsUltrametricDist Z] [IsAlgClosed Z]

section Lift
variable [CompleteSpace D] [Algebra C E] [FiniteDimensional C E] [Algebra.IsSeparable C E]
  {σ : C →+* Z} {τ : E →+* Z}

/--
Separation criterion: conjugates of τ extending σ stay a unit apart on
at least one coordinate τx that is integral after recentering over D.
-/
def HasSeparatedLifts (D : Subfield Z) (σ : C →+* Z) (τ : E →+* Z) : Prop :=
  ∀ u : E →+* Z, (∀ x, u (algebraMap C E x) = σ x) →
    (∃ M : Subfield Z, ∃ _ : Fact (D ≤ M), ∃ t : E →+* M, ∃ f : M →ₐ[D] Z,
      Isometry f ∧ (∀ x, ↑(t x) = τ x) ∧ (∀ x, f (t x) = u x)) →
    u ≠ τ → ∃ x, ∃ d : D, ‖u x - τ x‖ = 1 ∧ ‖τ x - d‖ ≤ 1

private theorem advance [Fact (D ≤ M)] (hM : IsLevel D M) (hm : ∀ x, σ x ∈ M)
    (hτ : ∀ x, τ (algebraMap C E x) = σ x) (h : HasSeparatedLifts D σ τ) :
    ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ M ≤ N ∧ ∀ x, τ x ∈ N := by
  have := hM.finite
  have := hM.galois
  let A := adjoin M (Set.range τ)
  let L := A.toSubfield
  have ml : M ≤ L := fun _ hy => A.algebraMap_mem ⟨_, hy⟩
  have : Fact (M ≤ L) := ⟨ml⟩
  have : Fact (D ≤ L) := ⟨le_trans Fact.out ml⟩
  have : FiniteDimensional M L := (adjoin_image hm hτ).1
  have : Algebra.IsSeparable M L := (adjoin_image hm hτ).2
  have : FiniteDimensional D L := FiniteDimensional.trans D M L
  have : Algebra.IsSeparable D L := Algebra.IsSeparable.trans D M L
  have ht (x) : τ x ∈ L := subset_adjoin _ _ ⟨x, rfl⟩
  suffices ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ L ≤ N by
    obtain ⟨N, _, hN, hn⟩ := this
    exact ⟨N, inferInstance, hN, ml.trans hn, fun x => hn (ht x)⟩
  apply exists_level_of_separation
  intro f hf
  -- First, f fixes M.
  have hsub : (f.comp (IsScalarTower.toAlgHom D M L)).toRingHom = M.subtype := by
    by_contra hn
    obtain ⟨x, hx, he⟩ := hM.separates_embedding _ hn
    exact hf (algebraMap M L x) hx he
  have hsub' (x) : f (algebraMap M L x) = x := DFunLike.congr_fun hsub x
  -- Then f fixes τ E, by the separation test.
  let t := τ.codRestrict L ht
  have fix : f.toRingHom.comp t = τ := by
    have hm' (x : C) : f (t (algebraMap C E x)) = σ x := by
      rw [show t (algebraMap C E x) = algebraMap M L ⟨σ x, hm x⟩ from
           Subtype.ext (hτ x), hsub']
    by_contra hn
    obtain ⟨x, d, hx, hd⟩ := h _ hm'
      ⟨L, inferInstance, t, f, CompletedClosure.isometry f, fun _ => rfl, fun _ => rfl⟩ hn
    apply hf (t x - algebraMap D L d) hd
    rw [map_sub, f.commutes]
    change ‖f (t x) - d - (τ x - d)‖ = 1
    rw [sub_sub_sub_cancel_right]
    exact hx
  have ext : (⟨f.toRingHom, hsub'⟩ : A →ₐ[M] Z) = A.val :=
    algHom_ext_of_eq_adjoin M rfl (by
      rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun fix x)
  exact fun x => DFunLike.congr_fun ext x

/-- Lift level membership along a finite separable extension, if embeddings
are distinguished by residue contrasts as in `HasSeparatedLifts`. -/
theorem InLevel.extend (hσ : InLevel D σ) (hτ : ∀ x, τ (algebraMap C E x) = σ x)
    (h : HasSeparatedLifts D σ τ) : InLevel D τ := by
  obtain ⟨M, _, hM, hm⟩ := hσ
  obtain ⟨N, _, hN, -, hn⟩ := advance hM hm hτ h
  exact ⟨N, inferInstance, hN, hn⟩

end Lift

omit [IsUltrametricDist Z] [IsAlgClosed Z] in
theorem IsLevel.refl (D : Subfield Z) [Fact (D ≤ D)] : IsLevel D D := by
  refine ⟨FiniteDimensional.finiteDimensional_self D, IsGalois.self D, fun σ h => ?_⟩
  exact (h (AlgEquiv.ext fun x => σ.commutes x)).elim

omit [IsUltrametricDist Z] [IsAlgClosed Z] in
theorem InLevel.of_mem {σ : C →+* Z} (h : ∀ x, σ x ∈ D) : InLevel D σ := by
  have : Fact (D ≤ D) := ⟨le_rfl⟩
  exact ⟨D, inferInstance, IsLevel.refl D, h⟩

/-- Enlarge to a common level, allowing extension of the base. -/
theorem IsLevel.enlarge {H : Subfield Z} [Fact (D ≤ M)] [Fact (H ≤ L)]
    [CompleteSpace D] (hm : IsLevel D M) (hl : IsLevel H L) (h : H ≤ D) :
    ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ M ≤ N ∧ L ≤ N := by
  have := hl.finite
  have := hl.galois
  have sep : HasSeparatedLifts D H.subtype L.subtype := by
    intro u hu _ hn
    obtain ⟨x, hx, he⟩ := hl.separates_embedding ⟨u, hu⟩ hn
    exact ⟨x, 0, he, by simpa using hx⟩
  obtain ⟨N, _, hN, mn, ln⟩ := advance (σ := H.subtype) (τ := L.subtype) hm
    (fun x => (h.trans Fact.out) x.prop) (fun _ => rfl) sep
  exact ⟨N, inferInstance, hN, mn, fun _ hy => ln ⟨_, hy⟩⟩

theorem IsLevel.common [Fact (D ≤ M)] [Fact (D ≤ L)] [CompleteSpace D]
    (hm : IsLevel D M) (hl : IsLevel D L) :
    ∃ N : Subfield Z, ∃ _ : Fact (D ≤ N), IsLevel D N ∧ M ≤ N ∧ L ≤ N :=
  hm.enlarge hl le_rfl

theorem InLevel.mono [CompleteSpace M] {σ : C →+* Z}
    (hσ : InLevel D σ) (h : D ≤ M) : InLevel M σ := by
  have : Fact (M ≤ M) := ⟨le_rfl⟩
  obtain ⟨L, _, hl, hu⟩ := hσ
  obtain ⟨N, _, hN, -, ln⟩ := (IsLevel.refl M).enlarge hl h
  exact ⟨N, inferInstance, hN, fun x => ln (hu x)⟩

omit [IsUltrametricDist Z] in
open Polynomial in
/-- Adjoin all roots of a separable polynomial, when integral with
pairwise distinct residues. -/
theorem exists_level_split {f : Polynomial D} (hf : f.Separable)
    (hb : ∀ x ∈ f.rootSet Z, ‖x‖ ≤ 1)
    (hd : ∀ x ∈ f.rootSet Z, ∀ y ∈ f.rootSet Z, x ≠ y → ‖x - y‖ = 1) :
    ∃ M : Subfield Z, ∃ _ : Fact (D ≤ M), IsLevel D M ∧
      f.rootSet Z ⊆ M ∧ (f.map (algebraMap D M)).Splits := by
  let A := adjoin D (f.rootSet Z)
  let M := A.toSubfield
  have : Fact (D ≤ M) := ⟨fun _ hx => A.algebraMap_mem ⟨_, hx⟩⟩
  have : Polynomial.IsSplittingField D M f :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  refine ⟨M, inferInstance, ⟨Polynomial.IsSplittingField.finiteDimensional M f,
    IsGalois.of_separable_splitting_field hf, ?_⟩,
    subset_adjoin _ _, Polynomial.IsSplittingField.splits M f⟩
  intro σ hσ
  by_contra! he
  have hid : σ.toAlgHom = AlgHom.id D M := by
    apply algHom_ext_of_eq_adjoin (S := A) D rfl
    intro x hx
    let y : M := ⟨x, subset_adjoin _ _ hx⟩
    let i := IsScalarTower.toAlgHom D M Z
    have hy : aeval y f = 0 := by
      suffices i (aeval y f) = i 0 from i.injective this
      rw [← aeval_algHom_apply, map_zero]
      exact (mem_rootSet.mp hx).2
    have hσy : i (σ y) ∈ f.rootSet Z := by
      apply mem_rootSet.mpr
      rw [aeval_algHom_apply, aeval_algHom_apply, hy, map_zero, map_zero]
      exact ⟨(mem_rootSet.mp hx).1, rfl⟩
    change σ y = y
    refine i.injective (by_contra fun hn => ?_)
    exact he y (hb x hx) (hd _ hσy x hx hn)
  exact hσ (AlgEquiv.ext (show ∀ x, σ.toAlgHom x = AlgHom.id D M x from DFunLike.congr_fun hid))

namespace IsLevel
omit [IsAlgClosed Z]
variable [Fact (D ≤ M)] [CompleteSpace D] (hm : IsLevel D M)

include hm

theorem complete : CompleteSpace M := by
  have := hm.finite
  exact CompletedClosure.completeSpace_of_finiteDimensional D M

theorem isometry (σ : Gal(M/D)) : Isometry σ := by
  have := hm.finite
  exact CompletedClosure.isometry σ.toAlgHom

theorem norm_map (σ : Gal(M/D)) (x : M) : ‖σ x‖ = ‖x‖ := by
  simpa using (hm.isometry σ).dist_eq x 0

end IsLevel

end OAI.Analysis.Nonarchimedean.Unramified
