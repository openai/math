module

public import OAI.NumberTheory.Langlands.PeriodDescent
public import OAI.NumberTheory.Langlands.PeriodDual
public import OAI.NumberTheory.Langlands.PeriodBaseChange

/-!
# Basic admissibility theorems for p-adic periods

In particular, API for de Rham admissibility.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {E G : Type} [Field E] [Group G] {X Y : FRep E G}

section

variable {k A : Type} [Field k] [Algebra k E] [CommRing A] [Algebra k A]
    {σ : Representation k G A}

theorem Admissible.tmul_hom_mem (h : X.Admissible σ) (f : X.Hom Y) (x : X) (a : A) :
    PT.tmul k E (f x) a ∈ Y.periodSpan σ :=
  map_left_mem_periodSpan f (admissible_iff.mp h (PT.tmul k E x a))

theorem Admissible.prod (hx : X.Admissible σ) (hy : Y.Admissible σ) :
    (X.prod Y).Admissible σ := by
  let i : X.Hom (X.prod Y) := .inl _ _ _
  let j : Y.Hom (X.prod Y) := .inr _ _ _
  refine admissible_of_tmul_one fun z => ?_
  have he : i z.1 + j z.2 = z := Prod.ext (add_zero _) (zero_add _)
  rw [← he, map_add, LinearMap.add_apply]
  exact Submodule.add_mem _ (hx.tmul_hom_mem _ _ _) (hy.tmul_hom_mem _ _ _)

theorem admissible_map_iff {L : Type} [Field L] [Algebra k L] (f : E →ₐ[k] L) :
    (X.map f.toRingHom).Admissible σ ↔ X.Admissible σ := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  exact X.admissible_baseChange_iff L σ

end

variable [PeriodRings] {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] E]
    {i : G →* Gp p}

theorem CrisAdmissible.adm (h : X.CrisAdmissible i) : X.Admissible (BCris.rep i) := h

theorem StAdmissible.adm (h : X.StAdmissible i) : X.Admissible (BSt.rep i) := h

theorem DRAdmissible.adm (h : X.DRAdmissible i) : X.Admissible (BdR.rep i) := h

theorem CrisAdmissible.st [PeriodRingModel] (h : X.CrisAdmissible i) :
    X.StAdmissible i :=
  h.adm.map_period (IsScalarTower.toAlgHom ..) fun g a => (BSt.smul_cris (i g) a).symm

theorem StAdmissible.dR [PeriodRingModel] (h : X.StAdmissible i) :
    X.DRAdmissible i :=
  h.adm.map_period (IsScalarTower.toAlgHom ..) fun g a => (BdR.smul_st (i g) a).symm

theorem CrisAdmissible.dR [PeriodRingModel] (h : X.CrisAdmissible i) :
    X.DRAdmissible i :=
  h.st.dR

theorem Iso.dRAdmissible_iff (e : X.Iso Y) :
    X.DRAdmissible i ↔ Y.DRAdmissible i :=
  e.admissible_iff

theorem dRAdmissible_of_trivial (h : ∀ g x, X.ρ g x = x) : X.DRAdmissible i :=
  admissible_of_trivial h (BdR.action i).one

namespace DRAdmissible

theorem iso (h : X.DRAdmissible i) (e : X.Iso Y) : Y.DRAdmissible i :=
  e.dRAdmissible_iff.mp h

theorem tensor (hx : X.DRAdmissible i) (hy : Y.DRAdmissible i) :
    (X.tensor Y).DRAdmissible i :=
  hx.adm.tensor hy.adm (BdR.action i)

theorem prod (hx : X.DRAdmissible i) (hy : Y.DRAdmissible i) :
    (X.prod Y).DRAdmissible i :=
  hx.adm.prod hy.adm

theorem comp {G' : Type} [Group G'] (h : X.DRAdmissible i) (f : G' →* G) :
    (X.comp f).DRAdmissible (i.comp f) :=
  h.adm.comp f

theorem conj (h : X.DRAdmissible i) {j : G →* Gp p} (a : Gp p)
    (he : ∀ g, a * i g = j g * a) : X.DRAdmissible j :=
  h.adm.map_period ((BdR.action (.id (Gp p))).alg a) fun g x => by
    change a • i g • x = j g • a • x
    rw [← mul_smul, he, mul_smul]

theorem of_surjective (h : X.DRAdmissible i) (f : X.Hom Y) (hf : Function.Surjective f) :
    Y.DRAdmissible i :=
  h.adm.of_surjective f hf

variable [PeriodRingFacts]

theorem dual (h : X.DRAdmissible i) (hi : IsOpen (Set.range i)) :
    X.dual.DRAdmissible i := by
  have := fixedBase.finite hi
  have : Infinite E := Infinite.of_injective _ (algebraMap ℚ_[p] E).injective
  exact h.adm.dual (BdR.regular hi)

theorem of_injective (h : Y.DRAdmissible i) (hi : IsOpen (Set.range i))
    (f : X.Hom Y) (hf : Function.Injective f) : X.DRAdmissible i :=
  h.adm.of_injective (BdR.regular hi) f hf

end DRAdmissible

theorem dRAdmissible_comp_iff [PeriodRingModel] {G' : Type} [Group G'] {f : G' →* G}
    (hi : Function.Injective i) (ho : IsOpen (Set.range (i.comp f))) :
    (X.comp f).DRAdmissible (i.comp f) ↔ X.DRAdmissible i :=
  ⟨dRAdmissible_of_comp hi ho, fun h => h.comp f⟩

theorem dRAdmissible_conj_iff {j : G →* Gp p} (a : Gp p)
    (he : ∀ g, a * i g = j g * a) : X.DRAdmissible i ↔ X.DRAdmissible j :=
  ⟨fun h => h.conj a he, fun h => h.conj a⁻¹ fun g => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]⟩

theorem dRAdmissible_map_iff {L : Type} [Field L] [Algebra ℚ_[p] L] (f : E →ₐ[ℚ_[p]] L) :
    (X.map f.toRingHom).DRAdmissible i ↔ X.DRAdmissible i :=
  admissible_map_iff f

section

variable (L : Type) [Field L] [Algebra ℚ_[p] L] [Algebra E L] [IsScalarTower ℚ_[p] E L]

theorem dRAdmissible_baseChange_iff :
    (X.baseChange L).DRAdmissible i ↔ X.DRAdmissible i :=
  X.admissible_baseChange_iff L _

variable (E) {L}

theorem dRAdmissible_restrict_iff [FiniteDimensional E L] {Z : FRep L G} :
    (Z.restrictScalars E).DRAdmissible i ↔ Z.DRAdmissible i :=
  Z.admissible_restrict_iff E _

end

section

variable [PeriodRingFacts] [TopologicalSpace G] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℚ_[p] E]

/-- Retract de Rham period tensors, continuously on orbits, if admissible. -/
theorem DRAdmissible.exists_test (h : X.DRAdmissible i) (hi : Continuous i) :
    ∃ L : PT ℚ_[p] E X (BdR p) →ₗ[E] X,
      (∀ x, L (PT.tmul ℚ_[p] E x 1) = x) ∧
      ∀ v (f : Module.Dual E X), Continuous (fun g => f (L (X.diag (BdR.rep i) g v))) := by
  obtain ⟨t, h1, hc⟩ := BdR.orbit p
  let L := (PT.rid ℚ_[p] E X).toLinearMap.comp (PT.map LinearMap.id t)
  have hL x a : L (PT.tmul ℚ_[p] E x a) = algebraMap ℚ_[p] E (t a) • x :=
    PT.rid_tmul _ _ _ _ _
  refine ⟨L, fun x => by rw [hL, h1, map_one, one_smul], fun v f => ?_⟩
  induction v using h.adm.induction with
  | add _ _ ih ih' =>
    simp only [map_add]
    exact ih.add ih'
  | period b v hv =>
    rw [mem_periods] at hv
    simp_rw [(BdR.action i).diag_rmul, hv]
    clear hv
    induction v using PT.induction_on with
    | zero => simp [continuous_const]
    | add _ _ ih ih' =>
      simp only [map_add]
      exact ih.add ih'
    | tmul x a =>
      simp only [PT.rmul_tmul, hL, map_smul, mul_comm _ a, smul_eq_mul, ← Algebra.smul_def]
      exact ((hc a b).comp hi).smul continuous_const

theorem DRAdmissible.isContinuous (h : X.DRAdmissible i) (hi : Continuous i) :
    X.IsContinuous := by
  obtain ⟨L, hL, hc⟩ := h.exists_test hi
  intro x f
  simpa only [diag_tmul, (BdR.action i).one, hL] using hc (PT.tmul ℚ_[p] E x 1) f

end

variable [TopologicalSpace G]

theorem StAdmissible.potSt (h : X.StAdmissible i) :
    X.PotStAdmissible i :=
  ⟨⊤, isOpen_univ, h.adm.comp _⟩

theorem PotStAdmissible.dR [PeriodRingModel] (h : X.PotStAdmissible i)
    (hi : Function.Injective i) (ho : IsOpenMap i) : X.DRAdmissible i := by
  obtain ⟨H, hH, hx⟩ := h
  refine dRAdmissible_of_comp hi ?_ hx.dR
  convert ho _ hH using 1
  change Set.range (i ∘ H.subtype) = _
  rw [Set.range_comp, show Set.range H.subtype = H from Subtype.range_val]

section

variable (L : Type) [Field L] [Algebra ℚ_[p] L] [Algebra E L] [IsScalarTower ℚ_[p] E L]

theorem potStAdmissible_baseChange_iff :
    (X.baseChange L).PotStAdmissible i ↔ X.PotStAdmissible i :=
  exists_congr fun H => and_congr Iff.rfl <|
    (X.comp H.subtype).admissible_baseChange_iff L (BSt.rep (i.comp H.subtype))

variable (E) {L}

theorem potStAdmissible_restrict_iff [FiniteDimensional E L] {Z : FRep L G} :
    (Z.restrictScalars E).PotStAdmissible i ↔ Z.PotStAdmissible i :=
  exists_congr fun H => and_congr Iff.rfl <|
    (Z.comp H.subtype).admissible_restrict_iff E (BSt.rep (i.comp H.subtype))

end

end OAI.NumberTheory.Langlands.FRep
