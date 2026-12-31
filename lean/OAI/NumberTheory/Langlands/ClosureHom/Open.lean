module

public import OAI.NumberTheory.Langlands.GaloisMap
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Finite maps of fields with closures

A finite `ClosureHom` realizes the target field inside the source's algebraic
closure; the image of `galMap` is the subgroup fixing that field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ClosureHom

variable {K L : Type} [Field K] [Field L]
  (f : ClosureHom K L) (h : f.base.Finite)

/-- Image of `galMap`. -/
abbrev range : Subgroup (AbsGal K) := f.galMap.toMonoidHom.range

include h in
lemma bijective_bar : Function.Bijective f.bar := by
  let := f.base.toAlgebra
  have : Module.Finite K L := h
  let g : AlgClosure K →ₐ[K] AlgClosure L :=
    { f.bar with commutes' := f.commutes }
  exact (IsAlgClosure.isAlgebraic.algHom_bijective₂ g IsAlgClosed.lift).1

/-- The induced isomorphism on algebraic closures. -/
def barEquiv (h : f.base.Finite) : AlgClosure K ≃+* AlgClosure L :=
  RingEquiv.ofBijective f.bar (f.bijective_bar h)

lemma barEquiv_apply (x) : f.barEquiv h x = f.bar x := rfl

@[simp] lemma bar_barEquiv_symm (x) : f.bar ((f.barEquiv h).symm x) = x :=
  (f.barEquiv h).apply_symm_apply _

@[simp] lemma barEquiv_symm_bar (x) : (f.barEquiv h).symm (f.bar x) = x :=
  (f.barEquiv h).symm_apply_apply _

include h in
lemma injective_galMap : Function.Injective f.galMap := by
  intro x y hxy
  apply AlgEquiv.ext
  intro z
  obtain ⟨z, rfl⟩ := (f.bijective_bar h).surjective z
  rw [← f.bar_galMap, ← f.bar_galMap, hxy]

/-- The realization of the target in the source algebraic closure. -/
def emb (h : f.base.Finite) : L →+* AlgClosure K :=
  (f.barEquiv h).symm.toRingHom.comp (algebraMap L _)

@[simp] lemma bar_emb (x) : f.bar (f.emb h x) = algebraMap L _ x :=
  f.bar_barEquiv_symm h _

@[simp] lemma emb_base (x) : f.emb h (f.base x) = algebraMap K _ x :=
  f.bar.injective <| by rw [f.bar_emb, f.commutes]

lemma mem_range_iff {σ : AbsGal K} : σ ∈ f.range ↔ ∀ x, σ (f.emb h x) = f.emb h x := by
  constructor
  · rintro ⟨τ, rfl⟩ x
    apply f.bar.injective
    change f.bar (f.galMap τ _) = _
    rw [f.bar_galMap, f.bar_emb, τ.commutes]
  · intro hσ
    let e := f.barEquiv h
    let τ' := e.symm.trans (σ.toRingEquiv.trans e)
    have hτ : ∀ x, τ' (algebraMap L _ x) = algebraMap L _ x := by
      intro x
      change f.bar (σ (f.emb h x)) = _
      rw [hσ, f.bar_emb]
    let τ := AlgEquiv.ofRingEquiv hτ
    refine ⟨τ, ?_⟩
    apply AlgEquiv.ext
    intro z
    apply f.bar.injective
    rw [show f.galMap.toMonoidHom τ = f.galMap τ from rfl, f.bar_galMap]
    change f.bar (σ ((f.barEquiv h).symm (f.bar z))) = _
    rw [f.barEquiv_symm_bar]

/-- The realized embedding, bundled as a `K`-algebra map. -/
def algEmb (h : f.base.Finite) :
    letI := f.base.toAlgebra
    L →ₐ[K] AlgClosure K :=
  letI := f.base.toAlgebra
  { f.emb h with commutes' := f.emb_base h }

/-- Image of the realization. -/
def image (h : f.base.Finite) : IntermediateField K (AlgClosure K) :=
  letI := f.base.toAlgebra
  (f.algEmb h).fieldRange

/-- `algEmb` as an isomorphism onto its image. -/
def imageEquiv (h : f.base.Finite) :
    letI := f.base.toAlgebra
    L ≃ₐ[K] (f.image h) :=
  letI := f.base.toAlgebra
  (f.algEmb h).equivFieldRange

instance : FiniteDimensional K (f.image h) :=
  letI := f.base.toAlgebra
  haveI : Module.Finite K L := h
  FiniteDimensional.of_surjective (f.imageEquiv h).toLinearMap (f.imageEquiv h).surjective

lemma mem_image {x : AlgClosure K} : x ∈ f.image h ↔ ∃ y, f.emb h y = x := Iff.rfl

lemma fixingSubgroup_image : (f.image h).fixingSubgroup = f.range := by
  apply Subgroup.ext
  intro σ
  rw [IntermediateField.mem_fixingSubgroup_iff, f.mem_range_iff h]
  constructor
  · exact fun h' x => h' _ ((f.mem_image h).mpr ⟨x, rfl⟩)
  · intro h' x hx
    obtain ⟨y, rfl⟩ := (f.mem_image h).mp hx
    exact h' _

include h in
lemma isOpen_range : IsOpen (f.range : Set (AbsGal K)) := by
  rw [← f.fixingSubgroup_image h]
  exact IntermediateField.fixingSubgroup_isOpen _

/-- The image as an open subgroup. -/
def openRange (h : f.base.Finite) : OpenSubgroup (AbsGal K) :=
  ⟨f.range, f.isOpen_range h⟩

@[simp] lemma openRange_toSubgroup : (f.openRange h).toSubgroup = f.range := rfl

@[simp] lemma mem_openRange {σ : AbsGal K} : σ ∈ f.openRange h ↔ σ ∈ f.range := Iff.rfl

end OAI.NumberTheory.Langlands.ClosureHom
