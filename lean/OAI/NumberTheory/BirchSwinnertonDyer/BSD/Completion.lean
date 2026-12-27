module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute

/-!
# Maps on completions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Topology

lemma exists_extend_norm {k F E : Type*} [Field k] [NormedField F] [NormedField E]
    [CompleteSpace E] (i : k →+* F) (hi : DenseRange i) (j : k →+* E)
    (h : ∀ x, ‖j x‖ = ‖i x‖) :
    ∃ f : F →+* E, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (i x) = j x := by
  let : NormedField k := NormedField.induced _ _ i i.injective
  have ui := (AddMonoidHomClass.isometry_of_norm i (fun _ => rfl)).isUniformInducing
  have hj := (AddMonoidHomClass.isometry_of_norm j h).uniformContinuous
  let f := IsDenseInducing.extendRingHom ui hi hj
  have hc : Continuous f :=
    (uniformContinuous_uniformly_extend ui hi hj).continuous
  have he (x) : f (i x) = j x := uniformly_extend_of_ind ui hi hj x
  exact ⟨f, congrFun (hi.equalizer hc.norm continuous_norm
    (funext fun x => (congrArg norm (he x)).trans (h x))), he⟩

variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L]
  {M : Type} [Field M] [NumberField M] [Places M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

namespace Place

section Extend
variable (v : Place K) {E : Type*} [NormedField E] [CompleteSpace E]
  (j : K →+* E) (h : ∀ x, ‖j x‖ = v.abs x)

/-- Extend a norm-preserving map to the completion. -/
def extend : v.Completion →+* E :=
  (exists_extend_norm _ v.dense j h).choose

lemma norm_extend (x) : ‖v.extend j h x‖ = ‖x‖ :=
  (exists_extend_norm _ v.dense j h).choose_spec.1 x

lemma extend_algebraMap (x) :
    v.extend j h (algebraMap _ _ x) = j x :=
  (exists_extend_norm _ v.dense j h).choose_spec.2 x

end Extend

variable (w : Place L) {v : Place K}

/-- Canonical map on completions. -/
def completionMap (h : w.below K = v) : v.Completion →+* w.Completion :=
  v.extend ((algebraMap L _).comp (algebraMap _ L))
    (fun x => (w.abs_algebraMap x).trans (by rw [h]))

lemma norm_completionMap (h : w.below K = v) (x) :
    ‖w.completionMap h x‖ = ‖x‖ :=
  v.norm_extend _ _ x

lemma completionMap_algebraMap (h : w.below K = v) (x) :
    w.completionMap h (algebraMap K _ x) =
      algebraMap L _ (algebraMap K L x) :=
  v.extend_algebraMap _ _ x

/-- Canonical algebra structure on completions.
Use as a local instance where no prior instance is given. -/
@[instance_reducible]
def completionAlg (h : w.below K = v) : NormedAlgebra v.Completion w.Completion :=
  letI := (w.completionMap h).toAlgebra
  { norm_smul_le r x := by
      rw [Algebra.smul_def]
      change ‖w.completionMap h r * x‖ ≤ _
      rw [norm_mul, norm_completionMap] }

lemma isometry_completionMap (h : w.below K = v) :
    Isometry (w.completionMap h) :=
  AddMonoidHomClass.isometry_of_norm _ (w.norm_completionMap h)

/-- The algebra structure on `w.Completion` over the small number field. -/
@[instance_reducible]
def baseAlg (K : Type) [Field K] [Algebra K L] : Algebra K w.Completion :=
  ((algebraMap L _).comp (algebraMap K L)).toAlgebra

lemma baseAlg_tower (K : Type) [Field K] [Algebra K L] :
    letI := w.baseAlg K; IsScalarTower K L w.Completion :=
  letI := w.baseAlg K; .of_algebraMap_eq (fun _ => rfl)

variable (K) in
/-- Relative local degree. -/
def relDegree : ℕ :=
  letI := w.completionAlg (K := K) rfl
  Module.finrank (w.below K).Completion w.Completion

/-- Compatibility for an algebra structure on completions.

Prefer assuming this, rather than forcing `w.completionAlg`, in statements
to be specialized later (e.g. at a tower over `ℚ`, where we may have a
preexisting `ℚ_[p]`-algebra structure). -/
structure IsCompletionTower (v : Place K) (w : Place L)
    [NormedAlgebra v.Completion w.Completion] : Prop where
  comm (x : K) :
    algebraMap v.Completion w.Completion (algebraMap K _ x) =
      algebraMap L _ (algebraMap K L x)

lemma isCompletionTower (h : w.below K = v) :
    letI := w.completionAlg h; v.IsCompletionTower w :=
  letI := w.completionAlg h
  ⟨w.completionMap_algebraMap h⟩

private lemma normedAlgebra_ext {F E : Type*} [NormedField F] [NormedField E]
    (a b : NormedAlgebra F E) (h : a.toAlgebra = b.toAlgebra) : a = b := by
  cases a; cases b; cases h; rfl

namespace IsCompletionTower

lemma refl (v : Place K) : v.IsCompletionTower v := ⟨fun _ => rfl⟩

variable {w} [A : NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h

lemma below : w.below K = v :=
  ext_abs fun x => by
    rw [← abs_algebraMap, abs_apply, ← h.comm, norm_algebraMap', abs_apply]

lemma algebraMap_eq (x : v.Completion) :
    algebraMap v.Completion w.Completion x = w.completionMap h.below x :=
  congrFun (v.dense.equalizer (continuous_algebraMap _ _)
    (w.isometry_completionMap h.below).continuous
    (funext fun y => (h.comm y).trans (w.completionMap_algebraMap _ y).symm)) x

lemma eq_completionAlg : A = w.completionAlg h.below :=
  normedAlgebra_ext _ _ (Algebra.algebra_ext _ _ h.algebraMap_eq)

lemma finrank : Module.finrank v.Completion w.Completion = w.relDegree K := by
  have e := h.below
  subst v
  rw [h.eq_completionAlg]
  rfl

omit h in
lemma finiteDimensional (_h : v.IsCompletionTower w) : FiniteDimensional v.Completion w.Completion :=
  .of_locallyCompactSpace _

lemma scalarTower [Algebra K w.Completion] [IsScalarTower K L w.Completion] :
    IsScalarTower K v.Completion w.Completion :=
  .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply K L w.Completion x).trans (h.comm x).symm

lemma scalarTower_trans {u : Place M}
    [NormedAlgebra w.Completion u.Completion] [NormedAlgebra v.Completion u.Completion]
    (hwu : w.IsCompletionTower u) (hvu : v.IsCompletionTower u) :
    IsScalarTower v.Completion w.Completion u.Completion := by
  apply IsScalarTower.of_algebraMap_eq
  refine congrFun (v.dense.equalizer (continuous_algebraMap _ _)
    ((continuous_algebraMap w.Completion u.Completion).comp
      (continuous_algebraMap v.Completion w.Completion)) ?_)
  funext x
  simp only [Function.comp_apply, hvu.comm, h.comm, hwu.comm]
  rw [IsScalarTower.algebraMap_apply K L M]

end IsCompletionTower

section Equiv

variable {L' : Type} [Field L'] [NumberField L'] [Places L']
variable (w' : Place L') (e : L ≃+* L')

lemma exists_completionEquiv (h : ∀ x, w'.abs (e x) = w.abs x) :
    ∃ f : w.Completion ≃+* w'.Completion, (∀ x, ‖f x‖ = ‖x‖) ∧
      ∀ x, f (algebraMap L _ x) = algebraMap L' _ (e x) := by
  obtain ⟨f,hf,hc⟩ := exists_extend_norm _ w.dense
    ((algebraMap L' w'.Completion).comp e.toRingHom) h
  have hs : Function.Surjective f := by
    intro y
    refine w'.dense.induction_on (p := fun y => y ∈ Set.range f) y
      (AddMonoidHomClass.isometry_of_norm f hf).isClosedEmbedding.isClosed_range ?_
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    exact ⟨_,hc x⟩
  exact ⟨RingEquiv.ofBijective f ⟨f.injective,hs⟩,hf,hc⟩

variable (h : ∀ x, w'.abs (e x) = w.abs x)

/-- Equivalence on completions induced by a norm-preserving equivalence. -/
def completionEquiv : w.Completion ≃+* w'.Completion :=
  (w.exists_completionEquiv w' e h).choose

lemma norm_completionEquiv (x) : ‖w.completionEquiv w' e h x‖ = ‖x‖ :=
  (w.exists_completionEquiv w' e h).choose_spec.1 x

lemma completionEquiv_algebraMap (x) :
    w.completionEquiv w' e h (algebraMap L _ x) = algebraMap L' _ (e x) :=
  (w.exists_completionEquiv w' e h).choose_spec.2 x

end Equiv

section Aut

omit [NumberField K] [Places K]
variable (σ : Gal(L/K)) {w' : Place L} (e : σ • w = w')

/-- Map on completions induced by a Galois element. -/
def autCompletionTo : w.Completion ≃+* w'.Completion :=
  w.completionEquiv w' σ.toRingEquiv (fun x => by
    rw [← e, abs_smul]
    exact congrArg w.abs (σ.symm_apply_apply x))

lemma isometry_autCompletionTo : Isometry (w.autCompletionTo σ e) :=
  AddMonoidHomClass.isometry_of_norm _ (w.norm_completionEquiv _ _ _)

lemma autCompletionTo_algebraMap (x) :
    w.autCompletionTo σ e (algebraMap L _ x) = algebraMap L _ (σ x) :=
  w.completionEquiv_algebraMap _ _ _ x

abbrev autCompletion : w.Completion ≃+* (σ • w).Completion :=
  w.autCompletionTo σ rfl

end Aut

end Place

namespace FPlace

variable (w : FPlace L) {v : FPlace K}

abbrev completionMap (h : w.below K = v) : v.Completion →+* w.Completion :=
  (Place.finite w).completionMap (v := .finite v) (congrArg Place.finite h)

abbrev completionAlg (h : w.below K = v) : NormedAlgebra v.Completion w.Completion :=
  (Place.finite w).completionAlg (v := .finite v) (congrArg Place.finite h)

lemma isometry_completionMap (h : w.below K = v) : Isometry (w.completionMap h) :=
  Place.isometry_completionMap _ _

lemma completionMap_algebraMap (h : w.below K = v) (x) :
    w.completionMap h (algebraMap K _ x) =
      algebraMap L _ (algebraMap K L x) :=
  (Place.finite w).completionMap_algebraMap (v := .finite v) _ x

abbrev baseAlg (K : Type) [Field K] [Algebra K L] : Algebra K w.Completion :=
  (Place.finite w).baseAlg K

lemma baseAlg_tower (K : Type) [Field K] [Algebra K L] :
    letI := w.baseAlg K; IsScalarTower K L w.Completion :=
  (Place.finite w).baseAlg_tower K

variable (K) in
abbrev relDegree : ℕ := (Place.finite w).relDegree K

abbrev IsCompletionTower (v : FPlace K) (w : FPlace L)
    [NormedAlgebra v.Completion w.Completion] : Prop :=
  (Place.finite v).IsCompletionTower (.finite w)

lemma isCompletionTower (h : w.below K = v) :
    letI := w.completionAlg h; v.IsCompletionTower w :=
  (Place.finite w).isCompletionTower (v := .finite v) (congrArg Place.finite h)

omit [NumberField K] [Places K]
variable (σ : Gal(L/K)) {w' : FPlace L}

abbrev autCompletionTo (e : σ • w = w') : w.Completion ≃+* w'.Completion :=
  (Place.finite w).autCompletionTo σ (w' := .finite w') (congrArg Place.finite e)

lemma isometry_autCompletionTo (e : σ • w = w') : Isometry (w.autCompletionTo σ e) :=
  Place.isometry_autCompletionTo _ _ _

lemma autCompletionTo_algebraMap (e : σ • w = w') (x) :
    w.autCompletionTo σ e (algebraMap L _ x) = algebraMap L _ (σ x) :=
  (Place.finite w).autCompletionTo_algebraMap σ (w' := .finite w') _ x

abbrev autCompletion : w.Completion ≃+* (σ • w).Completion :=
  w.autCompletionTo σ rfl

end FPlace

lemma Place.IsCompletionTower.below_fin {v : FPlace K} {w : FPlace L}
    [NormedAlgebra v.Completion w.Completion] (h : v.IsCompletionTower w) :
    w.below K = v :=
  Place.finite.inj h.below

namespace IPlace

variable (w : IPlace L) {v : IPlace K}

abbrev completionMap (h : w.below K = v) : v.Completion →+* w.Completion :=
  (Place.infinite w).completionMap (v := .infinite v) (congrArg Place.infinite h)

abbrev completionAlg (h : w.below K = v) : NormedAlgebra v.Completion w.Completion :=
  (Place.infinite w).completionAlg (v := .infinite v) (congrArg Place.infinite h)

lemma isometry_completionMap (h : w.below K = v) : Isometry (w.completionMap h) :=
  Place.isometry_completionMap _ _

lemma completionMap_algebraMap (h : w.below K = v) (x) :
    w.completionMap h (algebraMap K _ x) =
      algebraMap L _ (algebraMap K L x) :=
  (Place.infinite w).completionMap_algebraMap (v := .infinite v) _ x

abbrev baseAlg (K : Type) [Field K] [Algebra K L] : Algebra K w.Completion :=
  (Place.infinite w).baseAlg K

lemma baseAlg_tower (K : Type) [Field K] [Algebra K L] :
    letI := w.baseAlg K; IsScalarTower K L w.Completion :=
  (Place.infinite w).baseAlg_tower K

variable (K) in
abbrev relDegree : ℕ := (Place.infinite w).relDegree K

abbrev IsCompletionTower (v : IPlace K) (w : IPlace L)
    [NormedAlgebra v.Completion w.Completion] : Prop :=
  (Place.infinite v).IsCompletionTower (.infinite w)

lemma isCompletionTower (h : w.below K = v) :
    letI := w.completionAlg h; v.IsCompletionTower w :=
  (Place.infinite w).isCompletionTower (v := .infinite v) (congrArg Place.infinite h)

omit [NumberField K] [Places K]
variable (σ : Gal(L/K)) {w' : IPlace L}

abbrev autCompletionTo (e : σ • w = w') : w.Completion ≃+* w'.Completion :=
  (Place.infinite w).autCompletionTo σ (w' := .infinite w') (congrArg Place.infinite e)

lemma isometry_autCompletionTo (e : σ • w = w') : Isometry (w.autCompletionTo σ e) :=
  Place.isometry_autCompletionTo _ _ _

lemma autCompletionTo_algebraMap (e : σ • w = w') (x) :
    w.autCompletionTo σ e (algebraMap L _ x) = algebraMap L _ (σ x) :=
  (Place.infinite w).autCompletionTo_algebraMap σ (w' := .infinite w') _ x

abbrev autCompletion : w.Completion ≃+* (σ • w).Completion :=
  w.autCompletionTo σ rfl

end IPlace

lemma Place.IsCompletionTower.below_inf {v : IPlace K} {w : IPlace L}
    [NormedAlgebra v.Completion w.Completion] (h : v.IsCompletionTower w) :
    w.below K = v :=
  Place.infinite.inj h.below

lemma FPlace.isCompletionTower_rat (w : FPlace L) :
    (ratPlace w.p).IsCompletionTower w := by
  constructor
  exact RingHom.congr_fun (Subsingleton.elim
    ((algebraMap (ratPlace w.p).Completion w.Completion).comp (algebraMap ℚ _))
    ((algebraMap L _).comp (algebraMap ℚ L)))

lemma IPlace.isCompletionTower_rat (w : IPlace L) :
    ratInf.IsCompletionTower w := by
  constructor
  exact RingHom.congr_fun (Subsingleton.elim
    ((algebraMap ratInf.Completion w.Completion).comp (algebraMap ℚ _))
    ((algebraMap L _).comp (algebraMap ℚ L)))

namespace Place.IsCompletionTower
variable {v : FPlace K} {w : FPlace L}
  [NormedAlgebra v.Completion w.Completion]

lemma comm_fin (h : v.IsCompletionTower w) (x) :
    algebraMap v.Completion w.Completion (algebraMap K _ x) =
      algebraMap L _ (algebraMap K L x) :=
  h.comm x

lemma finrank_fin (h : v.IsCompletionTower w) :
    Module.finrank v.Completion w.Completion = w.relDegree K :=
  h.finrank

end Place.IsCompletionTower

namespace Place.IsCompletionTower
variable {v : IPlace K} {w : IPlace L}
  [NormedAlgebra v.Completion w.Completion]

lemma comm_inf (h : v.IsCompletionTower w) (x) :
    algebraMap v.Completion w.Completion (algebraMap K _ x) =
      algebraMap L _ (algebraMap K L x) :=
  h.comm x

lemma finrank_inf (h : v.IsCompletionTower w) :
    Module.finrank v.Completion w.Completion = w.relDegree K :=
  h.finrank

end Place.IsCompletionTower

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
