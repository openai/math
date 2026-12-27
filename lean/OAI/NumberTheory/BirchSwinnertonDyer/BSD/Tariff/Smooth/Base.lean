module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Residue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Smooth proper models over an open of the integers
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth

open BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian BSDSpec.Tariff
open CategoryTheory Limits AlgebraicGeometry Filter

attribute [local instance] Complete.op Complete.proper Complete.geom Complete.smooth

variable {K : Type} [Field K] [NumberField K] [Places K]
  {d : ℕ} (Z : Complete K d)

omit [NumberField K] [Places K] in
lemma smooth_z : Smooth Z.z := SmoothOfRelativeDimension.smooth d _

attribute [local instance] smooth_z smoothOfRelativeDimension_isStableUnderBaseChange
theorem eventually_base :
    ∀ᶠ v : FPlace K in cofinite, ∃ i, i ≫ Z.i = spm v.intMap := by
  have ho := Z.i.isOpenEmbedding.isOpen_range
  have hz : zero K ∈ Set.range Z.i := by
    refine ⟨Z.η default, ?_⟩
    rw [← Scheme.Hom.comp_apply, Z.comm, generic_apply]
  have ht : Tendsto (fun v : FPlace K => v.toPrime) cofinite cofinite :=
    (standard K).index.injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_special ho hz)] with v hv
  refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
  rintro _ ⟨x,rfl⟩
  apply ((IsLocalRing.specializes_closedPoint x).map (spm v.intMap).continuous).mem_open ho
  exact hv ⟨default, by
    rw [special_apply]
    exact PrimeSpectrum.ext (Ideal.ext fun y => (v.intMap_mem_maximalIdeal y).symm)⟩

omit [Places K] in
private lemma size_of_pb (p : FinitePrime K)
    (b : Spec (.of (residue p)) ⟶ Z.B) (e : b ≫ Z.i = special p) :
    size (pullback.snd Z.z b) = Nat.card (samples Z.model p) := by
  refine Nat.card_congr (Equiv.ofBijective (fun s => ⟨s.1 ≫ pullback.fst _ _, ?_⟩) ?_)
  · unfold Complete.model
    rw [Category.assoc, pullback.condition_assoc, ← Category.assoc, s.2, Category.id_comp, e]
  constructor
  · intro x y he
    exact Subtype.ext (pullback.hom_ext (congrArg Subtype.val he) (x.2.trans y.2.symm))
  · rintro ⟨s,hs⟩
    have : s ≫ Z.z = 𝟙 _ ≫ b := by
      rw [Category.id_comp, ← cancel_mono Z.i, Category.assoc, e]
      exact hs
    exact ⟨⟨_,pullback.lift_snd _ _ this⟩, Subtype.ext (pullback.lift_fst _ _ this)⟩

lemma base_fiber (v : FPlace K) (h : ∃ i, i ≫ Z.i = spm v.intMap) :
    ∃ (S : Scheme.{0}) (f : S ⟶ Spec (.of (residue v.toPrime))),
      Special Z.variety v f ∧ SmoothOfRelativeDimension d f ∧
      size f = Nat.card (samples Z.model v.toPrime) := by
  obtain ⟨i,ei⟩ := h
  let e : LocalRes v.Completion ≃+* residue v.toPrime := v.residueEquiv.symm
  let b := spm (e.toRingHom.comp (IsLocalRing.residue _)) ≫ i
  refine ⟨_, pullback.snd Z.z b, ?_,
    (Pulls.pb _ _).prop (@SmoothOfRelativeDimension d) Z.smooth, size_of_pb Z _ _ ?_⟩
  · refine ⟨_, pullback.snd Z.z i, inferInstance, inferInstance, ?_, e,
      (Pulls.pb _ _).of_comp (Pulls.pb _ _)⟩
    let a := spm (algebraMap K v.Completion)
    have ew : a ≫ Z.η = spm (algebraMap (LocalInt v.Completion) v.Completion) ≫ i := by
      rw [← cancel_mono Z.i, Category.assoc, Category.assoc, Z.comm, ei,
        ← spm_comp, ← spm_comp]
      rfl
    refine ⟨_, _, Pulls.pb _ a, Pulls.of_comp ?_ (Pulls.pb _ _)⟩
    rw [← ew]
    exact (Pulls.pb _ _).comp (Pulls.pb _ _)
  · unfold b
    rw [Category.assoc, ei, ← spm_comp]
    exact congrArg spm (RingHom.ext fun x =>
      v.residueEquiv.symm_apply_apply (Ideal.Quotient.mk _ x))

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : ℕ → Rho (Galois K)}

/-- Listed in every degree, with spectrum from the global representations. -/
theorem base_print (R : Reps Z.variety ℓ V) :
    ∀ᶠ v : FPlace K in cofinite, Printed V v d (density d Z.model v.toPrime) := by
  filter_upwards [eventually_base Z, eventually_unlike ℓ] with v h hne
  obtain ⟨S,f,s,hd,e⟩ := base_fiber Z v h
  obtain ⟨c,hc,e'⟩ := exists_census f
  refine ⟨c, R.album hne s hc hd, ?_⟩
  simp [density, v.q_eq, e', e]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth
