module

public import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
public import OAI.NumberTheory.Langlands.ArchGalois

/-!
# Archimedean orientation

`ClosureHom.archTwist` is the induced map ℂ → ℂ in the chosen coordinates.
For continuous maps between archimedean fields, it is either identity or
conjugation. The twist depends on the **whole** closure hom, not just its base
embedding (if the source is real).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ClosureHom

variable {K L M : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [NontriviallyNormedField L] [LocalFld L] [IsArch L]
    [NontriviallyNormedField M] [LocalFld M] [IsArch M]
    (f : ClosureHom K L) (hf : Continuous f.base)

/-- The orientation twist. -/
def archTwist : ℂ →+* ℂ :=
  (archAlgEquiv L).toRingHom.comp (f.bar.comp (archAlgEquiv K).symm.toRingHom)

theorem archTwist_apply (z) :
    f.archTwist z = archAlgEquiv L (f.bar ((archAlgEquiv K).symm z)) := by rfl

@[simp] theorem archTwist_archAlgEquiv (x : AlgClosure K) :
    f.archTwist (archAlgEquiv K x) = archAlgEquiv L (f.bar x) := by
  rw [archTwist_apply, RingEquiv.symm_apply_apply]

@[simp] theorem archTwist_archEmb (x : K) :
    f.archTwist (archEmb K x) = archEmb L (f.base x) := by
  rw [← archAlgEquiv_algebraMap, archTwist_archAlgEquiv, commutes, archAlgEquiv_algebraMap]

@[simp] theorem id_archTwist :
    (ClosureHom.id K).archTwist = RingHom.id ℂ := by
  refine DFunLike.ext _ _ fun z => ?_
  rw [archTwist_apply]
  exact RingEquiv.apply_symm_apply _ _

theorem comp_archTwist (g : ClosureHom L M) :
    (g.comp f).archTwist = g.archTwist.comp f.archTwist := by
  refine DFunLike.ext _ _ fun z => ?_
  rw [RingHom.comp_apply, archTwist_apply, archTwist_apply f, archTwist_archAlgEquiv]
  rfl

theorem auto_archTwist (h : absDegree K = 1) :
    (auto (AbsGal.archConj K)).archTwist = starRingEnd ℂ := by
  refine DFunLike.ext _ _ fun z => ?_
  rw [archTwist_apply, auto_bar_apply, AbsGal.archAlgEquiv_archConj h,
    RingEquiv.apply_symm_apply]

/-- The orientation twist on units. -/
def archTwistUnits : ℂˣ →* ℂˣ :=
  Units.map f.archTwist.toMonoidHom

@[simp] theorem coe_archTwistUnits (z) :
    (f.archTwistUnits z : ℂ) = f.archTwist z := by rfl

@[simp] theorem archTwistUnits_neg (z) :
    f.archTwistUnits (-z) = -f.archTwistUnits z :=
  Units.ext (map_neg f.archTwist (z : ℂ))

@[simp] theorem id_archTwistUnits (z) :
    (ClosureHom.id K).archTwistUnits z = z := by
  apply Units.ext
  rw [coe_archTwistUnits, id_archTwist]
  rfl

include hf

theorem isometry_archTwist : Isometry f.archTwist :=
  (isometry_archAlgEquiv L).comp ((f.isometry_bar hf).comp (isometry_archAlgEquiv_symm K))

theorem norm_archTwist (z) : ‖f.archTwist z‖ = ‖z‖ :=
  (f.isometry_archTwist hf).norm_map_of_map_zero (map_zero _) z

theorem archTwist_or :
    f.archTwist = RingHom.id ℂ ∨ f.archTwist = starRingEnd ℂ :=
  Complex.ringHom_eq_id_or_conj_of_continuous (f.isometry_archTwist hf).continuous

theorem archTwist_involutive : Function.Involutive f.archTwist := by
  rcases f.archTwist_or hf with h | h
  · rw [h]
    exact fun _ => rfl
  · rw [h]
    exact star_star

theorem continuous_archTwistUnits : Continuous f.archTwistUnits :=
  Units.isEmbedding_val₀.continuous_iff.mpr
    ((f.isometry_archTwist hf).continuous.comp Units.continuous_val)

theorem archTwist_star (z) :
    f.archTwist (star z) = star (f.archTwist z) := by
  rcases f.archTwist_or hf with h | h <;> rw [h] <;> rfl

theorem archTwistUnits_star (z) :
    f.archTwistUnits (star z) = star (f.archTwistUnits z) :=
  Units.ext (f.archTwist_star hf z)

theorem archTwistUnits_involutive : Function.Involutive f.archTwistUnits :=
  fun z => Units.ext (f.archTwist_involutive hf z)

theorem comp_archTwistUnits_rev (g : ClosureHom L M) (hg : Continuous g.base) (z) :
    (g.comp f).archTwistUnits z = f.archTwistUnits (g.archTwistUnits z) := by
  apply Units.ext
  rw [coe_archTwistUnits, coe_archTwistUnits, coe_archTwistUnits, comp_archTwist,
    RingHom.comp_apply]
  rcases f.archTwist_or hf with h | h
  · rw [h]
    rfl
  · rw [h]
    exact g.archTwist_star hg z

end OAI.NumberTheory.Langlands.ClosureHom
