module

public import OAI.NumberTheory.ShaCohomology

/-!
# Constructing continuous first cohomology classes

The inverse to evaluation at (1, g) sends a crossed homomorphism a to
the homogeneous cocycle (g, h) ↦ a h - a g.
-/

noncomputable section

namespace OAI.NumberTheory.ShaCohomology

open CategoryTheory Limits TopRep ContinuousCohomology

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep ℤ G}

universe w

private lemma cycles_of_closed (C : CochainComplex (TopModuleCat.{w} ℤ) ℕ)
    (x : C.X 1) (hx : (C.d 1 2).hom x = 0) : ∃ z, (C.iCycles 1).hom z = x := by
  let a := C.cyclesIsKernel 1 2 (by simp)
  let b := TopModuleCat.isLimitKer (C.d 1 2)
  let e := a.conePointUniqueUpToIso b
  have h : e.hom ≫ TopModuleCat.kerι (C.d 1 2) = C.iCycles 1 :=
    a.conePointUniqueUpToIso_hom_comp b WalkingParallelPair.zero
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 ⟨x, hx⟩
  refine ⟨z, ?_⟩
  rw [← h]
  exact congrArg (TopModuleCat.kerι (C.d 1 2)).hom hz

public lemma exists_eval (a : C(G, X))
    (ha : ∀ g h, a (g * h) = a g + X.ρ g (a h)) :
    ∃ z : cocycles X 1, ∀ g, eval z g = a g := by
  let f : C(G × G, X) :=
    ⟨fun p => a p.2 - a p.1, (a.continuous.comp continuous_snd).sub
      (a.continuous.comp continuous_fst)⟩
  let x : (homogeneousCochains X).X 1 := ⟨f.curry, by
    intro σ
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change X.ρ σ (a (σ⁻¹ * h) - a (σ⁻¹ * g)) = a h - a g
    have e (y : G) : X.ρ σ (a (σ⁻¹ * y)) = a y - a σ := by
      rw [eq_sub_iff_add_eq', ← ha, mul_inv_cancel_left]
    rw [map_sub, e, e, sub_sub_sub_cancel_right]⟩
  have hx : ((homogeneousCochains X).d 1 2).hom x = 0 := by
    rw [Subtype.ext_iff, homogeneousCochains.d_apply X 1]
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    apply ContinuousMap.ext
    intro k
    change a k - a h - (a k - a g - (a h - a g)) = 0
    abel
  obtain ⟨z, hz⟩ := cycles_of_closed (homogeneousCochains X) x hx
  refine ⟨z, fun g => ?_⟩
  unfold eval cochain
  rw [hz]
  change a g - a 1 = a g
  have h := ha 1 1
  rw [one_mul, map_one X.ρ] at h
  change a 1 = a 1 + a 1 at h
  exact sub_eq_self.mpr (add_right_cancel (h.symm.trans (zero_add _).symm))

public lemma eval_sub_of_pi_eq {z t : cocycles X 1} (h : (π X 1).hom z = (π X 1).hom t) :
    ∃ P : X, ∀ g, eval z g - eval t g = X.ρ g P - P := by
  have h' : (π X 1).hom (z - t) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨P, hp⟩ := (zero_iff _).mp h'
  refine ⟨P, fun g => ?_⟩
  specialize hp g
  unfold eval cochain at hp
  rw [map_sub] at hp
  exact hp

public lemma eval_add (z t : cocycles X 1) (g : G) :
    eval (z + t) g = eval z g + eval t g := by
  unfold eval cochain
  rw [map_add]
  rfl

public lemma local_zero_of_eval (z : cocycles X 1) (φ : H →ₜ* G)
    (P : X) (hp : ∀ g, eval z (φ g) = X.ρ (φ g) P - P) :
    (ContinuousCohomology.map φ (𝟙 _) (X := X) 1).hom ((π X 1).hom z) = 0 := by
  let f := 𝟙 (TopRep.res φ.toMonoidHom X)
  let t := (cocyclesMap φ f 1 (X := X)).hom z
  have e := ConcreteCategory.congr_hom (π_map φ f 1 (X := X)) z
  change (ContinuousCohomology.map φ f 1 (X := X)).hom ((π X 1).hom z) =
    (π (TopRep.res φ.toMonoidHom X) 1).hom t at e
  refine e.trans ((zero_iff _).mpr ⟨P, fun g => ?_⟩)
  have ht : ((homogeneousCochains (TopRep.res φ.toMonoidHom X)).iCycles 1).hom t =
      ((cochainsMap φ f (X := X)).f 1).hom (((homogeneousCochains X).iCycles 1).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f (X := X)) 1) _
  unfold eval cochain
  rw [ht]
  change cochain z (φ 1) (φ g) = X.ρ (φ g) P - P
  rw [map_one]
  exact hp g

end OAI.NumberTheory.ShaCohomology
