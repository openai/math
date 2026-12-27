module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.Point
public import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-!
# Zariski descent for projective points

Given a patching problem for finitely many principal opens, intersect
the kernels defining the points on patches to obtain the global point.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open TensorProduct

section Invertible
variable {R : Type} [CommRing R]
variable {M : Type} [AddCommGroup M] [Module R M]

private theorem contract_localized [Module.FinitePresentation R M]
    (S : Submonoid R) (A : Type) [CommRing A] [Algebra R A] [IsLocalization S A]
    [Module.Invertible A (A ⊗[R] M)] :
    Function.Bijective
      (IsLocalizedModule.map S (TensorProduct.mk R A _ 1) (Algebra.linearMap R A)
        (contractLeft R M)) := by
  let d : Module.Dual R M →ₗ[R] Module.Dual A (A ⊗[R] M) :=
    IsLocalizedModule.mapExtendScalars S (TensorProduct.mk R A M 1) (Algebra.linearMap R A) A
  have hd := IsLocalizedModule.isBaseChange S A d
  let e :=
    (AlgebraTensorModule.distribBaseChange R A (Module.Dual R M) M).trans
      (TensorProduct.congr hd.equiv (.refl _ _))
  have eq : IsLocalizedModule.map S (TensorProduct.mk R A _ 1) (Algebra.linearMap R A)
        (contractLeft R M) =
      ((contractLeft A (A ⊗[R] M)).comp e.toLinearMap).restrictScalars R := by
    apply IsLocalizedModule.ext S (TensorProduct.mk R A _ 1)
      (IsLocalizedModule.map_units (Algebra.linearMap R A))
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply]
    simp [e, IsBaseChange.equiv_tmul]
    exact (IsLocalizedModule.map_apply S (TensorProduct.mk R A _ 1) (Algebra.linearMap R A) x y).symm
  rw [eq]
  exact Module.Invertible.bijective.comp e.bijective

theorem invertible_of_localization_span (s : Set R) (hs : Ideal.span s = ⊤)
    (h : ∀ r : s, Module.Invertible (Localization.Away r.1) (Localization.Away r.1 ⊗[R] M)) :
    Module.Invertible R M := by
  have : Module.FinitePresentation R M := by
    refine Module.FinitePresentation.of_localizationSpan' s hs
      (Rₚ := fun r => Localization.Away r.1)
      (fun r => TensorProduct.mk R (Localization.Away r.1) M 1) ?_
    intro r
    have := h r
    exact Module.finitePresentation_of_projective _ _
  constructor
  refine bijective_of_isLocalized_span s hs _
    (fun r => TensorProduct.mk R (Localization.Away r.1) _ 1) _
    (fun r => Algebra.linearMap R (Localization.Away r.1)) _ ?_
  intro r
  have := h r
  exact contract_localized ..

end Invertible

section Localization

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private theorem inv_of_local {M : Type} [AddCommGroup M] [Module R M] {L : LineMod A}
    (S : Submonoid R) [IsLocalization S A]
    (f : M →ₛₗ[algebraMap R A] L)
    (hspan : Submodule.span A (Set.range f) = ⊤)
    (htor : ∀ x, f x = 0 → ∃ s ∈ S, s • x = 0) :
    Module.Invertible A (A ⊗[R] M) := by
  let := Module.compHom L (algebraMap R A)
  let : IsScalarTower R A L := ⟨fun r a l =>
    (congrArg (· • l) (Algebra.smul_def r a)).trans (mul_smul _ _ _)⟩
  let f' : M →ₗ[R] L := { f with map_smul' := fun r x => f.map_smulₛₗ r x }
  let m := TensorProduct.mk R A M 1
  let g := f'.liftBaseChange A
  have gm (x) : g (m x) = f x := by simp [g,m]; rfl
  refine Module.Invertible.congr (LinearEquiv.ofBijective g ⟨?_,?_⟩).symm
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨x,s⟩,e⟩ := IsLocalizedModule.surj S m z
    change (s : R) • z = m x at e
    have hx : f x = 0 := by rw [← gm, ← e, LinearMap.map_smul_of_tower, hz, smul_zero]
    obtain ⟨t,ht,htx⟩ := htor x hx
    apply IsLocalizedModule.smul_injective m s
    change (s:R) • z = (s:R) • 0
    rw [smul_zero, e, ← m.map_zero, IsLocalizedModule.eq_iff_exists S m]
    exact ⟨⟨t,ht⟩, by rw [smul_zero]; exact htx⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨x,rfl⟩; exact ⟨_,gm x⟩

theorem LineMod.Trans.away_zero {M : LineMod R} {L : LineMod A}
    (t : Trans (algebraMap R A) M L) (x : M) (hx : t x = 0)
    (r : R) [IsLocalization.Away r A] : ∃ n : ℕ, r ^ n • x = 0 := by
  have e : TensorProduct.mk R A M 1 x = TensorProduct.mk R A M 1 0 := by
    apply t.baseEquiv.injective
    simpa using hx
  rw [IsLocalizedModule.eq_iff_exists (.powers r)] at e
  obtain ⟨⟨_,n,rfl⟩,e⟩ := e
  rw [smul_zero] at e
  exact ⟨_,e⟩

end Localization

namespace PS.Point

variable {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def evalLin (x : Point ι S) (f : R →+* S) : (ι →₀ R) →ₛₗ[f] x.line :=
  let a : R →ₛₗ[f] S := { f with map_smul' := f.map_mul }
  x.proj.comp (Finsupp.mapRange.linearMap a)

@[simp] theorem evalLin_single (x : Point ι S) (f : R →+* S) (i : ι) :
    x.evalLin f (Finsupp.single i 1) = x.coord i := by
  change x.proj (Finsupp.mapRange f (map_zero _) _) = _
  simp [coord]

theorem trans_evalLin {x : Point ι S} {y : Point ι T}
    {g : S →+* T} (h : x.Maps g y) (f : R →+* S) (a : ι →₀ R) :
    h.trans (x.evalLin f a) = y.evalLin (g.comp f) a := by
  change h.trans (x.proj _) = y.proj _
  rw [trans_proj]
  apply congrArg; ext; rfl

variable {s : Set R}

def Compatible (p : ∀ r : s, Point ι (Localization.Away r.1)) : Prop :=
  ∀ (r t : s) {A : Type} [CommRing A]
    (f : Localization.Away r.1 →+* A)
    (g : Localization.Away t.1 →+* A),
    f.comp (algebraMap R _) = g.comp (algebraMap R _) →
      (p r).map f = (p t).map g

private theorem transfer (r : R) [Algebra R S] [IsLocalization.Away r S] [Algebra R T]
    (x : Point ι S) (y : Point ι T)
    (hc : ∀ {A : Type} [CommRing A] (f : S →+* A) (g : T →+* A),
      f.comp (algebraMap R S) = g.comp (algebraMap R T) → x.map f = y.map g)
    (A : Type) [CommRing A] [Algebra T A] [IsLocalization.Away (algebraMap R T r) A]
    (a : ι →₀ R) (h : x.evalLin (algebraMap R S) a = 0) :
    ∃ n : ℕ, y.evalLin (algebraMap R T) (r ^ n • a) = 0 := by
  let u := algebraMap R T r
  let g := algebraMap T A
  have hu : IsUnit ((g.comp (algebraMap R T)) r) := IsLocalization.Away.algebraMap_isUnit u
  let f : S →+* A := IsLocalization.Away.lift r hu
  have e : f.comp (algebraMap R _) = g.comp (algebraMap R _) :=
    RingHom.ext (IsLocalization.Away.lift_eq r hu)
  have hz : (maps_map y g).trans (y.evalLin (algebraMap R _) a) = 0 := by
    calc
      _ = _ := trans_evalLin (maps_map y g) _ _
      _ = (y.map g).evalLin (f.comp (algebraMap R S)) a := by rw [e]
      _ = _ := (trans_evalLin (map_eq_iff.mp (hc f g e)) _ _).symm
      _ = 0 := by rw [h, map_zero]
  simp only [map_smulₛₗ, map_pow]
  exact (maps_map y g).trans.away_zero _ hz u

theorem glue [Finite s] (hs : Ideal.span s = ⊤)
    (p : ∀ r : s, Point ι (Localization.Away r.1)) (hp : Compatible p) :
    ∃ x : Point ι R, ∀ r : s, x.map (algebraMap R _) = p r := by
  let K := ⨅ r : s, LinearMap.ker ((p r).evalLin (algebraMap R _))
  let M := (ι →₀ R) ⧸ K
  let g (r : s) : M →ₛₗ[algebraMap R _] (p r).line :=
    K.liftQ ((p r).evalLin (algebraMap R _)) (iInf_le _ r)
  have ge (r : s) (i : ι) : g r (K.mkQ (Finsupp.single i 1)) = (p r).coord i :=
    evalLin_single ..
  refine ⟨⟨K, invertible_of_localization_span s hs (fun r =>
    inv_of_local (.powers r.1) (g r) ?_ ?_)⟩, fun r => map_eq_iff.mpr ⟨g r, ge r⟩⟩
  · rw [eq_top_iff, ← (p r).span]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_, ge r i⟩
  intro x hx
  obtain ⟨a,rfl⟩ := K.mkQ_surjective x
  choose n hn using fun t => transfer r.1 (p r) (p t) (hp r t)
    (Localization.Away (algebraMap R (Localization.Away t.1) r.1)) a hx
  obtain ⟨b,hb⟩ := Finite.exists_le n
  refine ⟨_, ⟨b,rfl⟩, ?_⟩
  rw [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  dsimp [K]
  rw [Submodule.mem_iInf]
  intro t
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (hb t)
  rw [e, add_comm, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ (hn t)

theorem eq_of_away (hs : Ideal.span s = ⊤) (x y : Point ι R)
    (h : ∀ r : s, x.map (algebraMap R (Localization.Away r.1)) =
      y.map (algebraMap R _)) : x = y :=
  eq_of_detection x y fun a ha =>
    Module.eq_zero_of_isLocalized_span s hs _
      (fun r => Algebra.linearMap R (Localization.Away r.1)) a (fun r => ha _ (h r))

theorem patch (P : ∀ {S : Type} [CommRing S], (R →+* S) → Point ι S → Prop)
    (hcomp : ∀ {S T A : Type} [CommRing S] [CommRing T] [CommRing A]
      {i : R →+* S} {j : R →+* T} {x y},
      P i x → P j y → ∀ (f : S →+* A) (g : T →+* A), f.comp i = g.comp j →
        x.map f = y.map g)
    (hspan : Ideal.span {r : R | ∃ x, P (algebraMap R (Localization.Away r)) x} = ⊤) :
    ∃ x : Point ι R, ∀ {S : Type} [CommRing S] {i : R →+* S} {y}, P i y → x.map i = y := by
  obtain ⟨s, hs, he⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  choose p hp using fun r : s =>
    (show ∃ x, P (algebraMap R (Localization.Away r.1)) x from hs r.2)
  obtain ⟨x,hx⟩ := glue he p (fun r t => hcomp (hp r) (hp t))
  refine ⟨x, ?_⟩
  intro S _ i y hy
  have him : Ideal.span (i '' s) = ⊤ := by rw [← Ideal.map_span, he, Ideal.map_top]
  apply eq_of_away him
  rintro ⟨_,r,hr,rfl⟩
  suffices ∀ {A : Type} [CommRing A] (g : S →+* A), IsUnit ((g.comp i) r) →
      (x.map i).map g = y.map g from this _ (IsLocalization.Away.algebraMap_isUnit (i r))
  intro A _ g hu
  let f : Localization.Away r →+* _ := IsLocalization.Away.lift r hu
  have e : f.comp (algebraMap R _) = g.comp i := RingHom.ext (IsLocalization.Away.lift_eq r hu)
  rw [map_map, ← e, ← map_map, hx ⟨r,hr⟩]
  exact hcomp (hp ⟨r,hr⟩) hy f g e

end PS.Point
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
