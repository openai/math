module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Kummer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.UnitClass
public import OAI.NumberTheory.Transcendence.Deep.Et.TuftGlobal
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Picard torsion and Kummer for proper schemes
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


variable {X : Scheme.{0}}

/-- As in `Et.cohom_tuft`. -/
lemma vanish_tuft [IsTuft X] (A : AbSh (EtSite X)) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (A.H i) :=
  CxSh.tuft_exact (A := (A.single 0).god) (fun x => by
    have : Subsingleton (((A.single 0).stalk x).E i) := Cx.single.subsingleton hi
    exact ((A.single 0).augment_qiso (AbSh.single.boundedBelow ..) x i).2.subsingleton)

variable {R : Type} [CommRing R] [StrictHenselian R] {n : ℕ}

lemma tuft_specΓ (s : X ⟶ Sp R) [UniversallyClosed s] :
    IsTuft (Spec Γ(X, ⊤)) := by
  have : IsIntegralHom (Spec.map s.appTop) :=
    IsIntegralHom.SpecMap_iff.mpr
      (isIntegral_appTop_of_universallyClosed s)
  exact IsTuft.of_integral (Spec.map s.appTop ≫ inv (Sp R).toSpecΓ)
    (isStrictCenter_closedPoint R)

lemma toPic_injective (s : X ⟶ Sp R) [UniversallyClosed s] (h : Good n X) :
    Injective (toPic n X) := by
  have := tuft_specΓ s
  have ht : Good n (Spec Γ(X, ⊤)) := .of_base (𝟙 _) h
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u,rfl⟩ := (toPic_zero_iff h x).mp hx
  obtain ⟨u,rfl⟩ := (pullU_zero_bijective X.toSpecΓ
    (by rw [Scheme.toSpecΓ_appTop]; exact ConcreteCategory.bijective_of_isIso _)).2 u
  rw [← pull_conn ht, @Subsingleton.elim _ (vanish_tuft _ one_ne_zero)
    (conn ht (j := 1) rfl u) 0, map_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
