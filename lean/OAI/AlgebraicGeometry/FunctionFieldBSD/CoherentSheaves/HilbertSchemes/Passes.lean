module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.StepTest
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Hilbert
import OAI.NumberTheory.Transcendence.Geo.Smooth.RegularSmooth

/-! # Henselian lift using Artin steps -/

@[expose] public section
noncomputable section

open Function IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {R S T k : Type} [CommRing R] [CommRing S] [CommRing T] [Field k]

lemma Passes.smoothLocal [IsLocalRing T] [IsNoetherianRing R]
    [Algebra R T] [Algebra.EssFiniteType R T]
    {r : T →+* k} (sr : Surjective r) (h : Passes (algebraMap R T) r) :
    Algebra.FormallySmooth R T := by
  obtain ⟨n,p,_,g,surj⟩ := Algebra.EssFiniteType.exists_local_presentation R T
  have e : g.toRingHom.comp (algebraMap R _) = algebraMap R T :=
    RingHom.ext (g.commutes)
  rw [← e] at h
  rw [← RingHom.formallySmooth_algebraMap, ← e]
  refine h.presentation ?_ ?_ surj sr
  · rw [RingHom.essFiniteType_algebraMap]
    infer_instance
  · rw [RingHom.formallySmooth_algebraMap]
    infer_instance

lemma Passes.localization [Algebra S T] (M : Submonoid S) [IsLocalization M T]
    {f : R →+* S} {r : T →+* k}
    (h : Passes f (r.comp (algebraMap S T))) :
    Passes ((algebraMap S T).comp f) r := by
  intro B A _ _ _ _ _ _ s a e b eb
  obtain ⟨c,eq,ef⟩ := h s (a.comp (algebraMap S T))
    (by rw [← RingHom.comp_assoc, e]) b eb
  have := IsLocalHom.of_surjective _ s.surj
  have un (x : M) : IsUnit (c x) := by
    rw [← isUnit_map_iff s.q, ← RingHom.comp_apply, eq]
    exact (IsLocalization.map_units T x).map a
  refine ⟨IsLocalization.lift un, IsLocalization.ringHom_ext M ?_, ?_⟩
  · rw [RingHom.comp_assoc, IsLocalization.lift_comp, eq]
  · rw [← RingHom.comp_assoc, IsLocalization.lift_comp, ef]

open PrimeSpectrum in
lemma Hensel.steps [IsNoetherianRing R]
    {p : R →+* S} (hp : Hensel p)
    (f : R →+* T) (ft : f.FiniteType)
    (v : T →+* S) (sq : v.comp f = p)
    (h : ∀ {k : Type} [Field k] (r : S →+* k), Passes f (r.comp v)) :
    ∃ x : T →+* R, x.comp f = .id R ∧ p.comp x = v := by
  let := f.toAlgebra
  have : Algebra.FiniteType R T := ft
  have : Algebra.FinitePresentation R T :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have surj : Surjective v := Surjective.of_comp (g := f) (show Surjective (v.comp f) by
    rw [sq]; exact hp.surj)
  obtain ⟨I,bad⟩ := (isClosed_iff_zeroLocus_ideal (Algebra.smoothLocus R T)ᶜ).mp
    Algebra.isOpen_smoothLocus.isClosed_compl
  have top : I ⊔ RingHom.ker v = ⊤ := by
    by_contra ne
    obtain ⟨m,mm,le⟩ := Ideal.exists_le_maximal _ ne
    obtain ⟨li,lv⟩ := sup_le_iff.mp le
    have fail : (⟨m,inferInstance⟩ : PrimeSpectrum T) ∈ (Algebra.smoothLocus R T)ᶜ := by
      rw [bad]; exact li
    let L := Localization.AtPrime m
    apply fail
    change Algebra.FormallySmooth R L
    apply Passes.smoothLocal residue_surjective
    rw [IsScalarTower.algebraMap_eq R T L]
    apply Passes.localization m.primeCompl
    have ker : RingHom.ker v ≤ RingHom.ker ((residue L).comp (algebraMap T L)) := by
      change _ ≤ Ideal.comap _ (RingHom.ker (residue L))
      rw [ker_residue]
      exact lv.trans (IsLocalization.AtPrime.under_maximalIdeal L m).ge
    have e : (v.liftOfSurjective surj ⟨_,ker⟩).comp v =
        (residue L).comp (algebraMap T L) := v.liftOfSurjective_comp ..
    rw [← e]
    exact h _
  obtain ⟨t,ti,y,yk,e⟩ := Submodule.mem_sup.mp
    (show (1 : T) ∈ I ⊔ RingHom.ker v by rw [top]; trivial)
  have ev : IsUnit (v t) := by
    rw [← add_zero (v t), ← RingHom.mem_ker.mp yk, ← map_add, e, map_one]
    exact isUnit_one
  have sm : (algebraMap R (Localization.Away t)).Smooth := by
    rw [RingHom.smooth_algebraMap, ← Algebra.basicOpen_subset_smoothLocus_iff_smooth]
    intro x hx
    by_contra nx
    have : x ∈ zeroLocus (I : Set T) := by rw [← bad]; exact nx
    exact hx (this ti)
  let w : Localization.Away t →+* S := IsLocalization.Away.lift t ev
  have ew : w.comp (algebraMap T _) = v := IsLocalization.lift_comp _
  obtain ⟨x,xf,xp⟩ := hp.lift _ sm w (by
    rw [IsScalarTower.algebraMap_eq R T, ← RingHom.comp_assoc, ew]; exact sq)
  rw [IsScalarTower.algebraMap_eq R T, ← RingHom.comp_assoc] at xf
  exact ⟨_,xf,by rw [← RingHom.comp_assoc, xp, ew]⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
