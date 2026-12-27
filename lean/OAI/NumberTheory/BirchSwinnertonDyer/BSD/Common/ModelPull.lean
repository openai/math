module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KillsGeom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RigidMorphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.ModelExtension

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
local notation "a" => algebraMap R K

private lemma factors {F : Type} [Field F] (f : R →+* F) :
    (∃ b, f = RingHom.comp b a) ∨ (∃ b, f = RingHom.comp b (residue R)) := by
  by_cases h : RingHom.ker f = ⊥
  · have unit (x : nonZeroDivisors R) : IsUnit (f x) :=
      (map_ne_zero_of_mem_nonZeroDivisors f ((RingHom.injective_iff_ker_eq_bot f).mpr h) x.property).isUnit
    exact .inl ⟨_,(IsLocalization.lift_comp unit).symm⟩
  have := (RingHom.ker_isPrime f).isMaximal_of_ne_bot h
  exact .inr ⟨Ideal.Quotient.lift (maximalIdeal R) f
    (show maximalIdeal R ≤ RingHom.ker f from (eq_maximalIdeal this).ge),rfl⟩

lemma GS.geom_dvr (G : GS R) [(G.bc a).GeomConnected] [(G.bc (residue R)).GeomConnected] :
    G.GeomConnected := by
  refine ⟨G.model, ⟨geometrically_iff_of_commRing.mpr ?_⟩⟩
  intro F _ _ Y s t h
  let φ := algebraMap R F
  have : (G.bc φ).GeomConnected := by
    rcases factors K φ with ⟨b,e⟩ | ⟨b,e⟩
    · rw [e]
      exact inferInstanceAs (((G.bc a).bc b).GeomConnected)
    · rw [e]
      exact inferInstanceAs (((G.bc (residue R)).bc b).GeomConnected)
  have := GeometricallyConnected.connectedSpace_of_subsingleton (G.bc φ).scheme.hom
  let d := ((G.space.isPullback_bc φ).isoIsPullback _ _ h).hom.homeomorph
  exact d.surjective.connectedSpace d.continuous

namespace ModelExtension

/-- Extending after scaling on the second factor by a component annihilator. -/
lemma extend_scaled
    (G H : GS R) [G.IsSmooth] [H.IsSmooth] [G.FiniteType] [H.FiniteType]
    [(G.bc a).IsAV] [(H.bc a).IsAV]
    {m : ℤ} (hm : (H.bc (residue R)).Kills m)
    {A B : GS K} [B.IsAV]
    (P : Biext A B) (u : G.bc a ⟶ A) (v : H.bc a ⟶ B) :
    ∃ Q : Biext G H, Nonempty ((Q.bc a).Morphism P u (m • v)) := by
  let H₀ := H.identitySub.obj
  let i : H₀ ⟶ H := H.identitySub.ι
  have : IsIso (i.bc a) := H.identitySub_iso _ (GS.nonlocal_fraction R K)
  have : (H₀.bc a).IsAV := GS.IsAV.of_iso (asIso (i.bc a))
  have : (H₀.bc (residue R)).GeomConnected := by
    rw [H.identityObj_bc]
    infer_instance
  have := GS.geom_dvr K H₀
  have := GS.identitySub_ft R K H
  obtain ⟨N,⟨F⟩⟩ := P.exists_pull u (i.bc a ≫ v)
  obtain ⟨S,e⟩ := extend K G H₀ N
  obtain ⟨L⟩ : Nonempty ((S.bc a).Morphism P u (i.bc a ≫ v)) :=
    Biext.morphism_iff.mpr (e.trans F.line_cl)
  obtain ⟨w,hw⟩ := hm.factorIdentity
  obtain ⟨d,gd⟩ := rigidity (R := R) K
  obtain ⟨Q,⟨E⟩⟩ := d.exists_pull (gd G) (gd H) (gd H₀) S (𝟙 G) w
  have k : w.bc a ≫ i.bc a = m • 𝟙 (H.bc a) := congrArg (fun z => z.bc a) hw
  refine ⟨Q,?_⟩
  rw [show m • v = w.bc a ≫ i.bc a ≫ v by
    rw [← Category.assoc, k,Preadditive.zsmul_comp,Category.id_comp]]
  exact ⟨(E.bc a).trans L⟩

end ModelExtension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
