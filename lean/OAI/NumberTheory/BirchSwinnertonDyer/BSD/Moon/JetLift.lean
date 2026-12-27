module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Jet
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Lifting through étale maps

Local absolutely integrally closed domains lift points through étale
maps. We need the version with the point over a field possibly bigger
than the residue field.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon

variable {R S k : Type} [CommRing R] [IsDomain R]
  (split : ∀ p : Polynomial R, p.Monic → p.Splits)
  [CommRing S] [Field k]

include split

section
variable [Algebra R k] [IsLocalHom (algebraMap R k)] [Algebra R S]

open Polynomial

private theorem lift_standard [Algebra.IsStandardEtale R S] (f : S →ₐ[R] k) :
    ∃ g : S →ₐ[R] R, (Algebra.ofId R k).comp g = f := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation R S) := inferInstance
  obtain ⟨root, unit⟩ := P.hasMap.map f
  have nz := (P.monic_f.map (algebraMap R k)).ne_zero
  have : f P.x ∈ (P.f.map (algebraMap R k)).roots :=
    (mem_roots nz).mpr (by rw [IsRoot.def, eval_map]; exact root)
  rw [(split _ P.monic_f).roots_map_of_ne_zero nz, Multiset.mem_map] at this
  obtain ⟨a, ha, e⟩ := this
  have map : P.HasMap a := by
    constructor
    · simpa using (mem_roots P.monic_f.ne_zero).mp ha
    · apply IsLocalHom.map_nonunit (S := k) (f := algebraMap R k)
      rw [← e] at unit
      change IsUnit ((Algebra.ofId R k) _)
      rw [← aeval_algHom_apply]
      exact unit
  refine ⟨(P.lift a map).comp P.equivRing.toAlgHom, P.hom_ext ?_⟩
  simpa

private theorem lift_etale [Algebra.Etale R S] (f : S →ₐ[R] k) :
    ∃ g : S →ₐ[R] R, (Algebra.ofId R k).comp g = f := by
  have := RingHom.ker_isPrime f.toRingHom
  obtain ⟨s, hs, _⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R)
    (RingHom.ker f.toRingHom)
  have h (y : Submonoid.powers s) : IsUnit (f y) := by
    obtain ⟨_, n, rfl⟩ := y
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hs).pow _
  obtain ⟨g, e⟩ := lift_standard (S := Localization.Away s) split (IsLocalization.liftAlgHom h)
  refine ⟨g.comp (IsScalarTower.toAlgHom R S _), ?_⟩
  rw [← AlgHom.comp_assoc, e]
  ext x
  simp
end

local notation "mp" u:max => Spec.map (CommRingCat.ofHom u)

variable (r : R →+* k) [IsLocalHom r]

private theorem section_affine
    (p : Spec (.of S) ⟶ Spec (.of R)) [Etale p] (x : Spec (.of k) ⟶ Spec (.of S))
    (e : x ≫ p = mp r) :
    ∃ y, y ≫ p = 𝟙 _ ∧ mp r ≫ y = x := by
  let i := (Spec.preimage p).hom
  let f := (Spec.preimage x).hom
  have pi : mp i = p := Spec.map_preimage p
  have xf : mp f = x := Spec.map_preimage x
  have : f.comp i = r := by
    have : mp (f.comp i) = mp r := by rw [CommRingCat.ofHom_comp, Spec.map_comp, pi, xf, e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  let := i.toAlgebra
  let := r.toAlgebra
  have : IsLocalHom (algebraMap R k) := ‹IsLocalHom r›
  have : Algebra.Etale R S := RingHom.etale_algebraMap.mp
    (show i.Etale from HasRingHomProperty.Spec_iff.mp (show Etale (mp i) by rw [pi]; infer_instance))
  obtain ⟨g, hg⟩ := lift_etale split (S := S) (k := k) ⟨f, DFunLike.congr_fun ‹f.comp i = r›⟩
  refine ⟨mp g.toRingHom, ?_, ?_⟩
  · rw [← pi, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show g.toRingHom.comp i = .id _ from RingHom.ext g.commutes]
    simp
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show r.comp g.toRingHom = f from congrArg AlgHom.toRingHom hg, xf]

variable {X Y : Scheme.{0}}

private theorem section_etale
    (p : X ⟶ Spec (.of R)) [Etale p] (x : Spec (.of k) ⟶ X)
    (e : x ≫ p = mp r) :
    ∃ y, y ≫ p = 𝟙 _ ∧ mp r ≫ y = x := by
  let z : (Spec (.of k)) := IsLocalRing.closedPoint k
  obtain ⟨T, _, i, _, c⟩ :
      ∃ (T : Type) (_ : CommRing T) (i : Spec (.of T) ⟶ X),
        IsOpenImmersion i ∧ x z ∈ Set.range i := by
    let i := X.affineCover.f (X.affineCover.idx (x z))
    have : IsOpenImmersion i := inferInstance
    exact ⟨_, _, i, this, X.affineCover.covers _⟩
  let x' := IsOpenImmersion.lift i x (by
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim t z])
  have eq : x' ≫ i = x := IsOpenImmersion.lift_fac ..
  obtain ⟨y, a, b⟩ := section_affine split r (i ≫ p) x' (by rw [← Category.assoc, eq, e])
  exact ⟨y ≫ i, by rw [Category.assoc, a], by rw [← Category.assoc, b, eq]⟩

open Limits in
private theorem lift_square
    (p : X ⟶ Y) [Etale p] (x : Spec (.of k) ⟶ X) (y : Spec (.of R) ⟶ Y)
    (e : x ≫ p = mp r ≫ y) :
    ∃ a, a ≫ p = y ∧ mp r ≫ a = x := by
  obtain ⟨a, h, h'⟩ := section_etale split r (pullback.snd p y)
    (pullback.lift _ _ e) (pullback.lift_snd ..)
  refine ⟨a ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h, Category.id_comp]
  · rw [← Category.assoc, h', pullback.lift_fst]

omit split in
public theorem Box.jet_ind_aux {X Y : Land} {f : Y ⟶ X} (hf : Et f) (y : Y.Pt)
    (P : ∀ x, Jet (f y) x → Prop)
    (k : ∀ z (t : Jet y z), P (f z) (t.map f)) :
    ∀ x t, P x t := by
  rintro ⟨c, r⟩ t
  have : Etale f.scm := hf
  have := t.isLocal
  obtain ⟨a, w, l⟩ := lift_square t.test.splits t.left f.scm y.scm t.scm
    (by rw [t.left_eq, Land.apply_scm])
  obtain ⟨b, eb⟩ : ∃ b : spec (Ω c) ⟶ Y, b.scm = mp t.right ≫ a := Land.exists_arrow _
  have : b ≫ f = r := by
    apply Land.arrow_ext
    rw [Land.comp_scm, eb, Category.assoc, w, t.right_eq]; rfl
  subst r
  obtain ⟨u, eq⟩ := Jet.over (a := y) (b := ⟨c, b⟩) (f := f) t a w l eb.symm
  rw [← eq]
  exact k _ u

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
