module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Generic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Pt
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Horizontal and vertical points

`Horiz s` means `s` factors through the generic point.
`Over v s` means the closed point maps to `v`. Then we have
a parameter in `R`; after base change, horizontal iff this
parameter has become a unit.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {R R' : Type} [CommRing R] [CommRing R']
variable {s : B.X.pt R} {s' : B.X.pt R'}

/-- Horizontal. -/
def Horiz (s : B.X.pt R) : Prop := ∃ a, B.η.hom.pt a = s

lemma Horiz.map (hs : Horiz s) (φ : R →+* R') : Horiz (s.map φ) := by
  obtain ⟨a,rfl⟩ := hs
  exact ⟨a.map φ, Scheme.pt.pt_map ..⟩

lemma horiz_iff : Horiz s ↔ ∃ φ : B.K →+* R, B.η.map φ = s := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.toRingHom, congrArg B.η.hom.pt (Sp.pt_toRingHom a)⟩
  · rintro ⟨φ,rfl⟩
    exact ⟨Sp.pt φ,rfl⟩

lemma horiz_eta (B : Base) : Horiz B.η :=
  horiz_iff.mpr ⟨_, B.η.map_id⟩

variable [IsLocalRing R] {v : B.V}

lemma horiz_iff_support : Horiz s ↔ s.support = genericPoint B.X := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [Scheme.pt.support_pt,B.η_apply]
  · exact fun h => horiz_iff.mpr ⟨_, s.ptOs_map_evalOs' _ h⟩

/-- Vertical over v. -/
def Over (v : B.V) (s : B.X.pt R) : Prop := s.support = v.x

lemma horiz_or_over (s : B.X.pt R) : Horiz s ∨ ∃ v, Over v s := by
  rw [horiz_iff_support]
  exact B.generic_or_v _

namespace Over

def hom (hs : Over v s) : v.O →+* R := s.evalOs' _ hs

instance (hs : Over v s) : IsLocalHom hs.hom := by
  have h : s.support = v.x := hs
  change IsLocalHom (s.evalOs' v.x h)
  infer_instance

lemma map_hom (hs : Over v s) : v.localPt.map hs.hom = s :=
  s.ptOs_map_evalOs' _ hs

def par (hs : Over v s) : R := hs.hom v.uniformizer

lemma not_unit (hs : Over v s) : ¬ IsUnit hs.par := fun h =>
  v.irreducible_uniformizer.not_isUnit ((isUnit_map_iff hs.hom _).mp h)

open scoped nonZeroDivisors

lemma localPt_inj (v : B.V) :
    Function.Injective (v.localPt.map : (v.O →+* R') → _) :=
  Scheme.ptOs_map_injective v.x

lemma horiz_map_iff (hs : Over v s) (φ : R →+* R') :
    Horiz (s.map φ) ↔ IsUnit (φ hs.par) := by
  rw [horiz_iff, ← v.localPt_incl]
  have eq : v.localPt.map (φ.comp hs.hom) = s.map φ := by
    rw [← Scheme.pt.map_map,map_hom]
  constructor
  · rintro ⟨ψ,h⟩
    rw [Scheme.pt.map_map, ← eq] at h
    change IsUnit (φ.comp hs.hom <| v.uniformizer)
    rw [← localPt_inj v h]
    exact (IsLocalization.map_units B.K
      (⟨v.uniformizer, mem_nonZeroDivisors_of_ne_zero
        v.irreducible_uniformizer.ne_zero⟩ : v.O⁰)).map ψ
  · intro h
    have g : ∀ y : v.O⁰, IsUnit (φ.comp hs.hom <| y) := by
      intro y
      obtain ⟨n,u,e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero y.property) v.irreducible_uniformizer
      rw [e, map_mul,map_pow]
      exact (u.isUnit.map _).mul (h.pow n)
    refine ⟨IsLocalization.lift g, ?_⟩
    rwa [Scheme.pt.map_map, Base.V.incl, IsLocalization.lift_comp]

variable [IsLocalRing R']

lemma map_or_horiz (hs : Over v s) (φ : R →+* R') :
    Over v (s.map φ) ∨ Horiz (s.map φ) := by
  rcases horiz_or_over (s.map φ) with h|⟨w,h⟩
  · exact .inr h
  have e : s.support = w.x :=
    (s.specializes_support_map φ).mem_closed w.closed h
  exact .inl (Eq.trans h (e.symm.trans hs))

lemma comp_hom (hs : Over v s) (φ : R →+* R') (h : s.map φ = s')
    (hs' : Over v s') : φ.comp hs.hom = hs'.hom :=
  localPt_inj v (by rw [← Scheme.pt.map_map, map_hom, map_hom,h])

lemma map_par (hs : Over v s) (φ : R →+* R') (h : s.map φ = s')
    (hs' : Over v s') : φ hs.par = hs'.par :=
  DFunLike.congr_fun (hs.comp_hom φ h hs') v.uniformizer

end Over

variable {X : SFT B.X} {x : X.X}

lemma overOs (h : X.π x = v.x) : Over v (osBase x) :=
  (support_osBase x).trans h

lemma horizOs (h : X.π x = genericPoint B.X) : Horiz (osBase x) :=
  horiz_iff_support.mpr ((support_osBase x).trans h)

lemma hom_os {T : Scheme.{0}} (p : T ⟶ B.X) (x : T) (h : Over v (p.pt (T.ptOs x))) :
    h.hom = p.mapOs' x v.x (by
      rwa [Over, Scheme.pt.support_pt, Scheme.pt.support_ptOs] at h) := by
  have e : p x = v.x := by
    rwa [Over, Scheme.pt.support_pt, Scheme.pt.support_ptOs] at h
  rw [Over.hom, Scheme.pt.evalOs'_pt _ _ _ _ (Scheme.pt.support_ptOs ..) e,
    Scheme.pt.evalOs'_ptOs, RingHom.id_comp]

/-- The horizontal part is dense. -/
def HDense (s : B.X.pt R) : Prop :=
  ∃ (R' : Type) (_ : CommRing R') (φ : R →+* R'),
    Function.Injective φ ∧ Horiz (s.map φ)

omit [IsLocalRing R] in
lemma Horiz.dense (hs : Horiz s) : HDense s :=
  ⟨R, inferInstance, RingHom.id R, Function.injective_id, hs.map _⟩

open scoped nonZeroDivisors

lemma Over.dense (hs : Over v s) (h : hs.par ∈ R⁰) : HDense s :=
  ⟨Localization.Away hs.par, inferInstance, algebraMap _ _,
    IsLocalization.injective _ (Submonoid.powers_le.mpr h),
    (hs.horiz_map_iff _).mpr (IsLocalization.Away.algebraMap_isUnit _)⟩

lemma dense_ptOs {T : Scheme.{0}} (p : T ⟶ B.X) [Flat p] (x : T) :
    HDense (p.pt (T.ptOs x)) := by
  rcases horiz_or_over (p.pt (T.ptOs x)) with h|⟨v,h⟩
  · exact h.dense
  have f : h.hom.Flat := by
    rw [hom_os]
    suffices ∀ y (e : p x = y), (p.mapOs' x y e).Flat from this _ _
    rintro _ rfl
    exact Flat.stalkMap p x
  apply h.dense
  let := h.hom.toAlgebra
  have : Module.Flat v.O (T.Os x) := f
  rw [← isRegular_iff_mem_nonZeroDivisors, ← isLeftRegular_iff_isRegular]
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T.Os x)
    (mem_nonZeroDivisors_of_ne_zero v.irreducible_uniformizer.ne_zero)

lemma osDense [Flat X.π] (x : X.X) : HDense (osBase x) :=
  dense_ptOs X.π x

/-- Fraction inclusion abbreviation. -/
abbrev fr (R : Type) [CommRing R] := algebraMap R (FractionRing R)

lemma HDense.frac (hs : HDense s) [IsDomain R] : Horiz (s.map (fr R)) := by
  rcases horiz_or_over s with h|⟨v,h⟩
  · exact h.map _
  obtain ⟨R',inst,φ,i,d⟩ := hs
  have : Nontrivial R' := i.nontrivial
  have u := (h.horiz_map_iff _).mp d
  rw [h.horiz_map_iff, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
    (fun e => u.ne_zero (by rw [e,map_zero]))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
