module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadSmooth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open AlgebraicGeometry CategoryTheory BSD.Common BSDSpec.P8.VII

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

section

variable {X : Sch R}

theorem smooth_of_lifts [IsNoetherianRing R] [LocallyOfFiniteType X.scheme.hom]
    (h : ∀ {S T : Type} [CommRing S] [CommRing T] [IsLocalRing S] [IsLocalRing T]
      (f : R →+* S) (i : S →+* T) [IsLocalHom i],
      Function.Surjective i → RingHom.ker i ^ 2 = ⊥ →
        Function.Surjective (X.map i (show i.comp f = _ from rfl))) :
    Smooth X.scheme.hom := by
  apply (LiftTest.infinitesimal_smooth _).mp
  intro S T _ _ _ _ i hi x y sq
  let f := spPreimage y
  have hx : x ≫ X.scheme.hom = spMap (i.comp f) := by
    rw [sq.w, spMap_comp, spMap_spPreimage]
  obtain ⟨x, rfl⟩ := Sch.exists_probe_of_over _ hx
  have := LiftTest.infinitesimal_isLocalHom hi
  obtain ⟨z, rfl⟩ := h f i hi.1 hi.2 x
  exact ⟨⟨⟨X.probe z, (Sch.probe_map ..).symm, (Sch.probe_over z).trans (spMap_spPreimage _)⟩⟩⟩

theorem probe_iso {a : R →+* S} {x : X.pt a} (h : Sch.Univ x) :
    IsIso (X.probe x) :=
  (Sch.prop_probe_iff (MorphismProperty.isomorphisms _) x).mpr ((Sch.isIso_scheme_iff _).mpr h)

theorem lft [Algebra R S] [Algebra.FiniteType R S] {x : X.pt (algebraMap R S)} (h : Sch.Univ x) :
    LocallyOfFiniteType X.scheme.hom := by
  have := probe_iso h
  apply (MorphismProperty.cancel_left_of_respectsIso (@LocallyOfFiniteType)
    (X.probe x) _).mp
  rw [Sch.probe_over]
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- Nonvanishing open. -/
def nonvanishing (r : X.Func) : X.OpenSub :=
  .ofOpens (X.funcProbe ⁻¹ᵁ PrimeSpectrum.basicOpen r)

theorem contains_nonvanishing [IsLocalRing S] {a : R →+* S} (x : X.pt a) (r : X.Func) :
    (nonvanishing r).contains x ↔ IsUnit (X.eval x r) := by
  rw [Sch.OpenSub.contains_local, nonvanishing, Sch.OpenSub.opens_ofOpens]
  change ((X.model.equiv a x).left ≫ X.funcProbe) (IsLocalRing.closedPoint S)
    ∈ PrimeSpectrum.basicOpen r ↔ _
  rw [← Sch.spMap_eval]
  exact IsLocalRing.notMem_maximalIdeal

end

open Coord Polynomial

/-- The affine curve. -/
@[instance_reducible]
def curve (R : Type) [CommRing R] : Sch R where
  pt {S} _ _ := Cpt S
  map i _ := Cpt.map i
  representable := ⟨.affine (algebraMap R (Coord R))
    (fun f => (Equiv.ofBijective _ (bijective f)).symm) (by
      intro S T _ _ f g j h x
      let i := (Equiv.ofBijective _ (bijective f)).symm x
      have e := (Equiv.ofBijective _ (bijective f)).apply_symm_apply x
      exact congrArg Subtype.val (((Equiv.ofBijective _ (bijective g)).symm_apply_eq
        (y := ⟨_, ringHom_triangle i.property h⟩)).mpr (congrArg (Cpt.map j) e.symm)))⟩

namespace curve

variable (R)

theorem bc (i : R →+* S) : (curve R).bc i = curve S := rfl

theorem universal :
    Sch.Univ (X := curve R) (a := algebraMap R _) (univ R) :=
  Sch.univ_iff.mpr fun _ => bijective _

instance : (curve R).Aff := (universal _).aff

instance : LocallyOfFiniteType (curve R).scheme.hom := lft (universal _)

instance [IsDomain R] : AlgebraicGeometry.IsIntegral (curve R).scheme.left := by
  have := probe_iso (universal R)
  let f := (curve R).probe (f := algebraMap R _) (univ R)
  have := Nonempty.map f (by infer_instance)
  exact isIntegral_of_isOpenImmersion (inv f)

/-- The smooth locus, given by partials. -/
def regular : (curve R).OpenSub :=
  nonvanishing ((curve R).mkFunc
    (fun {S} _ {_} p => (derivative (quintic S)).eval (Cpt.x p))
    (fun i _ _ => by rw [← quintic_map i, derivative_map]; exact eval_map_apply ..)) ⊔
  nonvanishing ((curve R).mkFunc (fun p => 2 * Cpt.y p)
    (fun _ _ _ => by rw [map_mul, map_ofNat]; rfl))

variable {R}

theorem contains [IsLocalRing S] {f : R →+* S} (p : (curve R).pt f) :
    (regular R).contains p ↔
      IsUnit ((derivative (quintic S)).eval (Cpt.x p)) ∨ IsUnit (2 * Cpt.y p) := by
  simp [regular, Sch.OpenSub.contains_sup, contains_nonvanishing]

theorem contains_seed [IsLocalRing S] (f : R →+* S) :
    (regular R).contains (a := f) (Cpt.seed S) :=
  (contains _).mpr (Or.inl (by simp [quintic_derivative]))

theorem lift (i : S →+* T) [IsLocalHom i] (hs : Function.Surjective i)
    (h : RingHom.ker i ^ 2 = ⊥) (p : Cpt T)
    (hp : IsUnit ((derivative (quintic T)).eval p.x) ∨ IsUnit (2 * p.y)) :
    ∃ q, Cpt.map i q = p := by
  obtain ⟨x, hx⟩ := hs p.x
  obtain ⟨y, hy⟩ := hs p.y
  obtain ⟨a, b, hab⟩ : IsCoprime ((derivative (quintic S)).eval x) (2 * y) := by
    have cop {c d : S} (hc : IsUnit c) : IsCoprime c d := by
      obtain ⟨t, ht⟩ := hc.exists_left_inv
      exact ⟨t, 0, by rw [ht, zero_mul, add_zero]⟩
    cases hp with
    | inl h =>
      apply cop
      rw [← isUnit_map_iff i, ← eval_map_apply, ← derivative_map, quintic_map, hx]
      exact h
    | inr h =>
      symm
      apply cop
      rwa [← isUnit_map_iff i, map_mul, map_ofNat, hy]
  let e := y ^ 2 - (quintic S).eval x
  have he : i e = 0 := by simp [e, ← eval_map_apply, hx, hy, p.eqn]
  have h₂ : e ^ 2 = 0 := h.le (Ideal.pow_mem_pow he 2)
  refine ⟨⟨x + a * e, y - b * e, ?_⟩, by ext <;> simp [he, hx, hy]⟩
  rw [eval_add_of_sq_eq_zero _ _ _ (by rw [mul_pow, h₂, mul_zero])]
  linear_combination b ^ 2 * h₂ - e * hab

variable (R)

theorem full [Healthy R] : regular R = ⊤ := by
  apply top_unique
  apply Sch.OpenSub.le_of_field
  intro K _ a p _
  apply (contains _).mpr
  have := Healthy.map a
  by_cases h : Cpt.y p = 0
  · left; apply Healthy.slope; simp [← Cpt.eqn, h]
  · right; exact Healthy.two.mul (isUnit_iff_ne_zero.mpr h)

instance [Healthy R] [IsNoetherianRing R] : Smooth (curve R).scheme.hom := by
  apply smooth_of_lifts
  intro S T _ _ _ _ f i _ hs h p
  exact lift i hs h p ((contains p).mp (by simp [full]))

instance [IsNoetherianRing R] : Smooth (regular R).obj.scheme.hom := by
  have : LocallyOfFiniteType (regular R).obj.scheme.hom := by
    rw [← Over.w (regular R).ι.scheme]
    infer_instance
  apply smooth_of_lifts
  intro S T _ _ _ _ f i _ hs h p
  obtain ⟨q, hq⟩ := lift i hs h p.val ((contains _).mp p.property)
  refine ⟨⟨q, ?_⟩, Subtype.ext hq⟩
  rw [← Sch.OpenSub.contains_map_local_iff _ _ i rfl]
  exact (show (curve R).map i rfl (show (curve R).pt f from q) = p.val from hq) ▸ p.property

variable {R} {K : Type} [Field K]

instance (i : R →+* K) :
    AlgebraicGeometry.IsIntegral ((regular R).obj.bc i).scheme.left := by
  have h : AlgebraicGeometry.IsIntegral ((curve R).bc i).scheme.left :=
    show AlgebraicGeometry.IsIntegral (curve K).scheme.left by infer_instance
  let p : ((regular R).bc i).obj.pt (.id K) := ⟨Cpt.seed _, contains_seed _⟩
  have : Nonempty ((regular R).bc i).obj.scheme.left := ⟨Sch.support _ p⟩
  exact isIntegral_of_isOpenImmersion ((regular R).bc i).ι.scheme.left

end curve
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
