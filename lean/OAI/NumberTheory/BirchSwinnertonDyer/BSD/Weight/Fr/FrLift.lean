module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrStore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Hensel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Approximation and lifting over the valuation ring

Approximation by DVRs; lifting points along residue and generic fiber.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr

variable (f : Fr)

section Approx

open IsLocalRing NumberField

private theorem dominated {D : Type} [CommRing D] [IsDomain D] [ValuationRing D]
    (g : D →+* f.R) [IsLocalHom g] {x : f.R} {a b : D} (hb : g b ≠ 0)
    (h : x * g b = g a) : x ∈ g.range := by
  suffices b ∣ a by
    obtain ⟨c,rfl⟩ := this
    exact ⟨c, mul_right_cancel₀ hb (by rw [h,map_mul,mul_comm])⟩
  rcases ValuationRing.dvd_total b a with h'|⟨c,rfl⟩
  · exact h'
  have hu : IsUnit c :=
    (isUnit_map_iff g c).mp (isUnit_iff_exists_inv'.mpr ⟨x,
      mul_right_cancel₀ hb (by rw [mul_right_comm, h, one_mul, map_mul])⟩)
  exact hu.mul_right_dvd.mpr dvd_rfl

private theorem approx_aux (E : Type) [Field E] [NumberField E] (i : E →+* K) :
    ∃ D : Subring f.R, IsDiscreteValuationRing D ∧
      ∀ x : f.R, f.gen x ∈ i.range → x ∈ D := by
  obtain ⟨a,ha⟩ := f.lift_gen (i.comp (algebraMap (𝓞 E) E)) (by
    intro x
    have h : IsIntegral ℤ (i (algebraMap (𝓞 E) E x)) :=
      x.property.map i.toIntAlgHom
    exact IsIntegrallyClosed.isIntegral_iff.mp (h.tower_top (A := f.R)))
  have ai : Function.Injective a := by
    intro x y h
    have e := congrArg f.gen h
    change f.gen.comp a x = f.gen.comp a y at e
    rw [ha] at e
    exact IsFractionRing.injective _ _ (i.injective e)
  let P := (maximalIdeal f.R).comap a
  let D := Localization.AtPrime P
  have hp : P ≠ ⊥ := by
    have : (f.p : 𝓞 E) ∈ P := by
      rw [show P = _ from rfl, Ideal.mem_comap, map_natCast]
      exact (f.isUnit_natCast_iff _).not.mpr (by simp)
    intro h
    rw [h, Ideal.mem_bot] at this
    exact (Nat.cast_ne_zero.mpr f.p_prime.ne_zero) this
  have : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hp D
  have hloc (x : P.primeCompl) : IsUnit (a x) := notMem_maximalIdeal.mp x.property
  let g : D →+* f.R := IsLocalization.lift hloc
  have ga (x) : g (algebraMap (𝓞 E) D x) = a x := IsLocalization.lift_eq _ _
  have gi : Function.Injective g := (IsLocalization.lift_injective_iff hloc).mpr
    fun x y => ⟨fun h => by rw [← ga, ← ga, h], fun h => by rw [ai h]⟩
  have : IsLocalHom g := by
    constructor
    intro x hx
    obtain ⟨⟨r,s⟩,hrs⟩ := IsLocalization.surj P.primeCompl x
    have hr : IsUnit (a r) := by
      rw [← ga, ← hrs, map_mul, ga]
      exact hx.mul (hloc s)
    have : r ∈ P.primeCompl := notMem_maximalIdeal.mpr hr
    exact isUnit_of_mul_isUnit_left (hrs.symm ▸ IsLocalization.map_units D (⟨r,this⟩ : P.primeCompl))
  let e : D ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h => gi (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  refine ⟨g.range, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e, fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := hx
  obtain ⟨⟨r,s⟩,hrs⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) y
  have ha' (r) : f.gen (a r) = i (algebraMap (𝓞 E) E r) := RingHom.congr_fun ha r
  apply f.dominated g (a := algebraMap (𝓞 E) D r) (b := algebraMap (𝓞 E) D s)
  · rw [ga]
    exact (map_ne_zero_iff _ ai).mpr (nonZeroDivisors.ne_zero s.property)
  · apply f.gen_injective
    rw [map_mul, ga, ga, ha', ha', ← hy, ← map_mul]
    exact congrArg i hrs

attribute [local instance high] kalg

theorem DVR (s : Set f.R) (hs : s.Finite) :
    ∃ D : Subring f.R, s ⊆ D ∧ IsDiscreteValuationRing D := by
  have : Finite (f.gen '' s) := (hs.image _).to_subtype
  let E := IntermediateField.adjoin ℚ (f.gen '' s)
  have : NumberField E := by
    have := IntermediateField.finiteDimensional_adjoin (K := ℚ)
      (S := f.gen '' s) (fun x _ => Algebra.IsIntegral.isIntegral x)
    exact NumberField.of_module_finite ℚ E
  obtain ⟨D,dvr,hD⟩ := f.approx_aux E E.val.toRingHom
  exact ⟨D, fun x hx => hD _ ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨x,hx,rfl⟩⟩,rfl⟩, dvr⟩

end Approx

open AlgebraicGeometry CategoryTheory BSD.Common
open FullSha.Blackboard

private theorem hensel : HenselMap f.red := by
  intro P hm x h _
  apply f.lift_root P hm x
  rw [Polynomial.eval_map]
  exact h

variable {A : Type} [CommRing A] {a : A →+* f.R} {b : A →+* K} {c : A →+* f.k}

theorem red_surjective (X : Sch A) [Smooth X.scheme.hom]
    (h : f.red.comp a = c) : Function.Surjective (X.map f.red h) := by
  intro x
  obtain ⟨C,n,v,hc,he⟩ := X.exists_etale_chart x
  obtain ⟨i,hi,rfl⟩ := C.exists_lift hc
  have hs : Function.Surjective ((Sch.affineSpace A (Fin n)).map f.red h) := by
    intro y
    choose z hz using fun j => IsLocalRing.residue_surjective (y j)
    exact ⟨z,funext hz⟩
  obtain ⟨y,hy⟩ := hs ((C.toAffine v).app _ ⟨i,hi⟩)
  obtain ⟨z,hz,_⟩ := f.hensel.lift h _ _ _ hy.symm
  refine ⟨X.map z.1 z.2 C.pt, ?_⟩
  rw [X.map_map]
  exact X.map_congr (congrArg Subtype.val hz) _

theorem gen_bijective (X : Sch A) [IsProper X.scheme.hom]
    (h : f.gen.comp a = b) : Function.Bijective (X.map f.gen h) :=
  X.map_bijective_valuation h

theorem red_bijective (X : Sch A) [Etale X.scheme.hom]
    (h : f.red.comp a = c) : Function.Bijective (X.map f.red h) := by
  refine ⟨fun x y e => ?_, f.red_surjective X h⟩
  let u : X ⟶ Sch.trivial A := ⟨fun _ _ => (), fun _ _ _ => rfl⟩
  have : IsIso (Sch.trivial A).scheme.hom := Sch.trivial_isIso
  have : Etale u.scheme.left := by
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @Etale) _
      (Sch.trivial A).scheme.hom, Over.w]
    infer_instance
  exact uniqueLift h u x y e rfl

variable {X Y : Sch A} (u : X ⟶ Y)

theorem red_bijOn [Etale u.scheme.left] (h : f.red.comp a = c) (y : Y.pt a) :
    Set.BijOn (X.map f.red h) {x | u.app a x = y} {x | u.app c x = Y.map f.red h y} := by
  refine ⟨fun x hx => (u.naturality _ h x).trans (congrArg _ hx),
    fun x₁ hx₁ x₂ hx₂ e => uniqueLift h u _ _ e (Eq.trans hx₁ (Eq.symm hx₂)), fun x hx => ?_⟩
  obtain ⟨z,hz,hz'⟩ := f.hensel.lift h u x y hx
  exact ⟨z,hz',hz⟩

theorem gen_bijOn [IsProper u.scheme.left] (h : f.gen.comp a = b) (y : Y.pt a) :
    Set.BijOn (X.map f.gen h) {x | u.app a x = y} {x | u.app b x = Y.map f.gen h y} := by
  subst b
  let v : Sch.trivial f.R ⟶ Y.bc a :=
    ⟨fun i _ => Y.map i rfl y, fun j h _ => by
      cases h; exact (Y.map_map _ _ _ _ _).symm⟩
  let Z := Sch.fiberProd (u.bc a) v
  let w : Z ⟶ Sch.trivial f.R := Sch.fiberSnd _ _
  have : IsProper w.scheme.left :=
    MorphismProperty.of_isPullback (P := @IsProper) (Sch.fiberSquare _ _).scheme
      (Sch.prop_bc (@IsProper) u inferInstance _)
  have : IsProper Z.scheme.hom := by
    have : IsIso (Sch.trivial f.R).scheme.hom := Sch.trivial_isIso
    rw [← Over.w w.scheme]; infer_instance
  obtain ⟨hi,hs⟩ := f.gen_bijective Z (a := .id _) (b := f.gen) rfl
  refine ⟨fun x hx => (u.naturality _ rfl x).trans (congrArg _ hx),
    fun x₁ hx₁ x₂ hx₂ e => ?_, fun x hx => ?_⟩
  · let z₁ : Z.pt (.id _) := ⟨⟨x₁,()⟩, Eq.trans hx₁ (Y.map_id _).symm⟩
    let z₂ : Z.pt (.id _) := ⟨⟨x₂,()⟩, Eq.trans hx₂ (Y.map_id _).symm⟩
    have : z₁ = z₂ := hi (Subtype.ext (Prod.ext e rfl))
    exact congrArg (fun z => z.val.1) this
  · obtain ⟨z,hz⟩ := hs ⟨⟨x,()⟩, hx⟩
    exact ⟨z.val.1, z.property.trans (Y.map_id _), congrArg (fun t => t.val.1) hz⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr
