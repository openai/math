module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Local rings detect morphisms

Over a noetherian base, for schemes locally of finite type, target
separated, one can specify a morphism just by giving it on points
in local rings. No auxiliary continuity or regularity hypotheses.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y

open CategoryTheory BSD.Common BSD.Common.Sch AlgebraicGeometry

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  {X Y : Sch R}

/-- A would-be natural transformation specified on local rings.
Naturality even for non-local homs. -/
public structure Sketch (X Y : Sch R) where
  apply {S : Type} [CommRing S] [IsLocalRing S] (a : R →+* S) : X.pt a → Y.pt a
  natural {S T : Type} [CommRing S] [CommRing T] [IsLocalRing S] [IsLocalRing T]
    {a : R →+* S} {b : R →+* T} (i : S →+* T) (w : i.comp a = b) (x : X.pt a) :
    apply b (X.map i w x) = Y.map i w (apply a x)

namespace Sketch


variable (s : Sketch X Y)

private def Fits {a : R →+* S} (x : X.pt a) (y : Y.pt a) : Prop :=
  ∀ ⦃T : Type⦄ [CommRing T] [IsLocalRing T] {b : R →+* T} (i : S →+* T) (w : i.comp a = b),
    s.apply b (X.map i w x) = Y.map i w y

private theorem fits_of [IsLocalRing S] {a : R →+* S} (x : X.pt a) :
    s.Fits x (s.apply a x) :=
  by intro T _ _ b i w; exact s.natural _ _ _

private theorem Fits.map {s : Sketch X Y} {a : R →+* S} {x : X.pt a} {y : Y.pt a}
    (h : s.Fits x y) {b : R →+* T} (i : S →+* T) (w : i.comp a = b) :
    s.Fits (X.map i w x) (Y.map i w y) := by
  intro _ _ _ _ j w'
  rw [map_map, map_map]
  exact h _ _

private theorem Fits.unique {s : Sketch X Y} {a : R →+* S} {x : X.pt a} {y z : Y.pt a}
    (h : s.Fits x y) (h' : s.Fits x z) : y = z :=
  pt_ext_local fun _ ↦ (h _ _).symm.trans (h' _ _)

/-- If a value works after an injective extension, it works. -/
private theorem fits_of_inj [IsSeparated Y.scheme.hom] {a : R →+* S} {b : R →+* T}
    {i : S →+* T} (w : i.comp a = b) (hi : Function.Injective i) {x : X.pt a} {y : Y.pt a}
    (h : s.Fits (X.map i w x) (Y.map i w y)) : s.Fits x y := by
  intro U _ _ _ j w'
  subst_vars
  let P := Ideal.comap j (IsLocalRing.maximalIdeal U)
  let M := P.primeCompl
  let p := algebraMap S (Localization.AtPrime P)
  let x' := X.map p rfl x
  suffices e : s.apply (p.comp a) x' = Y.map p rfl y by
    let k : Localization.AtPrime P →+* U := IsLocalization.lift (M := M) (g := j)
      (fun m => not_not.mp m.property)
    have kp : k.comp p = j := IsLocalization.lift_comp _
    unfold x' at e
    rw [← X.map_map_eq kp (hi := rfl) (hj := by rw [← RingHom.comp_assoc,kp]) x,
      s.natural, e, Y.map_map_eq kp]
  let A := Localization (M.map i)
  let k : Localization.AtPrime P →+* A := IsLocalization.map A i M.le_comap_map
  have cross : k.comp p = (algebraMap T A).comp i := IsLocalization.map_comp _
  apply Y.map_injective_sep (i := k) (IsLocalization.map_injective_of_injective _ _ _ hi) rfl
  refine ((s.fits_of x').map k rfl).unique ?_
  unfold x'
  have w' : (algebraMap T A).comp (i.comp a) = k.comp (p.comp a) := by
    rw [← RingHom.comp_assoc,← cross]; rfl
  rw [X.map_square cross (hj := rfl) (hb := w'), Y.map_square cross (hj := rfl) (hb := w')]
  exact h.map _ _

/-- Uniform annihilator for the kernel of localization. -/
private theorem kill [IsNoetherianRing S] (M : Submonoid S) [Algebra S T] [IsLocalization M T] :
    ∃ a : M, ∀ x : S, algebraMap S T x = 0 → a.val * x = 0 := by
  let I (a : M) : Ideal S := LinearMap.ker (LinearMap.mul S S a.val)
  obtain ⟨_,⟨a,rfl⟩,max⟩ := WellFoundedGT.exists_maximal (α := Ideal S)
    inferInstance (Set.range I) (Set.range_nonempty _)
  refine ⟨a, fun x hx ↦ ?_⟩
  obtain ⟨b,hb⟩ := (IsLocalization.map_eq_zero_iff M T x).mp hx
  have le : I a ≤ I (a*b) := by
    intro y hy
    change a.val * y = 0 at hy
    change a.val * b.val * y = 0
    rw [mul_comm _ b.val,mul_assoc,hy,mul_zero]
  change x ∈ I a
  apply max ⟨a*b,rfl⟩ le
  change a.val * b.val * x = 0
  rw [mul_assoc,hb,mul_zero]

private theorem near [IsNoetherianRing S] (M : Submonoid S) [Algebra S T] [IsLocalization M T]
    {ι : Type} [Finite ι] (c : ι → T) :
    ∃ (z : M) (i : Localization.Away z.val →+* T),
      i.comp (algebraMap S _) = algebraMap S T ∧ Function.Injective i ∧
      ∀ j, c j ∈ Set.range i := by
  obtain ⟨a,ha⟩ := kill (T := T) M
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite M c
  let z := a*b
  let p := algebraMap S (Localization.Away z.val)
  have u : IsUnit (p a.val) ∧ IsUnit (p b.val) := by
    rw [← IsUnit.mul_iff, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit z.val
  let i : Localization.Away z.val →+* T :=
    IsLocalization.Away.lift _ (IsLocalization.map_units T z)
  have e : i.comp p = algebraMap S T := IsLocalization.Away.lift_comp ..
  refine ⟨z,i,e,?_,fun j ↦ ?_⟩
  · refine IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers z.val)
      _ _ fun x hx ↦ u.1.mul_left_cancel ?_
    rw [mul_zero, ← map_mul, ha x (by rw [← e]; exact hx),map_zero]
  · obtain ⟨x,hx⟩ := hb j
    obtain ⟨y,hy⟩ := u.2.dvd (a := p x)
    refine ⟨y,(IsLocalization.map_units T b).mul_left_cancel ?_⟩
    change algebraMap S T x = _ at hx
    rw [Algebra.smul_def] at hx
    rw [← hx, ← e, RingHom.comp_apply, RingHom.comp_apply, hy, map_mul]

variable [IsNoetherianRing R] [LocallyOfFiniteType X.scheme.hom]
  [LocallyOfFiniteType Y.scheme.hom] [IsSeparated Y.scheme.hom]

private theorem exists_fits [IsLocalRing T] {b : R →+* T} (x : X.pt b) :
    ∃ c : X.AffChart, c.contains x ∧ ∃ y, s.Fits c.pt y := by
  obtain ⟨c,h⟩ := X.exists_affChart_contains x
  let P := Ideal.comap (c.lift h) (IsLocalRing.maximalIdeal T)
  let p := algebraMap c.S (Localization.AtPrime P)
  let x' := X.map p rfl c.pt
  let y := s.apply _ x'
  have fy := s.fits_of x'
  obtain ⟨d,hd⟩ := Y.exists_affChart_contains y
  obtain ⟨n,t,ht⟩ := exists_generates d.finiteType
  obtain ⟨q,hq⟩ := (d.contains_iff_range _).mp hd
  have : IsNoetherianRing c.S := by
    let := c.a.toAlgebra
    have : Algebra.FiniteType R c.S := c.finiteType
    exact Algebra.FiniteType.isNoetherianRing R c.S
  obtain ⟨z,i,e,j,k⟩ := near P.primeCompl (evalCoords t q)
  refine ⟨c.away z, (c.contains_away_iff _ h).mpr (not_not.mp z.property),?_⟩
  have w : i.comp (c.away z).a = p.comp c.a := congr($(e).comp c.a)
  obtain ⟨q',rfl⟩ := (ht.mem_range_map i w j q).mpr k
  refine ⟨d.hom.app _ q', s.fits_of_inj w j ?_⟩
  rw [← d.hom.naturality,hq]
  exact (X.map_map_eq e c.pt).symm ▸ fy

public theorem realize :
    ∃ f : X ⟶ Y, ∀ {S : Type} [CommRing S] [IsLocalRing S] (a : R →+* S) (x : X.pt a),
      f.app a x = s.apply a x := by
  let I := {c : X.AffChart // ∃ y, s.Fits c.pt y}
  let u (i : I) := i.val.hom
  let v (i : I) := Y.ofPt i.property.choose
  have fit (i : I) {S : Type} [CommRing S] {a : R →+* S} (x : (spec i.val.a).pt a) :
      s.Fits ((u i).app a x) ((v i).app a x) :=
    i.property.choose_spec.map x.val x.property
  have cov : IsCover u := .of_field (fun i => by unfold u; infer_instance)
    fun x => by
      obtain ⟨c,h,k⟩ := s.exists_fits x
      exact ⟨⟨c,k⟩,(c.contains_iff_range _).mp h⟩
  obtain ⟨f,hf⟩ := cov.exists_glue v fun i j _ _ _ x y e =>
    (fit i x).unique (e.symm ▸ fit j y)
  refine ⟨f, ?_⟩
  intro S _ _ a x
  obtain ⟨i,y,rfl⟩ := cov.exists_lift x
  rw [← comp_app, hf]
  exact (fit i y).unique (s.fits_of _)

public theorem realize_iso [IsSeparated X.scheme.hom]
    (bij : ∀ {S : Type} [CommRing S] [IsLocalRing S] (a : R →+* S),
      Function.Bijective (s.apply a)) :
    ∃ f : X ≅ Y, ∀ {S : Type} [CommRing S] [IsLocalRing S] (a : R →+* S) (x : X.pt a),
      f.hom.app a x = s.apply a x := by
  obtain ⟨f,hf⟩ := s.realize
  let t : Sketch Y X := {
    apply := fun a y => ((bij a).2 y).choose
    natural := by
      intro S T _ _ _ _ a b i w y
      apply (bij b).1
      rw [s.natural, ((bij b).2 _).choose_spec, ((bij a).2 _).choose_spec] }
  have st {S : Type} [CommRing S] [IsLocalRing S] (a : R →+* S) (y) :
      s.apply a (t.apply a y) = y := ((bij a).2 y).choose_spec
  obtain ⟨g,hg⟩ := t.realize
  refine ⟨⟨f,g,hom_ext_local ?_,hom_ext_local ?_⟩, hf⟩
  · intro S _ _ a x
    apply (bij a).1
    rw [comp_app,hf,hg,st]; rfl
  · intro S _ _ a y
    rw [comp_app,hf,hg,st]; rfl

end Sketch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y
