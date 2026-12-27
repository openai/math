module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-!
# Smooth subcharts of the cubic
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

open Polynomial

namespace Hypersurface

variable [Algebra R S]

/-- Infinitesimal criterion, elementary Newton step. -/
theorem lift_simple (p : R[X]) (I : Ideal S) (hI : I^2 = ⊥) (x : S ⧸ I)
    (hx : aeval x p = 0) (d : IsUnit (aeval x (derivative p))) :
    ∃! y : S, (Ideal.Quotient.mkₐ R I) y = x ∧ aeval y p = 0 := by
  let q := Ideal.Quotient.mkₐ R I
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective R I x
  rw [aeval_algHom_apply] at hx d
  have u := (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2,hI⟩).mp d
  let v : S := -(aeval a p * ↑u.unit⁻¹)
  have qv : q v = 0 := by dsimp [v]; rw [map_neg,map_mul,hx,zero_mul,neg_zero]
  have e : aeval a (derivative p) * v = -aeval a p := by
    dsimp [v]; rw [mul_neg,mul_left_comm,u.mul_val_inv,mul_one]
  have n (w : S) (h : q w = 0) : w^2 = 0 :=
    hI.le (Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp h) 2)
  refine ⟨a + v, ⟨by rw [map_add,qv,add_zero], ?_⟩, ?_⟩
  · rw [aeval_add_of_sq_eq_zero _ _ _ (n _ qv), e, add_neg_cancel]
  · rintro y ⟨h,k⟩
    rw [← show a + (y-a) = y by abel, aeval_add_of_sq_eq_zero _ _ _
      (n _ (by rw [map_sub,h,sub_self]))] at k
    exact sub_eq_iff_eq_add'.mp (u.mul_right_inj.mp ((eq_neg_of_add_eq_zero_right k).trans e.symm))

variable (p : R[X])

abbrev D := AdjoinRoot.mk p (derivative p)

abbrev B := Localization.Away (D p)

def gen : B p := algebraMap _ _ (AdjoinRoot.root p)

theorem eval_gen (f : B p →ₐ[R] S) :
    aeval (f (gen p)) p = 0 ∧ IsUnit (aeval (f (gen p)) (derivative p)) := by
  simp only [gen, aeval_algHom_apply, aeval_algebraMap_apply, AdjoinRoot.aeval_eq,
    AdjoinRoot.mk_self, map_zero, true_and]
  exact (IsLocalization.Away.algebraMap_isUnit (D p)).map f

theorem ext {f g : B p →ₐ[R] S} (h : f (gen p) = g (gen p)) : f = g :=
  IsLocalization.algHom_ext (Submonoid.powers (D p)) (AdjoinRoot.algHom_ext h)

theorem exists_lift (x : S) (h : aeval x p = 0) (u : IsUnit (aeval x (derivative p))) :
    ∃ f : B p →ₐ[R] S, f (gen p) = x := by
  let g := AdjoinRoot.liftAlgHom p (Algebra.ofId R S) x h
  have e : g (AdjoinRoot.root p) = x := by simp [g]
  rw [← e, aeval_algHom_apply, AdjoinRoot.aeval_eq] at u
  refine ⟨IsLocalization.Away.liftAlgHom (D p) u, ?_⟩
  simpa [gen]

theorem etale : Algebra.Etale R (B p) := by
  rw [Algebra.etale_iff]
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_,
    Algebra.FinitePresentation.trans R (AdjoinRoot p) _⟩
  intro S _ _ I hI
  rw [Function.bijective_iff_existsUnique]
  intro f
  obtain ⟨h,d⟩ := eval_gen p f
  obtain ⟨y,⟨r,z⟩,k⟩ := lift_simple p I hI _ h d
  rw [← r, aeval_algHom_apply] at d
  obtain ⟨g,rfl⟩ := exists_lift p y z ((IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2,hI⟩).mp d)
  exact ⟨g,ext p r,fun l hl => ext p (k _ ⟨DFunLike.congr_fun hl (gen p), (eval_gen p l).1⟩)⟩

end Hypersurface

namespace Plane

variable (i : Plane) (W : WeierstrassCurve R)

/-- The chart where the second-coordinate derivative is a unit. -/
def good := (i.chart W).away (i.d W)

theorem good_le : i.good W ≤ i.chart W := (i.chart W).away_le _

theorem good_contains {f : R →+* S} {p : (space W).pt f} {x y : S}
    (c : p.proj.Coords (i.vec x y)) :
    (i.good W).contains p ↔ IsUnit (i.grad (W.map f) (i.vec x y)) := by
  have h := (i.chart_contains W p).mpr ((c.inChart_iff _).mpr (by simp))
  obtain ⟨rfl,rfl⟩ := i.lift_xy W h c
  erw [← i.map_d W _ _ ((i.chart W).lift_a h)]
  exact (i.chart W).contains_away_iff _ h

def first : R[X] →+* (i.good W).S :=
  algebraMap _ (Hypersurface.B (i.poly W))

theorem first_comp : (i.first W).comp C = (i.good W).a := rfl

theorem etale : (i.first W).Etale :=
  (RingHom.etale_algebraMap (S := Hypersurface.B (i.poly W))).mpr (Hypersurface.etale _)

theorem smooth : SmoothOfRelativeDimension 1 (spMap (i.good W).a) := by
  have : Etale (spMap (i.first W)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (i.etale W)
  have : SmoothOfRelativeDimension 1 (spMap (C : R →+* R[X])) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    change RingHom.IsStandardSmoothOfRelativeDimension 1 (C : R →+* R[X])
    let e := MvPolynomial.uniqueAlgEquiv R Unit
    rw [show C = e.toRingEquiv.toRingHom.comp MvPolynomial.C from
      RingHom.ext fun r => (e.commutes r).symm]
    apply RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1
    simpa using (Sch.AffineSpace.standard_C (R := R) (ι := Unit))
  rw [← first_comp, spMap_comp]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) _)

theorem xz_good_origin (f : R →+* S) :
    (xz.good W).contains (f := f) (.origin _) := by
  rw [xz.good_contains W (x := 0) (y := 0) (Point.coords_origin _)]
  unfold grad; rw [WeierstrassCurve.Projective.eval_polynomialZ]; simp [vec]

end Plane

open Plane
open WeierstrassCurve.Projective

namespace Point

variable {W : WeierstrassCurve R} {F : WeierstrassCurve K}

/-- Regular point: every field specialization is relatively nonsingular. -/
def Regular (p : Point W) : Prop :=
  ∀ {K : Type} [Field K] (i : R →+* K) (v : Fin 3 → K), (p.proj.map i).Coords v →
    (W.map i).toProjective.Nonsingular v

theorem Regular.map {p : Point W} (h : p.Regular) (i : R →+* S)
    {V : WeierstrassCurve S} (e : W.map i = V) : (p.map i e).Regular := by
  intro K _ f v c
  rw [proj_map, PS.Point.map_map] at c
  subst V
  exact h (f.comp i) v c

theorem regular_of_field {p : Point W}
    (h : ∀ {K : Type} [Field K] (i : R →+* K), (p.map i rfl).Regular) : p.Regular := by
  intro K _ i v c
  exact h i (.id K) v (by rwa [PS.Point.map_id])

theorem regular_field_iff {p : Point F} {v : Fin 3 → K} (c : p.proj.Coords v) :
    p.Regular ↔ F.toProjective.Nonsingular v := by
  constructor
  · intro h; exact h (.id K) v (by simpa)
  · intro h L _ i u d
    obtain ⟨a,ha,rfl⟩ := (c.map i).smul_eq d
    exact (nonsingular_smul _ ha).mpr
      ((map_nonsingular F.toProjective i.injective v).mpr h)

theorem regular_affine {x y : K} (h : F.toAffine.Equation x y) :
    (affine x y h).Regular ↔ F.toAffine.Nonsingular x y :=
  (regular_field_iff (coords_affine x y h)).trans (nonsingular_some ..)

theorem regular_origin (W : WeierstrassCurve R) : (origin W).Regular := by
  apply regular_of_field
  intro K _ i
  rw [map_origin, regular_field_iff (coords_origin _)]
  exact nonsingular_zero

theorem regular_of_isElliptic [W.IsElliptic] (p : Point W) : p.Regular := by
  apply regular_of_field
  intro K _ i
  rcases (p.map i rfl).cases_field with e | ⟨x,y,h,e⟩
  · rw [e]; exact regular_origin _
  · rw [e, regular_affine]
    exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp h

end Point

variable (W : WeierstrassCurve R)

theorem regular_field_iff {f : R →+* K} (p : (space W).pt f) :
    p.Regular ↔ ∃ i : Plane, (i.good W).contains p := by
  constructor
  · intro h
    rcases Point.cases_field p with e | ⟨x,y,u,rfl⟩
    · rw [e]; exact ⟨xz,xz_good_origin W f⟩
    have c := Point.coords_affine x y u
    rw [Point.regular_field_iff c, nonsingular_iff_of_Z_ne_zero one_ne_zero] at h
    rcases h.2 with a|a
    · exact ⟨yx,(yx.good_contains W (x := y) (y := x) c).mpr (isUnit_iff_ne_zero.mpr a)⟩
    · exact ⟨xy,(xy.good_contains W (x := x) (y := y) c).mpr (isUnit_iff_ne_zero.mpr a)⟩
  · rintro ⟨i,m⟩
    have c := i.coords_lift W (Sch.AffChart.contains_mono (i.good_le W) m)
    rw [Point.regular_field_iff c]
    refine ⟨Point.valid_of_coords c, ?_⟩
    have h := ((i.good_contains W c).mp m).ne_zero
    cases i
    · exact Or.inr (.inl h)
    · exact Or.inl h
    · exact Or.inr (.inr h)

/-- Regular points form an open. -/
@[instance_reducible] def regOpen : (space W).OpenSub where
  contains p := p.Regular
  definesOpen := by
    let U := Sch.OpenSub.ofOpens (⨆ i : Plane, (i.good W).opens)
    have t : Sch.TestedByFields (X := space W) (fun p => p.Regular) :=
      fun _ => ⟨fun h _ _ i => h.map i rfl, fun h => Point.regular_of_field h⟩
    rw [t.congr U.testedByFields]
    · exact U.definesOpen
    intro K _ f p
    rw [regular_field_iff, U.contains_local, Sch.OpenSub.opens_ofOpens,
      TopologicalSpace.Opens.mem_iSup]
    exact exists_congr fun i => (i.good W).contains_iff p

theorem regular_iff {f : R →+* S} {g : R →+* T} [IsLocalRing S] [IsLocalRing T]
    (i : S →+* T) (e : i.comp f = g) [IsLocalHom i] (p : (space W).pt f) :
    ((space W).map i e p).Regular ↔ p.Regular :=
  (regOpen W).contains_map_local_iff p i e

theorem regular_of_good (i : Plane) {f : R →+* S} {p : (space W).pt f}
    (h : (i.good W).contains p) : p.Regular := by
  apply ((regOpen W).testedByFields p).mpr
  intro K _ j
  exact (regular_field_iff W _).mpr ⟨i,(i.good W).contains_map h j rfl⟩

def regChart (i : Plane) : (regOpen W).obj.AffChart where
  S := (i.good W).S
  a := (i.good W).a
  pt := ⟨(i.good W).pt, regular_of_good W i (i.good W).contains_pt⟩
  openImmersion := by
    refine @IsOpenImmersion.of_comp _ _ _ _ (regOpen W).ι.scheme.left _ ?_
    rw [← Sch.probe_app]
    exact (i.good W).openImmersion

theorem regAtlas : Sch.IsAtlas (regChart W) := by
  apply Sch.IsAtlas.of_exists_contains_field
  intro K _ f p
  obtain ⟨i,h⟩ := (regular_field_iff W p.val).mp p.property
  refine ⟨i,((regChart W i).contains_iff_range p).mpr ?_⟩
  obtain ⟨g,e⟩ := ((i.good W).contains_iff_range p.val).mp h
  exact ⟨g,Subtype.ext e⟩

theorem smooth_regOpen : SmoothOfRelativeDimension 1 (regOpen W).obj.scheme.hom :=
  ((regAtlas W).prop_iff (@SmoothOfRelativeDimension 1)).mpr fun i => i.smooth W

theorem quasi_compact_regOpen : QuasiCompact (regOpen W).obj.scheme.hom :=
  (regAtlas W).quasiCompact

theorem isIso_regOpen [W.IsElliptic] : IsIso (regOpen W).ι := by
  rw [Sch.isIso_iff_app]
  exact fun _ => ⟨Subtype.val_injective, fun x => ⟨⟨x,Point.regular_of_isElliptic x⟩,rfl⟩⟩

theorem smooth_space [W.IsElliptic] :
    SmoothOfRelativeDimension 1 (space W).scheme.hom := by
  have := (Sch.isIso_scheme_iff _).mpr (isIso_regOpen W)
  rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1)
    (regOpen W).ι.scheme.left, Over.w]
  exact smooth_regOpen W

/-- The specialization criterion in a form not requiring the space. -/
theorem Point.regular_map_iff [IsLocalRing R] [IsLocalRing S]
    (i : R →+* S) [IsLocalHom i] {V : WeierstrassCurve S} (h : W.map i = V) (p : Point W) :
    (p.map i h).Regular ↔ p.Regular := by
  subst V
  exact regular_iff W (f := .id R) i rfl p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
