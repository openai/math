module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Space
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Properties and universal bundle on projective space
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open AlgebraicGeometry CategoryTheory
variable {R S T ι : Type} [CommRing R] [CommRing S] [CommRing T]
variable {f : R →+* S} {g : R →+* T}

namespace PS

@[instance_reducible]
def hyperplane (R : Type) [CommRing R] (ι : Type) : LineBundle (PS R ι) where
  fiber x := Point.line x
  map _ _ e := (Point.map_eq_iff.mp e).trans
  map_id x a := by
    change Point ι _ at x
    induction a using x.ind with
    | coord i => simp
    | zero => simp
    | add _ _ a b => rw [map_add, a, b]
    | smul _ _ a => rw [LineMod.Trans.map_smul, a, RingHom.id_apply]
  map_map {_ _ _} _ _ _ {_ _ _} {x _ _} _ _ _ _ _ _ a := by
    change Point ι _ at x
    induction a using x.ind with
    | coord i => simp
    | zero => simp
    | add _ _ a b => rw [map_add, map_add, map_add, a, b]
    | smul _ _ a =>
      rw [LineMod.Trans.map_smul, LineMod.Trans.map_smul, LineMod.Trans.map_smul, a]; rfl

def coord (R : Type) [CommRing R] (i : ι) : (hyperplane R ι).Section where
  app x := Point.coord x i
  naturality _ _ e := (Point.map_eq_iff.mp e).trans_coord i

@[simp] theorem coord_app (i : ι) (x : (PS R ι).pt f) :
    (coord R i).app x = Point.coord x i := rfl

theorem generated (R : Type) [CommRing R] (ι : Type) :
    LineBundle.Generated (coord R (ι := ι)) := fun x => Point.span x

theorem spansAt (i : ι) (x : (PS R ι).pt f) :
    (coord R i).SpansAt x ↔ Point.InChart x i := Iff.rfl

theorem coords_total (u : (hyperplane R ι).Total f) :
    Point.Coords u.point (fun i => u.coord (coord R i)) :=
  Point.coords_frame _ u.frame

end PS

namespace LineBundle

variable {X : Sch R} {L : LineBundle X}

theorem Generated.total_ext {s : ι → L.Section} (h : Generated s)
    {u v : L.Total f} (e : u.point = v.point)
    (c : ∀ i, u.coord (s i) = v.coord (s i)) : u = v := by
  obtain ⟨x,a⟩ := u
  obtain ⟨y,b⟩ := v
  change x = y at e
  subst y
  have k : a.coord.toLinearMap = b.coord.toLinearMap := by
    apply LinearMap.ext_on (h x)
    rintro _ ⟨i,rfl⟩
    exact c i
  refine congrArg (TotalRaw.mk x) (LineMod.Frame.ext (a.coord.injective ?_))
  simpa using (DFunLike.congr_fun k b.val).symm

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.total_ext
    {u v : (PS.hyperplane R ι).Total f}
    (c : ∀ i, u.coord (PS.coord R i) = v.coord (PS.coord R i)) : u = v :=
  Generated.total_ext (PS.generated R ι) ((PS.coords_total u).unique (by simp_rw [c]; exact PS.coords_total v)) c

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.presents (R : Type) [CommRing R] (ι : Type) :
    Presents (PS.coord R (ι := ι)) ∅ where
  generated := PS.generated R ι
  vanishes _ _ h := h.elim
  lift v h _ := by
    have a := PS.Point.coords_mkPts v h
    exact ⟨⟨_, a.frame⟩, funext a.frame_coord,
      fun w e => PS.total_ext (fun i => (congrFun e i).trans (a.frame_coord i).symm)⟩

namespace Generated
variable {s : ι → L.Section} (h : Generated s)
include h

def toPS : X ⟶ PS R ι where
  app _ x := PS.Point.of _ _ (h x)
  naturality k hk x :=
    (PS.Point.map_eq_iff.mpr (PS.Point.maps_of_rep
      (PS.Point.rep_of _ _ (h x))
      (PS.Point.rep_of _ _ (h _)) (L.map k hk rfl).linear
      (fun i => (s i).naturality k hk rfl))).symm

theorem rep (x : X.pt f) :
    PS.Point.Rep (h.toPS.app _ x) (L.fiber x) (fun i => (s i).app x) :=
  PS.Point.rep_of _ _ (h x)

theorem coords_toPS (u : L.Total f) :
    PS.Point.Coords (h.toPS.app _ u.point) (fun i => u.coord (s i)) :=
  ⟨(h.rep _).equiv.trans u.frame.coord,
    fun i => congrArg u.frame.coord ((h.rep u.point).equiv_coord i)⟩

theorem inChart_iff (x : X.pt f) (i : ι) :
    PS.Point.InChart (h.toPS.app _ x) i ↔ (s i).SpansAt x := by
  constructor
  · intro a
    rw [Section.SpansAt, ← (h.rep x).equiv_coord]
    exact LineMod.Generates.map a (LineMod.Trans.ofEquiv (h.rep x).equiv)
  · intro a
    have b := LineMod.Generates.map a (LineMod.Trans.ofEquiv (h.rep x).equiv.symm)
    change LineMod.Generates ((h.rep x).equiv.symm _) at b
    rw [← (h.rep x).equiv_coord, LinearEquiv.symm_apply_apply] at b
    exact b

def iso : Iso ((PS.hyperplane R ι).pull h.toPS) L where
  app x := (h.rep x).equiv
  naturality {_ _} _ _ {_ _} {x y} k hk e a := by
    let p : PS.Point ι _ := h.toPS.app _ x
    let m := PS.Point.map_eq_iff.mp (point_naturality h.toPS e)
    change _ = (h.rep y).equiv (m.trans a)
    induction a using p.ind with
    | coord i =>
      erw [(h.rep x).equiv_coord i, m.trans_coord i, (h.rep y).equiv_coord i]
      exact (s i).naturality k hk e
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b]
    | smul _ _ a => simp only [LineMod.Trans.map_smul, map_smul, a]

theorem iso_coord (i : ι) :
    h.iso.sections ((PS.coord R i).pull h.toPS) = s i :=
  Section.ext (fun x => (h.rep x).equiv_coord i)

theorem toPS_bc (f : R →+* S) :
    toPS (h.bc f) = h.toPS.bc f := rfl

theorem toPS_pull {Y : Sch R} (g : Y ⟶ X) :
    toPS (h.pull g) = g ≫ h.toPS := rfl

omit h in
theorem toPS_coord (R : Type) [CommRing R] (ι : Type) :
    toPS (PS.generated R ι) = 𝟙 _ := by
  ext S _ f x : 1
  exact (rep (PS.generated R ι) x).unique (PS.Point.rep_coord x)

end Generated
end LineBundle

namespace PS

variable [Finite ι]

theorem valuation (K : Type) [Field K] [IsDomain R] [ValuationRing R]
    [Algebra R K] [IsFractionRing R K] :
    Function.Bijective (fun x : Point ι R => x.map (algebraMap R K)) := by
  have hinj := IsFractionRing.injective R K
  refine ⟨fun x y e => Point.eq_of_detection x y (fun a h =>
    hinj ((h _ e).trans (map_zero _).symm)), ?_⟩
  intro x
  obtain ⟨j,hj⟩ := x.exists_inChart
  let := Fintype.ofFinite ι
  let v := ValuationRing.valuation R K
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => v (hj.normed i)) ⟨j,Finset.mem_univ _⟩
  have hne : hj.normed i ≠ 0 := fun e => by
    simpa [e] using hi j (Finset.mem_univ _)
  have hi' := (hj.coords.inChart_iff i).mpr (isUnit_iff_ne_zero.mpr hne)
  have h (k : ι) : ∃ c : R, algebraMap R K c = hi'.normed k := by
    obtain ⟨c,hc⟩ := hi k (Finset.mem_univ _)
    refine ⟨c, mul_left_cancel₀ hne ?_⟩
    rw [hj.coords.cross hi'.coords i k, hi'.self, mul_one, mul_comm, ← Algebra.smul_def]
    exact hc
  choose c hc using h
  obtain ⟨y,hy⟩ := ChartPt.exists_z c (i := i) (hinj (by simp [hc]))
  refine ⟨y.val, (y.coords.map _).unique ?_⟩
  simp_rw [hy, hc]
  exact hi'.coords

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.valuativeCriterion (X : Sch R)
    (h : ∀ {A K : Type} [CommRing A] [Field K] [IsDomain A] [ValuationRing A]
      [Algebra A K] [IsFractionRing A K] (f : R →+* A),
      Function.Bijective (X.map (f := f) (algebraMap A K) rfl)) :
    ValuativeCriterion X.scheme.hom := by
  intro D
  let k := algebraMap D.R D.K
  let f := spPreimage D.i₂
  have hf : spMap f = D.i₂ := spMap_spPreimage _
  have e : D.i₁ ≫ X.scheme.hom = spMap (k.comp f) := by
    rw [spMap_comp, hf]
    exact D.commSq.w
  obtain ⟨y,hy⟩ := X.exists_probe_of_over _ e
  obtain ⟨x,rfl⟩ := (h (K := D.K) f).2 y
  let d : D.commSq.LiftStruct := ⟨X.probe x, (X.probe_map ..).symm.trans hy,
    (X.probe_over _).trans hf⟩
  refine ⟨⟨⟨d⟩,fun b => ?_⟩⟩
  obtain ⟨z,hz⟩ := X.exists_probe_of_over _ (b.fac_right.trans hf.symm)
  have : z = x := (h (K := D.K) f).1 (X.probe_injective (by
    rw [hy, X.probe_map, hz]
    exact b.fac_left))
  subst z
  exact CommSq.LiftStruct.ext hz.symm

variable (R ι)

open MvPolynomial in
theorem polynomial_smooth :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (MvPolynomial ι R) := by
  let P : Algebra.SubmersivePresentation R (MvPolynomial ι R) ι Empty := {
    val := X
    σ' := id
    aeval_val_σ' := by simp
    algebra := Algebra.id _
    algebraMap_eq := by ext <;> simp
    relation := Empty.elim
    span_range_relation_eq_ker := by
      rw [Set.range_eq_empty, Ideal.span_empty]
      change ⊥ = RingHom.ker (RingHom.id (MvPolynomial ι R))
      exact Ideal.ext (fun _ => Iff.rfl)
    map := Empty.elim
    map_inj := fun {_} => by contradiction
    jacobian_isUnit := by
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty]
      simp
  }
  exact P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

theorem smoothOfRelativeDimension :
    SmoothOfRelativeDimension (Nat.card ι - 1) (PS R ι).scheme.hom := by
  refine ((isAtlas R ι).ringProp_iff (@SmoothOfRelativeDimension _)).mpr (fun i => ?_)
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  change RingHom.IsStandardSmoothOfRelativeDimension _ (algebraMap R (Ring R i))
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  convert polynomial_smooth R {j // j ≠ i}
  let := Fintype.ofFinite ι
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype_compl]

instance : Smooth (PS R ι).scheme.hom := by
  have := smoothOfRelativeDimension R ι
  exact SmoothOfRelativeDimension.smooth (Nat.card ι - 1) _

private theorem proper_int : IsProper (PS ℤ ι).scheme.hom := by
  have : QuasiCompact (PS ℤ ι).scheme.hom := by
    rw [quasiCompact_iff_compactSpace]
    constructor
    rw [show Set.univ = ⋃ i : ι, ((aff ℤ i).opens : Set _) from
      Set.univ_subset_iff.mp (fun p _ => Set.mem_iUnion.mpr (isAtlas ℤ ι p)) |>.symm]
    exact isCompact_iUnion fun i => (aff ℤ i).isAffineOpen.isCompact
  have := LocallyOfFiniteType.isLocallyNoetherian (PS ℤ ι).scheme.hom
  exact IsProper.of_valuativeCriterion _
    (Sch.valuativeCriterion _ (by intros; exact valuation _))

instance : IsProper (PS R ι).scheme.hom :=
  MorphismProperty.of_isPullback (P := @IsProper)
    ((PS ℤ ι).isPullback_bc (Int.castRingHom R)) (proper_int ι)

variable (K : Type) [Field K] [Nonempty ι]

omit [Finite ι] in
theorem integral : AlgebraicGeometry.IsIntegral (PS K ι).scheme.left := by
  have : AlgebraicGeometry.IsReduced (PS K ι).scheme.left := by
    rw [IsReduced.iff_of_openCover _ (isAtlas K ι).cover]
    intro i
    change AlgebraicGeometry.IsReduced (Spec (.of (Ring K i)))
    infer_instance
  have hi (i : ι) : IsPreirreducible ((aff K i).opens : Set (PS K ι).scheme.left) := by
    let g := (PS K ι).probe (aff K i).pt
    change IsPreirreducible (Set.range g)
    rw [← Set.image_univ]
    apply IsPreirreducible.image _ _ g.continuous.continuousOn
    exact (preirreducibleSpace_iff (Spec (.of (Ring K i)))).mp inferInstance
  obtain ⟨i⟩ := ‹Nonempty ι›
  let a := ChartPt.of (fun _ => (1 : K)) (i := i) rfl
  let p := (PS K ι).support (f := .id K) a.val
  have hp (j : ι) : p ∈ (aff K j).opens :=
    ((aff K j).contains_iff _).mp ((aff_contains ..).mpr
      ((a.coords.inChart_iff _).mpr (by simp [a])))
  have : IrreducibleSpace (PS K ι).scheme.left := by
    rw [irreducibleSpace_def]
    refine ⟨⟨p, trivial⟩, ?_⟩
    rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
    obtain ⟨j,hj⟩ := isAtlas K ι x
    obtain ⟨k,hk⟩ := isAtlas K ι y
    obtain ⟨z, -, hu', hk'⟩ := hi j u _ hu (aff K k).opens.isOpen
      ⟨x,hj,hx⟩ ⟨p,hp j,hp k⟩
    obtain ⟨w, -, h⟩ := hi k u v hu hv ⟨z,hk',hu'⟩ ⟨y,hk,hy⟩
    exact ⟨w,trivial,h⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

omit [Finite ι] in
instance instGeom : GeometricallyIntegral (PS R ι).scheme.hom := by
  constructor
  have : ObjectProperty.IsClosedUnderIsomorphisms AlgebraicGeometry.IsIntegral.{0} :=
    ⟨fun e h => AlgebraicGeometry.IsIntegral.of_isIso e.hom⟩
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  exact ObjectProperty.prop_of_iso _
    ((PS R ι).isPullback_bc (algebraMap R K)).isoPullback (integral ι K)

end PS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
