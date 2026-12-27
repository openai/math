module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Addition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational

/-!
# Group scheme of smooth points
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

@[expose] public section

namespace Universal

open MvPolynomial

abbrev Base := MvPolynomial (Fin 5) ℤ

def curve : WeierstrassCurve Base := ⟨X 0, X 1, X 2, X 3, X 4⟩

def classify (W : WeierstrassCurve R) : Base →+* R :=
  eval₂Hom (Int.castRingHom _) ![W.a₁,W.a₂,W.a₃,W.a₄,W.a₆]

theorem map_classify (W : WeierstrassCurve R) : curve.map (classify W) = W := by
  ext <;> simp [curve, classify]

theorem classify_map (f : Base →+* R) : classify (curve.map f) = f := by
  apply MvPolynomial.ringHom_ext
  · exact DFunLike.congr_fun (Subsingleton.elim ((classify (curve.map f)).comp C) (f.comp C))
  · intro i; fin_cases i <;> simp [curve, classify]

theorem exists_map (W : WeierstrassCurve R) : ∃ f, curve.map f = W := ⟨_,map_classify W⟩

end Universal

structure SmoothLaw where
  group {R : Type} [CommRing R] (W : WeierstrassCurve R) : AddCommGroup (SmPoint W)
  zero {R : Type} [CommRing R] (W : WeierstrassCurve R) :
    letI := group W; (0 : SmPoint W) = .origin W
  map_add {R S : Type} [CommRing R] [CommRing S]
      (W : WeierstrassCurve R) (p q : SmPoint W) (i : R →+* S) :
    letI := group W; letI := group (W.map i)
    (p + q).map i rfl = p.map i rfl + q.map i rfl
  interp_add {K : Type} [Field K] [DecidableEq K]
      (W : WeierstrassCurve K) (p q : W.toAffine.Point) :
    letI := group W
    SmPoint.interp W (p+q) = SmPoint.interp W p + SmPoint.interp W q

end

namespace Universal

/- The universal law supplied by Addition produces an absolute law by
specializing it to each curve. -/

@[instance_reducible] private def specialize (f : Base →+* R) {W : WeierstrassCurve R} (h : curve.map f = W) :
    AddCommGroup (SmPoint W) :=
  h ▸ (realization curve).group f

@[instance_reducible] private def group (W : WeierstrassCurve R) : AddCommGroup (SmPoint W) :=
  specialize _ (map_classify W)

private theorem group_map (f : Base →+* R) :
    group (curve.map f) = (realization curve).group f := by
  simp only [group, classify_map]
  rfl

private theorem build : Nonempty SmoothLaw := by
  refine ⟨group,?_,?_,?_⟩
  · intro R _ W
    obtain ⟨f,rfl⟩ := exists_map W
    rw [group_map]; rfl
  · intro R S _ _ W p q i
    obtain ⟨f,rfl⟩ := exists_map W
    rw [group_map f]
    erw [group_map (i.comp f)]
    exact ((realization curve).add.naturality i rfl (p,q)).symm
  · intro K _ _ W p q
    obtain ⟨f,rfl⟩ := exists_map W
    rw [group_map f]
    simpa only [sumRule, SmPoint.read, Equiv.symm_apply_apply] using!
      ((realization curve).hadd f (SmPoint.interp _ p,SmPoint.interp _ q)).symm

end Universal

@[expose] public section

theorem smoothLaw_exists : Nonempty SmoothLaw := Universal.build

def smoothLaw : SmoothLaw := Classical.choice smoothLaw_exists

namespace SmPoint

variable {W : WeierstrassCurve R}

instance : AddCommGroup (SmPoint W) := smoothLaw.group W

theorem zero_eq_origin : (0 : SmPoint W) = origin _ := smoothLaw.zero W

theorem map_zero (i : R →+* S) {V : WeierstrassCurve S} (h : W.map i = V) :
    (0 : SmPoint W).map i h = 0 := by
  rw [zero_eq_origin, map_origin, zero_eq_origin]

theorem map_add (p r : SmPoint W) (i : R →+* S) {V : WeierstrassCurve S} (h : W.map i = V) :
    (p+r).map i h = p.map i h + r.map i h := by
  subst V; exact smoothLaw.map_add ..

theorem interp_add [DecidableEq K] (V : WeierstrassCurve K) (p q : V.toAffine.Point) :
    interp V (p+q) = interp V p + interp V q := smoothLaw.interp_add ..

end SmPoint

variable (W : WeierstrassCurve R)

/-- The group scheme of nonsingular points. -/
@[instance_reducible] def sm : GS R where
  pt f := SmPoint (W.map f)
  group f := smoothLaw.group (W.map f)
  map i h :=
    ⟨⟨(fun x => x.map i (map_triangle W h)), SmPoint.map_zero i (map_triangle W h)⟩,
      fun _ _ => SmPoint.map_add _ _ i (map_triangle W h)⟩
  representable := (smSpace W).representable

theorem sm_bc (f : R →+* S) : (sm W).bc f = sm (W.map f) := rfl

theorem sm_space : (sm W).space = smSpace W := rfl

variable {f : R →+* S} {g : R →+* T}

theorem val_zero : (0 : (sm W).pt f).val = Point.origin _ :=
  congrArg Subtype.val SmPoint.zero_eq_origin

theorem val_map (p : (sm W).pt f) (i : S →+* T) (h : i.comp f = g) :
    ((sm W).map i h p).val = (space W).map i h p.val := rfl

def toSm [DecidableEq K] (f : R →+* K) : (W.map f).toAffine.Point ≃+ (sm W).pt f where
  toEquiv := SmPoint.interp _
  map_add' := SmPoint.interp_add _

theorem toSm_val [DecidableEq K] (f : R →+* K) (p : (W.map f).toAffine.Point) :
    (toSm W f p).val = Point.interp p := rfl

@[simp] theorem toSm_some_val [DecidableEq K] (f : R →+* K) {x y : K}
    (h : (W.map f).toAffine.Nonsingular x y) :
    (toSm W f (.some x y h)).val = .affine x y h.1 := rfl

section

variable {F : Type} [Field F] [DecidableEq K] [DecidableEq F]
  [Algebra R K] [Algebra R F]

theorem map_toSm (i : K →ₐ[R] F) (p : (W.map (algebraMap R K)).toAffine.Point) :
    (sm W).map i.toRingHom (by exact i.comp_algebraMap) (toSm W _ p) =
      toSm W (algebraMap R F) (WeierstrassCurve.Affine.Point.map
        (W' := W.toAffine) i p) :=
  map_interp W i p

end

instance : (sm W).IsSmooth where
  exists_model := ⟨(smSpace W).model, inferInstance⟩

instance : (sm W).Separated where
  exists_model := ⟨(smSpace W).model, inferInstance⟩

instance : (sm W).FiniteType where
  exists_model := ⟨(smSpace W).model, inferInstance, inferInstance⟩

instance : SmoothOfRelativeDimension 1 (sm W).space.scheme.hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (smSpace W).scheme.hom)

instance : GeometricallyIntegral (sm W).space.scheme.hom :=
  inferInstanceAs (GeometricallyIntegral (smSpace W).scheme.hom)

/-- When the discriminant is a unit, all points are regular. -/
def asSmooth [W.IsElliptic] : Point W ≃ SmPoint W where
  toFun p := ⟨p,Point.regular_of_isElliptic p⟩
  invFun := Subtype.val

/-- Law on the full cubic when elliptic. -/
def fullLaw : Law where
  group V := (asSmooth V).addCommGroup
  zero _ := congrArg Subtype.val SmPoint.zero_eq_origin
  map_add V _ p q i := congrArg Subtype.val
    (SmPoint.map_add (asSmooth V p) (asSmooth V q) i rfl)
  interp_add V _ p q := congrArg Subtype.val (SmPoint.interp_add V p q)

theorem sm_hom_of_field [IsDomain R] [IsNoetherianRing R]
    (G : GS R) [IsSeparated G.space.scheme.hom] (u : (sm W).space ⟶ G.space)
    (h : ∀ {K : Type} [Field K] (k : R →+* K) (p q : (sm W).pt k),
      (u.app k (p+q) : G.pt k) = (fun a b : G.pt k => a+b) (u.app k p) (u.app k q))
    (f : R →+* S) (p q : (sm W).pt f) :
    (u.app f (p+q) : G.pt f) = (fun a b : G.pt f => a+b) (u.app f p) (u.app f q) := by
  let X := smSpace W
  let a : X.prod X ⟶ G.space :=
    ⟨fun f x => u.app f ((fun a b : (sm W).pt f => a+b) x.1 x.2),
      fun i e x => ((congrArg (u.app _) (SmPoint.map_add x.1 x.2 i (map_triangle W e))).symm.trans
        (u.naturality i e _))⟩
  let b : X.prod X ⟶ G.space :=
    ⟨fun f x => (fun a b : G.pt f => a+b) (u.app f x.1) (u.app f x.2),
      fun i e x => (congrArg₂ (fun (a b : G.pt _) => a+b)
        (u.naturality i e x.1) (u.naturality i e x.2)).trans
        (map_add (G.map i e) _ _).symm⟩
  have := prod_smooth (X := X) (Y := X)
  have := prod_geom (X := X) (Y := X)
  have := domain_total (X.prod X)
  have z : a = b := Sch.hom_ext_eta (h _ _ _)
  exact congr($(z).app f (p,q))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
