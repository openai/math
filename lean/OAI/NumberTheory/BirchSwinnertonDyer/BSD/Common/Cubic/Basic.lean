module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Group

/-!
# The smooth cubic group scheme

API:

* `grp W` group scheme, underlying `space W`.
* `ec W` elliptic curve
* `aff W f x y h` point in affine part
* `ofPt W f` mathlib points as field points, additive equiv

All commute with strict base-change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

theorem law_exists : Nonempty Law := by
  exact ⟨fullLaw⟩

theorem space_good (W : WeierstrassCurve R) [W.IsElliptic] :
    SmoothOfRelativeDimension 1 (space W).scheme.hom ∧
    GeometricallyIntegral (space W).scheme.hom := by
  exact ⟨smooth_space W, inferInstance⟩

def law : Law := Classical.choice law_exists

namespace Point

variable {W : WeierstrassCurve R} [W.IsElliptic]

instance : AddCommGroup (Point W) := law.group W

theorem zero_eq_origin : (0 : Point W) = origin _ := law.zero W

theorem map_zero (i : R →+* S) {V : WeierstrassCurve S} [V.IsElliptic] (h : W.map i = V) :
    (0 : Point W).map i h = 0 := by
  rw [zero_eq_origin, map_origin, zero_eq_origin]

theorem map_add (p r : Point W) (i : R →+* S)
    {V : WeierstrassCurve S} [V.IsElliptic] (h : W.map i = V) :
    (p+r).map i h = p.map i h + r.map i h := by
  subst V; exact law.map_add ..

end Point

variable (W : WeierstrassCurve R) [W.IsElliptic]

/-- The smooth cubic as a group scheme. -/
@[instance_reducible] def grp : GS R where
  pt f := Point (W.map f)
  group f := law.group (W.map f)
  map i h :=
    ⟨⟨(fun x => x.map i (map_triangle W h)), Point.map_zero i (map_triangle W h)⟩,
      fun _ _ => Point.map_add _ _ i (map_triangle W h)⟩
  representable := (space W).representable

theorem grp_bc (f : R →+* S) : (grp W).bc f = grp (W.map f) := rfl

theorem grp_space : (grp W).space = space W := rfl

def aff (f : R →+* S) (x y : S) (h : (W.map f).toAffine.Equation x y) :
    (grp W).pt f := Point.affine x y h

variable {f : R →+* S} {g : R →+* T}

@[simp] theorem aff_eq_aff {x y x' y' : S} {h : (W.map f).toAffine.Equation x y}
    {h' : (W.map f).toAffine.Equation x' y'} :
    aff W f x y h = aff W f x' y' h' ↔ x = x' ∧ y = y' :=
  Point.affine_eq_affine

@[simp] theorem aff_ne_zero [Nontrivial S] (x y : S) (h : (W.map f).toAffine.Equation x y) :
    aff W f x y h ≠ 0 := by
  change Point.affine x y h ≠ (0 : Point (W.map f))
  rw [Point.zero_eq_origin]
  exact Point.affine_ne_origin _ _ h

@[simp] theorem map_aff (i : S →+* T) (e : i.comp f = g)
    (x y : S) (h : (W.map f).toAffine.Equation x y) :
    (grp W).map i e (aff W f x y h) =
      aff W g (i x) (i y) (by subst g; exact h.map i) :=
  Point.map_affine i (map_triangle W e) x y h

section FieldPoints
variable [DecidableEq K] (fK : R →+* K)

/-- Field points as mathlib points, compatibly with addition. -/
def ofPt : (W.map fK).toAffine.Point ≃+ (grp W).pt fK where
  toEquiv := Equiv.ofBijective Point.interp Point.interp_bijective
  map_add' := law.interp_add _

@[simp] theorem ofPt_some {x y : K} (h : (W.map fK).toAffine.Nonsingular x y) :
    ofPt W fK (.some x y h) = aff W fK x y h.1 := rfl

@[simp] theorem ofPt_mk {x y : K} (h : (W.map fK).toAffine.Equation x y) :
    ofPt W fK (.mk h) = aff W fK x y h := rfl

@[simp] theorem ofPt_symm_aff {x y : K} (h : (W.map fK).toAffine.Equation x y) :
    (ofPt W fK).symm (aff W fK x y h) = .mk h :=
  (ofPt W fK).symm_apply_apply (.mk h)

end FieldPoints

theorem aff_or_zero (f : R →+* K) (p : (grp W).pt f) :
    (∃ x y h, p = aff W f x y h) ∨ p = 0 := by
  rcases (p : Point (W.map f)).cases_field with e | h
  · exact Or.inr (e.trans Point.zero_eq_origin.symm)
  · exact Or.inl h

instance isAV (V : WeierstrassCurve K) [V.IsElliptic] : (grp V).IsAV where
  exists_model :=
    have := (space_good V).1
    ⟨(space V).model, SmoothOfRelativeDimension.smooth 1 _, inferInstance,
      (space_good V).2⟩

@[simp] theorem dim (V : WeierstrassCurve K) [V.IsElliptic] :
    (grp V).dim = 1 := by
  have : Nonempty (space V).scheme.left :=
    ⟨(space V).support (0 : (grp V).pts K)⟩
  have := (space_good V).1
  exact (space V).dim_eq 1

/-- The elliptic curve associated to a nonsingular Weierstrass equation. -/
@[instance_reducible] def ec (V : WeierstrassCurve K) [V.IsElliptic] : EC K where
  toGS := grp V
  isAV := inferInstance
  dim_eq_one := dim V

section Algebra

variable {F : Type} [Field F] [DecidableEq K] [DecidableEq F]
  [Algebra R K] [Algebra R F]

theorem map_ofPt (i : K →ₐ[R] F) (p : (W.map (algebraMap R K)).toAffine.Point) :
    (grp W).map i.toRingHom (by exact i.comp_algebraMap) (ofPt W _ p) =
      ofPt W (algebraMap R F) (WeierstrassCurve.Affine.Point.map
        (W' := W.toAffine) i p) := by
  cases p with
  | zero =>
    change (grp W).map _ _ (ofPt W _ 0) = ofPt W _ 0
    simp
  | some x y h =>
    rw [ofPt_some, map_aff]
    rfl

end Algebra

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
