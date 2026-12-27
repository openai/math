module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub

/-!
# Plane cubic affine charts

For each `i : Plane` there is a chart `i.chart W` on `space W`,
with coordinates `i.x W`, `i.y W` in its coordinate ring `i.A W`.

* `xy`: the usual affine locus. Ring defeq mathlib CoordinateRing.
* `yx`: same locus swapping coordinates (for smoothness calculations)
* `xz`: chart Y ≠ 0, containing the point at infinity.
  Here `xz.y W` is the coordinate z.

See `Plane.xy_pt`, `Plane.xy_contains`, `Point.near`, `xz_contains`,
`Plane.coords_lift`, `Plane.lift_xy`, `Plane.xy_domain`.

These apply directly to `(grp W).space` as well (defeq).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

open Polynomial
open WeierstrassCurve.Projective

/-- Indexing the affine charts we need: `xy` (`z=1`), `yx` (`z=1`),
`xz` (`y=1`). Each is a hypersurface in the indicated coordinates. -/
inductive Plane
  | xy
  | yx
  | xz
  deriving Fintype, DecidableEq

namespace Plane

def vec (i : Plane) (x y : R) : Fin 3 → R :=
  match i with
  | .xy => ![x,y,1]
  | .yx => ![y,x,1]
  | .xz => ![x,1,y]

def index : Plane → Fin 3
  | .xy | .yx => 2
  | .xz => 1

variable (i : Plane)

@[simp] theorem vec_index (x y : R) : i.vec x y i.index = 1 := by cases i <;> rfl

theorem comp_vec (f : R →+* S) (x y : R) :
    f ∘ i.vec x y = i.vec (f x) (f y) := by
  cases i <;> simp [vec, comp_fin3]

theorem exists_vec (v : Fin 3 → R) (h : v i.index = 1) :
    ∃ x y : R, v = i.vec x y := by
  rw [← fin3_def v]
  cases i <;> simp [index] at h <;> rw [h] <;> exact ⟨_,_,rfl⟩

theorem vec_unique {p : PS.Point (Fin 3) R} {x y x' y' : R}
    (h : p.Coords (i.vec x y)) (h' : p.Coords (i.vec x' y')) :
    x = x' ∧ y = y' := by
  have e (j) := h.cross h' j i.index
  simp only [vec_index, mul_one, one_mul] at e
  cases i
  · exact ⟨e 0,e 1⟩
  · exact ⟨e 1,e 0⟩
  · exact ⟨e 0,e 2⟩

variable (W : WeierstrassCurve R)

@[instance_reducible] def poly : R[X][X] :=
  match i with
  | .xy => W.toAffine.polynomial
  | .yx =>
      C X ^ 2 + (C (C W.a₁) * X + C (C W.a₃)) * C X -
        (X ^ 3 + C (C W.a₂) * X ^ 2 + C (C W.a₄) * X + C (C W.a₆))
  | .xz =>
      X + C (C W.a₁) * C X * X + C (C W.a₃) * X ^ 2 -
        (C X ^ 3 + C (C W.a₂) * C X ^ 2 * X +
          C (C W.a₄) * C X * X ^ 2 + C (C W.a₆) * X ^ 3)

theorem eval₂_poly (g : R[X] →+* S) (y : S) :
    (i.poly W).eval₂ g y = 0 ↔
      (W.map (g.comp C)).toProjective.Equation (i.vec (g X) y) := by
  rw [equation_iff]
  cases i <;> simp [poly, vec, WeierstrassCurve.Affine.polynomial, eval₂_pow] <;> ring_nf

abbrev A := AdjoinRoot (i.poly W)
def x : i.A W := AdjoinRoot.of _ X
def y : i.A W := AdjoinRoot.root _
abbrev base : R →+* i.A W := algebraMap _ _

theorem equation :
    (W.map (i.base W)).toProjective.Equation (i.vec (i.x W) (i.y W)) :=
  (i.eval₂_poly ..).mp (AdjoinRoot.eval₂_root _)

theorem exists_lift (f : R →+* S) (u v : S)
    (h : (W.map f).toProjective.Equation (i.vec u v)) :
    ∃ g : i.A W →+* S, g.comp (i.base W) = f ∧ g (i.x W) = u ∧ g (i.y W) = v := by
  have z : (i.poly W).eval₂ (eval₂RingHom f u) v = 0 := by
    rw [eval₂_poly]
    simpa
  refine ⟨AdjoinRoot.lift _ _ z, ?_, ?_, ?_⟩
  · ext r
    change AdjoinRoot.lift _ _ z (AdjoinRoot.of _ (C r)) = _
    simp
  · simp [x]
  · simp [y]

theorem ringHom_ext {g g' : i.A W →+* S} (e : g.comp (i.base W) = g'.comp (i.base W))
    (ex : g (i.x W) = g' (i.x W)) (ey : g (i.y W) = g' (i.y W)) :
    g = g' := AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (DFunLike.congr_fun e) ex) ey

theorem span_top (u v : S) : Ideal.span (Set.range (i.vec u v)) = ⊤ :=
  Point.span_top _ _ (i.vec_index ..)

def pt : (space W).pt (i.base W) :=
  Point.mkCoords _ (span_top ..) (i.equation W)

theorem coords : (i.pt W).proj.Coords (i.vec (i.x W) (i.y W)) :=
  PS.Point.coords_mkPts _ (span_top ..)

theorem coords_map {f : R →+* S} (g : i.A W →+* S) (e : g.comp (i.base W) = f) :
    ((space W).map g e (i.pt W)).proj.Coords (i.vec (g (i.x W)) (g (i.y W))) := by
  rw [← comp_vec]
  exact (i.coords W).map g

theorem range_iff (f : R →+* S) (p : (space W).pt f) :
    p ∈ Set.range (((space W).ofPt (i.pt W)).app f) ↔ p.proj.InChart i.index := by
  constructor
  · rintro ⟨⟨g,e⟩,rfl⟩
    exact ((i.coords_map W g e).inChart_iff _).mpr (by simp)
  · intro h
    obtain ⟨u,v,k⟩ := i.exists_vec _ h.self
    have c := h.coords
    rw [k] at c
    obtain ⟨g,e,rfl,rfl⟩ := i.exists_lift W f u v (Point.valid_of_coords c)
    exact ⟨⟨g,e⟩,Point.ext ((i.coords_map W g e).unique c)⟩

@[instance_reducible] def chart : (space W).AffChart where
  S := i.A W
  a := i.base W
  pt := i.pt W
  openImmersion := by
    let U := (Sch.OpenSub.ofHom (PS.incl R i.index)).pull (embed W)
    let j := (space W).ofPt (i.pt W)
    have h {S : Type} [CommRing S] (f : R →+* S) (p : (space W).pt f) :
        p ∈ Set.range (j.app f) ↔ U.contains p :=
      (i.range_iff W f p).trans (PS.range_incl R i.index f _).symm
    let k := U.lift j (fun g => (h ..).mp ⟨g,rfl⟩)
    have hk : IsIso k.scheme.left := by
      rw [Sch.isIso_scheme_iff, Sch.isIso_iff_app]
      intro S _ f
      constructor
      · rintro ⟨g,e⟩ ⟨g',e'⟩ H
        have K : (space W).map g e (i.pt W) = (space W).map g' e' (i.pt W) :=
          congrArg Subtype.val H
        have c := i.coords_map W g e
        rw [K] at c
        obtain ⟨r,s⟩ := i.vec_unique c (i.coords_map W g' e')
        exact Subtype.ext (i.ringHom_ext W (e.trans e'.symm) r s)
      · rintro ⟨p,d⟩
        obtain ⟨g,rfl⟩ := (h ..).mpr d
        exact ⟨g,rfl⟩
    apply (Sch.prop_probe_iff (@IsOpenImmersion) _).mpr
    change IsOpenImmersion (k ≫ U.ι).scheme.left
    rw [Sch.scheme_comp, Over.comp_left]
    infer_instance

theorem chart_contains {f : R →+* S} (p : (space W).pt f) :
    (i.chart W).contains p ↔ p.proj.InChart i.index :=
  ((i.chart W).contains_iff_range _).trans (i.range_iff W f p)

theorem coords_lift {f : R →+* S} {p : (space W).pt f} (h : (i.chart W).contains p) :
    p.proj.Coords (i.vec ((i.chart W).lift h (i.x W)) ((i.chart W).lift h (i.y W))) := by
  have a := i.coords_map W _ ((i.chart W).lift_a h)
  erw [(i.chart W).map_lift h] at a
  exact a

theorem lift_xy {f : R →+* S} {p : (space W).pt f} (h : (i.chart W).contains p)
    {u v : S} (c : p.proj.Coords (i.vec u v)) :
    (i.chart W).lift h (i.x W) = u ∧ (i.chart W).lift h (i.y W) = v :=
  i.vec_unique (i.coords_lift W h) c

theorem xy_equation :
    (W.map (xy.base W)).toAffine.Equation (xy.x W) (xy.y W) :=
  (equation_some ..).mp (xy.equation W)

theorem xy_pt :
    (xy.chart W).pt = Point.affine _ _ (xy_equation W) := rfl

theorem xy_contains {f : R →+* S} (p : (space W).pt f) :
    (xy.chart W).contains p ↔ ∃ u v h, p = Point.affine u v h :=
  (xy.chart_contains W p).trans (Point.inChart_iff p)

theorem xz_contains_origin (f : R →+* S) :
    (xz.chart W).contains (f := f) (.origin _) :=
  (xz.chart_contains W _).mpr
    (((Point.coords_origin _).inChart_iff 1).mpr isUnit_one)

theorem isAtlas : Sch.IsAtlas (fun j : Plane => j.chart W) := by
  apply Sch.IsAtlas.of_exists_contains_field
  intro K _ f p
  rcases Point.cases_field p with e | e
  · rw [e]
    exact ⟨xz,xz_contains_origin W f⟩
  · exact ⟨xy,(xy_contains W p).mpr e⟩

instance : LocallyOfFinitePresentation (space W).scheme.hom := by
  apply ((isAtlas W).ringProp_iff (@LocallyOfFinitePresentation)).mpr
  intro j
  change (j.base W).FinitePresentation
  exact RingHom.finitePresentation_algebraMap.mpr (AdjoinRoot.finitePresentation _)

theorem xy_domain [IsDomain R] : IsDomain (xy.chart W).S :=
  inferInstanceAs (IsDomain W.toAffine.CoordinateRing)

/-- The derivative in the second coordinate of the chart. -/
def d : i.A W := AdjoinRoot.mk _ (derivative (i.poly W))

/-- The corresponding projective partial derivative. -/
def grad (v : Fin 3 → R) : R :=
  MvPolynomial.eval v (match i with
    | .xy => W.toProjective.polynomialY
    | .yx => W.toProjective.polynomialX
    | .xz => W.toProjective.polynomialZ)

theorem eval₂_derivative (g : R[X] →+* S) (v : S) :
    (derivative (i.poly W)).eval₂ g v =
      i.grad (W.map (g.comp C)) (i.vec (g X) v) := by
  cases i <;>
    simp only [grad, eval_polynomialY, eval_polynomialX, eval_polynomialZ] <;>
    simp [poly, WeierstrassCurve.Affine.polynomial, vec, derivative_mul, derivative_pow,
      eval₂_pow, map_ofNat] <;>
    ring

theorem map_d (f : R →+* S) (g : i.A W →+* S) (e : g.comp (i.base W) = f) :
    g (i.d W) = i.grad (W.map f) (i.vec (g (i.x W)) (g (i.y W))) := by
  subst f
  rw [d, ← AdjoinRoot.aeval_eq, aeval_def, hom_eval₂, eval₂_derivative]
  rfl

end Plane

namespace Point

variable {W : WeierstrassCurve R}

/-- Factor exhibiting the vanishing of z to order 3 at infinity. -/
def factor (W : WeierstrassCurve R) (x z : R) : R :=
  1 + W.a₁ * x + W.a₃ * z - (W.a₂ * x^2 + W.a₄ * x * z + W.a₆ * z^2)

theorem map_factor (i : R →+* S) {V : WeierstrassCurve S} (h : W.map i = V) (x z : R) :
    i (factor W x z) = factor V (i x) (i z) := by subst V; simp [factor]

@[simp] theorem factor_zero (W : WeierstrassCurve R) : factor W 0 0 = 1 := by simp [factor]

theorem equation_xz (W : WeierstrassCurve R) (x z : R) :
    W.toProjective.Equation ![x,1,z] ↔ z * factor W x z = x^3 := by
  rw [equation_iff, ← sub_eq_zero (a := z * _)]
  simp [factor]
  ring_nf

def near (x z : R) (h : z * factor W x z = x^3) : Point W :=
  mkCoords _ (span_top ![x,1,z] 1 rfl) ((equation_xz ..).mpr h)

theorem coords_near (x z : R) (h : z * factor W x z = x^3) :
    (near x z h).proj.Coords ![x,1,z] := PS.Point.coords_mkPts _ (span_top _ 1 rfl)

@[simp] theorem near_eq_near {x z u v : R} {h k} :
    near (W := W) x z h = near u v k ↔ x = u ∧ z = v := by
  constructor
  · intro e
    have a := coords_near x z h
    rw [e] at a
    exact Plane.xz.vec_unique a (coords_near u v k)
  · rintro ⟨rfl,rfl⟩; rfl

theorem near_zero (W : WeierstrassCurve R) :
    near 0 0 (by simp) = origin W := rfl

theorem map_near (i : R →+* S) {V : WeierstrassCurve S} (h : W.map i = V)
    (x z : R) (k : z * factor W x z = x^3) :
    (near x z k).map i h =
      near (i x) (i z) (by rw [← map_factor i h, ← map_mul, k, map_pow]) := by
  have c := (coords_near x z k).map i
  change PS.Point.Coords _ (i ∘ _) at c
  rw [comp_fin3,map_one] at c
  exact Point.ext (c.unique (coords_near ..))

end Point

open Plane in
theorem xz_contains (W : WeierstrassCurve R) {f : R →+* S} (p : (space W).pt f) :
    (xz.chart W).contains p ↔ ∃ x z h, p = Point.near x z h := by
  constructor
  · intro k
    have c := xz.coords_lift W k
    have h := (Point.equation_xz ..).mp (Point.valid_of_coords c)
    exact ⟨_,_,h,Point.ext (c.unique (Point.coords_near ..))⟩
  · rintro ⟨_,_,h,rfl⟩
    exact (xz.chart_contains ..).mpr
      (((Point.coords_near _ _ h).inChart_iff 1).mpr isUnit_one)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
