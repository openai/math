module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Compat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts

/-!
# Two charts on the smooth-point group of a Weierstrass equation

Coordinates `xc`, `yc` on `Aff`; parameter `t` on `Near`, cutting out O. The latter
chart lies in the plane Y ≠ 0 with coordinates [-t:1:z], further restricted
to make `factor` a unit; the basic identity z factor = (-t)³ ensures in
particular x t² = factor on the overlap. These definitions work over a
general ring and are functorial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K]
variable {W : WeierstrassCurve R} {a : R →+* S} {b : R →+* T} {k : R →+* K}

variable {p q : (sm W).pt a} {x y : S}

def XY (p : (sm W).pt a) (x y : S) : Prop :=
  ∃ h, p.val = Point.affine x y h

def Aff (p : (sm W).pt a) : Prop :=
  ∃ x y, XY p x y

lemma XY.equation (h : XY p x y) : (W.map a).toAffine.Equation x y := h.choose

lemma XY.aff (h : XY p x y) : Aff p := ⟨_,_,h⟩

lemma XY.unique (h : XY p x y) (k : XY q x y) : p = q :=
  SmPoint.ext (h.choose_spec.trans k.choose_spec.symm)

lemma XY.inj {x' y' : S} (h : XY p x y) (k : XY p x' y') : x = x' ∧ y = y' :=
  Point.affine_eq_affine.mp (h.choose_spec.symm.trans k.choose_spec)

lemma XY.map (h : XY p x y) (i : S →+* T) (e : i.comp a = b) :
    XY ((sm W).map i e p) (i x) (i y) := by
  unfold XY
  rw [val_map, h.choose_spec]
  exact ⟨_,Point.map_affine i (map_triangle W e) ..⟩

open Classical in
def coords (p : (sm W).pt a) : S × S :=
  if h : Aff p then (h.choose, h.choose_spec.choose) else 0

def xc (p : (sm W).pt a) := (coords p).1
def yc (p : (sm W).pt a) := (coords p).2

lemma Aff.xy (h : Aff p) : XY p (xc p) (yc p) := by
  unfold xc yc coords
  rw [_root_.dite_eq_left h]; exact h.choose_spec.choose_spec

lemma XY.x_eq (h : XY p x y) : xc p = x := (h.aff.xy.inj h).1
lemma XY.y_eq (h : XY p x y) : yc p = y := (h.aff.xy.inj h).2

lemma Aff.map (h : Aff p) (i : S →+* T) (e : i.comp a = b) :
    Aff ((sm W).map i e p) :=
  (h.xy.map i e).aff

lemma Aff.map_x (h : Aff p) (i : S →+* T) (e : i.comp a = b) :
    i (xc p) = xc ((sm W).map i e p) := (h.xy.map i e).x_eq.symm

lemma Aff.map_y (h : Aff p) (i : S →+* T) (e : i.comp a = b) :
    i (yc p) = yc ((sm W).map i e p) := (h.xy.map i e).y_eq.symm

lemma definesChart {P : Sch.PtPred (sm W).space} (c : (space W).AffChart)
    (h : ∀ {S : Type} [CommRing S] {a : R →+* S} (p : (sm W).pt a),
      P p ↔ c.contains p.val) :
    Sch.DefinesOpen P := by
  let U := (Sch.OpenSub.ofOpens c.opens).pull (incl W)
  exact ⟨U.opens, fun p => (h p).trans (U.contains_iff p)⟩

def affOpen (W : WeierstrassCurve R) : (sm W).space.OpenSub :=
  ⟨fun p => Aff p, definesChart (Plane.xy.chart W) fun p => (Plane.xy_contains W p.val).symm⟩

lemma aff_of_residue [IsLocalRing S] [IsLocalRing T]
    (i : S →+* T) [IsLocalHom i] (e : i.comp a = b) :
    Aff ((sm W).map i e p) → Aff p :=
  ((affOpen W).contains_map_local_iff p i e).mp

lemma aff_of_field (h : ∀ {K : Type} [Field K] (i : S →+* K),
    Aff ((sm W).map (g := i.comp a) i rfl p)) : Aff p :=
  ((affOpen W).testedByFields p).mpr h

lemma Aff.ne [Nontrivial S] (h : Aff p) : p ≠ 0 := by
  rintro rfl
  exact Point.affine_ne_origin _ _ _ (h.xy.choose_spec.symm.trans (val_zero W))

@[simp] lemma aff_iff {p : (sm W).pt k} : Aff p ↔ p ≠ 0 := by
  refine ⟨Aff.ne, fun hp => ?_⟩
  exact (Point.cases_field p.val).resolve_left
    (fun h => hp (SmPoint.ext (h.trans (val_zero W).symm)))

lemma Aff.neg (h : Aff p) : Aff (-p) := by
  apply aff_of_field
  intro Kl _ i
  rw [map_neg, aff_iff, neg_ne_zero, ← aff_iff]
  exact h.map _ _

lemma XY.ns {p : (sm W).pt k} {x y} (h : XY p x y) :
    (W.map k).toAffine.Nonsingular x y := by
  have r : p.val.Regular := p.property
  rw [h.choose_spec] at r
  exact (Point.regular_affine _).mp r

lemma xy_toSm [DecidableEq K] {x y} (h : (W.map k).toAffine.Nonsingular x y) :
    XY (toSm W k (.some x y h)) x y := ⟨h.1,rfl⟩

lemma XY.toSm_eq [DecidableEq K] {p : (sm W).pt k} {x y} (h : XY p x y) :
    toSm W k (.some x y h.ns) = p := (xy_toSm _).unique h

lemma exists_xy (h : (W.map a).toAffine.Equation x y)
    (ns : ∀ {K : Type} [Field K] (i : S →+* K),
      (W.map (i.comp a)).toAffine.Nonsingular (i x) (i y)) :
    ∃ p : (sm W).pt a, XY p x y := by
  refine ⟨⟨.affine x y h, ?_⟩, h,rfl⟩
  refine Point.regular_of_field ?_
  intro K _ i
  rw [Point.map_affine, Point.regular_affine]
  exact ns i

variable {z : S}

def XZ (p : (sm W).pt a) (x z : S) : Prop :=
  IsUnit (Point.factor (W.map a) x z) ∧ ∃ h, p.val = Point.near x z h

def Near (p : (sm W).pt a) : Prop := ∃ x z, XZ p x z

lemma XZ.near (h : XZ p x z) : Near p := ⟨_,_,h⟩

lemma XZ.inj {x' z'} (h : XZ p x z) (k : XZ p x' z') : x = x' ∧ z = z' :=
  Point.near_eq_near.mp (h.2.choose_spec.symm.trans k.2.choose_spec)

lemma XZ.map (h : XZ p x z) (i : S →+* T) (e : i.comp a = b) :
    XZ ((sm W).map i e p) (i x) (i z) := by
  constructor
  · rw [← Point.map_factor i (map_triangle W e)]
    exact h.1.map i
  rw [val_map, h.2.choose_spec]
  exact ⟨_, Point.map_near i (map_triangle W e) ..⟩

lemma xz_zero : XZ (0 : (sm W).pt a) 0 0 := ⟨by simp, _, (val_zero W).trans
  (Point.near_zero _).symm⟩

@[simp] lemma near_zero : Near (0 : (sm W).pt a) := xz_zero.near

open Classical in
def ncoords (p : (sm W).pt a) : S × S :=
  if h : Near p then (h.choose, h.choose_spec.choose) else 0

def t (p : (sm W).pt a) := -(ncoords p).1
def zc (p : (sm W).pt a) := (ncoords p).2
def factor (p : (sm W).pt a) := Point.factor (W.map a) (-t p) (zc p)

lemma Near.xz (h : Near p) : XZ p (-t p) (zc p) := by
  unfold t zc ncoords
  rw [_root_.dite_eq_left h, neg_neg]; exact h.choose_spec.choose_spec

lemma Near.factor_unit (h : Near p) : IsUnit (factor p) := h.xz.1

lemma Near.factor_eq (h : Near p) : zc p * factor p = (-t p)^3 := h.xz.2.choose

lemma XZ.t_eq (h : XZ p x z) : t p = -x := neg_eq_iff_eq_neg.mp (h.near.xz.inj h).1
lemma XZ.z_eq (h : XZ p x z) : zc p = z := (h.near.xz.inj h).2

lemma Near.map (h : Near p) (i : S →+* T) (e : i.comp a = b) :
    Near ((sm W).map i e p) :=
  (h.xz.map i e).near

lemma Near.map_t (h : Near p) (i : S →+* T) (e : i.comp a = b) :
    i (t p) = t ((sm W).map i e p) := by rw [(h.xz.map i e).t_eq, map_neg, neg_neg]

lemma Near.map_factor (h : Near p) (i : S →+* T) (e : i.comp a = b) :
    i (factor p) = factor ((sm W).map i e p) := by
  unfold factor
  rw [Point.map_factor i (map_triangle W e), map_neg, h.map_t i e, (h.xz.map i e).z_eq]

@[simp] lemma t_zero : t (0 : (sm W).pt a) = 0 := by rw [xz_zero.t_eq, neg_zero]
@[simp] lemma factor_zero : factor (0 : (sm W).pt a) = 1 := by simp [factor, xz_zero.z_eq]

lemma Near.t_zero_iff (h : Near p) : t p = 0 ↔ p = 0 := by
  refine ⟨fun ht => ?_, by rintro rfl; exact t_zero⟩
  have hz : zc p = 0 := h.factor_unit.mul_right_cancel (by rw [h.factor_eq, ht]; simp)
  have k := h.xz
  rw [ht, neg_zero, hz] at k
  exact SmPoint.ext (k.2.choose_spec.trans xz_zero.2.choose_spec.symm)

lemma XY.proj (h : XY p x y) : p.val.proj.Coords ![x,y,1] := by
  rw [h.choose_spec]
  exact Point.coords_affine ..

lemma XZ.proj (h : XZ p x z) : p.val.proj.Coords ![x,1,z] := by
  rw [h.2.choose_spec]
  exact Point.coords_near ..

lemma overlap_z (h : Near p) (g : Aff p) :
    zc p * xc p = -t p ∧ zc p * yc p = 1 := by
  constructor
  · simpa using h.xz.proj.cross g.xy.proj 2 0
  · exact h.xz.proj.cross g.xy.proj 2 1 |>.trans (one_mul 1)

lemma Near.overlap (h : Near p) (g : Aff p) : xc p * t p ^ 2 = factor p := by
  obtain ⟨e,u⟩ := overlap_z h g
  apply (IsUnit.of_mul_eq_one _ u).mul_left_cancel
  rw [← mul_assoc, e, h.factor_eq]
  ring

lemma Near.unit (h : Near p) (g : Aff p) : IsUnit (t p) := by
  have u := h.factor_unit
  rw [← h.overlap g, sq, ← mul_assoc] at u
  exact (IsUnit.mul_iff.mp u).2

open Plane in
def fstar (W : WeierstrassCurve R) : (xz.chart W).S :=
  Point.factor (W.map (xz.chart W).a) (xz.x W) (xz.y W)

open Plane in
lemma near_iff_chart :
    Near p ↔ ((xz.chart W).away (fstar W)).contains p.val := by
  let c := xz.chart W
  change Near p ↔ (c.away _).contains _
  by_cases h : c.contains p.val
  · obtain ⟨x,z,m,e⟩ := (xz_contains ..).mp h
    have hproj : p.val.proj.Coords ![x,1,z] := by rw [e]; exact Point.coords_near ..
    rw [c.contains_away_iff (fstar W) h]
    have val : c.lift h (fstar W) = Point.factor (W.map a) x z := by
      obtain ⟨ex,ez⟩ := xz.lift_xy W h hproj
      unfold fstar
      rw [Point.map_factor _ (map_triangle W (c.lift_a h))]
      rw [ex,ez]
    rw [val]
    constructor
    · rintro ⟨x',z',k⟩
      obtain ⟨rfl,rfl⟩ := xz.vec_unique k.proj hproj
      exact k.1
    · exact fun u => ⟨_,_,u,_,e⟩
  · refine iff_of_false ?_ (fun k => h (Sch.AffChart.contains_mono (c.away_le _) k))
    rintro ⟨_,_,_,_,e⟩
    exact h ((xz_contains ..).mpr ⟨_,_,_,e⟩)

def nearOpen (W : WeierstrassCurve R) : (sm W).space.OpenSub :=
  ⟨fun p => Near p, definesChart _ fun _ => near_iff_chart⟩

lemma near_of_residue [IsLocalRing S] [IsLocalRing T]
    (i : S →+* T) [IsLocalHom i] (e : i.comp a = b) :
    Near ((sm W).map i e p) → Near p :=
  ((nearOpen W).contains_map_local_iff p i e).mp

lemma near_of_field (h : ∀ {K : Type} [Field K] (i : S →+* K),
    Near ((sm W).map (g := i.comp a) i rfl p)) : Near p :=
  ((nearOpen W).testedByFields p).mpr h

lemma XY.neg_field {p : (sm W).pt k} {x y} (h : XY p x y) :
    XY (-p) x ((W.map k).toAffine.negY x y) := by
  classical
  rw [← h.toSm_eq, ← map_neg, WeierstrassCurve.Affine.Point.neg_some]
  exact xy_toSm _

lemma XY.neg [IsDomain S] (h : XY p x y) :
    XY (-p) x ((W.map a).toAffine.negY x y) := by
  let i := algebraMap S (FractionRing S)
  have hi : Function.Injective i := IsFractionRing.injective ..
  have ex := h.aff.neg.xy
  have e := ex.map i (rfl : i.comp a = _)
  rw [map_neg] at e
  obtain ⟨u,v⟩ := e.inj (h.map i rfl).neg_field
  rw [hi u, hi (v.trans (WeierstrassCurve.Affine.map_negY
    (W' := (W.map a).toAffine) i x y))] at ex
  exact ex

lemma XY.overlap {p : (sm W).pt k} {x y}
    (h : XY p x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    Near p ∧ t p = -x/y := by
  have c : (Plane.xz.chart W).contains p.val :=
    (Plane.xz.chart_contains ..).mpr ((h.proj.inChart_iff 1).mpr (isUnit_iff_ne_zero.mpr hy))
  obtain ⟨u,z,m,e⟩ := (xz_contains ..).mp c
  have g : p.val.proj.Coords ![u,1,z] := by rw [e]; exact Point.coords_near ..
  have ux : u * y = x := by simpa using g.cross h.proj 0 1
  have un : u ≠ 0 := by rintro rfl; apply hx; rw [← ux,zero_mul]
  have hz : XZ p u z :=
    ⟨isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [m]; exact pow_ne_zero _ un)), _, e⟩
  exact ⟨hz.near, (eq_div_iff hy).mpr (by rw [hz.t_eq, neg_mul, ux])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
