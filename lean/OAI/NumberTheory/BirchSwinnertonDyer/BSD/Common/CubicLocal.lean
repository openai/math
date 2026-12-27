module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Integral
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Extension of addition on local points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

namespace SmPoint

variable {W : WeierstrassCurve R}

abbrev Coords (p : SmPoint W) (v : Fin 3 → R) := p.val.proj.Coords v

theorem coords_ext {p q : SmPoint W} {v : Fin 3 → R}
    (h : p.Coords v) (k : q.Coords v) : p = q :=
  ext (Point.ext (h.unique k))

open WeierstrassCurve.Projective

theorem map_coords {p : SmPoint W} {v} (h : p.Coords v) (i : R →+* S)
    {V : WeierstrassCurve S} (e : W.map i = V) :
    (p.map i e).Coords (i ∘ v) := h.map i

section

variable {V : WeierstrassCurve K} {p q : SmPoint V} {x y : Fin 3 → K}

theorem nonsing (h : p.Coords x) : V.toProjective.Nonsingular x :=
  (Point.regular_field_iff h).mp p.property

/-- The mathlib point corresponding to a field point. -/
def read (p : SmPoint V) : V.toAffine.Point := (interp V).symm p

private theorem read_coords (h : p.Coords x) :
    Point.toAffine V.toProjective x = read p := by
  obtain ⟨a,rfl⟩ := (interp V).surjective p
  rw [read,Equiv.symm_apply_apply]
  cases a with
  | zero =>
    have c : (interp V 0).Coords ![0,1,0] := Point.coords_origin _
    obtain ⟨u,k,rfl⟩ := c.smul_eq h
    rw [Point.toAffine_smul _ k, Point.toAffine_zero]; rfl
  | some a b n =>
    have c : (interp V (.some _ _ n)).Coords ![a,b,1] := Point.coords_affine _ _ n.1
    obtain ⟨u,k,rfl⟩ := c.smul_eq h
    rw [Point.toAffine_smul _ k, Point.toAffine_some (nonsing c)]

private theorem of_nonsing (h : V.toProjective.Nonsingular x) :
    (interp V (Point.toAffine V.toProjective x)).Coords x := by
  have s : Ideal.span (Set.range x) = ⊤ := by
    by_cases e : x 2 = 0
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1,rfl⟩) (isUnit_Y_of_Z_eq_zero h e)
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨2,rfl⟩) (isUnit_iff_ne_zero.mpr e)
  let t := Point.mkCoords x s h.1
  have c : t.proj.Coords x := PS.Point.coords_mkPts _ s
  let z : SmPoint V := ⟨t,(Point.regular_field_iff c).mpr h⟩
  rw [read_coords (p := z) c, read, Equiv.apply_symm_apply]
  exact c

private theorem neg_coords (h : p.Coords x) :
    (interp V (-read p)).Coords (V.toProjective.neg x) := by
  have a := of_nonsing (nonsingular_neg (nonsing h))
  rwa [Point.toAffine_neg (nonsing h), read_coords h] at a

private theorem add_coords [DecidableEq K] (h : p.Coords x) (k : q.Coords y) (e : p ≠ q) :
    (interp V (read p + read q)).Coords (V.toProjective.addXYZ x y) := by
  have a := of_nonsing (nonsingular_add (nonsing h) (nonsing k))
  rw [Point.toAffine_add (nonsing h) (nonsing k), read_coords h, read_coords k] at a
  rwa [add_of_not_equiv] at a
  intro u
  apply e
  apply (interp V).symm.injective
  exact (read_coords h).symm.trans ((Point.toAffine_of_equiv u).trans (read_coords k))

theorem read_origin : read (origin V) = 0 := (interp V).symm_apply_apply 0

theorem read_injective : Function.Injective (read (V := V)) := (interp V).symm.injective

end

/-- Read after specialization to a field. -/
def value (p : SmPoint W) (i : R →+* K) : (W.map i).toAffine.Point :=
  read (p.map i rfl)

def IsSum (p q r : SmPoint W) : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] (i : R →+* K),
    r.value i = p.value i + q.value i

def IsNeg (p q : SmPoint W) : Prop :=
  ∀ {K : Type} [Field K] (i : R →+* K), q.value i = -p.value i

private theorem value_eq {x : Fin 3 → R} {p : SmPoint W} (h : p.Coords x) (i : R →+* K)
    {r : (W.map i).toAffine.Point} (k : (interp _ r).Coords (i ∘ x)) :
    p.value i = r :=
  (interp _).eq_symm_apply.mpr (coords_ext k (map_coords h i rfl)) |>.symm

variable [IsLocalRing R] [IsDomain R]
open IsLocalRing

theorem of_fieldwise (x : Fin 3 → R)
    (h : ∀ {K : Type} [Field K] (i : R →+* K), ∃ p : SmPoint (W.map i), p.Coords (i ∘ x)) :
    ∃ p : SmPoint W, p.Coords x := by
  obtain ⟨z,c⟩ := h (residue R)
  obtain ⟨j,k⟩ := z.val.proj.exists_inChart
  have s := Ideal.eq_top_of_isUnit_mem (Ideal.span (Set.range x))
    (Ideal.subset_span ⟨j,rfl⟩) (isUnit_of_map_unit (residue R) _ ((c.inChart_iff _).mp k))
  have e : W.toProjective.Equation x := by
    obtain ⟨p,g⟩ := h (algebraMap R (FractionRing R))
    exact (map_equation _ (IsFractionRing.injective R (FractionRing R)) x).mp (nonsing g).1
  let t := Point.mkCoords x s e
  have a : t.proj.Coords x := PS.Point.coords_mkPts _ s
  refine ⟨⟨t,?_⟩,a⟩
  exact (Point.regular_map_iff W (residue R) rfl t).mp
    ((Point.regular_field_iff (p := t.map (residue R) rfl) (a.map (residue R))).mpr (nonsing c))

theorem exists_neg (p : SmPoint W) : ∃ q, IsNeg p q := by
  obtain ⟨_,h⟩ := p.val.proj.exists_inChart
  have k {K : Type} [Field K] (i : R →+* K) :
      (interp _ (-p.value i)).Coords (i ∘ W.toProjective.neg h.normed) := by
    rw [← WeierstrassCurve.Projective.map_neg]
    exact neg_coords (map_coords (p := p) h.coords i rfl)
  obtain ⟨q,c⟩ := of_fieldwise _ (fun i => ⟨_,k i⟩)
  exact ⟨q, fun i => value_eq c i (k i)⟩

theorem sum_of_coords (p q : SmPoint W) (x : Fin 3 → R)
    (h : ∀ {K : Type} [Field K] [DecidableEq K] (i : R →+* K),
      (interp _ (p.value i + q.value i)).Coords (i ∘ x)) :
    ∃ r, IsSum p q r := by
  classical
  obtain ⟨r,c⟩ := of_fieldwise _ (fun i => ⟨_,h i⟩)
  exact ⟨r, fun i => value_eq c i (h i)⟩

/- Distinct reductions stay distinct. -/
omit [IsDomain R] in
private theorem map_ne (X : Sch R) [IsSeparated X.scheme.hom] (p q : X.pt (.id R))
    (h : X.map (residue R) rfl p ≠ X.map (residue R) rfl q) (i : R →+* K) :
    X.map i rfl p ≠ X.map i rfl q := by
  intro e
  let g := Ideal.Quotient.mk (RingHom.ker i)
  have u : X.map g rfl p = X.map g rfl q := by
    apply X.map_injective_sep i.kerLift_injective (show i.kerLift.comp _ = i from rfl)
    rw [Sch.map_map, Sch.map_map]
    exact e
  have m : RingHom.ker i ≤ maximalIdeal R := le_maximalIdeal (RingHom.ker_ne_top _)
  let j := Ideal.Quotient.lift (RingHom.ker i) (residue R) (fun x hx =>
    (residue_eq_zero_iff x).mpr (m hx))
  have k := congrArg (X.map j (show j.comp (g.comp (.id R)) = residue R from rfl)) u
  rw [Sch.map_map, Sch.map_map] at k
  exact h k

def red (p : SmPoint W) := p.map (residue R) rfl

theorem sum_of_ne (p q : SmPoint W) (h : p.red ≠ q.red) :
    ∃ r, IsSum p q r := by
  obtain ⟨_,c⟩ := p.val.proj.exists_inChart
  obtain ⟨_,d⟩ := q.val.proj.exists_inChart
  refine sum_of_coords p q (W.toProjective.addXYZ c.normed d.normed) ?_
  intro K _ _ i
  rw [← map_addXYZ]
  exact add_coords (map_coords (p := p) c.coords i rfl) (map_coords (p := q) d.coords i rfl)
    (map_ne (smSpace W) p q h i)

omit [IsDomain R] in
/-- Reduction is in the affine chart iff its field value isn't zero. -/
theorem value_residue_ne_iff (p : SmPoint W) :
    p.value (residue R) ≠ 0 ↔ p.val.proj.InChart 2 := by
  have k := ((Plane.xy.chart W).contains_map_local_iff (f := .id R) p.val (residue R) rfl)
  rw [Plane.xy_contains, Plane.chart_contains] at k
  rw [show p.value (residue R) = p.red.read from rfl, ← read_origin, Ne, read_injective.eq_iff]
  refine Iff.trans ?_ k
  constructor
  · intro h
    exact p.red.val.cases_field.resolve_left (fun e => h (ext e))
  · rintro ⟨x,y,e,k'⟩ q
    exact Point.affine_ne_origin _ _ _ (k'.symm.trans (congrArg Subtype.val q))

theorem sum_of_shift
    (aff : ∀ x y : SmPoint W, x.red = y.red →
      x.val.proj.InChart 2 → y.val.proj.InChart 2 → ∃ z, IsSum x y z)
    (r : SmPoint W) (hr : r.val.proj.InChart 2) (p q : SmPoint W) :
    ∃ z, IsSum p q z := by
  classical
  let i := residue R
  have trySum (x y : SmPoint W) (h : x.value i ≠ 0 ∨ y.value i ≠ 0) : ∃ z, IsSum x y z := by
    by_cases e : x.red = y.red
    · have k : x.value i = y.value i := congrArg read e
      apply aff x y e <;> rw [← value_residue_ne_iff]
      · exact h.elim id (fun H => k.trans_ne H)
      · exact h.elim (fun H => k.symm.trans_ne H) id
    · exact sum_of_ne _ _ e
  by_cases hp : p.value i = 0
  · obtain ⟨s,hs⟩ := exists_neg r
    have h := (value_residue_ne_iff r).mpr hr
    obtain ⟨u,hu⟩ := trySum p r (.inr h)
    obtain ⟨v,hv⟩ := trySum q s (.inr (by rw [hs i]; exact neg_ne_zero.mpr h))
    obtain ⟨z,hz⟩ := trySum u v (.inl (by rw [hu i, hp, zero_add]; exact h))
    exact ⟨z,fun j => by rw [hz j, hu j, hv j, hs j]; abel⟩
  · exact trySum p q (.inl hp)

end SmPoint

/-! ## Near the diagonal in the affine chart -/

namespace Chord

open WeierstrassCurve.Affine

variable (W : WeierstrassCurve R)

/-- Numerator of the secant slope (extends to the diagonal). -/
def M (x y u : R) := x^2+x*u+u^2+W.a₂*(x+u)+W.a₄-W.a₁*y

def N (y u v : R) := y - W.toAffine.negY u v

def third (x y u m n : R) : Fin 3 → R :=
  let b := m^2 + W.a₁*m*n - (W.a₂+x+u)*n^2
  ![n*b,-(W.a₁*n+m)*b+(x*m-(y+W.a₃)*n)*n^2,n^3]

variable (i : R →+* S) (x y u v m n : R)

theorem map_M : i (M W x y u) = M (W.map i) (i x) (i y) (i u) := by simp [M]

theorem map_N : i (N W y u v) = N (W.map i) (i y) (i u) (i v) := by simp [N, negY]

theorem map_third :
    i ∘ third W x y u m n = third (W.map i) (i x) (i y) (i u) (i m) (i n) := by
  simp [third, WeierstrassCurve.Projective.comp_fin3]

theorem tangent (h : W.toAffine.Nonsingular x y) : M W x y x ≠ 0 ∨ N W y x y ≠ 0 := by
  rcases ((nonsingular_iff ..).mp h).2 with a|a
  · left; rw [M]; intro e; apply a; linear_combination -e
  · right; exact sub_ne_zero.mpr a

theorem relation (h : W.toAffine.Equation x y) (k : W.toAffine.Equation u v) :
    N W y u v * (y - v) = M W x y u * (x-u) := by
  rw [equation_iff] at h k
  rw [M,N,negY]
  linear_combination h-k

theorem third_of_slope (L : R) (e : m = n*L) :
    third W x y u m n =
      (n^3) • ![W.toAffine.addX x u L, W.toAffine.addY x u y L, 1] := by
  rw [WeierstrassCurve.Projective.smul_fin3, third, e, addY, negAddY, negY, addX]
  simp; constructor <;> ring

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.Point.Coords.smul
    {ι : Type} {p : PS.Point ι R} {v : ι → R} (h : p.Coords v)
    {a : R} (ha : IsUnit a) : p.Coords (a • v) := by
  obtain ⟨e,k⟩ := h
  exact ⟨ha.unit • e, fun i => by simp [k]⟩

theorem coords_third [DecidableEq K] (V : WeierstrassCurve K) (x y u v : K)
    (h : V.toAffine.Nonsingular x y) (k : V.toAffine.Nonsingular u v)
    (good : M V x y u ≠ 0 ∨ N V y u v ≠ 0) :
    (SmPoint.interp V (Point.some _ _ h + Point.some _ _ k)).Coords
      (third V x y u (M V x y u) (N V y u v)) := by
  have e := relation _ _ _ _ _ h.1 k.1
  by_cases n : N V y u v = 0
  · have g := good.resolve_right (not_not.mpr n)
    rw [n,zero_mul,eq_comm,mul_eq_zero] at e
    rw [Point.add_of_Y_eq (sub_eq_zero.mp (e.resolve_left g)) (sub_eq_zero.mp n), n]
    rw [show third V x y u (M V x y u) 0 = (-(M V x y u)^3) • ![0,1,0] by
      rw [third, WeierstrassCurve.Projective.smul_fin3]
      simp; ring]
    exact (Point.coords_origin V).smul ((isUnit_iff_ne_zero.mpr g).pow _).neg
  have l := sub_ne_zero.mp n
  rw [Point.add_some (not_and_of_not_right _ l)]
  rw [third_of_slope _ _ _ _ _ _ (V.toAffine.slope x u y v)]
  · rw [SmPoint.Coords, SmPoint.val_interp_some]
    exact (Point.coords_affine ..).smul ((isUnit_iff_ne_zero.mpr n).pow _)
  · by_cases a : x = u
    · have b := Y_eq_of_Y_ne h.1 k.1 a l
      subst u; subst v
      rw [slope_of_Y_ne rfl l,N,mul_div_cancel₀ _ (sub_ne_zero.mpr l),M]
      ring
    · rw [slope_of_X_ne a, ← mul_div_assoc, e, mul_div_cancel_right₀ _ (sub_ne_zero.mpr a)]

end Chord

namespace SmPoint
variable {W : WeierstrassCurve R}

theorem aff_specialize (p : SmPoint W) {x y h} (e : p.val = Point.affine x y h) (i : R →+* K) :
    ∃ g, p.value i = .some (i x) (i y) g := by
  let V := W.map i
  have k : (p.map i rfl).val = Point.affine _ _ (h.map i) := by
    rw [val_map, e, Point.map_affine]
  have g := (Point.regular_affine (h.map i)).mp (k ▸ (p.map i rfl).property)
  exact ⟨g,(interp V).symm_apply_eq.mpr (ext k)⟩

open IsLocalRing Chord

variable [IsLocalRing R] [IsDomain R]

theorem sum_of_aff (p q : SmPoint W) (e : p.red = q.red)
    (hp : p.val.proj.InChart 2) (hq : q.val.proj.InChart 2) :
    ∃ z, IsSum p q z := by
  let i := residue R
  obtain ⟨x,y,h,a⟩ := p.val.inChart_iff.mp hp
  obtain ⟨u,v,g,b⟩ := q.val.inChart_iff.mp hq
  have r : p.value i = q.value i := congrArg read e
  obtain ⟨d,d'⟩ := p.aff_specialize a i
  obtain ⟨k,k'⟩ := q.aff_specialize b i
  rw [d',k',WeierstrassCurve.Affine.Point.some.injEq] at r
  have redGood : i (M W x y u) ≠ 0 ∨ i (N W y u v) ≠ 0 := by
    rw [map_M,map_N,r.1,r.2]
    exact tangent _ _ _ k
  apply sum_of_coords p q (third W x y u (M W x y u) (N W y u v))
  intro K _ _ j
  obtain ⟨_,cp⟩ := p.aff_specialize a j
  obtain ⟨_,cq⟩ := q.aff_specialize b j
  rw [map_third, map_M, map_N, cp, cq]
  apply coords_third
  have t {x : R} (h : i x ≠ 0) : j x ≠ 0 :=
    ((isUnit_of_map_unit i _ (isUnit_iff_ne_zero.mpr h)).map j).ne_zero
  rw [← map_M, ← map_N]
  exact redGood.imp t t

theorem exists_sum (r : SmPoint W) (hr : r.val.proj.InChart 2) (p q : SmPoint W) :
    ∃ z, IsSum p q z :=
  sum_of_shift sum_of_aff r hr p q

end SmPoint

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
