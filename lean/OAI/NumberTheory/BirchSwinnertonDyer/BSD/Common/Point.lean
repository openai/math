module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Projective cubic functor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]
variable {ι : Type}

namespace PS.Point.Coords
variable {p : PS.Point ι R} {x y : ι → R}

theorem smul_eq (h : p.Coords x) (h' : p.Coords y) :
    ∃ a : R, IsUnit a ∧ a • x = y := by
  refine ⟨_, (LineMod.Generates.iff_coord h'.frame).mp h.frame.spans, ?_⟩
  ext i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← h.frame_coord,
    LineMod.Frame.coord_smul_val, frame_coord]

end PS.Point.Coords

namespace Cubic

/-- A projective point satisfying the Weierstrass equation. -/
@[ext] structure Point (W : WeierstrassCurve R) where
  proj : PS.Point (Fin 3) R
  valid {A : Type} [CommRing A] (f : R →+* A) {v : Fin 3 → A} :
    (proj.map f).Coords v → (W.map f).toProjective.Equation v

namespace Point
variable {W : WeierstrassCurve R}

theorem valid_of_coords {p : Point W} {v} (h : p.proj.Coords v) :
    W.toProjective.Equation v := by
  apply p.valid (.id R)
  simpa

open WeierstrassCurve.Projective

def mkCoords (v : Fin 3 → R) (h : Ideal.span (Set.range v) = ⊤)
    (eqn : W.toProjective.Equation v) : Point W where
  proj := .mkPts v h
  valid f _ e := by
    obtain ⟨a,ha,rfl⟩ := ((PS.Point.coords_mkPts v h).map f).smul_eq e
    exact (equation_smul _ ha).mpr (eqn.map f)

def map (p : Point W) (f : R →+* S) {V : WeierstrassCurve S}
    (h : W.map f = V) : Point V where
  proj := p.proj.map f
  valid g _ e := by
    subst V
    rw [PS.Point.map_map] at e
    exact p.valid (g.comp f) e

variable {V : WeierstrassCurve S}

@[simp] theorem proj_map (p : Point W) (f : R →+* S) (h : W.map f = V) :
    (p.map f h).proj = p.proj.map f := rfl

theorem map_id (p : Point W) : p.map (.id R) rfl = p :=
  Point.ext (p.proj.map_id)

theorem map_map (p : Point W) (f : R →+* S) (h : W.map f = V)
    {U : WeierstrassCurve T} (g : S →+* T) (e : V.map g = U) :
    (p.map f h).map g e = p.map (g.comp f)
      (show W.map (g.comp f) = U from by subst V; exact e) :=
  Point.ext (p.proj.map_map f g)

theorem span_top (v : Fin 3 → R) (i : Fin 3) (e : v i = 1) :
    Ideal.span (Set.range v) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨i,e⟩)

/-- Affine point. -/
def affine (x y : R) (h : W.toAffine.Equation x y) : Point W :=
  mkCoords ![x,y,1] (span_top _ 2 rfl) ((equation_some ..).mpr h)

theorem coords_affine (x y : R) (h : W.toAffine.Equation x y) :
    (affine x y h).proj.Coords ![x,y,1] := PS.Point.coords_mkPts _ (span_top _ 2 rfl)

theorem affine_eq_affine {x y x' y' : R} {h : W.toAffine.Equation x y}
    {h' : W.toAffine.Equation x' y'} :
    affine x y h = affine x' y' h' ↔ x = x' ∧ y = y' := by
  constructor
  · intro e
    have a := coords_affine _ _ h
    rw [e] at a
    have k := a.cross (coords_affine _ _ h')
    constructor
    · simpa using k 0 2
    · simpa using k 1 2
  · rintro ⟨rfl,rfl⟩; rfl

theorem map_affine (f : R →+* S) (e : W.map f = V)
    (x y : R) (h : W.toAffine.Equation x y) :
    (affine x y h).map f e = affine (f x) (f y) (by subst V; exact h.map f) := by
  apply Point.ext
  rw [proj_map]
  apply ((coords_affine _ _ h).map f).unique
  simpa [← Function.comp_def, comp_fin3] using
    (coords_affine (W := V) _ _ (show V.toAffine.Equation (f x) (f y) from by subst V; exact h.map f))

/-- Infinity point. -/
def origin (W : WeierstrassCurve R) : Point W :=
  mkCoords ![0,1,0] (span_top _ 1 rfl) equation_zero

theorem coords_origin (W : WeierstrassCurve R) :
    (origin W).proj.Coords ![0,1,0] := PS.Point.coords_mkPts _ (span_top _ 1 rfl)

theorem affine_ne_origin [Nontrivial R] (x y : R) (h : W.toAffine.Equation x y) :
    affine x y h ≠ origin W := by
  intro e
  have a := coords_affine _ _ h
  rw [e] at a
  simpa using a.cross (coords_origin W) 2 1

theorem map_origin (f : R →+* S) (e : W.map f = V) :
    (origin W).map f e = origin V := by
  apply Point.ext
  rw [proj_map]
  apply ((coords_origin W).map f).unique
  simpa [← Function.comp_def, comp_fin3] using coords_origin V

theorem inChart_iff (p : Point W) :
    p.proj.InChart 2 ↔ ∃ x y h, p = affine x y h := by
  constructor
  · intro hp
    let x := hp.normed 0
    let y := hp.normed 1
    have c : p.proj.Coords ![x,y,1] := by
      rw [← hp.self, fin3_def]
      exact hp.coords
    have e := (equation_some ..).mp (valid_of_coords c)
    exact ⟨x,y,e,Point.ext (c.unique (coords_affine x y e))⟩
  · rintro ⟨x,y,h,rfl⟩
    exact ((coords_affine x y h).inChart_iff 2).mpr isUnit_one

section field
variable {F : WeierstrassCurve K}

theorem cases_field (p : Point F) :
    p = origin F ∨ ∃ x y h, p = affine x y h := by
  by_cases h : p.proj.InChart 2
  · exact Or.inr (p.inChart_iff.mp h)
  obtain ⟨i,hi⟩ := p.proj.exists_inChart
  rw [hi.coords.inChart_iff, isUnit_iff_ne_zero, not_not] at h
  have hx := X_eq_zero_of_Z_eq_zero (valid_of_coords hi.coords) h
  have hi' : i = 1 := by
    have e := hi.self
    fin_cases i
    · exact absurd (hx.symm.trans e) zero_ne_one
    · rfl
    · exact absurd (h.symm.trans e) zero_ne_one
  subst i
  left
  apply Point.ext
  apply hi.coords.unique
  rw [← fin3_def hi.normed, hx, hi.self, h]
  exact coords_origin F

/-- Interpret mathlib points. -/
def interp : F.toAffine.Point → Point F
  | .zero => origin _
  | .some _ _ h => affine _ _ h.1

theorem interp_zero : interp (F := F) 0 = origin _ := rfl

theorem interp_some {x y : K} (h : F.toAffine.Nonsingular x y) :
    interp (.some x y h) = affine x y h.1 := rfl

theorem interp_mk [F.IsElliptic] {x y : K} (h : F.toAffine.Equation x y) :
    interp (.mk h) = affine x y h := rfl

theorem interp_bijective [F.IsElliptic] : Function.Bijective (interp (F := F)) := by
  constructor
  · rintro (_ | _) (_ | _) h
    · rfl
    · rw [interp_some] at h
      exact (affine_ne_origin _ _ _ h.symm).elim
    · rw [interp_some] at h
      exact (affine_ne_origin _ _ _ h).elim
    · rw [interp_some, interp_some] at h
      obtain ⟨rfl,rfl⟩ := affine_eq_affine.mp h
      rfl
  · intro p
    rcases p.cases_field with rfl | ⟨x,y,h,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨.mk h,rfl⟩

end field

end Point
end Cubic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
