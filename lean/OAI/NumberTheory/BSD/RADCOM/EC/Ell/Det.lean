module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Lift
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.FormulaField

/-!
# The cubic collinearity determinant
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Col

open CategoryTheory AG AG.Space

variable {R S F : Type} [CommRing R] [CommRing S] [Field F] {E : Curve}

def det (P Q T : Raw R) : R :=
  P.x * P.z * (Q.y * T.z ^ 3 - Q.z ^ 3 * T.y) +
  Q.x * Q.z * (T.y * P.z ^ 3 - T.z ^ 3 * P.y) +
  T.x * T.z * (P.y * Q.z ^ 3 - P.z ^ 3 * Q.y)

theorem det_scale (P Q T : Raw R) (a b c : R) :
    det (P.scale a) (Q.scale b) (T.scale c) = det P Q T * (a*b*c)^3 := by
  simp [det]
  ring

theorem det_map (f : R →+* S) (P Q T : Raw R) :
    f (det P Q T) = det (P.map f) (Q.map f) (T.map f) := by
  simp [det]

def coeff (P Q T : E.Proj R) : R := det P.toRaw Q.toRaw T.toRaw

theorem map_zero_iff [IsLocalRing S] (f : R →+* S) (P Q T : E.Proj R) :
    f (coeff P Q T) = 0 ↔ coeff (P.map f) (Q.map f) (T.map f) = 0 := by
  rw [coeff, coeff, det_map, P.map_spec, Q.map_spec, T.map_spec, det_scale]
  exact ((((P.factor f).isUnit.mul (Q.factor f).isUnit).mul (T.factor f).isUnit).pow 3)
    |>.mul_left_eq_zero

theorem cycle (P Q T : E.Proj R) : coeff P Q T = coeff Q T P := by
  unfold coeff det
  abel

theorem diag (P Q : E.Proj R) : coeff P P Q = 0 := by
  unfold coeff det
  ring

private theorem neg_aff [E.Smooth F] {x y : F} (h : E.On x y) :
    -Proj.affine x y h = Proj.affine x (-y) (by simpa [On] using h) := by
  simpa [Point.toProj_neg] using congrArg Point.toProj (neg_affine_eq x y h)

private theorem vertical [E.Smooth F] (P : E.Proj F) : coeff 0 P (-P) = 0 := by
  induction P using Proj.cases with
  | zero => apply diag
  | affine =>
    rw [neg_aff]
    simp [coeff, det]

private theorem chord_field [E.Smooth F] (P Q : E.Proj F) :
    coeff P Q (-(P+Q)) = 0 := by
  induction P using Proj.cases with
  | zero => rw [zero_add, vertical]
  | affine x y hx =>
    induction Q using Proj.cases with
    | zero =>
      rw [cycle, add_zero]
      simpa using vertical (-Proj.affine x y hx)
    | affine u v hu =>
      by_cases he : x = u ∧ y = -v
      · rcases he with ⟨rfl,rfl⟩
        rw [← neg_aff hu, neg_add_cancel, neg_zero, cycle, cycle]
        simpa using vertical (-Proj.affine x v hu)
      obtain ⟨m,n,r,w,hr,hadd,_,rfl,rfl,rfl,_⟩ := chord_exists hx hu he
      have hh := congrArg Point.toProj hadd
      rw [Point.toProj_add, Point.toProj_affine, Point.toProj_affine, Point.toProj_affine] at hh
      rw [hh, neg_aff]
      simp [coeff, det]
      ring

theorem sum_zero [IsLocalRing R] [E.Smooth R] (P Q T : E.Proj R)
    (h : P + Q + T = 0) : coeff P Q T = 0 := by
  obtain rfl : T = -(P+Q) := eq_neg_of_add_eq_zero_right h
  obtain ⟨S,_,_,g,p,q,t,_,_,_,rfl,rfl,_⟩ := Proj.triple_lift P Q 0
  rw [← Proj.map_add, ← Proj.map_neg, ← map_zero_iff]
  obtain ⟨F,_,i,_,hi⟩ := smooth_embeds E S
  have hz : coeff p q (-(p+q)) = 0 := by
    apply hi
    rw [map_zero, map_zero_iff, Proj.map_neg, Proj.map_add, chord_field]
  rw [hz, map_zero]

variable {A : Type} [CommRing A] {Y : Space A} (p q r : Y ⟶ E.X A)

def sectionFn : Y.Fn := fun _ x => coeff (p x) (q x) (r x)

def line : Line Y :=
  3 • ((E.theta A).pull p + (E.theta A).pull q + (E.theta A).pull r)

theorem member : sectionFn p q r ∈ (line p q r).sects := by
  apply Line.mem_sects_grid.mpr
  intro ι R S g x
  change coeff (p _) (q _) (r _) = _ * _
  rw [p.natural, q.natural, r.natural, line, Line.nsmul_act, Line.add_act, Line.add_act]
  let P := fun i => p (x i)
  let Q := fun i => q (x i)
  let T := fun i => r (x i)
  change det _ _ _ =
    (↑(((Proj.gridFactor g P)⁻¹ * (Proj.gridFactor g Q)⁻¹ *
      (Proj.gridFactor g T)⁻¹) ^ 3) : S) *
      g.toRingHom (det (Proj.rawPi P) (Proj.rawPi Q) (Proj.rawPi T))
  rw [det_map, show (Proj.rawPi P).map g.toRingHom = _ from Proj.grid_spec g P,
    show (Proj.rawPi Q).map g.toRingHom = _ from Proj.grid_spec g Q,
    show (Proj.rawPi T).map g.toRingHom = _ from Proj.grid_spec g T,
    det_scale, ← mul_inv, ← mul_inv, inv_pow, mul_left_comm, ← Units.val_mul,
    ← Units.val_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]

theorem affine_test [IsLocalRing A] (y z : A) (h : E.On 0 y) (k : E.On 1 z) :
    coeff 0 (Proj.affine 0 y h) (Proj.affine 1 z k) = 1 := by
  simp [coeff, det]

end OAI.NumberTheory.BSD.RADCOM.Curve.Col
