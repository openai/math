module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Group
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Group

/-!
# The elliptic curve as a group space

Compatibility with grids follows from the complete polynomial addition relation.
Global points over a field are identified with the Mathlib elliptic-curve group.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B]

instance (R : LR A) [E.Smooth A] : E.Smooth R := E.smooth_map (algebraMap A R)

namespace Proj

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

theorem grid_kum (P : ∀ i, E.Proj (R i)) :
    (Kum.pi fun i => (P i).kum).map g =
      (grid g P).kum.scale ((gridFactor g P : S)^2) := by
  change (⟨g _, g ((rawPi P).z ^ 2), g ((rawPi P).y * (rawPi P).z)⟩ : Kum S) = _
  rw [map_pow, map_mul]
  exact kum_of_raw (grid_spec g P)

theorem grid_col (P Q : ∀ i, E.Proj (R i)) (j) :
    (Kum.pi fun i => (P i).col (Q i) j).map g =
      ((grid g P).col (grid g Q) j).scale
        ((gridFactor g P : S)^4 * (gridFactor g Q : S)^4) := by
  simp only [col, pi_colK]
  rw [show 4 = 2*2 from rfl, pow_mul, pow_mul]
  exact E.map_colK_of_scale _ _ g.toRingHom (grid_kum g P) (grid_kum g Q) j

theorem addRel_grid {P Q T : ∀ i, E.Proj (R i)} (h : ∀ i, (P i).AddRel (Q i) (T i)) :
    (grid g P).AddRel (grid g Q) (grid g T) := by
  intro j
  apply Kum.Rep.of_scale (((gridFactor g P).isUnit.pow 4).mul ((gridFactor g Q).isUnit.pow 4))
  rw [← grid_col]
  exact ((Kum.pi_rep (fun i => h i j)).map g.toRingHom).trans ⟨_, grid_kum g T⟩

theorem grid_add [E.Smooth A] (P Q : ∀ i, E.Proj (R i)) :
    grid g (P + Q) = grid g P + grid g Q :=
  (addRel_grid g (T := P + Q) (fun i => addRel (P i) (Q i))).eq_add

end Proj

instance [E.Smooth A] : Space.Group (E.X A) where
  pts R := inferInstanceAs (AddCommGroup (E.Proj R))
  map_add g P Q := Proj.grid_add g P Q

theorem origin_eq_zero [E.Smooth A] : E.origin A = 0 := rfl

@[simp] theorem pull_zero_theta [E.Smooth A] (Y : Space A) :
    (E.theta A).pull (0 : Y ⟶ E.X A) = 0 := by
  change ((E.theta A).pull (E.origin A)).pull (Y.toPt) = 0
  rw [theta_origin]
  rfl

/-- Global points over a field. -/
def points (E : Curve) (F : Type) [Field F] [E.Smooth F] :
    E.Point F ≃+ (pt F ⟶ E.X F) :=
  (E.project F).trans (E.X F).valueEquiv.symm

variable {F L : Type} [Field F] [Field L] [E.Smooth F]

theorem points_eq (P : E.Point F) :
    E.points F P = ofValue P.toProj := rfl

theorem points_apply (P : E.Point F) {R : LR F} (o : pt F R) :
    E.points F P o = P.toProj.map (algebraMap F R) := rfl

@[simp] theorem value_points (P : E.Point F) :
    value (E.points F P) = P.toProj :=
  value_ofValue (X := E.X F) P.toProj

@[simp] theorem toProj_points_symm (p : pt F ⟶ E.X F) :
    ((E.points F).symm p).toProj = value p :=
  toProj_project_symm (value p)

theorem points_affine_apply (x y : F) (h : E.On x y) {R : LR F} (o : pt F R) :
    E.points F (E.affine x y h) o =
      Proj.affine (algebraMap F R x) (algebraMap F R y)
        (Proj.on_map (algebraMap F R) x y h) :=
  Proj.map_affine _ x y h

theorem base_points [E.Smooth L] (φ : F →+* L) (P : E.Point F) :
    (E.points F P).base φ = E.points L (E.map φ P) := by
  apply Space.Hom.ext
  intro R o
  change P.toProj.map ((algebraMap L R).comp φ) = (E.map φ P).toProj.map (algebraMap L R)
  rw [Point.toProj_map, Proj.map_map]

end OAI.NumberTheory.BSD.RADCOM.Curve
