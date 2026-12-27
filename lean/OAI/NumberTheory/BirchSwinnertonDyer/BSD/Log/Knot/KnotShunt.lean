module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotWaist

/-!
# Reorder a right factor across a spectator

If Y is exhibited as X ⊗ D, and X',Y' extend X,Y by a common
right tensor factor U, then Y' can be exhibited as X' ⊗ D. The
`shunt` knot below does this literally by permuting U and D.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.Knot
open CategoryTheory Proj

variable {R : Type*} [Ring R]

/-- The pure permutation ((x,y),z) ↦ ((x,z),y). -/
def twist (x y z : Log.Shape) : standard R (x*y*z) ⟶ standard R (x*z*y) :=
  Raw.hom (Matrix.of fun r c => if r = ((c.1.1,c.2),c.1.2) then 1 else 0)
    (Matrix.mul_one _) (Matrix.one_mul _)

theorem twist_matrix (x y z : Log.Shape) (p q) :
    (twist (R := R) x y z).matrix p q = if p = ((q.1.1,q.2),q.1.2) then 1 else 0 := rfl

variable {X Y X' Y' U D E : Raw R} {x y z : Log.Shape}
variable {s t w s' w' : Subring R}

theorem twist_comp (f : standard R (x*z*y) ⟶ X) (i j) :
    (twist x y z ≫ f).matrix i j =
      f.matrix i ((j.1.1,j.2),j.1.2) := by
  simp only [Hom.matrix_comp, Matrix.mul_apply, twist_matrix]
  simp

theorem comp_twist (f : X ⟶ standard R (x*y*z)) (i j) :
    (f ≫ twist x y z).matrix i j =
      f.matrix ((i.1.1,i.2),i.1.2) j := by
  have e (q) : (twist (R := R) x y z).matrix i q =
      if q = ((i.1.1,i.2),i.1.2) then 1 else 0 := by
    rw [twist_matrix]
    congr 1
    apply propext
    constructor <;> rintro rfl <;> rfl
  simp only [Hom.matrix_comp, Matrix.mul_apply, e]
  simp

@[reassoc]
theorem twist_grid {X Y U D E F : Raw R} (f : X ⟶ Y) {u : U ⟶ F} {d : D ⟶ E}
    (hc : Cross s t w) (hu : u.over s) (hd : d.over t) :
    twist X.shape U.shape D.shape ≫ grid (grid f d) u ≫ twist _ _ _ =
      grid (grid f u) d := by
  apply Hom.ext_matrix
  refine Matrix.ext fun i j => ?_
  rw [twist_comp, comp_twist]
  exact ((hc.commute _ (hu ..) _ (hd ..)).right_comm _).symm

variable (K : Knot X D Y) (S : Knot X U X') (M : Knot Y U Y')

/-- Exchange two right factors through the given coordinate knots. -/
def shunt : Knot X' D Y' where
  hom := grid S.inv (𝟙 D) ≫ twist _ _ _ ≫ grid K.hom (𝟙 U) ≫ M.hom
  inv := M.inv ≫ grid K.inv (𝟙 U) ≫ twist _ _ _ ≫ grid S.hom (𝟙 D)

variable {K S M} {t' : Subring R}

/-- The shunted knot is tight when the three supports are separated.
Here s contains X and U, while s' contains X and D. -/
theorem tight_shunt
    (hk : K.Tight) (hs : S.Tight) (hm : M.Tight)
    (hc : Cross s t w) (hc' : Cross s' t' w')
    (hd : D.over t) (hu : U.over t') (hu' : U.over s)
    (bk : K.Over s') (bs : S.Over s) :
    (shunt K S M).Tight := by
  have hr : Cross t s w :=
    ⟨hc.right,hc.left,fun _ hd _ hs => (hc.commute _ hs _ hd).symm⟩
  constructor
  · simp only [shunt,Category.assoc]
    rw [grid_comp_assoc _ _ hc bs.hom hd.id, hs.hom_inv, Category.id_comp,
        twist_grid_assoc _ hr hd.id hu'.id]
    rw [grid_comp_assoc _ _ hc' bk.inv hu.id, hk.inv_grid, Category.id_comp,
        grid_comp_assoc _ _ hc' bk.inv hu.id, hk.inv_hom, Category.id_comp,
        hm.grid_hom, hm.inv_hom]
  · simp only [shunt,Category.assoc]
    rw [hm.hom_inv_assoc, grid_comp_assoc _ _ hc' bk.hom hu.id,
        Category.id_comp,Category.comp_id,
        grid_comp_assoc _ _ hc' bk.hom hu.id, hk.hom_inv,Category.id_comp,
        twist_grid_assoc _ hc hu'.id hd.id,
        grid_comp_assoc _ _ hc bs.inv hd.id, hs.inv_grid, Category.id_comp,
        grid_comp _ _ hc bs.inv hd.id, hs.inv_hom, Category.id_comp]

theorem Simple.grid_hom (h : Simple E) (f : X ⟶ Y) (g : U ⟶ E)
    (i j) (e : E.shape) :
    (grid f g ≫ (waist Y E).hom).matrix i j =
      f.matrix i j.1 * g.matrix e j.2 := by
  let := h.unique.some
  change ∑ b : Y.shape × E.shape, Y.proj i b.1 * (f.matrix b.1 j.1 * g.matrix b.2 j.2) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  simp only [← mul_assoc, ← Finset.sum_mul]
  change (Y.proj * f.matrix) i j.1 * _ = _
  rw [f.left_matrix]
  rw [Subsingleton.elim e default]

@[reassoc]
theorem twist_waist (h : Simple E) (f : X ⟶ Y) {g : U ⟶ U} {d : D ⟶ E}
    (hc : Cross s t w) (hg : g.over s) (hd : d.over t) :
    twist X.shape U.shape D.shape ≫ grid (grid f d ≫ (waist Y E).hom) g =
      grid (grid f g) d ≫ (waist _ _).hom := by
  apply Hom.ext_matrix
  refine Matrix.ext fun i j => ?_
  let e := h.unique.some.default
  rw [twist_comp,h.grid_hom _ _ _ _ e]
  change (grid f d ≫ (waist Y E).hom).matrix i.1 (j.1.1,j.2) * _ = _
  rw [h.grid_hom _ _ _ _ e]
  exact ((hc.commute _ (hg ..) _ (hd ..)).right_comm _).symm

/-- Read a row extended by the identity on U. -/
theorem hom_shunt
    (hs : S.Tight) (hm : M.Tight)
    (hc : Cross s t w) (hc' : Cross s' t' w')
    (hu : U.over t') (hu' : U.over s) (hy : Y.over s')
    (bk : K.Over s') (bs : S.Over s)
    (he : Simple E) {j : Y ⟶ X} {d : D ⟶ E} (hd : d.over t)
    (eq : K.hom ≫ j = grid (𝟙 X) d ≫ (waist _ _).hom) :
    (shunt K S M).hom ≫ M.map S j (𝟙 _) =
      grid (𝟙 X') d ≫ (waist _ _).hom := by
  simp only [shunt,Category.assoc]
  rw [hm.hom_map _ hc' hy _ hu.id, grid_comp_assoc _ _ hc' bk.hom hu.id,
    Category.id_comp,eq,twist_waist_assoc he _ hc hu'.id hd,
    grid_comp_assoc _ _ hc bs.inv hd,hs.inv_grid,Category.id_comp,
    he.hom_naturality,grid_comp_assoc _ _ hc bs.inv (he.over t).id,hs.inv_hom,Category.comp_id]

variable {R' : Type*} [Ring R'] (φ : R →+* R')

theorem map_twist (x y z : Log.Shape) :
    (twist x y z).matrix.map φ = (twist (R := R') x y z).matrix := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply,twist_matrix]
  split <;> simp

theorem push_shunt :
    (shunt K S M).push φ = shunt (K.push φ) (S.push φ) (M.push φ) := by
  apply Knot.ext <;> apply Hom.ext_matrix
  · rw [hom_push]
    simp only [shunt,Hom.matrix_comp,grid_matrix,Matrix.map_mul]
    rw [push_mkron,push_mkron,map_twist]
    rfl
  · rw [inv_push]
    simp only [shunt,Hom.matrix_comp,grid_matrix,Matrix.map_mul]
    rw [push_mkron,push_mkron,map_twist]
    rfl

end BSD.Log.Knot

namespace BSD.Log.Knot

variable {R : Type*} [Ring R] {I : Type} {L : Plot R} {b : Budget I}

theorem good_twist {x y z : I → Log.Shape} (hl : b.Fits (x*z*y)) (hr : b.Fits (x*y*z)) :
    L.Good b (VP.matrices fun i => twist (x i) (y i) (z i)) :=
  .test hl hr fun _ u v =>
    .ite (fun j => u j = (((v j).1.1,(v j).2),(v j).1.2)) .one .zero

theorem Tame.shunt
    {X Y X' Y' D U : I → Raw R}
    {K : ∀ i, Knot (X i) (D i) (Y i)}
    {S : ∀ i, Knot (X i) (U i) (X' i)}
    {M : ∀ i, Knot (Y i) (U i) (Y' i)}
    (hk : Tame L b K) (hs : Tame L b S) (hm : Tame L b M)
    (hd : L.Good b (VP.pmatrix D)) (hu : L.Good b (VP.pmatrix U)) :
    Tame L b (fun i => Knot.shunt (K i) (S i) (M i)) where
  hom :=
    (((hm.hom.mul (hk.hom.kron hu)).mul
      (good_twist (hk.hom.col.mul hu.row) (hs.inv.row.mul hd.row))).mul (hs.inv.kron hd))
  inv :=
    (((hs.hom.kron hd).mul
      (good_twist (hs.hom.col.mul hd.row) (hk.inv.row.mul hu.row))).mul
      (hk.inv.kron hu)).mul hm.inv

end BSD.Log.Knot

end OAI.NumberTheory.BirchSwinnertonDyer
