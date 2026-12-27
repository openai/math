module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Tile
public import Mathlib.CategoryTheory.Products.Basic

/-!
# External product for vertical cubes

The functor `sew` puts the axes of the two factors end to end, so the product
on vertical chains needs no sum over shuffles.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {m n k : ℕ}

section
variable {A : Type} [Preorder A]

def sew (s : Split m n k) (p : Grid A m ⥤ C) (q : Grid A n ⥤ D) :
    Grid A k ⥤ C × D :=
  (project s.l ⋙ p).prod' (project s.r ⋙ q)

theorem sew_pre (s : Split m n k) (p : Grid A m ⥤ C) (q : Grid A n ⥤ D)
    {I : Type*} [Category* I] (f : I ⥤ Grid A k) :
    f ⋙ sew s p q = ((f ⋙ project s.l) ⋙ p).prod' ((f ⋙ project s.r) ⋙ q) := rfl

theorem sew_l (s : Split (m+1) n (k+1)) (p : Grid A (m+1) ⥤ C) (q : Grid A n ⥤ D)
    (i a) : pin (s.l i) a ⋙ sew s p q = sew s.downL (pin i a ⋙ p) q := by
  rw [sew_pre, s.pin_ll, s.pin_lr]; rfl

theorem sew_r (s : Split m (n+1) (k+1)) (p : Grid A m ⥤ C) (q : Grid A (n+1) ⥤ D)
    (i a) : pin (s.r i) a ⋙ sew s p q = sew s.downR p (pin i a ⋙ q) := by
  rw [sew_pre, s.pin_rl, s.pin_rr]; rfl

end

def Tile.cross (t : Tile C) (u : Tile D) : Tile (C × D) :=
  ⟨_, sew (.std ..) t.p u.p⟩


/-- Product by literal concatenation; no shuffles. -/
def cross : Row C →ₗ[ℚ] Row D →ₗ[ℚ] Row (C × D) :=
  Free.lift fun t => Free.lift fun u => dot (t.cross u)

@[simp] theorem cross_dot (t : Tile C) (u : Tile D) :
    cross (dot t) (dot u) = dot (t.cross u) := by simp [cross]

theorem cross_dab (s : Split m n k) (p : Wire m ⥤ C) (q : Wire n ⥤ D) :
    cross (dab p) (dab q) = dab (sew s p q) := by
  rcases s with ⟨rfl⟩; exact cross_dot _ _

@[simp] theorem aug_cross (x : Row C) (y : Row D) : aug (cross x y) = aug x * aug y := by
  induction x using Free.ind with
  | atom t =>
    induction y using Free.ind <;> simp_all
  | _ => simp_all [add_mul, mul_assoc]

theorem cross_push {D' : Type 1} [Category.{0} D'] (F : C ⥤ E) (G : D ⥤ D') (x y) :
    cross (push F x) (push G y) = push (F.prod G) (cross x y) := by
  induction x using Free.ind with
  | atom t =>
    induction y using Free.ind <;> simp_all
    rfl
  | _ => simp_all

variable {d e : ℤ}

theorem At.cross {x : Row C} {y : Row D} (hx : At d x) (hy : At e y) :
    At (d+e) (cross x y) := by
  refine hx.ind ?_ (by simp) ?_ ?_
  · rintro m p rfl
    refine hy.ind ?_ (by simp) ?_ ?_
    · rintro n q rfl; rw [cross_dab (.std ..), ← Nat.cast_add]; exact at_dab _
    · intro x y h g; rw [map_add]; exact h.add g
    · intro c x h; rw [map_smul]; exact h.smul _
  · intro x x' h g; rw [map_add, LinearMap.add_apply]; exact h.add g
  · intro c x h; rw [map_smul, LinearMap.smul_apply]; exact h.smul _

theorem door_l (s : Split m n k) (p : Wire m ⥤ C) (q : Wire n ⥤ D) (i) :
    door (sew s p q) (s.l i) = cross (door p i) (dab q) := by
  cases m
  · exact Fin.elim0 i
  cases k
  · have := s.eqn; omega
  simp [door, sew_l, cross_dab s.downL]

theorem door_r (s : Split m n k) (p : Wire m ⥤ C) (q : Wire n ⥤ D) (i) :
    door (sew s p q) (s.r i) = cross (dab p) (door q i) := by
  cases n
  · exact Fin.elim0 i
  cases k
  · have := s.eqn; omega
  simp [door, sew_r, cross_dab s.downR]

def crimp (d : ℤ) : ℚ := (-1)^d
@[simp] theorem crimp_zero : crimp 0 = 1 := zpow_zero _
@[simp] theorem crimp_nat (m : ℕ) : crimp m = sgn m := zpow_natCast _ _
theorem crimp_add (d e) : crimp (d+e) = crimp d * crimp e := zpow_add₀ (by simp) _ _
@[simp] theorem crimp_self (d) : crimp d * crimp d = 1 := by simp [crimp, ← mul_zpow]

theorem bd_cross {x : Row C} (hx : At d x) (y : Row D) :
    bd (cross x y) = cross (bd x) y + crimp d • cross x (bd y) := by
  refine hx.ind ?_ (by simp) ?_ ?_
  · rintro m p rfl
    induction y using Row.ind with
    | tile n q =>
      let s := Split.std m n
      rw [cross_dab s, bd_dab, s.sum, bd_dab, bd_dab]
      simp [door_l, door_r, LinearMap.sum_apply, sgn_add, mul_smul, Finset.smul_sum]
    | zero => simp
    | add x y h g => simp [h,g]; exact add_add_add_comm ..
    | smul c y g => simp [g, smul_comm c (sgn m)]
  · intro x y h g; simp [h,g]; exact add_add_add_comm ..
  · intro c x h; simp [h, smul_comm c (crimp d)]

theorem cross_cy {x : Row C} {y : Row D} (hx : x ∈ Cy C d) (hy : y ∈ Cy D e) :
    cross x y ∈ Cy (C × D) (d+e) := by
  rw [mem_cy] at *
  exact ⟨hx.1.cross hy.1, by rw [bd_cross hx.1, hx.2, hy.2]; simp⟩

/-- External product on vertical homology. -/
def outer : V C d →ₗ[ℚ] V D e →ₗ[ℚ] V (C × D) (d+e) :=
  (wash ..).pair (wash ..) (wash ..) cross (fun _ hx _ hy => cross_cy hx hy)
    (by
      rintro _ ⟨x,hx,rfl⟩ y hy
      change At _ x at hx
      obtain ⟨ha,hb⟩ := mem_cy.mp hy
      refine ⟨cross x y, ?_, by rw [bd_cross hx,hb]; simp⟩
      simpa [At, add_right_comm] using hx.cross ha)
    (by
      rintro x hx _ ⟨y,hy,rfl⟩
      change At _ y at hy
      obtain ⟨ha,hb⟩ := mem_cy.mp hx
      refine ⟨crimp d • cross x y, ?_, by rw [map_smul, bd_cross ha, hb]; simp [smul_smul]⟩
      simpa [At, add_assoc] using (ha.cross hy).smul (crimp d))

@[simp] theorem outer_mark (x : Cy C d) (y : Cy D e) :
    outer (mark x) (mark y) = mark ⟨cross x y, cross_cy x.property y.property⟩ := rfl

@[simp] theorem aug_outer (x : V C d) (y : V D e) :
    V.aug (outer x y) = V.aug x * V.aug y := by
  obtain ⟨x,rfl⟩ := rep x; obtain ⟨y,rfl⟩ := rep y
  simp

theorem outer_run {D' : Type 1} [Category.{0} D'] (F : C ⥤ E) (G : D ⥤ D')
    (x : V C d) (y : V D e) :
    outer (run F x) (run G y) = run (F.prod G) (outer x y) := by
  obtain ⟨x,rfl⟩ := rep x; obtain ⟨y,rfl⟩ := rep y
  simp [cross_push]

/-! ### Points -/

def point (X : C) : Row C := dab ((Functor.const (Wire 0)).obj X)

@[simp] theorem aug_point (X : C) : aug (point X) = 1 := aug_dab _
@[simp] theorem bd_point (X : C) : bd (point X) = 0 := bd_vertex _
theorem at_point (X : C) : At 0 (point X) := at_dab _

@[simp] theorem push_point (F : C ⥤ D) (X) :
    push F (point X) = point (F.obj X) := by
  unfold point; rw [push_dab]
  congr 1
  exact CategoryTheory.Functor.ext (fun _ => rfl) (by
    intros
    change F.map (𝟙 X) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp)

theorem point_cross (X : C) (y : Row D) : cross (point X) y = push (Prod.sectR X D) y := by
  induction y using Row.ind with
  | tile n p =>
    let s : Split 0 n n := ⟨zero_add _⟩
    have hr : project (A := Bit) s.r = 𝟭 _ := gridExt fun x i =>
      congrArg x.c (Fin.ext (zero_add _))
    rw [point, cross_dab s, push_dab, sew, hr]
    rfl
  | _ => simp_all

theorem cross_point (x : Row C) (Y : D) : cross x (point Y) = push (Prod.sectL C Y) x := by
  induction x using Row.ind with
  | tile n p =>
    rw [point, cross_dab (.std ..), push_dab]
    rfl
  | _ => simp_all

end BSD.P6.PathMark.Paint
end
end OAI.NumberTheory.BirchSwinnertonDyer
