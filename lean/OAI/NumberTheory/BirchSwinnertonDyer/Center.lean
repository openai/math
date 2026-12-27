module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.TowerRel
public import Mathlib.CategoryTheory.Center.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change

/-!
# Center compatibility

Action of the center of a coefficient category on sheaves and towers.
Also the natural action of center elements in matrix categories.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.CatCenter
open _root_.CategoryTheory _root_.CategoryTheory.CatCenter
open BSD.P2 BSD.SharedCat
open CategoryTheory Limits


section
variable {C D : Type*} [Category* C] [Category* D]

/-- F carries c to d, in each object. -/
def Resp (F : C ⥤ D) (c : CatCenter C) (d : CatCenter D) : Prop :=
  ∀ x, F.map (c.app x) = d.app _

theorem Resp.comp {D' : Type*} [Category* D'] {F : C ⥤ D} {G : D ⥤ D'}
    {c d e} (h : Resp F c d) (h' : Resp G d e) : Resp (F ⋙ G) c e :=
  fun x => (congrArg G.map (h x)).trans (h' _)

variable [Abelian C] [Abelian D]
variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]

def sh (c : CatCenter C) (X : Sh I T C) : End X where
  app _ :=
    { app := fun _ => c.app _
      naturality := fun _ _ _ => c.naturality _ }
  naturality _ _ _ := NatTrans.ext (funext fun _ => c.naturality _)

omit [Abelian C] [AddCommGroup T] [IsOrderedAddMonoid T] [Finite I] [LinearOrder I] in
theorem sh_nat (c : CatCenter C) {X Y : Sh I T C} (f : X ⟶ Y) :
    f ≫ c.sh Y = c.sh X ≫ f :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => c.naturality _))

omit [AddCommGroup T] [IsOrderedAddMonoid T] [LinearOrder I] in
theorem gamma (c : CatCenter C) (X : Sh I T C) (x : T) :
    (Γmap (c.sh X)).app x = c.app ((Γ X).obj x) := by
  change limMap ((c.sh X).app x) = c.app (limit (X.obj x))
  apply limit.hom_ext
  intro j
  rw [limMap_π]
  exact c.naturality _

open scoped Cut

def tower (X : Sh I T C) (ps : List (Cut T)) : CatCenter C →+* TowerEnd X ps where
  toFun c := TowerEnd.mk (fun _ _ => c.sh _) (fun _ _ _ _ _ => (c.sh_nat _).symm)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable {X : Sh I T C} {Y : Sh J U D}

omit [Finite I] [LinearOrder I] in
theorem slot_tower (ps) (c : CatCenter C) (qs) (h) :
    TowerEnd.slot qs h (tower X ps c) = c.sh _ := rfl

omit [Finite I] [LinearOrder I] in
theorem tower_comm (ps) (c : CatCenter C) {qs} (b : TowerEnd X qs) :
    (tower X ps c).Comm b :=
  fun _ _ _ => c.sh_nat _

variable {c : CatCenter C} {d : CatCenter D} {F : C ⥤ D} {τ : TMap T U}

theorem Resp.natRel (h : Resp F c d) (S : Txn F τ X Y) :
    S.NatRel S (c.sh X) (d.sh Y) := by
  intro x
  rw [gamma, h, gamma]
  exact (d.naturality _).symm

theorem Resp.towerRel (h : Resp F c d) (S : Txn F τ X Y) (ps qs) :
    S.TowerRel (tower X ps c) (tower Y qs d) :=
  by intros _ _ _ _ _ _ _ _; exact h.natRel _

end

universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
variable [Preadditive P] [Preadditive Q] [Preadditive R]

def obs : CatCenter P →+* CatCenter (Obj P) where
  toFun c := Obj.changeNat c
  map_zero' := by
    simpa using! Obj.changeNat_add (F := 𝟭 P) (G := 𝟭 P) 0 0
  map_add' := Obj.changeNat_add
  map_mul' _ _ := Obj.changeNat_comp _ _
  map_one' := Obj.changeNat_id

theorem resp_reps (c : CatCenter P) : Resp (reps P) c (obs c) := fun _ => rfl

variable {c : CatCenter P} {d : CatCenter Q} {e : CatCenter R}

def test (c : CatCenter P) (T : TestAb P) : T ⟶ T := (Additive.preNat c).app T

theorem obs_app (c : CatCenter P) (X : Obj P) (T : TestAb P) :
    ((obs c).app X).hom.app T = X.obj.map (c.test T) := rfl

theorem Resp.change {F : P ⥤ Q} [F.Additive] (h : Resp F c d) :
    Resp (Obj.change F) (obs c) (obs d) := by
  intro X
  ext T : 3
  exact congrArg X.obj.map (show c.test _ = (TestAb.restrict F).map (d.test T) from by
    ext Y : 3; exact congrArg T.obj.map (h Y))

variable (μ : BiAdd P Q R)

theorem resp_day_right (h : ∀ Y, Resp (μ.right Y) c e) (Y) :
    Resp (μ.day.right Y) (obs c) (obs e) := by
  intro X
  ext T : 3
  refine (μ.day_map_id_right _ _ _).trans ?_
  exact congrArg X.obj.map (show c.test _ = (μ.observer Y).map (e.test T) from by
    ext x : 3
    exact congrArg Y.obj.map
      (show (μ.focus T).map (c.app x) = (μ.focusFunctor.map (e.test T)).app x from by
        ext y : 3
        exact congrArg T.obj.map (h y x)))

theorem resp_day_left (h : ∀ X, Resp (μ.left X) d e) (X) :
    Resp (μ.day.left X) (obs d) (obs e) := by
  intro Y
  ext T : 3
  refine (μ.day_map_id_left _ _ _).trans ?_
  exact congrArg X.obj.map (show (μ.observerFunctor.map ((obs d).app Y)).app T =
      (μ.observer Y).map (e.test T) from by
    ext x : 3
    exact congrArg Y.obj.map
      (show d.test _ = (μ.focusFunctor.map (e.test T)).app x from by
        ext y : 3
        exact congrArg T.obj.map (h x y)))

end CategoryTheory.CatCenter

namespace BSD.Log
open _root_.CategoryTheory CategoryTheory CatCenter

variable {R R' A : Type*} [Ring R] [Ring R'] [Ring A]
variable {m n r : Type*}

def wash (x : R) (p : Matrix m n R) : Matrix m n R := p.map (x * ·)

theorem wash_mul [Fintype n] (x : R) (p : Matrix m n R) (q : Matrix n r R) :
    wash x p * q = wash x (p * q) := by
  ext
  simp [wash, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem mul_wash [Fintype n] (x : R) (p : Matrix m n R) (q : Matrix n r R)
    (h : ∀ i j, Commute (p i j) x) :
    p * wash x q = wash x (p * q) := by
  rw [← wash_mul]
  ext
  simp only [wash, Matrix.mul_apply, Matrix.map_apply, ← mul_assoc, (h _ _).eq]

def Rinses (X : Raw R) (x : R) (f : X ⟶ X) : Prop :=
  f.matrix = wash x X.proj

namespace Rinses
variable {X Y : Raw R} {x y : R} {f g : X ⟶ X}

theorem unique (h : Rinses X x f) (k : Rinses X x g) : f = g :=
  Proj.Hom.ext_matrix (h.trans k.symm)

theorem post (h : Rinses X x f) (u : Y ⟶ X) :
    (u ≫ f).matrix = wash x u.matrix := by
  rw [Proj.Hom.matrix_comp, h, wash_mul, u.left_matrix]

theorem pre (h : Rinses X x f) (u : X ⟶ Y) (hu : ∀ i j, Commute (u.matrix i j) x) :
    (f ≫ u).matrix = wash x u.matrix := by
  rw [Proj.Hom.matrix_comp, h, mul_wash _ _ _ hu, u.right_matrix]

theorem comp (h : Rinses X x f) (k : Rinses X y g) : Rinses X (y*x) (f ≫ g) := by
  rw [Rinses, k.post, h]
  ext; exact (mul_assoc ..).symm

theorem baseChange (h : Rinses X x f) (φ : R →+* R') :
    Rinses ((Raw.baseChange φ).obj X) (φ x) ((Raw.baseChange φ).map f) := by
  rw [Rinses, Raw.matrix_baseChange, Raw.proj_baseChange, h]
  ext i j; exact map_mul φ x (X.proj i j)

end Rinses

structure Clear (x : R) (S : Subring R) : Prop where
  mem : x ∈ S
  commute : ∀ {y}, y ∈ S → Commute y x

namespace Clear
variable {S T U : Subring R} {x : R}

def app (h : Clear x S) (X : RawOver S) : X ⟶ X :=
  RawOver.liftHom (Raw.hom (wash x X.raw.proj) (by rw [wash_mul, X.raw.proj_idem]) (by
    rw [mul_wash, X.raw.proj_idem]
    exact fun i j => h.commute (X.raw_over i j))) fun i j => S.mul_mem h.mem (X.raw_over i j)

theorem rinse (h : Clear x S) (X : RawOver S) :
    Rinses X.raw x (h.app X).raw := rfl

def center (h : Clear x S) : CatCenter (RawOver S) where
  app X := h.app X
  naturality {X Y} f := Proj.Hom.raw_ext (Proj.Hom.ext_matrix
    (((h.rinse Y).post f.raw).trans ((h.rinse X).pre f.raw
      (fun i j => h.commute (f.raw_over i j))).symm))

def centers (φ : A →+* R) (h : ∀ a, Clear (φ a) S) : A →+* CatCenter (RawOver S) where
  toFun a := (h a).center
  map_one' := CatCenter.ext _ _ fun X => Proj.Hom.raw_ext (Proj.Hom.ext_matrix (by
    ext i j; change φ 1 * _ = _; rw [map_one, one_mul]; rfl))
  map_zero' := CatCenter.ext _ _ fun X => Proj.Hom.raw_ext (Proj.Hom.ext_matrix (by
    ext i j; change φ 0 * _ = _; rw [map_zero, zero_mul]; rfl))
  map_mul' a b := CatCenter.ext _ _ fun X => Proj.Hom.raw_ext (by
    rw [mul_app']
    refine ((h _).rinse X).unique ?_
    rw [map_mul]
    exact ((h b).rinse X).comp ((h a).rinse X))
  map_add' a b := CatCenter.ext _ _ fun X => Proj.Hom.raw_ext (Proj.Hom.ext_matrix (by
    ext i j; change φ (a+b) * _ = _; rw [map_add, add_mul]; rfl))

theorem resp_enlarge (e : S ≤ T) (h : Clear x S) (k : Clear x T) :
    Resp (RawOver.enlarge e) h.center k.center := fun _ => rfl

theorem resp_baseChange {T' : Subring R'} (φ : R →+* R') (hφ : ∀ a ∈ S, φ a ∈ T')
    (h : Clear x S) {y} (k : Clear y T') (e : φ x = y) :
    Resp (RawOver.baseChange φ hφ) h.center k.center := by
  subst y
  intro X
  exact Proj.Hom.raw_ext (((h.rinse X).baseChange φ).unique (k.rinse _))

variable (K : Kronecker (RawOver.ctrl S) (RawOver.ctrl T) (RawOver.ctrl U))

theorem resp_right (h : Clear x S) (k : Clear x U) (Y) :
    Resp (K.biAdd.right Y) h.center k.center := by
  intro X
  refine Proj.Hom.raw_ext (Proj.Hom.ext_matrix ?_)
  ext i j
  exact mul_assoc x (X.raw.proj i.1 j.1) (Y.raw.proj i.2 j.2)

theorem resp_left (e : S ≤ U) (h : Clear x T) (k : Clear x U) (X) :
    Resp (K.biAdd.left X) h.center k.center := by
  intro Y
  refine Proj.Hom.raw_ext (Proj.Hom.ext_matrix ?_)
  ext i j
  exact (k.commute (e (X.raw_over i.1 j.1))).left_comm (Y.raw.proj i.2 j.2)

end Clear
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
