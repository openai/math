module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Setup.Category
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Tensor via simulating ambient diagrams
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

namespace Setup
variable {R : Arith} {D : Set R.Token} {p : Setup D} {s : Side}


theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Scene.Laws.ok_inv
    {v : Scene D} (h : v.Laws)
    {X Y : s.cat R} {x : v.Tag X} {y : v.Tag Y}
    {i : IsoA X Y} (a : v.Ok x y i.hom) : v.Ok y x i.inv := by
  apply h.mono (z := y) a (Mor.isIso_iff.mp i.hom_isIso).1
  rw [IsoA.inv_hom]
  exact h.identity

/-- Chart: an object X downstairs realizing A upstairs up to allowable iso. -/
structure Chart (X : p.cat s) (A : s.cat R) where
  tag : p.scene.Tag A
  i : IsoA A (p.inc X)
  ok : p.scene.Ok tag (p.tag X) i.hom

def base (X : p.cat s) : Chart X (p.inc X) :=
  ⟨_, IsoA.refl _, p.laws.identity⟩

variable {X Y Z : p.cat s} {A A' B B' C : s.cat R}

/-- Logical relation on arrows, in charts on the endpoints. -/
def Rel (x : Chart X A) (y : Chart Y B) (f : Mor X Y) (g : Mor A B) : Prop :=
  g ≫ₐ y.i.hom = x.i.hom ≫ₐ p.inc.map f

theorem rel_id (x : Chart X A) : Rel x x (aid X) (aid A) := by simp [Rel]

theorem rel_base (f : Mor X Y) : Rel (base X) (base Y) f (p.inc.map f) := by
  simp [Rel, base]

variable {x : Chart X A} {y : Chart Y B} {f f' : Mor X Y} {g g' : Mor A B}

theorem Rel.seq {z : Chart Z C} {f' : Mor Y Z} {g' : Mor B C}
    (a : Rel x y f g) (b : Rel y z f' g') :
    Rel x z (f ≫ₐ f') (g ≫ₐ g') := by
  unfold Rel at *
  rw [Mor.seq_assoc, b, ← Mor.seq_assoc, a, Mor.seq_assoc, AF.map_seq]

theorem Rel.add (a : Rel x y f g) (b : Rel x y f' g') :
    Rel x y (f+f') (g+g') := by
  unfold Rel at *
  rw [Mor.add_seq, a, b, AF.map_add, Mor.seq_add]

theorem Rel.eq (a : Rel x y f g) (b : Rel x y f' g') (e : g = g') : f = f' := by
  subst g'
  exact p.faithful (x.i.hom_isIso.cancel_left.mp (Eq.trans (Eq.symm a) b))

/-- Re-chart A as A'. -/
def To (x : Chart X A) (x' : Chart X A') (f : Mor A A') : Prop :=
  f ≫ₐ x'.i.hom = x.i.hom

theorem Chart.to (x : Chart X A) : To x (base X) x.i.hom := Mor.seq_aid _

theorem same (x : Chart X A) : To x x (aid _) := Mor.aid_seq _

theorem Rel.change {x' : Chart X A'} {y' : Chart Y B'} {u : Mor A A'} {v : Mor B B'}
    {g' : Mor A' B'} (h : Rel x' y' f g') (a : To x x' u) (b : To y y' v)
    (e : g ≫ₐ v = u ≫ₐ g') : Rel x y f g := by
  unfold Rel To at *
  rw [← b, ← Mor.seq_assoc, e, Mor.seq_assoc, h, ← Mor.seq_assoc, a]

/-- Re-chart by precomposition. -/
def Chart.pre (x : Chart X A) (j : IsoA A' A)
    {t : p.scene.Tag A'} (ok : p.scene.Ok t x.tag j.hom) : Chart X A' :=
  ⟨t, j.trans x.i, p.laws.comp ok x.ok⟩

variable (x y)

def realize (g : Mor A B) (h : p.scene.Ok x.tag y.tag g) : Mor X Y :=
  p.lift _ (p.laws.comp (p.laws.ok_inv x.ok) (p.laws.comp h y.ok))

theorem rel_realize (h : p.scene.Ok x.tag y.tag g) :
    Rel x y (realize x y g h) g :=
  (x.i.hom_inv_seq _).symm

def iso (j : IsoA A B) (h : p.scene.Ok x.tag y.tag j.hom) : IsoA X Y where
  hom := realize x y j.hom h
  inv := realize y x j.inv (p.laws.ok_inv h)
  hom_inv := ((rel_realize ..).seq (rel_realize ..)).eq (rel_id _) j.hom_inv
  inv_hom := ((rel_realize ..).seq (rel_realize ..)).eq (rel_id _) j.inv_hom

theorem rel_iso (j : IsoA A B) (h : p.scene.Ok x.tag y.tag j.hom) :
    Rel x y (iso x y j h).hom j.hom :=
  rel_realize x y h

end Setup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

namespace Setup
variable {R : Arith} {D : Set R.Token} {p : Setup D} {s : Side}


/-- Realization of a given tag by a small object. -/
structure Host {A : s.cat R} (t : p.scene.Tag A) where
  obj : p.cat s
  i : IsoA A (p.inc obj)
  ok : p.scene.Ok t (p.tag obj) i.hom

def pairHost (X Y : p.cat s) : Host (p.scene.prod (p.tag X) (p.tag Y)) := by
  apply Classical.choice
  obtain ⟨Z, i, h⟩ := p.closed.prod X.2 Y.2
  exact ⟨⟨⟨Z, (p.closed.ends _ h).2.2⟩, i, p.laws.prod.mpr h⟩⟩

def unitHost (p : Setup D) (s) : Host (p.scene.unit s) := by
  apply Classical.choice
  obtain ⟨Z, i, h⟩ := p.closed.unit s
  exact ⟨⟨⟨Z, p.closed.ends _ h⟩, i, p.laws.unit.mpr h⟩⟩

def fiberHost (X : p.cat .c) : Host (p.scene.fiber (p.tag X)) := by
  apply Classical.choice
  obtain ⟨Z, i, h⟩ := p.closed.fiber X.2
  exact ⟨⟨⟨Z, (p.closed.ends _ h).2⟩, i, p.laws.fiber.mpr h⟩⟩

abbrev pair (X Y : p.cat s) := (pairHost X Y).obj
abbrev unity (p : Setup D) (s) := (unitHost p s).obj
abbrev fiber (X : p.cat .c) := (fiberHost X).obj


def Host.chart {A : s.cat R} {t : p.scene.Tag A} (h : Host t) :
    Chart h.obj A :=
  ⟨_, h.i, h.ok⟩

def unit (p : Setup D) (s) : Chart (p.unity s) (tUnit (s.cat R)) :=
  (unitHost p s).chart

section
variable {X X' Y Y' : p.cat s} {A A' B B' : s.cat R}

def Chart.t (x : Chart X A) (y : Chart Y B) : Chart (pair X Y) (A ⊗ₒ B) :=
  (pairHost X Y).chart.pre (x.i.tensor y.i) (p.laws.tensor x.ok y.ok)

theorem Chart.t_hom (x : Chart X A) (y : Chart Y B) :
    (x.t y).i.hom = x.i.hom ⊗ₐ y.i.hom ≫ₐ (pairHost X Y).i.hom := rfl

theorem To.t {x : Chart X A} {x' : Chart X A'} {y : Chart Y B} {y' : Chart Y B'}
    {a : Mor A A'} {b : Mor B B'} (h : To x x' a) (j : To y y' b) :
    To (x.t y) (x'.t y') (a ⊗ₐ b) := by
  unfold To at *
  rw [Chart.t_hom, Chart.t_hom, ← Mor.seq_assoc, tMap_seq_tMap, h, j]

def pairMap (f : Mor X X') (g : Mor Y Y') : Mor (pair X Y) (pair X' Y') :=
  realize ((base X).t (base Y)) ((base X').t (base Y')) _
    (p.laws.tensor (p.ok f) (p.ok g))


theorem Rel.t {x : Chart X A} {x' : Chart X' A'} {y : Chart Y B} {y' : Chart Y' B'}
    {f : Mor X X'} {g : Mor Y Y'} {a : Mor A A'} {b : Mor B B'}
    (h : Rel x x' f a) (j : Rel y y' g b) :
    Rel (x.t y) (x'.t y') (pairMap f g) (a ⊗ₐ b) := by
  apply Rel.change _ (x.to.t y.to) (x'.to.t y'.to) (g' := p.inc.map f ⊗ₐ p.inc.map g)
  · unfold Rel at *
    rw [tMap_seq_tMap, tMap_seq_tMap, h, j]
  · unfold pairMap
    apply rel_realize
end

variable {X X' : p.cat .c} {A A' : R.C}

def Chart.f (x : Chart X A) : Chart (fiber X) (R.η A) :=
  (fiberHost X).chart.pre (R.η.iso x.i) (p.laws.map x.ok)

theorem Chart.f_hom (x : Chart X A) :
    x.f.i.hom = R.η.map x.i.hom ≫ₐ (fiberHost X).i.hom := rfl

theorem To.f {x : Chart X A} {x' : Chart X A'} {a : Mor A A'}
    (h : To x x' a) : To x.f x'.f (R.η.map a) := by
  unfold To at *
  rw [Chart.f_hom, Chart.f_hom, ← Mor.seq_assoc, ← AF.map_seq, h]

def fiberMap (f : Mor X X') : Mor (fiber X) (fiber X') :=
  realize (base X).f (base X').f _ (p.laws.map (p.ok f))

theorem Rel.f {x : Chart X A} {x' : Chart X' A'} {f : Mor X X'} {a : Mor A A'}
    (h : Rel x x' f a) :
    Rel x.f x'.f (fiberMap f) (R.η.map a) := by
  apply Rel.change _ x.to.f x'.to.f (g' := R.η.map (p.inc.map f))
  · unfold Rel at h
    rw [← AF.map_seq, ← AF.map_seq, h]
  · unfold fiberMap
    apply rel_realize

end Setup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

namespace Setup
variable {R : Arith} {D : Set R.Token} {p : Setup D} {s : Side}


def assoc (X Y Z : p.cat s) :
    IsoA (pair (pair X Y) Z) (pair X (pair Y Z)) :=
  iso (((base X).t (base Y)).t (base Z)) ((base X).t ((base Y).t (base Z)))
    (tAssoc ..) p.laws.assoc

def braid (X Y : p.cat s) : IsoA (pair X Y) (pair Y X) :=
  iso ((base X).t (base Y)) ((base Y).t (base X)) (tBraid ..) p.laws.braid

def left (X : p.cat s) : IsoA (pair (p.unity s) X) X :=
  iso ((unit p s).t (base X)) (base X) (tLUnit _) p.laws.left

def right (X : p.cat s) : IsoA (pair X (p.unity s)) X :=
  iso ((base X).t (unit p s)) (base X) (tRUnit _) p.laws.right

def mul (X Y : p.cat .c) : IsoA (pair (fiber X) (fiber Y)) (fiber (pair X Y)) :=
  iso ((base X).f.t (base Y).f) ((base X).t (base Y)).f (R.ηT.mul ..) p.laws.map_mul

def one (p : Setup D) : IsoA (p.unity .g) (fiber (p.unity .c)) :=
  iso (unit p .g) (unit p .c).f R.ηT.unit p.laws.map_unit


section

variable {X Y Z : p.cat s} {A B C : s.cat R}
    (x : Chart X A) (y : Chart Y B) (z : Chart Z C)

theorem rel_assoc :
    Rel ((x.t y).t z) (x.t (y.t z)) (assoc X Y Z).hom (tAssoc ..).hom :=
  Rel.change (by unfold assoc; apply rel_iso)
    ((x.to.t y.to).t z.to) (x.to.t (y.to.t z.to)) (tAssoc_nat ..).symm

theorem rel_braid : Rel (x.t y) (y.t x) (braid X Y).hom (tBraid ..).hom :=
  Rel.change (by unfold braid; apply rel_iso)
    (x.to.t y.to) (y.to.t x.to) (tBraid_nat ..).symm

theorem rel_left : Rel ((p.unit s).t x) x (left X).hom (tLUnit _).hom :=
  Rel.change (by unfold left; apply rel_iso)
    ((same _).t x.to) x.to (tLUnit_nat _).symm

theorem rel_right : Rel (x.t (p.unit s)) x (right X).hom (tRUnit _).hom :=
  Rel.change (by unfold right; apply rel_iso)
    (x.to.t (same _)) x.to (tRUnit_nat _).symm

end

theorem rel_mul {X Y : p.cat .c} {A B : R.C} (x : Chart X A) (y : Chart Y B) :
    Rel (x.f.t y.f) (x.t y).f (mul X Y).hom (R.ηT.mul ..).hom :=
  Rel.change (by unfold mul; apply rel_iso)
    (x.to.f.t y.to.f) (x.to.t y.to).f (R.ηT.mul_nat ..).symm

theorem rel_one : Rel (p.unit .g) (p.unit .c).f p.one.hom R.ηT.unit.hom := by
  unfold one
  apply rel_iso

end Setup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

namespace Setup
variable {R : Arith} {D : Set R.Token} {p : Setup D} {s : Side}

instance tensor (p : Setup D) (s : Side) : Tensor (p.cat s) where
  tObj := pair
  tMap := pairMap
  tAssoc := assoc
  tBraid := braid
  tUnit := p.unity s
  tLUnit := left
  tRUnit := right
  tMap_aid X Y :=
    ((rel_id (base X)).t (rel_id (base Y))).eq (rel_id _) (tMap_aid ..)
  tMap_seq f f' g g' :=
    (((rel_base f).seq (rel_base f')).t ((rel_base g).seq (rel_base g'))).eq
      (((rel_base f).t (rel_base g)).seq ((rel_base f').t (rel_base g'))) (tMap_seq ..)
  add_tMap f f' g :=
    (((rel_base f).add (rel_base f')).t (rel_base g)).eq
      (((rel_base f).t (rel_base g)).add ((rel_base f').t (rel_base g))) (add_tMap ..)
  tMap_add f g g' :=
    ((rel_base f).t ((rel_base g).add (rel_base g'))).eq
      (((rel_base f).t (rel_base g)).add ((rel_base f).t (rel_base g'))) (tMap_add ..)
  tAssoc_nat f g h :=
    ((((rel_base f).t (rel_base g)).t (rel_base h)).seq (rel_assoc ..)).eq
      ((rel_assoc ..).seq ((rel_base f).t ((rel_base g).t (rel_base h)))) (tAssoc_nat ..)
  tBraid_nat f g :=
    (((rel_base f).t (rel_base g)).seq (rel_braid ..)).eq
      ((rel_braid ..).seq ((rel_base g).t (rel_base f))) (tBraid_nat ..)
  tLUnit_nat f :=
    (((rel_id _).t (rel_base f)).seq (rel_left _)).eq
      ((rel_left _).seq (rel_base f)) (tLUnit_nat ..)
  tRUnit_nat f :=
    (((rel_base f).t (rel_id _)).seq (rel_right _)).eq
      ((rel_right _).seq (rel_base f)) (tRUnit_nat ..)
  tSymmetry X Y :=
    ((rel_braid (base X) (base Y)).seq (rel_braid ..)).eq (rel_id _) (tSymmetry ..)
  tTriangle X Y :=
    ((rel_assoc (base X) (p.unit _) (base Y)).seq ((rel_id _).t (rel_left _))).eq
      ((rel_right _).t (rel_id _)) (tTriangle ..)
  tHexagon X Y Z :=
    ((rel_assoc (base X) (base Y) (base Z)).seq
      ((rel_braid ..).seq (rel_assoc ..))).eq
      (((rel_braid ..).t (rel_id _)).seq
        ((rel_assoc ..).seq ((rel_id _).t (rel_braid ..)))) (tHexagon ..)
  tPentagon W X Y Z :=
    (((rel_assoc (base W) (base X) (base Y)).t (rel_id (base Z))).seq
      ((rel_assoc ..).seq ((rel_id _).t (rel_assoc ..)))).eq
      ((rel_assoc ..).seq (rel_assoc ..)) (tPentagon ..)


@[instance_reducible]
def η (p : Setup D) : TFun (p.cat .c) (p.cat .g) where
  obj := fiber
  map := fiberMap
  mul := mul
  unit := p.one
  map_aid X := (rel_id (base X)).f.eq (rel_id _) (R.η.map_aid _)
  map_seq f g :=
    ((rel_base f).seq (rel_base g)).f.eq ((rel_base f).f.seq (rel_base g).f) (R.η.map_seq ..)
  map_add f g :=
    ((rel_base f).add (rel_base g)).f.eq ((rel_base f).f.add (rel_base g).f) (R.η.map_add ..)
  mul_nat f g :=
    (((rel_base f).f.t (rel_base g).f).seq (rel_mul ..)).eq
      ((rel_mul ..).seq ((rel_base f).t (rel_base g)).f) (R.ηT.mul_nat ..)
  assoc X Y Z :=
    (((rel_mul (base X) (base Y)).t (rel_id (base Z).f)).seq
      ((rel_mul ..).seq (rel_assoc ..).f)).eq
      ((rel_assoc ..).seq (((rel_id _).t (rel_mul ..)).seq (rel_mul ..))) (R.ηT.assoc ..)
  braid X Y :=
    ((rel_mul (base X) (base Y)).seq (rel_braid ..).f).eq
      ((rel_braid ..).seq (rel_mul ..)) (R.ηT.braid ..)
  lunit X :=
    ((rel_one.t (rel_id (base X).f)).seq ((rel_mul ..).seq (rel_left _).f)).eq
      (rel_left _) (R.ηT.lunit ..)
  runit X :=
    (((rel_id (base X).f).t rel_one).seq ((rel_mul ..).seq (rel_right _).f)).eq
      (rel_right _) (R.ηT.runit ..)

end Setup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

namespace Setup
variable {R : Arith} {D : Set R.Token} {p : Setup D} {s : Side}

@[simp] theorem base_i (X : p.cat s) : (base X).i.hom = aid _ := rfl

@[simp] theorem unit_i (p : Setup D) (s) : (p.unit s).i = (p.unitHost s).i := rfl

/-- Inclusion tensor constraints. -/
def monoidal (p : Setup D) (s : Side) : (p.inc (s := s)).Monoidal where
  mul X Y := (pairHost X Y).i
  unit := (p.unitHost s).i
  mul_nat f g := by
    simpa [Rel, Chart.t_hom] using! (rel_base f).t (rel_base g)
  assoc X Y Z := by
    symm
    simpa [Rel, Chart.t_hom] using! rel_assoc (base X) (base Y) (base Z)
  braid X Y := by
    symm
    simpa [Rel, Chart.t_hom] using! rel_braid (base X) (base Y)
  lunit X := by
    symm
    simpa [Rel, Chart.t_hom] using! rel_left (base X)
  runit X := by
    symm
    simpa [Rel, Chart.t_hom] using! rel_right (base X)


def cell (p : Setup D) : AI ((p.inc (s := .c)).seq R.η)
    (p.η.toAF.seq p.inc) where
  app X := (fiberHost X).i
  natural f := by
    simpa [Rel, Chart.f_hom] using! (rel_base f).f

theorem cell_mul (X Y : p.cat .c) :
    (R.ηT.mul _ _).hom ≫ₐ R.η.map ((p.monoidal .c).mul X Y).hom ≫ₐ
      (p.cell.app _).hom =
    (p.cell.app X).hom ⊗ₐ (p.cell.app Y).hom ≫ₐ
      ((p.monoidal .g).mul _ _).hom ≫ₐ p.inc.map (p.η.mul X Y).hom := by
  simpa [Rel, Chart.f_hom, Chart.t_hom] using! rel_mul (base X) (base Y)

theorem cell_unit :
    R.ηT.unit.hom ≫ₐ R.η.map (p.monoidal .c).unit.hom ≫ₐ (p.cell.app _).hom =
    (p.monoidal .g).unit.hom ≫ₐ p.inc.map p.η.unit.hom :=
  rel_one

end Setup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
