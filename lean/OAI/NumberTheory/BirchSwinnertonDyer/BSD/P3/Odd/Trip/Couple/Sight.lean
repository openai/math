module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Envelope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WindBreeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.TensorChange

/-!
# Sight

Comparing the integral pair section object with its sensor realizations.
Everything here is at a fixed index; no family constructions yet.
We work over minimal supports for both unary axes and their union.

Notation:
* `q` is an ordered couple of test names; false and true name x and y.
* `t` is `q.sight R p n`, for sensor tests with those primes and exponents.
* `t.S`, `t.SX`, `t.SY` are pair and individual sensors.
* `q.web R a b` is the pair raw wire section object with poles a,b.
* `t.tube h` identifies it (represented after sensor test) with
  the sections at corresponding rectangular twist.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Log

variable (q : Couple) (R : Realization) [R.World] (p : Nat.Primes) (n : ℕ)


abbrev xB : AxBlock ℝ Unit := .of (AxBlock.spot q.x)
abbrev yB : AxBlock ℝ Unit := .of (AxBlock.spot q.y)

/-- Minimal pair support. -/
@[instance_reducible]
def block : AxBlock ℝ Bool where
  k := ⟨fun i => cond i q.y q.x, by
    intro i j
    cases i <;> cases j <;> simp [q.ne, Ne.symm q.ne]⟩
  s := {q.x,q.y}
  mem := by rintro (_|_) <;> simp

@[simp] lemma block_x : q.block.k false = q.x := rfl
@[simp] lemma block_y : q.block.k true = q.y := rfl
@[simp] lemma block_s : q.block.s = {q.x,q.y} := rfl

abbrev xE := AxBlock.spot false
abbrev yE := AxBlock.spot true

lemma xSub : q.xB.Sub xE q.block :=
  ⟨Set.range_subset_iff.mpr fun _ => q.block.mem false, fun _ => rfl⟩
lemma ySub : q.yB.Sub yE q.block :=
  ⟨Set.range_subset_iff.mpr fun _ => q.block.mem true, fun _ => rfl⟩
lemma sep : Disjoint q.xB.s q.yB.s :=
  Set.disjoint_range_iff.mpr fun _ _ => q.ne

abbrev wx : Pole ⥤ RawOver (q.left R) := R.sWire (realAxis q.x)
abbrev wy : Pole ⥤ RawOver (q.right R) := R.sWire (realAxis q.y)

/-- Rectangular raw wire object. -/
abbrev web (a b : Pole) : RawOver (q.pair R) :=
  (q.K R).obj ((q.wx R).obj a) ((q.wy R).obj b)

/-- Package parameters for a test. -/
structure Sight (q : Couple) (R : Realization) (p : Nat.Primes) where
  n : ℕ

abbrev sight : q.Sight R p := ⟨n⟩

namespace Sight

variable {q R p} (t : q.Sight R p)

abbrev S : Sense R p Bool := ⟨t.n, q.block.map phy⟩
abbrev SX : Sense R p Unit := ⟨t.n, q.xB.map phy⟩
abbrev SY : Sense R p Unit := ⟨t.n, q.yB.map phy⟩

omit [R.World] in
lemma xSub : t.SX.B.Sub xE t.S.B := q.xSub.map phy

omit [R.World] in
lemma ySub : t.SY.B.Sub yE t.S.B := q.ySub.map phy

omit [R.World] in
lemma sep : Disjoint t.SX.B.s t.SY.B.s := AxBlock.disjoint_map phy q.sep

abbrev tensor : BiAdd t.SX.P t.SY.P t.S.P :=
  t.SX.tensor t.xSub t.ySub t.sep

abbrev join := LegTwist.joinMap (S := Seam) (L := Leg) t.S.ref xE yE

abbrev square :
    Stack t.tensor.day t.join (t.SX.X 1) (t.SY.X 1) (t.S.X 1) :=
  t.SX.square xE yE t.xSub t.ySub t.sep

abbrev test : RawOver (q.pair R) ⥤ t.S.P :=
  (R.refine p).point t.S.B t.n

/-- Sensor test to the observation category. -/
abbrev δ := Obj.toReps t.test
abbrev δx : RawOver (q.left R) ⥤ Obj t.SX.P := Obj.toReps t.SX.breezeOver
abbrev δy : RawOver (q.right R) ⥤ Obj t.SY.P := Obj.toReps t.SY.breezeOver

abbrev compare :
    (q.K R).biAdd.Compare t.tensor t.SX.breezeOver t.SY.breezeOver t.test :=
  RawOver.compareKron _ _ _ _ _ _

variable {X X' : RawOver (q.left R)} {Y Y' : RawOver (q.right R)}

/-- Identify test on pair object with Day product of individual tests. -/
def cleave (X Y) :
    t.δ.obj ((q.K R).obj X Y) ≅ t.tensor.day.obj (t.δx.obj X) (t.δy.obj Y) :=
  (t.tensor.dayReps.app _ _ ≪≫
    (reps t.S.P).mapIso (t.compare.app X Y)).symm

@[reassoc]
lemma cleave_inv (f : X ⟶ X') (g : Y ⟶ Y') :
    t.tensor.day.map (t.δx.map f) (t.δy.map g) ≫ (t.cleave X' Y').inv =
    (t.cleave X Y).inv ≫ t.δ.map ((q.K R).map f g) := by
  simp only [cleave, Iso.symm_inv, Iso.trans_hom, Functor.mapIso_hom,
    δx, δy, δ, Obj.toReps_map]
  erw [t.tensor.dayReps.naturality_assoc, ← Functor.map_comp, t.compare.naturality, Functor.map_comp]
  exact (Category.assoc ..).symm

@[reassoc]
lemma cleave_hom (f : X ⟶ X') (g : Y ⟶ Y') :
    t.δ.map ((q.K R).map f g) ≫ (t.cleave X' Y').hom =
    (t.cleave X Y).hom ≫ t.tensor.day.map (t.δx.map f) (t.δy.map g) := by
  rw [← cancel_mono (t.cleave X' Y').inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, cleave_inv, Iso.hom_inv_id_assoc]

end Sight

/-- The join of two poles is their rectangular twist, independent of reference. -/
lemma join_unary {P S : Type}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    (r a b : P) :
    Twist.joinMap (S := S) r xE yE (.unary () a) (.unary () b) =
      .unary false a + .unary true b := by
  have e : (Twist.base r : Twist Unit P S) = .unary () r := by ext <;> simp
  have h : (Twist.base r : Twist Bool P S) =
      .unary false r + .unary true r := by
    ext i <;> simp
    cases i <;> simp
  simp [Twist.inflate, Twist.boxplus, e, h]
  abel

/-- Shape at ordinary poles. -/
def shape (a b : Pole) : STw p Bool :=
  STw.ofTT p (.unary false a + .unary true b)

namespace Sight
variable {q R p} (t : q.Sight R p)

omit [R.World] in
lemma join_path (a b : Pole) :
    t.join (STw.path p a) (STw.path p b) = shape p a b := by
  simp [join, shape, STw.path_apply]
  apply LegTwist.ext
  · simp
    exact join_unary _ _ _
  · ext i
    simp [Function.extend]

abbrev joinAt (a b : Pole) := t.join (STw.path p a) (STw.path p b)

omit [R.World] in
lemma join_eq {a b : Pole} {d : STw p Bool} (h : d = shape p a b) : t.joinAt a b = d :=
  (t.join_path ..).trans h.symm

abbrev Rooms (U : Sense R p Unit) := Sh Unit (STw p Unit) (Obj U.P)
abbrev Halls := Sh Bool (STw p Bool) (Obj t.S.P)

abbrev StackOf (A : Rooms t.SX) (B : Rooms t.SY) (C : t.Halls) :=
  Stack t.tensor.day t.join A B C

variable {X X' : RawOver (q.left R)} {Y Y' : RawOver (q.right R)}
    {A A' : Rooms t.SX} {B B' : Rooms t.SY} {C C' : t.Halls}
    {a a' b b' : Pole} {d d' : STw p Bool}

/-- Core comparison at the actual join twist. -/
def touch (s : t.StackOf A B C)
    (u : t.δx.obj X ≅ (Γ A).obj (STw.path p a))
    (v : t.δy.obj Y ≅ (Γ B).obj (STw.path p b)) :
    t.δ.obj ((q.K R).obj X Y) ≅ (Γ C).obj (t.joinAt a b) :=
  t.cleave X Y ≪≫ t.tensor.day.iso u v ≪≫ s.app _ _

variable {s : t.StackOf A B C} {s' : t.StackOf A' B' C'}
    {u : t.δx.obj X ≅ (Γ A).obj (STw.path p a)}
    {v : t.δy.obj Y ≅ (Γ B).obj (STw.path p b)}
    {u' : t.δx.obj X' ≅ (Γ A').obj (STw.path p a')}
    {v' : t.δy.obj Y' ≅ (Γ B').obj (STw.path p b')}

lemma touch_transfer {f : X ⟶ X'} {g : Y ⟶ Y'} {α β}
    {r : (Γ C).obj (t.joinAt a b) ⟶ (Γ C').obj (t.joinAt a' b')}
    (x : t.δx.map f ≫ u'.hom = u.hom ≫ α)
    (y : t.δy.map g ≫ v'.hom = v.hom ≫ β)
    (z : t.tensor.day.map α β ≫ (s'.app _ _).hom = (s.app _ _).hom ≫ r) :
    t.δ.map ((q.K R).map f g) ≫ (t.touch s' u' v').hom =
      (t.touch s u v).hom ≫ r := by
  simp only [touch, Iso.trans_hom, BiAdd.iso_hom, Category.assoc]
  rw [cleave_hom_assoc, BiAdd.comp_map_assoc, x, y, BiAdd.map_comp, Category.assoc, z]

def display (s : t.StackOf A B C)
    (u : t.δx.obj X ≅ (Γ A).obj (STw.path p a))
    (v : t.δy.obj Y ≅ (Γ B).obj (STw.path p b)) (h : d = shape p a b) :
    t.δ.obj ((q.K R).obj X Y) ≅ (Γ C).obj d :=
  t.touch s u v ≪≫ (Γ C).mapIso (eqToIso (t.join_eq h))

lemma display_join : t.display s u v (t.join_path ..) = t.touch s u v := by
  simp [display]

/-- Comparison on rectangular pairs. -/
def tube (h : d = shape p a b) :
    t.δ.obj (q.web R a b) ≅ (Γ (t.S.X 1)).obj d :=
  t.display t.square (t.SX.breeze.app a) (t.SY.breeze.app b) h

lemma tube_join :
    t.tube (t.join_path a b) =
    t.touch t.square (t.SX.breeze.app a) (t.SY.breeze.app b) :=
  display_join t

@[reassoc]
lemma tube_go (h : d = shape p a b) (h' : d' = shape p a' b')
    (x : a ≤ a') (y : b ≤ b') (l : d ≤ d') :
    t.δ.map ((q.K R).map ((q.wx R).go x) ((q.wy R).go y)) ≫ (t.tube h').hom =
      (t.tube h).hom ≫ (Γ (t.S.X 1)).go l := by
  cases (t.join_eq h)
  cases (t.join_eq h')
  rw [tube_join, tube_join]
  exact t.touch_transfer (t.SX.breeze.naturality x) (t.SY.breeze.naturality y)
    (t.square.naturality _ _)


lemma display_hom (h : d = shape p a b) :
    (t.display s u v h).hom =
      (t.cleave X Y).hom ≫ t.tensor.day.map u.hom v.hom ≫
      (s.app _ _).hom ≫ (Γ C).go (t.join_eq h).le := by
  cases (t.join_eq h)
  rw [display_join]
  simp [touch]

lemma tube_hom (h : d = shape p a b) :
    (t.tube h).hom =
      (t.cleave _ _).hom ≫
      t.tensor.day.map (t.SX.breeze.app a).hom (t.SY.breeze.app b).hom ≫
      (t.square.app _ _).hom ≫ (Γ _).go (t.join_eq h).le :=
  t.display_hom h

end Sight

lemma shape_mono {a a' b b'} (x : a ≤ a') (y : b ≤ b') :
    shape p a b ≤ shape p a' b' :=
  (STw.ofTT p).monotone' (add_le_add
    ((LegTwist.unary false).monotone' x) ((LegTwist.unary true).monotone' y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
