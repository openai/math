module
public import Mathlib.Algebra.Group.Subgroup.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.GlobalPush

/-!
# Element additive API

Bundled additive maps, and integer multiples.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
open CategoryTheory

variable {V : Type}
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {U U' : C}

namespace Band.Local
variable {X Y : Band C}


/-! ### Bundled additive homs -/

abbrev preAdd (f : U' ⟶ U) : X.Local U →+ X.Local U' :=
  .mk' (fun x => x.pre f) (by simp)

abbrev preAdd' (x : X.Local U) : (U' ⟶ U) →+ X.Local U' :=
  .mk' x.pre (by simp)

abbrev mapAdd (m : X ⟶ Y) : X.Local U →+ Y.Local U :=
  .mk' (fun x => x.map m) (by simp)

abbrev mapAdd' (x : X.Local U) : (X ⟶ Y) →+ Y.Local U :=
  .mk' x.map (by simp)

variable (F : C ⥤ D) [F.Additive] (e : X.CanPush F)

abbrev pushAdd : X.Local U →+ (X.push F e).Local (F.obj U) :=
  .mk' (push F e) (by simp)

variable {I : Type*}

@[simp] theorem neg_pre (f : U' ⟶ U) (x : X.Local U) :
    (-x).pre f = -x.pre f :=
  _root_.map_neg (preAdd f) _

@[simp] theorem zsmul_pre (f : U' ⟶ U) (n : ℤ) (x : X.Local U) :
    (n • x).pre f = n • x.pre f :=
  _root_.map_zsmul (preAdd f) _ _

@[simp] theorem sum_pre (f : U' ⟶ U) (s : Finset I) (x : I → X.Local U) :
    (∑ i ∈ s, x i).pre f = ∑ i ∈ s, (x i).pre f :=
  _root_.map_sum (preAdd f) _ _

@[simp] theorem pre_neg (x : X.Local U) (f : (U' ⟶ U)) :
    x.pre (-f) = -x.pre f :=
  _root_.map_neg (preAdd' x) _

@[simp] theorem pre_zsmul (x : X.Local U) (n : ℤ) (f : (U' ⟶ U)) :
    x.pre (n • f) = n • x.pre f :=
  _root_.map_zsmul (preAdd' x) _ _

@[simp] theorem pre_sum (x : X.Local U) (s : Finset I) (f : I → (U' ⟶ U)) :
    x.pre (∑ i ∈ s, f i) = ∑ i ∈ s, x.pre (f i) :=
  _root_.map_sum (preAdd' x) _ _

@[simp] theorem neg_map (m : X ⟶ Y) (x : X.Local U) :
    (-x).map m = -x.map m :=
  _root_.map_neg (mapAdd m) _

@[simp] theorem zsmul_map (m : X ⟶ Y) (n : ℤ) (x : X.Local U) :
    (n • x).map m = n • x.map m :=
  _root_.map_zsmul (mapAdd m) _ _

@[simp] theorem sum_map (m : X ⟶ Y) (s : Finset I) (x : I → X.Local U) :
    (∑ i ∈ s, x i).map m = ∑ i ∈ s, (x i).map m :=
  _root_.map_sum (mapAdd m) _ _

@[simp] theorem map_neg (x : X.Local U) (m : (X ⟶ Y)) :
    x.map (-m) = -x.map m :=
  _root_.map_neg (mapAdd' x) _

@[simp] theorem map_zsmul (x : X.Local U) (n : ℤ) (m : (X ⟶ Y)) :
    x.map (n • m) = n • x.map m :=
  _root_.map_zsmul (mapAdd' x) _ _

@[simp] theorem map_sum (x : X.Local U) (s : Finset I) (m : I → (X ⟶ Y)) :
    x.map (∑ i ∈ s, m i) = ∑ i ∈ s, x.map (m i) :=
  _root_.map_sum (mapAdd' x) _ _

@[simp] theorem neg_push (x : X.Local U) :
    (-x).push F e = -x.push F e :=
  _root_.map_neg (pushAdd F e) _

@[simp] theorem zsmul_push (n : ℤ) (x : X.Local U) :
    (n • x).push F e = n • x.push F e :=
  _root_.map_zsmul (pushAdd F e) _ _

@[simp] theorem sum_push (s : Finset I) (x : I → X.Local U) :
    (∑ i ∈ s, x i).push F e = ∑ i ∈ s, (x i).push F e :=
  _root_.map_sum (pushAdd F e) _ _

/-! ### Depth subgroup -/

variable {k : ℝ}

def level (X : Band C) (U : C) (k : ℝ) : AddSubgroup (X.Local U) where
  carrier := {x | x.Depth k}
  zero_mem' := Depth.zero (X := X) (U := U) (k := k)
  add_mem' := fun {x y} => Depth.add (x := x) (y := y) (k := k)
  neg_mem' := fun {x} => Depth.neg (x := x) (k := k)

abbrev appAdd (l : ℝ) : level X U k →+ (U ⟶ X.B k l) :=
  .mk' (fun x => x.val.app x.property l) (fun x y => add_app x.property y.property l)

theorem Depth.zsmul {x : X.Local U} (h : x.Depth k) (n : ℤ) : (n • x).Depth k :=
  (level X U k).zsmul_mem h n

@[reassoc]
theorem zsmul_app {x : X.Local U} (h : x.Depth k) (n : ℤ) (l : ℝ) :
    (n • x).app (h.zsmul n) l = n • x.app h l :=
  _root_.map_zsmul (appAdd (X := X) (U := U) (k := k) l) n ⟨x,h⟩

end Band.Local

namespace Global
variable [Nonempty V] {X Y : Wide V C}

/-! ### Bundled additive homs -/

abbrev preAdd (f : U' ⟶ U) : X.Global U →+ X.Global U' :=
  .mk' (fun x => x.pre f) (by simp)

abbrev preAdd' (x : X.Global U) : (U' ⟶ U) →+ X.Global U' :=
  .mk' x.pre (by simp)

abbrev mapAdd (m : X ⟶ Y) : X.Global U →+ Y.Global U :=
  .mk' (fun x => x.map m) (by simp)

abbrev mapAdd' (x : X.Global U) : (X ⟶ Y) →+ Y.Global U :=
  .mk' x.map (by simp)

variable (F : C ⥤ D) [F.Additive] (e : X.CanPush F)

abbrev pushAdd : X.Global U →+ (X.push F e).Global (F.obj U) :=
  .mk' (push F e) (by simp)

variable {I : Type*}

@[simp] theorem neg_pre (f : U' ⟶ U) (x : X.Global U) :
    (-x).pre f = -x.pre f :=
  _root_.map_neg (preAdd f) _

@[simp] theorem zsmul_pre (f : U' ⟶ U) (n : ℤ) (x : X.Global U) :
    (n • x).pre f = n • x.pre f :=
  _root_.map_zsmul (preAdd f) _ _

@[simp] theorem sum_pre (f : U' ⟶ U) (s : Finset I) (x : I → X.Global U) :
    (∑ i ∈ s, x i).pre f = ∑ i ∈ s, (x i).pre f :=
  _root_.map_sum (preAdd f) _ _

@[simp] theorem pre_neg (x : X.Global U) (f : (U' ⟶ U)) :
    x.pre (-f) = -x.pre f :=
  _root_.map_neg (preAdd' x) _

@[simp] theorem pre_zsmul (x : X.Global U) (n : ℤ) (f : (U' ⟶ U)) :
    x.pre (n • f) = n • x.pre f :=
  _root_.map_zsmul (preAdd' x) _ _

@[simp] theorem pre_sum (x : X.Global U) (s : Finset I) (f : I → (U' ⟶ U)) :
    x.pre (∑ i ∈ s, f i) = ∑ i ∈ s, x.pre (f i) :=
  _root_.map_sum (preAdd' x) _ _

@[simp] theorem neg_map (m : X ⟶ Y) (x : X.Global U) :
    (-x).map m = -x.map m :=
  _root_.map_neg (mapAdd m) _

@[simp] theorem zsmul_map (m : X ⟶ Y) (n : ℤ) (x : X.Global U) :
    (n • x).map m = n • x.map m :=
  _root_.map_zsmul (mapAdd m) _ _

@[simp] theorem sum_map (m : X ⟶ Y) (s : Finset I) (x : I → X.Global U) :
    (∑ i ∈ s, x i).map m = ∑ i ∈ s, (x i).map m :=
  _root_.map_sum (mapAdd m) _ _

@[simp] theorem map_neg (x : X.Global U) (m : (X ⟶ Y)) :
    x.map (-m) = -x.map m :=
  _root_.map_neg (mapAdd' x) _

@[simp] theorem map_zsmul (x : X.Global U) (n : ℤ) (m : (X ⟶ Y)) :
    x.map (n • m) = n • x.map m :=
  _root_.map_zsmul (mapAdd' x) _ _

@[simp] theorem map_sum (x : X.Global U) (s : Finset I) (m : I → (X ⟶ Y)) :
    x.map (∑ i ∈ s, m i) = ∑ i ∈ s, x.map (m i) :=
  _root_.map_sum (mapAdd' x) _ _

@[simp] theorem neg_push (x : X.Global U) :
    (-x).push F e = -x.push F e :=
  _root_.map_neg (pushAdd F e) _

@[simp] theorem zsmul_push (n : ℤ) (x : X.Global U) :
    (n • x).push F e = n • x.push F e :=
  _root_.map_zsmul (pushAdd F e) _ _

@[simp] theorem sum_push (s : Finset I) (x : I → X.Global U) :
    (∑ i ∈ s, x i).push F e = ∑ i ∈ s, (x i).push F e :=
  _root_.map_sum (pushAdd F e) _ _

variable {a : Pole V}

abbrev ofAdd (ha : X.High a) : (U ⟶ X.E a) →+ X.Global U :=
  .mk' (of ha) (of_add ha)

abbrev viewAdd (v : V) : X.Global U →+ (X.band v).Local U :=
  .mk' (fun x => x.view v) (fun _ _ => rfl)

@[simp] theorem of_zsmul (ha : X.High a) (n : ℤ) (f : U ⟶ X.E a) :
    of ha (n • f) = n • of ha f :=
  _root_.map_zsmul (ofAdd ha) n f

@[simp] theorem zsmul_view (n : ℤ) (x : X.Global U) (v : V) :
    (n • x).view v = n • x.view v :=
  _root_.map_zsmul (viewAdd v) n x

theorem Bound.zsmul {x : X.Global U} (h : x.Bound a) (n : ℤ) : (n • x).Bound a := by
  intro v
  rw [zsmul_view]
  exact (h v).zsmul n

@[reassoc]
theorem zsmul_app {x : X.Global U} (ha : X.High a) (h : x.Bound a) (n : ℤ) :
    (n • x).app ha (h.zsmul n) = n • x.app ha h := by
  apply of_injective ha
  simp


def level (X : Wide V C) (U : C) (a : Pole V) : AddSubgroup (X.Global U) where
  carrier := {x | x.Bound a}
  zero_mem' := Bound.zero (X := X) (U := U) (a := a)
  add_mem' := fun {x y} => Bound.add (x := x) (y := y) (a := a)
  neg_mem' := fun {x} => Bound.neg (x := x) (a := a)

abbrev appAdd (ha : X.High a) : level X U a →+ (U ⟶ X.E a) :=
  .mk' (fun x => x.val.app ha x.property) (fun x y => add_app ha x.property y.property)

end Global

section
variable [Nonempty V] {X : Wide V C} {a : Pole V}

@[simp] theorem atBand_zsmul (ha : X.High a) (n : ℤ) (f : U ⟶ X.E a) (v : V) :
    atBand ha (n • f) v = n • atBand ha f v := by
  rw [← Global.of_view, Global.of_zsmul, Global.zsmul_view]; rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
