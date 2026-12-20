module
public import OAI.NumberTheory.BSD.AG.Stage.Basic

/-!
# Splitting axes of a stage

Maps to and from stages by their cell coordinates. Splitting the stage
as a product with one curve (or one tower cell). Empty and singleton stages.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)

/-! ## Get and assemble -/

variable {E : Geo} {A : Type} [CommRing A] {t : Bool} {I J : Scope} {i j : Axis}
variable {R : LR} {X : Space}

abbrev Factor (E : Geo) (t : Bool) (i : Axis) : Space :=
  cell (i.color.geo E) (mode t i)

section
variable (E A t J i)

def get : Hom (stage E A t J) (Factor E t i) :=
  (power.get E t J i).comp (snd E A t J)

@[implicit_reducible]
def getBase : Hom (stage E A t J) ((Spec A).prod (Factor E t i)) :=
  (base E A t J).pair (get E A t J i)

@[implicit_reducible]
def coordBase : Hom (stage E A t J) ((Spec A).prod (Curve (i.color.geo E))) :=
  (base E A t J).pair (coord E A t J i)

end

theorem getBase_isOver : (getBase E A t J i).IsOver A := fun _ => rfl
theorem coordBase_isOver : (coordBase E A t J i).IsOver A := fun _ => rfl

theorem getBase_apply (p : stage E A t J R) :
    getBase E A t J i p = (p.1, get E A t J i p) := rfl

theorem coordBase_apply (p : stage E A t J R) :
    coordBase E A t J i p = (p.1, coord E A t J i p) := rfl

@[simp] theorem getBase_fst (p : stage E A t J R) : (getBase E A t J i p).1 = p.1 := rfl
@[simp] theorem getBase_snd (p : stage E A t J R) :
    (getBase E A t J i p).2 = get E A t J i p := rfl
@[simp] theorem coordBase_fst (p : stage E A t J R) : (coordBase E A t J i p).1 = p.1 := rfl
@[simp] theorem coordBase_snd (p : stage E A t J R) :
    (coordBase E A t J i p).2 = coord E A t J i p := rfl

theorem get_apply (p : stage E A t J R) (hi : i ∈ J) :
    get E A t J i p = p.2 ⟨i,hi⟩ := power.get_apply _ hi

theorem get_of_notMem (hi : i ∉ J) : get E A t J i = 0 := by
  rw [get, power.get_of_notMem hi]; rfl

theorem coordQ_eq (q : ℚ) :
    coordQ E A t J i q = (cell.evalQ _ _ q).comp (get E A t J i) := rfl

theorem get_false : get E A false J i = coord E A false J i :=
  Hom.ext _ _ fun p => (cell.evalQ_one_false (get E A false J i p)).symm

theorem getBase_false : getBase E A false J i = coordBase E A false J i := by
  rw [getBase, get_false]; rfl

theorem get_resize (hi : i ∈ J) (p : stage E A t I R) :
    get E A t J i (resize E A t I J p) = get E A t I i p := by
  rw [get_apply _ hi]
  rfl

theorem get_comp_resize (hi : i ∈ J) :
    (get E A t J i).comp (resize E A t I J) = get E A t I i :=
  Hom.ext _ _ (get_resize hi)

theorem getBase_comp_resize (hi : i ∈ J) :
    (getBase E A t J i).comp (resize E A t I J) = getBase E A t I i :=
  Hom.ext _ _ fun p => Prod.ext rfl (get_resize hi p)

theorem coordBase_comp_resize (hi : i ∈ J) :
    (coordBase E A t J i).comp (resize E A t I J) = coordBase E A t I i :=
  Hom.ext _ _ fun p => Prod.ext rfl (coord_resize hi p)

@[simp] theorem get_origin (p : Spec A R) : get E A t J i (origin E A t J p) = 0 :=
  power.get_zero

@[simp] theorem get_comp_origin : (get E A t J i).comp (origin E A t J) = 0 :=
  Hom.ext _ _ get_origin

theorem ext_get {p q : stage E A t J R} (hbase : p.1 = q.1)
    (h : ∀ i ∈ J, get E A t J i p = get E A t J i q) : p = q :=
  ext hbase fun i hi _ => by rw [coordQ_eq, Hom.comp_apply, h i hi, Hom.comp_apply]

theorem hom_ext_get {f g : Hom X (stage E A t J)}
    (hbase : (base E A t J).comp f = (base E A t J).comp g)
    (h : ∀ i ∈ J, (get E A t J i).comp f = (get E A t J i).comp g) :
    f = g :=
  hom_ext hbase fun i hi _ => by rw [coordQ_eq, Hom.comp_assoc, h i hi, Hom.comp_assoc]

section
variable (b : Hom X (Spec A)) (f : ∀ i ∈ J, Hom X (Factor E t i))

def assemble : Hom X (stage E A t J) :=
  b.pair (Hom.pi fun i => f i.val i.property)

@[simp] theorem base_comp_assemble :
    (base E A t J).comp (assemble b f) = b := rfl

@[simp] theorem assemble_fst (x : X R) : (assemble b f x).1 = b x := rfl

theorem get_assemble (hi : i ∈ J) (x : X R) :
    get E A t J i (assemble b f x) = f i hi x := by rw [get_apply _ hi]; rfl

theorem get_comp_assemble (hi : i ∈ J) :
    (get E A t J i).comp (assemble b f) = f i hi :=
  Hom.ext _ _ (get_assemble _ _ hi)

theorem coord_false_comp_assemble (f : ∀ i ∈ J, Hom X (Curve (i.color.geo E)))
    (hi : i ∈ J) :
    (coord E A false J i).comp (assemble b f) = f i hi := by
  rw [← get_false, get_comp_assemble _ _ hi]

end

/-! ## Put a factor -/

section

variable (i : Axis) (f : Hom X (stage E A t I)) (g : Hom X (Factor E t i))

/-- Resize a map, setting the coordinate at `i` (if present) to `g`. -/
def put (J : Scope) : Hom X (stage E A t J) :=
  assemble ((base E A t I).comp f) fun j _ =>
    if h : i = j then h ▸ g else (get E A t I j).comp f

@[simp] theorem base_comp_put :
    (base E A t J).comp (put i f g J) = (base E A t I).comp f := rfl

@[simp] theorem put_fst (x : X R) : (put i f g J x).1 = (f x).1 := rfl

theorem get_comp_put (hi : i ∈ J) :
    (get E A t J i).comp (put i f g J) = g := by
  rw [put, get_comp_assemble _ _ hi, dite_eq_left rfl]

theorem get_put (hi : i ∈ J) (x : X R) : get E A t J i (put i f g J x) = g x :=
  congrArg (fun k => k x) (get_comp_put i f g hi)

theorem get_comp_put_ne (hj : j ∈ J) (h : j ≠ i) :
    (get E A t J j).comp (put i f g J) = (get E A t I j).comp f := by
  rw [put, get_comp_assemble _ _ hj, dite_eq_right (Ne.symm h)]

theorem get_put_ne (hj : j ∈ J) (h : j ≠ i) (x : X R) :
    get E A t J j (put i f g J x) = get E A t I j (f x) :=
  congrArg (fun k => k x) (get_comp_put_ne i f g hj h)

theorem resize_comp_put (h : I ⊆ J.erase i) :
    (resize E A t J I).comp (put i f g J) = f := by
  refine hom_ext_get rfl fun j hj => ?_
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp (h hj)
  rw [← Hom.comp_assoc, get_comp_resize hj, get_comp_put_ne _ _ _ hj' hne]

end

/-! ## Empty and singleton -/

@[simp] theorem origin_comp_base_empty :
    (origin E A t ∅).comp (base E A t ∅) = Hom.id _ :=
  hom_ext_get rfl fun _ hi => (Finset.notMem_empty _ hi).elim

theorem base_empty_isIso : (base E A t ∅).IsIso :=
  ⟨_, origin_comp_base_empty, base_comp_origin⟩

theorem origin_empty_isIso : (origin E A t ∅).IsIso :=
  ⟨_, base_comp_origin, origin_comp_base_empty⟩

section
variable (E A t i)

/-- Identify a singleton stage with its one factor over base. -/
def axisCell : Hom ((Spec A).prod (Factor E t i)) (stage E A t {i}) :=
  put i ((origin E A t {i}).comp (Hom.fst _ _)) (Hom.snd _ _) {i}

/-- Identify a singleton ordinary stage with its curve over base. -/
def axis : Hom ((Spec A).prod (Curve (i.color.geo E))) (stage E A false {i}) :=
  axisCell E A false i

end

theorem axisCell_isOver : (axisCell E A t i).IsOver A := fun _ => rfl
theorem axis_isOver : (axis E A i).IsOver A := axisCell_isOver

@[simp] theorem base_comp_axisCell :
    (base E A t {i}).comp (axisCell E A t i) = Hom.fst _ _ := rfl
@[simp] theorem base_comp_axis :
    (base E A false {i}).comp (axis E A i) = Hom.fst _ _ := rfl

@[simp] theorem axisCell_fst (p : ((Spec A).prod (Factor E t i)) R) :
    (axisCell E A t i p).1 = p.1 := rfl
@[simp] theorem axis_fst (p : ((Spec A).prod (Curve (i.color.geo E))) R) :
    (axis E A i p).1 = p.1 := rfl

@[simp] theorem get_axisCell (p : ((Spec A).prod (Factor E t i)) R) :
    get E A t {i} i (axisCell E A t i p) = p.2 :=
  get_put i _ _ (Finset.mem_singleton_self i) p

@[simp] theorem get_comp_axisCell :
    (get E A t {i} i).comp (axisCell E A t i) = Hom.snd _ _ :=
  Hom.ext _ _ get_axisCell

@[simp] theorem coord_axis (p : ((Spec A).prod (Curve (i.color.geo E))) R) :
    coord E A false {i} i (axis E A i p) = p.2 := by
  rw [← get_false, axis, get_axisCell]

@[simp] theorem coord_comp_axis :
    (coord E A false {i} i).comp (axis E A i) = Hom.snd _ _ :=
  Hom.ext _ _ coord_axis

@[simp] theorem getBase_comp_axisCell :
    (getBase E A t {i} i).comp (axisCell E A t i) = Hom.id _ :=
  Hom.ext _ _ fun p => Prod.ext rfl (get_axisCell p)

@[simp] theorem coordBase_comp_axis :
    (coordBase E A false {i} i).comp (axis E A i) = Hom.id _ :=
  Hom.ext _ _ fun p => Prod.ext rfl (coord_axis p)

theorem axisCell_comp_getBase :
    (axisCell E A t i).comp (getBase E A t J i) = resize E A t J {i} :=
  Hom.ext _ _ fun p => ext_get rfl fun j hj => by
    obtain rfl := Finset.mem_singleton.mp hj
    rw [Hom.comp_apply, get_resize hj, get_axisCell]
    rfl

theorem axis_comp_coordBase :
    (axis E A i).comp (coordBase E A false J i) = resize E A false J {i} := by
  rw [axis, ← getBase_false, axisCell_comp_getBase]

@[simp] theorem axisCell_comp_getBase_singleton :
    (axisCell E A t i).comp (getBase E A t {i} i) = Hom.id _ :=
  axisCell_comp_getBase.trans resize_self

@[simp] theorem axis_comp_coordBase_singleton :
    (axis E A i).comp (coordBase E A false {i} i) = Hom.id _ :=
  axis_comp_coordBase.trans resize_self

theorem axisCell_isIso : (axisCell E A t i).IsIso :=
  ⟨_, getBase_comp_axisCell, axisCell_comp_getBase_singleton⟩

theorem axis_isIso : (axis E A i).IsIso := axisCell_isIso

theorem getBase_singleton_isIso : (getBase E A t {i} i).IsIso :=
  ⟨_, axisCell_comp_getBase_singleton, getBase_comp_axisCell⟩

theorem coordBase_singleton_isIso : (coordBase E A false {i} i).IsIso :=
  ⟨_, axis_comp_coordBase_singleton, coordBase_comp_axis⟩

@[simp] theorem axis_zero (p : Spec A R) :
    axis E A i (p,0) = origin E A false {i} p :=
  ext_false rfl fun _ hj => by
    obtain rfl := Finset.mem_singleton.mp hj
    rw [coord_axis, coord_origin]

/-! ## Split -/

section
variable (E A t J i)

@[implicit_reducible]
def splitCell :
    Hom (stage E A t J) ((stage E A t (J.erase i)).prod (Factor E t i)) :=
  (resize E A t J (J.erase i)).pair (get E A t J i)

def joinCell :
    Hom ((stage E A t (J.erase i)).prod (Factor E t i)) (stage E A t J) :=
  put i (Hom.fst _ _) (Hom.snd _ _) J

@[implicit_reducible]
def «split» :
    Hom (stage E A false J) ((stage E A false (J.erase i)).prod (Curve (i.color.geo E))) :=
  (resize E A false J (J.erase i)).pair (coord E A false J i)

def join :
    Hom ((stage E A false (J.erase i)).prod (Curve (i.color.geo E))) (stage E A false J) :=
  joinCell E A false J i

end

theorem splitCell_isOver : (splitCell E A t J i).IsOver A := fun _ => rfl
theorem joinCell_isOver : (joinCell E A t J i).IsOver A := fun _ => rfl
theorem split_isOver : (stage.split E A J i).IsOver A := fun _ => rfl
theorem join_isOver : (join E A J i).IsOver A := joinCell_isOver

theorem splitCell_false : splitCell E A false J i = stage.split E A J i := by
  rw [splitCell, get_false]; rfl

@[simp] theorem resize_comp_joinCell :
    (resize E A t J (J.erase i)).comp (joinCell E A t J i) = Hom.fst _ _ :=
  resize_comp_put i _ _ (fun _ h => h)

@[simp] theorem resize_comp_join :
    (resize E A false J (J.erase i)).comp (join E A J i) = Hom.fst _ _ :=
  resize_comp_joinCell

theorem get_comp_joinCell (hi : i ∈ J) :
    (get E A t J i).comp (joinCell E A t J i) = Hom.snd _ _ :=
  get_comp_put i _ _ hi

theorem coord_comp_join (hi : i ∈ J) :
    (coord E A false J i).comp (join E A J i) = Hom.snd _ _ := by
  rw [← get_false, join, get_comp_joinCell hi]
  rfl

theorem splitCell_comp_joinCell (hi : i ∈ J) :
    (splitCell E A t J i).comp (joinCell E A t J i) = Hom.id _ := by
  let r := resize E A t J (J.erase i)
  let g := get E A t J i
  let j := joinCell E A t J i
  change (r.comp j).pair (g.comp j) = _
  dsimp only [r,g,j]
  rw [resize_comp_joinCell, get_comp_joinCell hi]
  rfl

theorem split_comp_join (hi : i ∈ J) :
    (stage.split E A J i).comp (join E A J i) = Hom.id _ := by
  rw [← splitCell_false, join, splitCell_comp_joinCell hi]
  rfl

@[simp] theorem joinCell_comp_splitCell :
    (joinCell E A t J i).comp (splitCell E A t J i) = Hom.id _ :=
  Hom.ext _ _ fun p => ext_get rfl fun j hj => by
    rw [Hom.comp_apply, joinCell]
    by_cases h : j = i
    · subst j; rw [get_put _ _ _ hj]; rfl
    · rw [get_put_ne _ _ _ hj h]
      exact get_resize (Finset.mem_erase.mpr ⟨h,hj⟩) p

@[simp] theorem join_comp_split :
    (join E A J i).comp (stage.split E A J i) = Hom.id _ := by
  rw [← splitCell_false, join, joinCell_comp_splitCell]

theorem splitCell_isIso (hi : i ∈ J) : (splitCell E A t J i).IsIso :=
  ⟨_, joinCell_comp_splitCell, splitCell_comp_joinCell hi⟩

theorem joinCell_isIso (hi : i ∈ J) : (joinCell E A t J i).IsIso :=
  ⟨_, splitCell_comp_joinCell hi, joinCell_comp_splitCell⟩

theorem split_isIso (hi : i ∈ J) : (stage.split E A J i).IsIso :=
  ⟨_, join_comp_split, split_comp_join hi⟩

theorem join_isIso (hi : i ∈ J) : (join E A J i).IsIso :=
  joinCell_isIso hi

theorem cart_getBase (hi : i ∈ J) :
    Cart (resize E A t J (J.erase i)) (getBase E A t J i)
      (base E A t (J.erase i)) (Hom.fst _ _) where
  comm := rfl
  lifts u v h := by
    let f := u.pair ((Hom.snd _ _).comp v)
    let w := (joinCell E A t J i).comp f
    have hg : (get E A t J i).comp w = (Hom.snd _ _).comp v := by
      dsimp only [w]; rw [← Hom.comp_assoc, get_comp_joinCell hi]; rfl
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · dsimp only [w]; rw [← Hom.comp_assoc, resize_comp_joinCell]; rfl
    · exact Hom.ext _ _ fun x => Prod.ext (congrArg (fun k => k x) h)
        (congrArg (fun k => k x) hg)
    · rintro w' ⟨rfl,rfl⟩
      change w' = (joinCell E A t J i).comp ((splitCell E A t J i).comp w')
      rw [← Hom.comp_assoc, joinCell_comp_splitCell]
      rfl

theorem cart_coordBase (hi : i ∈ J) :
    Cart (resize E A false J (J.erase i)) (coordBase E A false J i)
      (base E A false (J.erase i)) (Hom.fst _ _) := by
  rw [← getBase_false]
  exact cart_getBase hi

end OAI.NumberTheory.BSD.AG.stage
