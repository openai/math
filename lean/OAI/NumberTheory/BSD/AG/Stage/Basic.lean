module
public import OAI.NumberTheory.BSD.AG.Stage.Defs

/-!
# Basic operations on stages

Coordinate formulas and the resize, base-change and transition maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
open RankCircuits.EC (Geo)

variable {E : Geo} {t : Bool} {I J K : Scope} {i : Axis} {R : LR}

namespace cell

variable {d : Bool}

theorem evalQ_intCast (m : ℤ) (x : cell E d R) :
    evalQ E d m x = m • evalQ E d 1 x := by
  cases d
  · simp
  · let y : ℚ →+ Curve E R := x
    simpa using! map_zsmul y m (1:ℚ)

theorem evalQ_ordinary (hd : d = false) (q : ℚ) (x : cell E d R) :
    evalQ E d q x = ⌊q⌋ • evalQ E d 1 x := by
  subst d
  simp

def divisions (hd : d = true) (x : cell E d R) : ℚ →+ Curve E R where
  toFun q := evalQ E d q x
  map_zero' := by subst d; exact map_zero (show ℚ →+ _ from x)
  map_add' p q := by subst d; exact map_add (show ℚ →+ _ from x) p q

end cell

namespace power

theorem get_of_notMem (hi : i ∉ J) :
    get E t J i = 0 := dite_eq_right hi

@[simp] theorem get_zero : get E t J i (0 : power E t J R) = 0 := by
  unfold get
  split <;> rfl

@[simp] theorem get_add (x y : power E t J R) :
    get E t J i (x+y) = get E t J i x + get E t J i y := by
  unfold get
  split
  · rfl
  · simp

@[simp] theorem coordQ_zero (q : ℚ) :
    coordQ E t J i q (0 : power E t J R) = 0 := by simp [coordQ]

@[simp] theorem coordQ_add (q : ℚ) (x y : power E t J R) :
    coordQ E t J i q (x+y) = coordQ E t J i q x + coordQ E t J i q y := by
  simp [coordQ]

def coordQAddHom (E : Geo) (t : Bool) (J : Scope) (i : Axis) (q : ℚ) :
    power E t J R →+ Curve (i.color.geo E) R where
  toFun x := coordQ E t J i q x
  map_zero' := coordQ_zero q
  map_add' := coordQ_add q

theorem coordQ_of_notMem (hi : i ∉ J) (q : ℚ) :
    coordQ E t J i q = 0 :=
  Hom.ext _ _ fun x => by simp [coordQ, get_of_notMem hi]

theorem coord_of_notMem (hi : i ∉ J) : coord E t J i = 0 :=
  coordQ_of_notMem hi _

theorem coordQ_resize (hi : i ∈ J) (q : ℚ) (x : power E t I R) :
    coordQ E t J i q (resize E t I J x) = coordQ E t I i q x := by
  simp only [coordQ, Hom.comp_apply, get_apply _ hi]
  rfl

theorem coord_proj (d : ℕ+) (x : power E true J R) :
    coord E false J i (proj E J d x) =
      coordQ E true J i (if i.div then (d:ℚ)⁻¹ else 1) x := by
  by_cases hi : i ∈ J
  · rw [coord_false_apply _ hi]; rfl
  · simp [coord_of_notMem hi, coordQ_of_notMem hi]

theorem coord_step (d : ℕ+) (x : power E false J R) :
    coord E false J i (step E J d x) =
      (if i.div then (d:ℕ) else 1) • coord E false J i x := by
  by_cases hi : i ∈ J
  · rw [coord_false_apply _ hi, coord_false_apply _ hi, ← get_apply x hi]
    rfl
  · simp [coord_of_notMem hi]

end power

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace stage

theorem hom_ext {X : Space} {f g : Hom X (stage E A t J)}
    (hbase : (base E A t J).comp f = (base E A t J).comp g)
    (h : ∀ i ∈ J, ∀ q, (coordQ E A t J i q).comp f = (coordQ E A t J i q).comp g) :
    f = g := Hom.ext _ _ fun x =>
  ext (congrArg (fun k => k x) hbase) fun i hi q =>
    congrArg (fun k => k x) (h i hi q)

theorem hom_ext_false {X : Space} {f g : Hom X (stage E A false J)}
    (hbase : (base E A false J).comp f = (base E A false J).comp g)
    (h : ∀ i ∈ J, (coord E A false J i).comp f = (coord E A false J i).comp g) :
    f = g := Hom.ext _ _ fun x =>
  ext_false (congrArg (fun k => k x) hbase) fun i hi =>
    congrArg (fun k => k x) (h i hi)

@[simp] theorem coordQ_one : coordQ E A t J i 1 = coord E A t J i := rfl

theorem coordQ_of_notMem (hi : i ∉ J) (q : ℚ) :
    coordQ E A t J i q = 0 := by
  rw [coordQ, power.coordQ_of_notMem hi]; rfl

theorem coord_of_notMem (hi : i ∉ J) : coord E A t J i = 0 :=
  coordQ_of_notMem hi _

theorem coord_false_apply (x : stage E A false J R) (hi : i ∈ J) :
    coord E A false J i x = x.2 ⟨i,hi⟩ :=
  power.coord_false_apply x.2 hi

theorem coordQ_intCast (m : ℤ) :
    coordQ E A t J i m = m • coord E A t J i :=
  Hom.ext _ _ fun x => cell.evalQ_intCast m (power.get E t J i x.2)

@[simp] theorem coordQ_zero : coordQ E A t J i 0 = 0 := by
  simpa using (coordQ_intCast (E := E) (A := A) (t := t) (J := J) (i := i) 0)

theorem coordQ_ordinary (hi : i.isDiv t = false) (q : ℚ) :
    coordQ E A t J i q = ⌊q⌋ • coord E A t J i :=
  Hom.ext _ _ fun x =>
    cell.evalQ_ordinary ((mode_eq _ _).trans hi) q (power.get E t J i x.2)

def divisions (E : Geo) (A : Type) [CommRing A] (t : Bool) (J : Scope) (i : Axis)
    (hi : i.isDiv t = true) : ℚ →+ Hom (stage E A t J) (Curve (i.color.geo E)) where
  toFun := coordQ E A t J i
  map_zero' := coordQ_zero
  map_add' p q := Hom.ext _ _ fun x =>
    map_add (cell.divisions ((mode_eq _ _).trans hi) (power.get E t J i x.2)) p q

theorem coordQ_add (hi : i.isDiv t = true) (p q : ℚ) :
    coordQ E A t J i (p + q) = coordQ E A t J i p + coordQ E A t J i q :=
  map_add (divisions E A t J i hi) p q

theorem coordQ_natCast_mul (hi : i.isDiv t = true) (m : ℕ) (q : ℚ) :
    coordQ E A t J i (m * q) = m • coordQ E A t J i q := by
  simpa only [nsmul_eq_mul] using! map_nsmul (divisions E A t J i hi) m q

theorem coordQ_intCast_mul (hi : i.isDiv t = true) (m : ℤ) (q : ℚ) :
    coordQ E A t J i (m * q) = m • coordQ E A t J i q := by
  simpa only [zsmul_eq_mul] using! map_zsmul (divisions E A t J i hi) m q

theorem ag_base : AG.base A (stage E A t J) = base E A t J := rfl

@[simp] theorem base_apply (x : stage E A t J R) : base E A t J x = x.1 := rfl
@[simp] theorem snd_apply (x : stage E A t J R) : snd E A t J x = x.2 := rfl

theorem origin_apply (p : Spec A R) : origin E A t J p = (p, 0) := rfl

@[simp] theorem origin_fst (p : Spec A R) : (origin E A t J p).1 = p := rfl

@[simp] theorem O_algebraMap_apply (a : A) (x : stage E A t J R) :
    (algebraMap A (O (stage E A t J)) a).val x = x.1 a := rfl

@[simp] theorem val_algebraMap_apply (a : A) (x : stage E A t J R) :
    algebraMap A (Val (stage E A t J)) a x = x.1 a := rfl

@[simp] theorem base_comp_origin :
    (base E A t J).comp (origin E A t J) = Hom.id _ := rfl

@[simp] theorem coordQ_origin (p : Spec A R) (q : ℚ) :
    coordQ E A t J i q (origin E A t J p) = 0 := power.coordQ_zero q

@[simp] theorem coord_origin (p : Spec A R) :
    coord E A t J i (origin E A t J p) = 0 := coordQ_origin p _

@[simp] theorem coordQ_comp_origin (q : ℚ) :
    (coordQ E A t J i q).comp (origin E A t J) = 0 :=
  Hom.ext _ _ fun p => coordQ_origin p q

@[simp] theorem coord_comp_origin :
    (coord E A t J i).comp (origin E A t J) = 0 := coordQ_comp_origin _

theorem base_isOver : (base E A t J).IsOver A := fun _ => rfl

theorem origin_isOver : (origin E A t J).IsOver A := fun _ => rfl

/-! ## Resize -/

@[simp] theorem base_comp_resize :
    (base E A t J).comp (resize E A t I J) = base E A t I := rfl

@[simp] theorem resize_fst (x : stage E A t I R) : (resize E A t I J x).1 = x.1 := rfl

theorem resize_isOver : (resize E A t I J).IsOver A := fun _ => rfl

theorem coordQ_resize (hi : i ∈ J) (q : ℚ) (x : stage E A t I R) :
    coordQ E A t J i q (resize E A t I J x) = coordQ E A t I i q x :=
  power.coordQ_resize hi q x.2

theorem coord_resize (hi : i ∈ J) (x : stage E A t I R) :
    coord E A t J i (resize E A t I J x) = coord E A t I i x :=
  coordQ_resize hi _ x

theorem coordQ_comp_resize (hi : i ∈ J) (q : ℚ) :
    (coordQ E A t J i q).comp (resize E A t I J) = coordQ E A t I i q :=
  Hom.ext _ _ (coordQ_resize hi q)

theorem coord_comp_resize (hi : i ∈ J) :
    (coord E A t J i).comp (resize E A t I J) = coord E A t I i :=
  coordQ_comp_resize hi _

@[simp] theorem resize_self : resize E A t I I = Hom.id _ :=
  hom_ext rfl fun _ hi q => coordQ_comp_resize hi q

theorem resize_comp_resize (h : I ∩ K ⊆ J) :
    (resize E A t J K).comp (resize E A t I J) = resize E A t I K := by
  refine Hom.ext _ _ fun x => ext rfl fun i hi q => ?_
  rw [Hom.comp_apply, coordQ_resize hi, coordQ_resize hi]
  by_cases hj : i ∈ J
  · rw [coordQ_resize hj]
  · rw [coordQ_of_notMem hj, coordQ_of_notMem (show i ∉ I from fun hi' =>
      hj (h (Finset.mem_inter.mpr ⟨hi', hi⟩)))]
    rfl

@[simp] theorem resize_origin (p : Spec A R) :
    resize E A t I J (origin E A t I p) = origin E A t J p :=
  ext rfl fun _ hi _ => by rw [coordQ_resize hi, coordQ_origin, coordQ_origin]

@[simp] theorem resize_comp_origin :
    (resize E A t I J).comp (origin E A t I) = origin E A t J :=
  Hom.ext _ _ fun p => resize_origin p

/-! ## Base change -/

theorem change_apply (φ : A →+* B) (x : stage E B t J R) :
    stage.change E φ t J x = (x.1.comp φ, x.2) := rfl

@[simp] theorem change_fst (φ : A →+* B) (x : stage E B t J R) :
    (stage.change E φ t J x).1 = x.1.comp φ := rfl

@[simp] theorem coordQ_change (φ : A →+* B) (q : ℚ) (x : stage E B t J R) :
    coordQ E A t J i q (stage.change E φ t J x) = coordQ E B t J i q x := rfl

@[simp] theorem coord_change (φ : A →+* B) (x : stage E B t J R) :
    coord E A t J i (stage.change E φ t J x) = coord E B t J i x := rfl

@[simp] theorem coordQ_comp_change (φ : A →+* B) (q : ℚ) :
    (coordQ E A t J i q).comp (stage.change E φ t J) = coordQ E B t J i q := rfl

@[simp] theorem coord_comp_change (φ : A →+* B) :
    (coord E A t J i).comp (stage.change E φ t J) = coord E B t J i := rfl

@[simp] theorem change_id : stage.change E (RingHom.id A) t J = Hom.id _ := rfl

theorem change_comp (φ : A →+* B) (ψ : B →+* C) :
    stage.change E (ψ.comp φ) t J =
      (stage.change E φ t J).comp (stage.change E ψ t J) := rfl

theorem change_comp_resize (φ : A →+* B) :
    (stage.change E φ t J).comp (resize E B t I J) =
      (resize E A t I J).comp (stage.change E φ t I) := rfl

@[simp] theorem change_origin (φ : A →+* B) (p : Spec B R) :
    stage.change E φ t J (origin E B t J p) = origin E A t J (p.comp φ) := rfl

theorem change_comp_origin (φ : A →+* B) :
    (stage.change E φ t J).comp (origin E B t J) =
      (origin E A t J).comp (Spec.map φ) := rfl

theorem change_cart (φ : A →+* B) :
    Cart (stage.change E φ t J) (base E B t J) (base E A t J) (Spec.map φ) where
  comm := rfl
  lifts u v h := by
    refine ⟨v.pair ((snd E A t J).comp u), ⟨?_, rfl⟩, ?_⟩
    · exact Hom.ext _ _ fun x => Prod.ext (congrArg (fun k => k x) h.symm) rfl
    · rintro w ⟨rfl, rfl⟩
      rfl

/-! ## Projection to levels -/

@[simp] theorem base_comp_proj (d : ℕ+) :
    (base E A false J).comp (proj E A J d) = base E A true J := rfl

@[simp] theorem proj_fst (d : ℕ+) (x : stage E A true J R) :
    (proj E A J d x).1 = x.1 := rfl

theorem proj_isOver (d : ℕ+) : (proj E A J d).IsOver A := fun _ => rfl

theorem change_comp_proj (φ : A →+* B) (d : ℕ+) :
    (stage.change E φ false J).comp (proj E B J d) =
      (proj E A J d).comp (stage.change E φ true J) := rfl

@[simp] theorem base_comp_step (d : ℕ+) :
    (base E A false J).comp (step E A J d) = base E A false J := rfl

@[simp] theorem step_fst (d : ℕ+) (x : stage E A false J R) :
    (step E A J d x).1 = x.1 := rfl

theorem step_isOver (d : ℕ+) : (step E A J d).IsOver A := fun _ => rfl

theorem change_comp_step (φ : A →+* B) (d : ℕ+) :
    (stage.change E φ false J).comp (step E B J d) =
      (step E A J d).comp (stage.change E φ false J) := rfl

@[simp] theorem base_comp_mul (n : ℤ) :
    (base E A t J).comp (mul E A t J n) = base E A t J := rfl

@[simp] theorem mul_fst (n : ℤ) (x : stage E A t J R) :
    (mul E A t J n x).1 = x.1 := rfl

theorem mul_isOver (n : ℤ) : (mul E A t J n).IsOver A := fun _ => rfl

theorem change_comp_mul (φ : A →+* B) (n : ℤ) :
    (stage.change E φ t J).comp (mul E B t J n) =
      (mul E A t J n).comp (stage.change E φ t J) := rfl

theorem coord_proj (d : ℕ+) (x : stage E A true J R) :
    coord E A false J i (proj E A J d x) =
      coordQ E A true J i (if i.div then (d:ℚ)⁻¹ else 1) x :=
  power.coord_proj d x.2

theorem coord_comp_proj (d : ℕ+) :
    (coord E A false J i).comp (proj E A J d) =
      coordQ E A true J i (if i.div then (d:ℚ)⁻¹ else 1) :=
  Hom.ext _ _ fun x => coord_proj d x

@[simp] theorem coord_proj_one (x : stage E A true J R) :
    coord E A false J i (proj E A J 1 x) = coord E A true J i x := by simp [coord_proj]

@[simp] theorem coord_comp_proj_one :
    (coord E A false J i).comp (proj E A J 1) = coord E A true J i :=
  Hom.ext _ _ fun x => coord_proj_one x

theorem coord_step (d : ℕ+) (x : stage E A false J R) :
    coord E A false J i (step E A J d x) =
      (if i.div then (d:ℕ) else 1) • coord E A false J i x :=
  power.coord_step d x.2

theorem coord_comp_step (d : ℕ+) :
    (coord E A false J i).comp (step E A J d) =
      (if i.div then (d:ℕ) else 1) • coord E A false J i :=
  Hom.ext _ _ fun x => coord_step d x

@[simp] theorem coordQ_mul (n : ℤ) (q : ℚ) (x : stage E A t J R) :
    coordQ E A t J i q (mul E A t J n x) = n • coordQ E A t J i q x :=
  map_zsmul (power.coordQAddHom E t J i q) n x.2

@[simp] theorem coord_mul (n : ℤ) (x : stage E A t J R) :
    coord E A t J i (mul E A t J n x) = n • coord E A t J i x :=
  coordQ_mul n _ x

theorem coordQ_comp_mul (n : ℤ) (q : ℚ) :
    (coordQ E A t J i q).comp (mul E A t J n) = n • coordQ E A t J i q :=
  Hom.ext _ _ fun x => coordQ_mul n q x

theorem coord_comp_mul (n : ℤ) :
    (coord E A t J i).comp (mul E A t J n) = n • coord E A t J i :=
  coordQ_comp_mul n _

@[simp] theorem proj_origin (d : ℕ+) (p : Spec A R) :
    proj E A J d (origin E A true J p) = origin E A false J p :=
  ext_false rfl fun _ _ => by simp [coord_proj]

@[simp] theorem proj_comp_origin (d : ℕ+) :
    (proj E A J d).comp (origin E A true J) = origin E A false J :=
  Hom.ext _ _ fun p => proj_origin d p

@[simp] theorem step_origin (d : ℕ+) (p : Spec A R) :
    step E A J d (origin E A false J p) = origin E A false J p :=
  ext_false rfl fun _ _ => by simp [coord_step]

@[simp] theorem step_comp_origin (d : ℕ+) :
    (step E A J d).comp (origin E A false J) = origin E A false J :=
  Hom.ext _ _ fun p => step_origin d p

@[simp] theorem mul_origin (n : ℤ) (p : Spec A R) :
    mul E A t J n (origin E A t J p) = origin E A t J p :=
  ext rfl fun _ _ _ => by simp

@[simp] theorem mul_comp_origin (n : ℤ) :
    (mul E A t J n).comp (origin E A t J) = origin E A t J :=
  Hom.ext _ _ fun p => mul_origin n p

@[simp] theorem step_one : step E A J 1 = Hom.id _ :=
  Hom.ext _ _ fun x => ext_false rfl fun _ _ => by simp [coord_step]

theorem step_mul (d e : ℕ+) :
    step E A J (d * e) = (step E A J d).comp (step E A J e) :=
  Hom.ext _ _ fun x => ext_false rfl fun _ _ => by
    rw [Hom.comp_apply, coord_step, coord_step, coord_step]
    split
    · exact mul_smul _ _ _
    · simp

theorem step_comp_proj_mul (d e : ℕ+) :
    (step E A J e).comp (proj E A J (d * e)) = proj E A J d :=
  Hom.ext _ _ fun x => ext_false rfl fun i _ => by
    rw [Hom.comp_apply, coord_step, coord_proj, coord_proj]
    split
    · next hi =>
        have h : i.isDiv true = true := hi
        have he : (e:ℚ) ≠ 0 := by positivity
        rw [← Hom.nsmul_apply, ← coordQ_natCast_mul h]
        simp [he]
    · simp

@[simp] theorem mul_one_eq_id : stage.mul E A t J 1 = Hom.id _ :=
  Hom.ext _ _ fun x => ext rfl fun _ _ _ => by simp

theorem mul_mul_eq_comp (m n : ℤ) :
    stage.mul E A t J (m * n) = (stage.mul E A t J m).comp (stage.mul E A t J n) :=
  Hom.ext _ _ fun x => ext rfl fun _ _ _ => by
    rw [Hom.comp_apply, coordQ_mul, coordQ_mul, coordQ_mul, mul_smul]

theorem proj_comp_resize (d : ℕ+) :
    (proj E A J d).comp (resize E A true I J) =
      (resize E A false I J).comp (proj E A I d) :=
  Hom.ext _ _ fun x => ext_false rfl fun _ hi => by
    rw [Hom.comp_apply, Hom.comp_apply, coord_proj, coordQ_resize hi,
      coord_resize hi, coord_proj]

theorem step_comp_resize (d : ℕ+) :
    (step E A J d).comp (resize E A false I J) =
      (resize E A false I J).comp (step E A I d) :=
  Hom.ext _ _ fun x => ext_false rfl fun _ hi => by
    rw [Hom.comp_apply, Hom.comp_apply, coord_step, coord_resize hi,
      coord_resize hi, coord_step]

theorem mul_comp_resize (n : ℤ) :
    (mul E A t J n).comp (resize E A t I J) =
      (resize E A t I J).comp (mul E A t I n) :=
  Hom.ext _ _ fun x => ext rfl fun _ hi _ => by
    rw [Hom.comp_apply, Hom.comp_apply, coordQ_mul, coordQ_resize hi,
      coordQ_resize hi, coordQ_mul]

theorem proj_comp_mul (d : ℕ+) (n : ℤ) :
    (proj E A J d).comp (mul E A true J n) =
      (mul E A false J n).comp (proj E A J d) :=
  Hom.ext _ _ fun x => ext_false rfl fun _ _ => by
    rw [Hom.comp_apply, Hom.comp_apply, coord_proj, coordQ_mul, coord_mul, coord_proj]

end stage

end OAI.NumberTheory.BSD.AG
