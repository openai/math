module
public import OAI.NumberTheory.BSD.AG.Stage.Sub
public import OAI.NumberTheory.BSD.AG.Stage.Basic
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Evaluation of rows

Basic laws of the row maps of `Stage.Sub`. In particular:

* Dependence only on coefficients in the scope.
* Pointwise additivity on curve factors.
* Compatibility with change, resize and projection.
* Additivity in admissible coefficients.
* Multiplication by `I` on the auxiliary curve.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

namespace Hom

variable {X Y Z : Space} [AddSpace Z]

theorem zero_comp (f : Hom X Y) : (0 : Hom Y Z).comp f = 0 := rfl

theorem add_comp (g g' : Hom Y Z) (f : Hom X Y) :
    (g + g').comp f = g.comp f + g'.comp f := rfl

theorem neg_comp (g : Hom Y Z) (f : Hom X Y) :
    (-g).comp f = -g.comp f := rfl

theorem sub_comp (g g' : Hom Y Z) (f : Hom X Y) :
    (g - g').comp f = g.comp f - g'.comp f := rfl

theorem nsmul_comp (n : ℕ) (g : Hom Y Z) (f : Hom X Y) :
    (n • g).comp f = n • g.comp f := rfl

theorem zsmul_comp (n : ℤ) (g : Hom Y Z) (f : Hom X Y) :
    (n • g).comp f = n • g.comp f := rfl

theorem sum_comp {ι : Type*} (s : Finset ι) (g : ι → Hom Y Z) (f : Hom X Y) :
    (∑ i ∈ s, g i).comp f = ∑ i ∈ s, (g i).comp f :=
  map_sum (precompAdd f) g s

end Hom

namespace stage

open RankCircuits.EC (Geo)

variable {E : Geo} {A B : Type} [CommRing A] [CommRing B]
variable {u v : A} {s t : Bool} {I J : Scope} {c : Color} {i : Axis} {x y : MarkRow}
variable {R : LR}

/-! ## Admissible coefficients -/

@[simp] theorem toRat_zero : toRat 0 = 0 := by simpa using toRat_ratCast 0
@[simp] theorem toRat_one : toRat 1 = 1 := by simpa using toRat_ratCast 1

@[simp] theorem toRat_intCast (m : ℤ) : toRat m = m := by simpa using toRat_ratCast m
@[simp] theorem toRat_natCast (m : ℕ) : toRat m = m := by simpa using toRat_ratCast m

/-- Coefficient for which `coordQ` is intended. -/
def Admissible (t : Bool) (i : Axis) (q : ℚ) : Prop :=
  i.isDiv t = false → ∃ m : ℤ, q = m

theorem Admissible.of_div (h : i.isDiv t = true) (q : ℚ) : Admissible t i q :=
  fun h' => by simp [h] at h'

theorem Admissible.intCast (m : ℤ) : Admissible t i m :=
  fun _ => ⟨m, rfl⟩

theorem Admissible.zero : Admissible t i 0 := fun _ => ⟨0, by simp⟩

theorem Admissible.one : Admissible t i 1 := fun _ => ⟨1, by simp⟩

/-- Gaussian coefficient for `entry` (ignoring color). -/
structure Coeff (t : Bool) (i : Axis) (z : ℂ) : Prop where
  rat : z ∈ QI
  int : i.isDiv t = false → z ∈ ZI

theorem Admissible.coeff {q : ℚ} (h : Admissible t i q) : Coeff t i q where
  rat := ratCast_mem_QI _
  int hi := by obtain ⟨m, rfl⟩ := h hi; rw [Rat.cast_intCast]; exact intCast_mem _ _

theorem coeff (h : AGRow t c x) (i : Axis) : Coeff t i (x i) :=
  ⟨h.rat i, fun hi => h.int hi⟩

variable {z w : ℂ}

theorem Coeff.adm_re (h : Coeff t i z) : Admissible t i (toRat z.re) := by
  intro hi
  obtain ⟨m, hm⟩ := (h.int hi).1
  exact ⟨m, by rw [hm, toRat_intCast]⟩

theorem Coeff.adm_im (h : Coeff t i z) : Admissible t i (toRat z.im) := by
  intro hi
  obtain ⟨m, hm⟩ := (h.int hi).2
  exact ⟨m, by rw [hm, toRat_intCast]⟩

theorem Coeff.re_eq (h : Coeff t i z) : z.re = toRat z.re := by
  obtain ⟨q, hq⟩ := h.rat.1
  rw [hq, toRat_ratCast]

theorem Coeff.im_eq (h : Coeff t i z) : z.im = toRat z.im := by
  obtain ⟨q, hq⟩ := h.rat.2
  rw [hq, toRat_ratCast]

theorem Coeff.eq (h : Coeff t i z) :
    z = toRat z.re + Complex.I * (toRat z.im : ℂ) :=
  Complex.ext (by simpa using h.re_eq) (by simpa using h.im_eq)

theorem Coeff.decomp (h : Coeff t i z) :
    ∃ a b : ℚ, Admissible t i a ∧ Admissible t i b ∧ z = a + Complex.I * (b:ℂ) :=
  ⟨_, _, h.adm_re, h.adm_im, h.eq⟩

theorem Coeff.real (h : Coeff t i z) (hr : z.im = 0) :
    ∃ a : ℚ, Admissible t i a ∧ z = a :=
  ⟨_, h.adm_re, by simpa [hr] using h.eq⟩

/-! ## Rotation -/

@[simp] theorem rot_E : rot E u t J .E = 0 := rfl

theorem rot_of_not (hu : u^2 ≠ -1) : rot E u t J c = 0 := by
  cases c
  · rfl
  · rw [rot, ite_eq_right hu]

theorem rot_M (hu : u^2 = -1) :
    rot E u t J .M = Curve.rot (algebraMap A (O (stage E A t J)) u) := by
  rw [rot, ite_eq_left hu]

theorem rot_apply (hu : u^2 = -1) (f : Hom (stage E A t J) (Curve (Color.M.geo E)))
    (p : stage E A t J R) :
    rot E u t J .M f p = Curve.turn R (p.1 u) (f p) := by
  rw [rot_M hu]
  exact Curve.rot_apply (by rw [← map_pow, hu, map_neg, map_one]) _ _

open Classical in
def rotAt (E : Geo) (u : A) (c : Color) (p : Spec A R) :
    Curve (c.geo E) R →+ Curve (c.geo E) R :=
  match c with
  | .E => 0
  | .M => if u^2 = -1 then Curve.turn R (p u) else 0

theorem rot_apply_eq_rotAt (f : Hom (stage E A t J) (Curve (c.geo E)))
    (p : stage E A t J R) :
    rot E u t J c f p = rotAt E u c p.1 (f p) := by
  cases c
  · rfl
  · by_cases hu : u^2 = -1
    · rw [rot_apply hu, rotAt, ite_eq_left hu]
    · rw [rot_of_not hu, rotAt, ite_eq_right hu]; rfl

theorem rot_comp (f : Hom (stage E A t J) (Curve (c.geo E)))
    {g : Hom (stage E A s I) (stage E A t J)} (hg : g.IsOver A) :
    (rot E u t J c f).comp g = rot E u s I c (f.comp g) := by
  by_cases hu : u^2 = -1
  · cases c
    · rfl
    · rw [rot_M hu, rot_M hu,
        Curve.rot_comp (by rw [← map_pow, hu, map_neg, map_one]), hg]
  · rw [rot_of_not hu, rot_of_not hu]
    rfl

theorem rot_comp_change (φ : A →+* B) (hu : u^2 = -1)
    (f : Hom (stage E A t J) (Curve (c.geo E))) :
    (rot E u t J c f).comp (stage.change E φ t J) =
      rot E (φ u) t J c (f.comp (stage.change E φ t J)) := by
  have hv : (φ u)^2 = -1 := by rw [← map_pow, hu, map_neg, map_one]
  cases c
  · rfl
  · refine Hom.ext _ _ fun p => ?_
    rw [Hom.comp_apply, rot_apply hu, rot_apply hv]
    rfl

theorem rot_rot [Curve.TurnAPI] (hu : u^2 = -1)
    (f : Hom (stage E A t J) (Curve (Color.M.geo E))) :
    rot E u t J .M (rot E u t J .M f) = -f := by
  rw [rot_M hu]
  exact Curve.rot_rot (by rw [← map_pow, hu, map_neg, map_one]) _

/-! ## Entries -/

@[simp] theorem entryReal_self (q : ℚ) :
    entryReal E A t J i.color i q = coordQ E A t J i q :=
  dite_eq_left rfl

theorem entryReal_cross (hi : i.color ≠ c) (q : ℚ) :
    entryReal E A t J c i q = 0 := dite_eq_right hi

@[simp] theorem entryReal_zero : entryReal E A t J c i 0 = 0 := by
  by_cases hi : i.color = c
  · subst c; simp
  · exact entryReal_cross hi _

theorem entry_self (z : ℂ) :
    entry E u t J i.color i z = coordQ E A t J i (toRat z.re) +
      rot E u t J i.color (coordQ E A t J i (toRat z.im)) := by
  simp only [entry, entryReal_self]

theorem entry_cross (hi : i.color ≠ c) (z : ℂ) :
    entry E u t J c i z = 0 := by simp [entry, entryReal_cross hi]

theorem entry_of_notMem (hi : i ∉ J) (z : ℂ) :
    entry E u t J c i z = 0 := by
  by_cases h : i.color = c
  · subst c
    simp [entry_self, coordQ_of_notMem hi]
  · exact entry_cross h _

@[simp] theorem entry_zero : entry E u t J c i 0 = 0 := by simp [entry]

theorem entry_real (hz : z.im = 0) :
    entry E u t J c i z = entryReal E A t J c i (toRat z.re) := by
  simp [entry, hz]

@[simp] theorem entry_ratCast (q : ℚ) :
    entry E u t J c i q = entryReal E A t J c i q := by simp [entry]

@[simp] theorem entry_intCast (m : ℤ) :
    entry E u t J c i m = entryReal E A t J c i m := by simp [entry]

@[simp] theorem entry_one :
    entry E u t J c i 1 = entryReal E A t J c i 1 := by simp [entry]

theorem entry_I :
    entry E u t J c i Complex.I = rot E u t J c (entryReal E A t J c i 1) := by
  simp [entry]

theorem entry_re_add_im (a b : ℚ) :
    entry E u t J c i (a + Complex.I * (b:ℂ)) =
      entryReal E A t J c i a + rot E u t J c (entryReal E A t J c i b) := by
  simp [entry]

theorem entryReal_add {p q : ℚ} (hp : Admissible t i p) (hq : Admissible t i q) :
    entryReal E A t J c i (p+q) =
      entryReal E A t J c i p + entryReal E A t J c i q := by
  by_cases h : i.color = c
  · subst c
    simp only [entryReal_self]
    cases hi : i.isDiv t
    · obtain ⟨m, rfl⟩ := hp hi
      obtain ⟨n, rfl⟩ := hq hi
      rw [← Int.cast_add, coordQ_intCast, coordQ_intCast, coordQ_intCast, add_smul]
    · exact coordQ_add hi _ _
  · simp [entryReal_cross h]

theorem Admissible.neg {p : ℚ} (hp : Admissible t i p) : Admissible t i (-p) := by
  intro hi
  obtain ⟨m, rfl⟩ := hp hi
  exact ⟨-m, by simp⟩

theorem entryReal_neg {p : ℚ} (hp : Admissible t i p) :
    entryReal E A t J c i (-p) = -entryReal E A t J c i p :=
  eq_neg_of_add_eq_zero_left (by rw [← entryReal_add hp.neg hp, neg_add_cancel, entryReal_zero])

theorem entry_add (hz : Coeff t i z) (hw : Coeff t i w) :
    entry E u t J c i (z+w) = entry E u t J c i z + entry E u t J c i w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hz.decomp
  obtain ⟨a',b',ha',hb',rfl⟩ := hw.decomp
  rw [show (a + Complex.I * (b:ℂ)) + (a' + Complex.I * (b':ℂ))
        = ((a+a':ℚ):ℂ) + Complex.I * ((b+b':ℚ):ℂ) by push_cast; ring]
  rw [entry_re_add_im, entry_re_add_im, entry_re_add_im,
    entryReal_add ha ha', entryReal_add hb hb', map_add]
  exact add_add_add_comm _ _ _ _

theorem entry_I_mul_real (hz : z.im = 0) :
    entry E u t J c i (Complex.I * z) = rot E u t J c (entry E u t J c i z) := by
  simp [entry, hz]

theorem entry_I_mul [Curve.TurnAPI] (hu : u^2 = -1) (hz : Coeff t i z) :
    entry E u t J .M i (Complex.I * z) = rot E u t J .M (entry E u t J .M i z) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hz.decomp
  rw [show Complex.I * (a + Complex.I * (b:ℂ)) =
      ((-b:ℚ):ℂ) + Complex.I * (a:ℂ) by
        rw [mul_add, ← mul_assoc, Complex.I_mul_I, Rat.cast_neg, neg_one_mul, add_comm]]
  rw [entry_re_add_im, entry_re_add_im, map_add, rot_rot hu, entryReal_neg hb, add_comm]

theorem entry_comp_resize (hi : i ∈ J) (z : ℂ) :
    (entry E u t J c i z).comp (resize E A t I J) = entry E u t I c i z := by
  by_cases h : i.color = c
  · subst c
    rw [entry_self, entry_self, Hom.add_comp, rot_comp _ resize_isOver,
      coordQ_comp_resize hi, coordQ_comp_resize hi]
  · simp only [entry_cross h, Hom.zero_comp]

theorem entryReal_comp_change (φ : A →+* B) (q : ℚ) :
    (entryReal E A t J c i q).comp (stage.change E φ t J) = entryReal E B t J c i q := by
  by_cases h : i.color = c
  · subst c; simp
  · simp only [entryReal_cross h, Hom.zero_comp]

theorem entry_comp_change (φ : A →+* B) {v : B}
    (h : u^2 = -1 ∧ φ u = v ∨ z.im = 0) :
    (entry E u t J c i z).comp (stage.change E φ t J) = entry E v t J c i z := by
  rcases h with ⟨hu,rfl⟩ | hz
  · rw [entry, entry, Hom.add_comp, rot_comp_change φ hu,
      entryReal_comp_change, entryReal_comp_change]
  · rw [entry_real hz, entry_real hz, entryReal_comp_change]

theorem entryReal_comp_proj_one {p : ℚ} (hp : Admissible false i p) :
    (entryReal E A false J c i p).comp (proj E A J 1) = entryReal E A true J c i p := by
  by_cases h : i.color = c
  · subst c
    obtain ⟨m, rfl⟩ := hp rfl
    simp only [entryReal_self, coordQ_intCast, Hom.zsmul_comp, coord_comp_proj_one]
  · simp only [entryReal_cross h, Hom.zero_comp]

theorem entry_comp_proj_one (hz : Coeff false i z) :
    (entry E u false J c i z).comp (proj E A J 1) = entry E u true J c i z := by
  rw [entry, entry, Hom.add_comp, rot_comp _ (proj_isOver _),
    entryReal_comp_proj_one hz.adm_re, entryReal_comp_proj_one hz.adm_im]

theorem entry_pair_add (z : ℂ) (p : Spec A R) (a b : power E t J R) :
    entry E u t J c i z (p,a+b) =
      entry E u t J c i z (p,a) + entry E u t J c i z (p,b) := by
  by_cases h : i.color = c
  · subst c
    simp only [entry_self, Hom.add_apply, rot_apply_eq_rotAt, coordQ,
      Hom.comp_apply, snd_apply, power.coordQ_add, map_add]
    exact add_add_add_comm _ _ _ _
  · simp [entry_cross h]

/-! ## Rows -/

theorem row_congr (h : ∀ i ∈ J, x i = y i) :
    row E u t J c x = row E u t J c y := by
  unfold row
  exact Finset.sum_congr rfl (fun i hi => by rw [h i hi])

theorem row_real (h : ∀ i, (x i).im = 0) :
    row E u t J c x = row E v t J c x := by
  simp only [row, entry_real (h _)]

@[simp] theorem row_zero : row E u t J c 0 = 0 := by simp [row]

theorem row_eq_zero (h : ∀ i ∈ J, x i = 0) : row E u t J c x = 0 :=
  (row_congr (y := 0) h).trans row_zero

@[simp] theorem row_single (z : ℂ) :
    row E u t J c (Finsupp.single i z) = entry E u t J c i z := by
  by_cases hi : i ∈ J
  · rw [row, Finset.sum_eq_single_of_mem i hi, Finsupp.single_eq_same]
    intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · rw [entry_of_notMem hi]
    exact row_eq_zero fun j hj => Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hi)

theorem row_smul_axis (z : ℂ) :
    row E u t J c (z • i.row) = entry E u t J c i z := by
  simp [Axis.row, Finsupp.smul_single]

@[simp] theorem row_rat_smul_axis (q : ℚ) :
    row E u t J i.color (q • i.row) = coordQ E A t J i q := by
  rw [← Rat.cast_smul_eq_qsmul ℂ, row_smul_axis, entry_ratCast, entryReal_self]

@[simp] theorem row_axis : row E u t J i.color i.row = coord E A t J i := by
  simp [Axis.row]

theorem row_add (hx : AGRow t c x) (hy : AGRow t c y) :
    row E u t J c (x+y) = row E u t J c x + row E u t J c y := by
  rw [row, row, row, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => entry_add (coeff hx i) (coeff hy i)

private def rowAdd (E : Geo) (u : A) (t : Bool) (J : Scope) (c : Color) :
    AGRow.addSubgroup t c →+ Hom (stage E A t J) (Curve (c.geo E)) where
  toFun x := row E u t J c x.val
  map_zero' := row_zero
  map_add' x y := row_add x.property y.property

theorem row_neg (hx : AGRow t c x) : row E u t J c (-x) = -row E u t J c x :=
  map_neg (rowAdd E u t J c) ⟨x,hx⟩

theorem row_sub (hx : AGRow t c x) (hy : AGRow t c y) :
    row E u t J c (x-y) = row E u t J c x - row E u t J c y :=
  map_sub (rowAdd E u t J c) ⟨x,hx⟩ ⟨y,hy⟩

theorem row_nsmul (hx : AGRow t c x) (n : ℕ) :
    row E u t J c (n • x) = n • row E u t J c x :=
  map_nsmul (rowAdd E u t J c) n ⟨x,hx⟩

theorem row_zsmul (hx : AGRow t c x) (n : ℤ) :
    row E u t J c (n • x) = n • row E u t J c x :=
  map_zsmul (rowAdd E u t J c) n ⟨x,hx⟩

theorem row_sum {ι : Type*} {S : Finset ι} {f : ι → MarkRow}
    (h : ∀ a ∈ S, AGRow t c (f a)) :
    row E u t J c (∑ a ∈ S, f a) = ∑ a ∈ S, row E u t J c (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha' := h a (Finset.mem_insert_self _ _)
    have hS : ∀ b ∈ S, AGRow t c (f b) :=
      fun b hb => h b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, row_add ha' (AGRow.sum hS), ih hS]

theorem row_I_real (hr : ∀ i, (x i).im = 0) :
    row E u t J c (Complex.I • x) = rot E u t J c (row E u t J c x) := by
  rw [row, row, map_sum]
  exact Finset.sum_congr rfl fun i _ => entry_I_mul_real (hr i)

theorem row_I [Curve.TurnAPI] (hx : AGRow t c x)
    (hu : u^2 = -1 ∨ ∀ i, (x i).im = 0) :
    row E u t J c (Complex.I • x) = rot E u t J c (row E u t J c x) := by
  rcases hu with hu | hr
  · cases c
    · exact row_I_real (hx.real rfl)
    · rw [row, row, map_sum]
      exact Finset.sum_congr rfl fun i _ => entry_I_mul hu (coeff hx i)
  · exact row_I_real hr

theorem row_pair_add (p : Spec A R) (a b : power E t J R) :
    row E u t J c x (p,a+b) = row E u t J c x (p,a) + row E u t J c x (p,b) := by
  simp only [row, Hom.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => entry_pair_add _ _ _ _

@[simp] theorem row_origin (p : Spec A R) : row E u t J c x (origin E A t J p) = 0 := by
  rw [origin_apply]
  simpa using (row_pair_add (u := u) (E := E) (t := t) (J := J)
    (c := c) (x := x) p 0 0).symm

@[simp] theorem row_comp_origin : (row E u t J c x).comp (origin E A t J) = 0 :=
  Hom.ext _ _ fun p => row_origin p

def rowAt (E : Geo) (u : A) (t : Bool) (J : Scope) (c : Color) (x : MarkRow)
    (p : Spec A R) : power E t J R →+ Curve (c.geo E) R where
  toFun a := row E u t J c x (p,a)
  map_zero' := row_origin p
  map_add' := row_pair_add p

@[simp] theorem rowAt_apply (p : Spec A R) (a : power E t J R) :
    rowAt E u t J c x p a = row E u t J c x (p,a) := rfl

@[simp] theorem row_mul (n : ℤ) (p : stage E A t J R) :
    row E u t J c x (mul E A t J n p) = n • row E u t J c x p :=
  map_zsmul (rowAt E u t J c x p.1) n p.2

theorem row_comp_mul (n : ℤ) :
    (row E u t J c x).comp (mul E A t J n) = n • row E u t J c x :=
  Hom.ext _ _ fun p => row_mul n p

theorem row_comp_change (φ : A →+* B) {v : B}
    (h : u^2 = -1 ∧ φ u = v ∨ ∀ i, (x i).im = 0) :
    (row E u t J c x).comp (stage.change E φ t J) = row E v t J c x := by
  rw [row, row, Hom.sum_comp]
  exact Finset.sum_congr rfl fun i _ => entry_comp_change φ (h.imp_right (· i))

theorem row_comp_proj_one (hx : AGRow false c x) :
    (row E u false J c x).comp (proj E A J 1) = row E u true J c x := by
  rw [row, row, Hom.sum_comp]
  exact Finset.sum_congr rfl fun i _ => entry_comp_proj_one (coeff hx i)

theorem row_comp_resize_congr (hxy : ∀ i ∈ I, y i = if i ∈ J then x i else 0) :
    (row E u t J c x).comp (resize E A t I J) = row E u t I c y := by
  rw [row, row, Hom.sum_comp]
  calc
    _ = ∑ i ∈ J, entry E u t I c i (y i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [entry_comp_resize hi]
      by_cases hi' : i ∈ I
      · rw [hxy i hi', ite_eq_left hi]
      · rw [entry_of_notMem hi', entry_of_notMem hi']
    _ = ∑ i ∈ I ∩ J, entry E u t I c i (y i) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right ?_
      intro i hj hij
      exact entry_of_notMem (fun hi => hij (Finset.mem_inter.mpr ⟨hi,hj⟩)) _
    _ = _ := by
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro i hi hij
      rw [hxy i hi, ite_eq_right (fun hj => hij (Finset.mem_inter.mpr ⟨hi,hj⟩)), entry_zero]

theorem row_comp_resize (h : x.support ⊆ J) :
    (row E u t J c x).comp (resize E A t I J) = row E u t I c x :=
  row_comp_resize_congr fun _ _ => by
    split
    · rfl
    · next hi => exact Finsupp.notMem_support_iff.mp fun hx => hi (h hx)

theorem row_comp_resize_of_subset (h : I ⊆ J) :
    (row E u t J c x).comp (resize E A t I J) = row E u t I c x :=
  row_comp_resize_congr fun _ hi => (ite_eq_left (h hi)).symm

end stage

end OAI.NumberTheory.BSD.AG
