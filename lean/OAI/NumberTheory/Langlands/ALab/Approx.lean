module

public import OAI.NumberTheory.Langlands.Additive

/-!
# Maps additive up to a small error

Relative to a specified class of negligible additive labels, closed under
products (in entropy geometry these must have zero rate), a map is small
if it factors through a negligible label, using allowed maps. "Additive
up to small errors" for an allowed map between additive labels means
that its two-variable additivity defect is small.

Compare P7 wave-entropy, small-error maps in EN6. No size/countability
hypotheses, no bound on a Choice of actual corrections; only their
ranges matter. In internal sequence applications the factorization may
use arbitrary coding and decoding sequences.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ALab

open Lab

/-- Negligible additive labels. -/
structure Nulls (K : LabelKit) where
  null : ALab K → Prop
  unit : null K.aunit
  prod {A B} : null A → null B → null (A.prod B)

variable {K : LabelKit} {N : Nulls K} {X Y Z : Lab K}

/-- Factoring through a negligible label by allowed maps. -/
def Small (N : Nulls K) (X Y : Lab K) (f : X → Y) : Prop :=
  ∃ (A : ALab K), N.null A ∧ ∃ (g : X.Map A.lab) (h : A.lab.Map Y), ∀ x, f x = h (g x)

namespace Small

theorem isMap {f : X → Y} (hf : Small N X Y f) : X.IsMap Y f := by
  obtain ⟨_, _, g, h, eq⟩ := hf
  rw [funext eq]
  exact h.isMap.comp g.isMap

theorem congr {f g : X → Y} (hf : Small N X Y f) (h : ∀ x, f x = g x) :
    Small N X Y g := funext h ▸ hf

theorem pre {f : Y → Z} (hf : Small N Y Z f) {g : X → Y} (hg : X.IsMap Y g) :
    Small N X Z (fun x => f (g x)) := by
  obtain ⟨A, h, u, v, e⟩ := hf
  exact ⟨A, h, u.comp ⟨_, hg⟩, v, fun x => e (g x)⟩

theorem post {f : X → Y} (hf : Small N X Y f) {g : Y → Z} (hg : Y.IsMap Z g) :
    Small N X Z (fun x => g (f x)) := by
  obtain ⟨A, h, u, v, e⟩ := hf
  exact ⟨A, h, u, Map.comp ⟨_, hg⟩ v, fun x => congrArg g (e x)⟩

theorem pair {f : X → Y} (hf : Small N X Y f) {g : X → Z} (hg : Small N X Z g) :
    Small N X (Y.prod Z) (fun x => (f x, g x)) := by
  obtain ⟨A, h, u, v, e⟩ := hf
  obtain ⟨B, h', u', v', e'⟩ := hg
  exact ⟨A.prod B, N.prod h h', u.pair u', v.prod v', fun x => Prod.ext (e x) (e' x)⟩

theorem const (N : Nulls K) (X Y : Lab K) (y : Y) : Small N X Y (fun _ => y) :=
  ⟨K.aunit, N.unit, .const _ _ (), .const _ _ y, fun _ => rfl⟩

variable (A : ALab K) {f g : X → A}

theorem add (hf : Small N X A.lab f) (hg : Small N X A.lab g) :
    Small N X A.lab (fun x => f x + g x) :=
  (hf.pair hg).post ((IsMap.fst _ _).add A (.snd ..))

theorem neg (hf : Small N X A.lab f) : Small N X A.lab (fun x => -f x) :=
  hf.post ((IsMap.id _).neg A)

theorem sub (hf : Small N X A.lab f) (hg : Small N X A.lab g) :
    Small N X A.lab (fun x => f x - g x) :=
  (hf.pair hg).post ((IsMap.fst _ _).sub A (.snd ..))

end Small

/-- Allowed map additive up to a small error. This is still an actual map;
we quotient by small maps when building a category of rows of labels. -/
structure Approx (N : Nulls K) (A B : ALab K) where
  toFun : A → B
  isMap' : A.lab.IsMap B.lab toFun
  err' : Small N (A.lab.prod A.lab) B.lab (fun x => toFun (x.1 + x.2) - toFun x.1 - toFun x.2)

variable {A B C D : ALab K}

namespace Approx

instance : CoeFun (Approx N A B) (fun _ => A → B) := ⟨toFun⟩
attribute [coe] toFun

theorem isMap (f : Approx N A B) : A.lab.IsMap B.lab f := f.isMap'

theorem err (f : Approx N A B) :
    Small N (A.lab.prod A.lab) B.lab (fun x => f (x.1 + x.2) - f x.1 - f x.2) := f.err'

@[ext]
theorem ext {f g : Approx N A B} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr
  exact funext h

@[simp] theorem mk_apply (f : A → B) (h e) (x : A) : (Approx.mk (N := N) f h e) x = f x := rfl

/-- Underlying map. -/
def toMap (f : Approx N A B) : Map A.lab B.lab := ⟨f, f.isMap⟩

@[simp] theorem toMap_apply (f : Approx N A B) (x : A) : f.toMap x = f x := rfl

/-- Every allowed additive map. -/
def exact (N : Nulls K) (f : Hom A B) : Approx N A B :=
  ⟨f, f.isMap, by simpa using Small.const N (A.lab.prod A.lab) B.lab 0⟩

@[simp] theorem exact_apply (N : Nulls K) (f : Hom A B) (x : A) : exact N f x = f x := rfl

/-- Identity. -/
def id (N : Nulls K) (A : ALab K) : Approx N A A := exact N (.id A)

@[simp] theorem id_apply (N : Nulls K) (A : ALab K) (x : A) : id N A x = x := rfl

/-- A small map is automatically additive up to small error. -/
def ofSmall (A B : ALab K) {f : A → B} (hf : Small N A.lab B.lab f) : Approx N A B :=
  let l := IsMap.fst A.lab A.lab
  let r := IsMap.snd A.lab A.lab
  ⟨f, hf.isMap, ((hf.pre (l.add A r)).sub B (hf.pre l)).sub B (hf.pre r)⟩

instance : Zero (Approx N A B) where zero := exact N 0

instance : Add (Approx N A B) where
  add f g := ⟨_, f.isMap.add B g.isMap, (f.err.add B g.err).congr (by
    intro x
    rw [sub_add_sub_comm, sub_add_sub_comm])⟩

instance : Neg (Approx N A B) where
  neg f := ⟨_, f.isMap.neg B, (f.err.neg B).congr (by
    intro x
    simp [sub_eq_add_neg, add_comm, add_left_comm])⟩

instance : Sub (Approx N A B) where
  sub f g := ⟨_, f.isMap.sub B g.isMap, (f.err.sub B g.err).congr (by
    intro x
    rw [sub_sub_sub_comm, sub_sub_sub_comm (f (_+_))])⟩

@[simp] theorem zero_apply (x : A) : (0 : Approx N A B) x = 0 := rfl
@[simp] theorem add_apply (f g : Approx N A B) (x : A) : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : Approx N A B) (x : A) : (-f) x = -f x := rfl
@[simp] theorem sub_apply (f g : Approx N A B) (x : A) : (f - g) x = f x - g x := rfl

instance : AddCommGroup (Approx N A B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext fun x => add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x => zero_add (f x)
  add_zero f := ext fun x => add_zero (f x)
  neg_add_cancel f := ext fun x => neg_add_cancel (f x)
  sub_eq_add_neg f g := ext fun x => sub_eq_add_neg (f x) (g x)
  add_comm f g := ext fun x => add_comm (f x) (g x)

theorem err_add (f : Approx N A B) {g h : X → A}
    (hg : IsMap X A.lab g) (hh : IsMap X A.lab h) :
    Small N X B.lab (fun x => f (g x + h x) - (f (g x) + f (h x))) := by
  simpa only [sub_sub] using f.err.pre (hg.pair hh)

/-- A small change of input yields a small change of output. -/
theorem small_sub (f : Approx N A B) {g h : X → A}
    (hgh : Small N X A.lab (fun x => g x - h x)) (hh : IsMap X A.lab h) :
    Small N X B.lab (fun x => f (g x) - f (h x)) := by
  refine ((f.err_add hh hgh.isMap).add B (hgh.post f.isMap)).congr ?_
  intro x
  rw [← sub_sub, sub_add_cancel, add_sub_cancel]

/-- Composite. -/
def comp (g : Approx N B C) (f : Approx N A B) : Approx N A C :=
  ⟨_, g.isMap.comp f.isMap, by
    simp only [sub_sub]
    have l := f.isMap.comp (IsMap.fst A.lab A.lab)
    have r := f.isMap.comp (IsMap.snd A.lab A.lab)
    have err₁ := g.small_sub (f.err_add (.fst ..) (.snd ..)) (l.add B r)
    exact (err₁.add C (g.err_add l r)).congr fun _ => sub_add_sub_cancel ..⟩

/-- Pairing. -/
def pair (f : Approx N A B) (g : Approx N A C) : Approx N A (B.prod C) :=
  ⟨_, f.isMap.pair g.isMap, f.err.pair g.err⟩

/-- Product. -/
def prod (f : Approx N A C) (g : Approx N B D) : Approx N (A.prod B) (C.prod D) :=
  (f.comp (exact N (.fst ..))).pair (g.comp (exact N (.snd ..)))

@[simp] theorem comp_apply (g : Approx N B C) (f : Approx N A B) (x : A) :
    g.comp f x = g (f x) := rfl

@[simp] theorem pair_apply (f : Approx N A B) (g : Approx N A C) (x : A) :
    f.pair g x = (f x, g x) := rfl

@[simp] theorem prod_apply (f : Approx N A C) (g : Approx N B D) (x : A.prod B) :
    f.prod g x = (f x.1, g x.2) := rfl

end Approx

end OAI.NumberTheory.Langlands.ALab
