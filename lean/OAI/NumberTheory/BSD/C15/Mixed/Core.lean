module

public import OAI.NumberTheory.BSD.C15.Mixed.Geography
public import OAI.NumberTheory.BSD.C03.Nary
public import OAI.NumberTheory.BSD.C15.Mixed.Energy
public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C07.Horiz.Plain
public import OAI.NumberTheory.BSD.C07.OK.Defs
public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.C03.Faithful
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.C06.Lex.WidthAct

public section

set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.ShaFiniteness Function Filter

namespace OAI.NumberTheory.BSD.Mixed

open AC

variable {X : Case} {S : ArithSys}

/-! ## Auxiliary family and mixed modules -/

/-- A unary family of modules, linear and exact on E-divided axes. -/
structure Seed (X : Case) (S : ArithSys) where
  atom : ∀ i : Axis, BLex (widthChart X.E {i}) S.A
  atom_linear {i} (hi : Uniform {i} .E) : (atom i).IsLinear S.k
  atom_exact {i} (hi : Uniform {i} .E) : (atom i).Exact

/-- Auxiliary line module on a scope. -/
@[expose] def Seed.aux (F : Seed X S) (u : Scope) :
    BLex (widthChart X.E u) S.A :=
  BLex.boxes (s := fun i : u => {i.val}) S.k u (fun i : u => F.atom i.val)

/-- The auxiliary line module realizes the Gram energy. -/
structure Bank (X : Case) (S : ArithSys) extends Seed X S where
  aux_stable {u} (hu : Uniform u .E) {w} (hw : GoodWidthIn u w) :
    ((toSeed.aux u).eval w).Semistable (energy X w)
  aux_rank {u} (hu : Uniform u .E) {w} (hw : GoodWidthIn u w) :
    ((toSeed.aux u).eval w).rank = 1

namespace Bank

variable (F : Bank X S)

-- Lock to avoid costly kernel reductions in projections (including replay).
private opaque moduleCore (z u : Scope) :
    {B : BLex (widthChart X.E (z ∪ u)) S.A //
      B = BLex.box (z ∪ u) (Horiz.plain S.coord X.E z) (F.aux u)} :=
  ⟨_, rfl⟩

/-- The mixed module. -/
def moduleOn (z u : Scope) : BLex (widthChart X.E (z ∪ u)) S.A :=
  (moduleCore F z u).val

lemma moduleOn_def (z u : Scope) :
    F.moduleOn z u =
      BLex.box (z ∪ u) (Horiz.plain S.coord X.E z) (F.aux u) :=
  (moduleCore F z u).property

/-- Value at a shape, i.e. at a width tagged with its scopes. -/
@[expose, implicit_reducible] def obj (s : Shape) : S.A.Bundle :=
  (F.moduleOn s.z s.u).eval s.w

/-- Ordinary section action. For shapes on different scopes, junk. -/
def act (s t : Shape) (x : MarkVal) : F.obj s ⟶ᵦ F.obj t := by
  classical
  by_cases h : s.Same t
  · unfold obj
    rw [← h.1, ← h.2]
    exact (F.moduleOn s.z s.u).act s.w t.w x
  · exact 0

lemma act_mk (z u : Scope) (a b : Width) (x : MarkVal) :
    F.act ⟨z, u, a⟩ ⟨z, u, b⟩ x = (F.moduleOn z u).act a b x := by
  unfold act
  refine (dite_eq_left ?_).trans ?_
  · exact ⟨rfl, rfl⟩
  · rfl

/-! ## Pure splitting
Natural Künneth isomorphism across the marker/auxiliary split,
on split polarizations.
-/

structure PureLaw
    (p : ∀ (s : Shape) (m n : Width), F.obj s ⟶ᵦ
      Horiz.obj S.coord X.E s.z m ⊗ᵦ (F.aux s.u).eval n) : Prop where
  bij {s : Shape} {m n} (h : s.Pure m n) :
    Bijective (p s m n).obj
  act {z u w w' m n m' n' x y}
      (h : Shape.Pure ⟨z, u, w⟩ m n) (h' : Shape.Pure ⟨z, u, w'⟩ m' n')
      (hx : x ∈ marks X.E (m' - m))
      (hy : y ∈ marks X.E (n' - n)) :
    p ⟨z, u, w'⟩ m' n' ∘ᵦ F.act ⟨z, u, w⟩ ⟨z, u, w'⟩ (x*y) =
      (Horiz.plain S.coord X.E z).act m m' x ⊗ₕᵦ (F.aux u).act n n' y ∘ᵦ p ⟨z, u, w⟩ m n

/-- Pure splitting, from whole to tensor. -/
def pureSplit (s : Shape) (m n : Width) :
    F.obj s ⟶ᵦ Horiz.obj S.coord X.E s.z m ⊗ᵦ (F.aux s.u).eval n :=
  Classical.epsilon F.PureLaw s m n

lemma pureSplit_spec (h : ∃ p, F.PureLaw p) : F.PureLaw F.pureSplit :=
  Classical.epsilon_spec h

/-! ## Literal multipliers

The action transported to pure shapes extends to a natural transformation:
it respects ordinary section actions on all valid widths and is integral
into the appropriate twist. These properties (`MulBase`) suffice to deduce
its remaining identities (`MulLaw`).
-/

structure MulBase
    (p : ∀ (s t : Shape) (_ : ℕ+ → MarkVal), (F.obj s).fiber ⟶ₒ (F.obj t).fiber) :
    Prop where
  integral {s t : Shape} {d f b}
      (h : s.Step t d) (hf : Horiz.OK X.E d f b) :
    (F.obj s).Integral (S.coord.tw b (F.obj t)) (p s t f)
  act {s t s' t' : Shape} {d e f b x}
      (h : s.Step t d) (h' : s'.Step t' d) (hd : s.Diff s' e)
      (hf : Horiz.OK X.E d f b) (hx : x ∈ marks X.E e) :
    (F.act t t' x).fiber ∘ₒ p s t f = p s' t' f ∘ₒ (F.act s s' x).fiber
  pure {z u w w' m m' n f b}
      (h : Shape.Pure ⟨z, u, w⟩ m n) (h' : Shape.Pure ⟨z, u, w'⟩ m' n)
      (hf : Horiz.OK X.E (m' - m) f b) :
    (F.pureSplit ⟨z, u, w'⟩ m' n).fiber ∘ₒ p ⟨z, u, w⟩ ⟨z, u, w'⟩ f =
      Horiz.mul S.coord X.E z m m' f ⊗ₕ ((F.aux u).eval n).fiber.id ∘ₒ
        (F.pureSplit ⟨z, u, w⟩ m n).fiber

structure MulLaw
    (p : ∀ (s t : Shape) (_ : ℕ+ → MarkVal), (F.obj s).fiber ⟶ₒ (F.obj t).fiber) :
    Prop extends F.MulBase p where
  congr {s t : Shape} {d f b g} (h : s.Step t d)
      (hf : Horiz.OK X.E d f b) (e : f =ᶠ[Lit.dlarge] g) :
    p s t f = p s t g
  zero {s t : Shape} {d} (h : s.Step t d) :
    p s t 0 = 0
  add {s t : Shape} {d f g b c} (h : s.Step t d)
      (hf : Horiz.OK X.E d f b) (hg : Horiz.OK X.E d g c) :
    p s t (f+g) = p s t f + p s t g
  neg {s t : Shape} {d f b} (h : s.Step t d) (hf : Horiz.OK X.E d f b) :
    p s t (-f) = -p s t f
  one {s : Shape} (hs : s.Valid) :
    p s s 1 = (F.obj s).fiber.id
  comp {s t r : Shape} {d e f g b c} (h : s.Step t d) (h' : t.Step r e)
      (hf : Horiz.OK X.E d f b) (hg : Horiz.OK X.E e g c) :
    p t r g ∘ₒ p s t f = p s r (f*g)
  pluck {s t : Shape} {d x} (h : s.Step t d) (hx : x ∈ marks X.E d) :
    p s t (Horiz.pluck x) = (F.act s t x).fiber

/-- Literal multiplier. Use with `s.Step t d`, `OK X.E d f b`. -/
def mul (s t : Shape) (f : ℕ+ → MarkVal) :
    (F.obj s).fiber ⟶ₒ (F.obj t).fiber :=
  Classical.epsilon F.MulLaw s t f

lemma mul_spec (h : ∃ p, F.MulLaw p) : F.MulLaw F.mul :=
  Classical.epsilon_spec h

/-! ## Binary splitting -/

structure SplitLaw
    (p : ∀ (s t r : Shape), F.obj r ⟶ᵦ F.obj s ⊗ᵦ F.obj t) : Prop where
  bij {s t r : Shape} (h : s.Join t r) :
    Bijective (p s t r).obj
  comm {s t r : Shape} (h : s.Join t r) :
    (Bundle.braid (F.obj s) (F.obj t)).hom ∘ᵦ p s t r = p t s r
  assoc {s t u v w r : Shape}
      (h₁ : s.Join t v) (h₂ : v.Join u r)
      (h₃ : t.Join u w) (h₄ : s.Join w r) :
    (Bundle.assoc (F.obj s) (F.obj t) (F.obj u)).hom ∘ᵦ
        p s t v ⊗ₕᵦ (F.obj u).id ∘ᵦ p v u r =
      (F.obj s).id ⊗ₕᵦ p t u w ∘ᵦ p s w r
  act {s t r s' t' r' : Shape} {d e x y}
      (h : s.Join t r) (h' : s'.Join t' r')
      (hs : s.Diff s' d) (ht : t.Diff t' e)
      (hx : x ∈ marks X.E d) (hy : y ∈ marks X.E e) :
    p s' t' r' ∘ᵦ F.act r r' (x*y) =
      F.act s s' x ⊗ₕᵦ F.act t t' y ∘ᵦ p s t r
  mul {s t r s' t' r' : Shape} {d e f g b c}
      (h : s.Join t r) (h' : s'.Join t' r')
      (hs : s.Step s' d) (ht : t.Step t' e)
      (hf : Horiz.OK X.E d f b) (hg : Horiz.OK X.E e g c) :
    (p s' t' r').fiber ∘ₒ F.mul r r' (f*g) =
      F.mul s s' f ⊗ₕ F.mul t t' g ∘ₒ (p s t r).fiber

/-- Künneth splitting between two frames, from whole to tensor. -/
def split (s t r : Shape) :
    F.obj r ⟶ᵦ F.obj s ⊗ᵦ F.obj t :=
  Classical.epsilon F.SplitLaw s t r

lemma split_spec (h : ∃ p, F.SplitLaw p) : F.SplitLaw F.split :=
  Classical.epsilon_spec h

end Bank

/-! ## API -/

class PureAPI : Prop where
  aux_linear {X : Case} {S : ArithSys} (F : Seed X S) {u} (hu : Uniform u .E) :
    (F.aux u).IsLinear S.k
  aux_exact {X : Case} {S : ArithSys} (F : Seed X S) {u} (hu : Uniform u .E) :
    (F.aux u).Exact
  linear {X : Case} {S : ArithSys} (F : Bank X S) {z u} (h : Frame z u) :
    (F.moduleOn z u).IsLinear S.k
  good {X : Case} {S : ArithSys} (F : Bank X S) {s : Shape} (hs : s.Good) :
    (F.moduleOn s.z s.u).Good s.w
  pureLaw {X : Case} {S : ArithSys} (F : Bank X S) : F.PureLaw F.pureSplit

class MulAPI : Prop where
  mulLaw {X : Case} {S : ArithSys} (F : Bank X S) : F.MulLaw F.mul

class SplitAPI : Prop where
  splitLaw {X : Case} {S : ArithSys} (F : Bank X S) : F.SplitLaw F.split

namespace Seed
export PureAPI (aux_linear aux_exact)
end Seed

namespace Bank
export PureAPI (linear good pureLaw)
export MulAPI (mulLaw)
export SplitAPI (splitLaw)

variable (F : Bank X S) {s t r : Shape} {m n : Width}

@[expose] def pureIso [PureAPI] (h : s.Pure m n) :
    F.obj s ≅ᵦ Horiz.obj S.coord X.E s.z m ⊗ᵦ (F.aux s.u).eval n :=
  (F.pureSplit s m n).toIso (F.pureLaw.bij h)

@[simp] lemma pureIso_hom [PureAPI] (h : s.Pure m n) :
    (F.pureIso h).hom = F.pureSplit s m n := rfl

@[simp] lemma pureIso_obj_hom [PureAPI] (h : s.Pure m n) :
    (F.pureIso h).obj.hom = (F.pureSplit s m n).obj := rfl

@[simp] lemma pureIso_fiber_hom [PureAPI] (h : s.Pure m n) :
    (F.pureIso h).fiber.hom = (F.pureSplit s m n).fiber := rfl

@[expose] def splitIso [SplitAPI] (h : s.Join t r) :
    F.obj r ≅ᵦ F.obj s ⊗ᵦ F.obj t :=
  (F.split s t r).toIso (F.splitLaw.bij h)

@[simp] lemma splitIso_hom [SplitAPI] (h : s.Join t r) :
    (F.splitIso h).hom = F.split s t r := rfl

@[simp] lemma splitIso_obj_hom [SplitAPI] (h : s.Join t r) :
    (F.splitIso h).obj.hom = (F.split s t r).obj := rfl

@[simp] lemma splitIso_fiber_hom [SplitAPI] (h : s.Join t r) :
    (F.splitIso h).fiber.hom = (F.split s t r).fiber := rfl

end Bank

/-! ## Further structure

Also the following isomorphisms respecting multiplication.

* N-ary splitting. No coherence required; properties on nonempty arities.
* Integral unimodular substitution in the marker block.
-/

namespace Bank

variable (F : Bank X S) {ι : Type} [Fintype ι]

structure ManyLaw
    (p : ∀ (s : ι → Shape) (r : Shape), F.obj r ⟶ᵦ Bundle.tensor (fun i => F.obj (s i))) :
    Prop where
  bij {s r} (h : Shape.Union s r) : Bijective (p s r).obj
  mul {s t : ι → Shape} {r r' : Shape} {d : ι → Width}
      {f : ι → ℕ+ → MarkVal} {b : ι → Lit.Budget ⊤}
      (h : Shape.Union s r) (h' : Shape.Union t r')
      (hs : ∀ i, (s i).Step (t i) (d i))
      (hf : ∀ i, Horiz.OK X.E (d i) (f i) (b i)) :
    (p t r').fiber ∘ₒ F.mul r r' (∏ i, f i) =
      Stage.Obj.Hom.tensor (fun i => F.mul (s i) (t i) (f i)) ∘ₒ (p s r).fiber

def splitMany (s : ι → Shape) (r : Shape) :
    F.obj r ⟶ᵦ Bundle.tensor (fun i => F.obj (s i)) :=
  Classical.epsilon (F.ManyLaw (ι := ι)) s r

lemma splitMany_spec (h : ∃ p, F.ManyLaw (ι := ι) p) :
    F.ManyLaw (ι := ι) F.splitMany :=
  Classical.epsilon_spec h

structure RotateLaw
    (p : ∀ (s t : Shape) (_ : Width), F.obj s ⟶ᵦ F.obj t) : Prop where
  bij {s t : Shape} {A} (h : s.Rotates t A) :
    Bijective (p s t A).obj
  mul {s t s' t' : Shape} {A d f b}
      (h : s.Rotates t A) (h' : s'.Rotates t' A)
      (hs : s.Step s' d) (hf : Horiz.OK X.E d f b) :
    (p s' t' A).fiber ∘ₒ F.mul s s' f =
      F.mul t t' (fun D => pullM A (f D)) ∘ₒ (p s t A).fiber

def rotate (s t : Shape) (A : Width) :
    F.obj s ⟶ᵦ F.obj t :=
  Classical.epsilon F.RotateLaw s t A

lemma rotate_spec (h : ∃ p, F.RotateLaw p) : F.RotateLaw F.rotate :=
  Classical.epsilon_spec h

end Bank

class ManyAPI : Prop where
  manyLaw {X : Case} {S : ArithSys} (F : Bank X S) {ι : Type} [Fintype ι] [Nonempty ι] :
    F.ManyLaw (ι := ι) F.splitMany

class RotateAPI : Prop where
  rotateLaw {X : Case} {S : ArithSys} (F : Bank X S) : F.RotateLaw F.rotate

namespace Bank
export ManyAPI (manyLaw)
export RotateAPI (rotateLaw)

variable (F : Bank X S)

section

variable [ManyAPI] {ι : Type} [Fintype ι] [Nonempty ι] {s : ι → Shape} {r : Shape}

@[expose] def splitManyIso (h : Shape.Union s r) :
    F.obj r ≅ᵦ Bundle.tensor (fun i => F.obj (s i)) :=
  (F.splitMany s r).toIso (F.manyLaw.bij h)

@[simp] lemma splitManyIso_hom (h : Shape.Union s r) :
    (F.splitManyIso h).hom = F.splitMany s r := rfl

@[simp] lemma splitManyIso_obj_hom (h : Shape.Union s r) :
    (F.splitManyIso h).obj.hom = (F.splitMany s r).obj := rfl

@[simp] lemma splitManyIso_fiber_hom (h : Shape.Union s r) :
    (F.splitManyIso h).fiber.hom = (F.splitMany s r).fiber := rfl

end

variable [RotateAPI] {s t : Shape} {A : Width}

@[expose] def rotateIso (h : s.Rotates t A) : F.obj s ≅ᵦ F.obj t :=
  (F.rotate s t A).toIso (F.rotateLaw.bij h)

@[simp] lemma rotateIso_hom (h : s.Rotates t A) :
    (F.rotateIso h).hom = F.rotate s t A := rfl

@[simp] lemma rotateIso_obj_hom (h : s.Rotates t A) :
    (F.rotateIso h).obj.hom = (F.rotate s t A).obj := rfl

@[simp] lemma rotateIso_fiber_hom (h : s.Rotates t A) :
    (F.rotateIso h).fiber.hom = (F.rotate s t A).fiber := rfl

end Bank

namespace Shape

variable {z u : Scope} {s t : Shape} {a b d : Width}

/-- Replace t by a constructor on s's scope. -/
lemma Same.build (h : s.Same t) : ∃ b, t = mk s.z s.u b := by
  refine ⟨t.w, ?_⟩
  exact Shape.ext h.1.symm h.2.symm rfl

lemma Diff.make (h : Frame z u) (ha : GoodWidthIn (z ∪ u) a) (hb : GoodWidthIn (z ∪ u) b) :
    (Shape.mk z u a).Diff (Shape.mk z u b) (b - a) :=
  ⟨⟨h, ha⟩, ⟨h, hb⟩, ⟨rfl, rfl⟩, rfl⟩

lemma Step.pureMk {v m m' n}
    (h : (Shape.mk z u v).Pure m n) (h' : (Shape.mk z u b).Pure m' n) :
    (Shape.mk z u v).Step (Shape.mk z u b) (m' - m) := by
  have e : b - v = m' - m := by
    rw [show b = _ from h'.eq, show v = _ from h.eq, add_sub_add_right_eq_sub]
  exact ⟨⟨h.valid, h'.valid, ⟨rfl, rfl⟩, e⟩, (h'.mz.sub h.mz).2⟩

end Shape


/-! ## Section actions -/

namespace Bank

variable (F : Bank X S) {s t r : Shape}

private lemma act_of_not (h : ¬ s.Same t) (x : MarkVal) :
    F.act s t x = 0 :=
  dite_eq_right h

lemma act_zero (s t : Shape) : F.act s t 0 = 0 := by
  by_cases h : s.Same t
  · obtain ⟨_, rfl⟩ := h.build
    cases s
    rw [F.act_mk, BLex.act_zero]
  · exact F.act_of_not h _

lemma act_add (s t : Shape) (x y : MarkVal) :
    F.act s t (x + y) = F.act s t x + F.act s t y := by
  by_cases h : s.Same t
  · obtain ⟨_, rfl⟩ := h.build
    cases s
    rw [F.act_mk, BLex.act_add, F.act_mk, F.act_mk]
  · simp only [F.act_of_not h, add_zero]

@[expose] def actAddHom (s t : Shape) : MarkVal →+ (F.obj s ⟶ᵦ F.obj t) :=
  ⟨⟨F.act s t, F.act_zero ..⟩, F.act_add s t⟩

lemma act_neg (s t : Shape) (x : MarkVal) :
    F.act s t (-x) = - F.act s t x :=
  (F.actAddHom s t).map_neg x

lemma act_sub (s t : Shape) (x y : MarkVal) :
    F.act s t (x - y) = F.act s t x - F.act s t y :=
  (F.actAddHom s t).map_sub x y

variable [AG.EncodeAPI]

lemma act_one (s : Shape) : F.act s s 1 = (F.obj s).id := by
  obtain ⟨z, u, a⟩ := s
  rw [F.act_mk]
  exact Bundle.Hom.ext ((F.moduleOn z u).over.act_one a)

lemma act_comp [AG.stage.GradeAPI] {d e : Width}
    (st : s.Diff t d) (tr : t.Diff r e)
    {x y : MarkVal} (hx : x ∈ marks X.E d) (hy : y ∈ marks X.E e) :
    F.act t r y ∘ᵦ F.act s t x = F.act s r (x * y) := by
  rw [mul_comm]
  obtain ⟨z, u, a⟩ := s
  obtain ⟨b, rfl⟩ := st.same.build
  obtain ⟨c, rfl⟩ := tr.same.build
  obtain rfl := st.diff
  obtain rfl := tr.diff
  rw [F.act_mk, F.act_mk, F.act_mk]
  exact Bundle.Hom.ext ((F.moduleOn z u).over.act_mul_diff st.width tr.width hy hx).symm

end Bank

end OAI.NumberTheory.BSD.Mixed
