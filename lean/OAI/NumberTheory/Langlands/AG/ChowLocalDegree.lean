module

public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.ChowSupport

/-!
# Local degrees

`Op.localDegree α x`: coefficient at a point isolated in a fiber,
upon operating on the base point class.

`localDegree f x a b`: use operation corresponding to source class
`a`, fixing target duality class `b`. Equivalently pull back the image
point and evaluate on `a`, then take degree at `x`.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k}

/-- Underlying point of a rational point. -/
def bpt (x : pt k ⟶ X) : X.Pt :=
  ptMap x (basePt k)

lemma bpt_comp (x : pt k ⟶ X) (f : X ⟶ Y) :
    bpt (x ≫ f) = ptMap f (bpt x) := by simp [bpt]

/-- Isolated in its fiber. -/
def IsolatedAt (f : X ⟶ Y) (x : pt k ⟶ X) : Prop :=
  ∃ s, IsOpen s ∧ bpt x ∈ s ∧ ∀ a ∈ s, ptMap f a = ptMap f (bpt x) → a = bpt x

lemma IsolatedAt.comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : pt k ⟶ X}
    (h : IsolatedAt f x) (h' : IsolatedAt g (x ≫ f)) : IsolatedAt (f ≫ g) x := by
  obtain ⟨s, hs, hx, hf⟩ := h
  obtain ⟨t, ht, hy, hg⟩ := h'
  rw [bpt_comp] at hy hg
  refine ⟨_, hs.inter (ht.preimage (continuous_ptMap f)), ⟨hx,hy⟩, ?_⟩
  rintro a ⟨ha,hb⟩ e
  exact hf a ha (hg _ hb (by simpa using e))

lemma IsolatedAt.of_comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : pt k ⟶ X}
    (h : IsolatedAt (f ≫ g) x) : IsolatedAt f x := by
  obtain ⟨s, hs, hx, h⟩ := h
  exact ⟨s,hs,hx,fun a ha e => h a ha (by simp [e])⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k]

open Classical in
/-- Local degree at an isolated point. -/
def massAt (x : X.Pt) : CH X →ₗ[ℚ] ℚ :=
  if _ : Good X then chDeg _ ∘ₗ (flatOp (locus.incl {x})).eval else 0

lemma massAt_eq [Good X] (x : X.Pt) (a : CH X) :
    massAt x a = chDeg _ ((flatOp (locus.incl {x})).eval a) := by
  rw [massAt, dite_eq_left (inferInstance : Good X)]; rfl

def fiberBpt (f : X ⟶ Y) (x : pt k ⟶ X) : pt k ⟶ pb f (x ≫ f) :=
  pb.lift x (𝟙 _) (by simp)

variable [Good (pt k)]

def Op.localDegree {f : X ⟶ Y} (α : Op f) (x : pt k ⟶ X) : ℚ :=
  massAt (bpt (fiberBpt f x)) (α.act (pb.isPullback ..) (ptClass k))

open Classical in
/-- Local degree with respect to the given classes. -/
def localDegree (f : X ⟶ Y) (x : pt k ⟶ X) (a : CH X) (b : CH Y) : ℚ :=
  if _ : Good Y then (Op.fromClass b f a).localDegree x else 0

lemma localDegree_eval [Good X] [Good Y] {b : CH Y} {n : ℤ} (hb : Duality b n)
    {f : X ⟶ Y} (α : Op f) (x : pt k ⟶ X) :
    localDegree f x (α.eval b) b = α.localDegree x := by
  rw [localDegree, dite_eq_left (inferInstance : Good Y), hb.ext (hb.fromClass_eval f _)]

lemma localDegree_act [Good X] [Good Y] {b : CH Y} {n : ℤ} (hb : Duality b n)
    (f : X ⟶ Y) (x : pt k ⟶ X) (a : CH X) :
    localDegree f x a b = massAt (bpt (fiberBpt f x))
      ((Op.fromClass b (x ≫ f) (ptClass k)).act (pb.isPullback f (x ≫ f)).flip a) := by
  obtain ⟨α,rfl⟩ := hb.surj f a
  rw [localDegree_eval hb, Op.exchange, hb.fromClass_eval]
  rfl

variable (k) in
/-- Rules for local degree. -/
class LocalDegreeAPI : Prop where
  isolated_base {X Y X' Y' : Space k} [Good X] [Good Y] [Good X'] [Good Y']
    {g : X' ⟶ X} {g' : Y' ⟶ Y} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (s : IsPullback g f' f g') (x : pt k ⟶ X') :
    IsolatedAt f' x ↔ IsolatedAt f (x ≫ g)
  degree_base {X Y X' Y' : Space k} [Good X] [Good Y] [Good X'] [Good Y']
    {g : X' ⟶ X} {g' : Y' ⟶ Y} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (s : IsPullback g f' f g') (α : Op f) {x : pt k ⟶ X'} (h : IsolatedAt f' x) :
    (α.base s).localDegree x = α.localDegree (x ≫ g)
  isolated_descent {X Y Z : Space k} [Good X] [Good Y] [Good Z]
    {f : X ⟶ Y} {g : Y ⟶ Z} {α : Op f} {x : pt k ⟶ X}
    (h : IsolatedAt (f ≫ g) x) (ne : α.localDegree x ≠ 0) :
    IsolatedAt g (x ≫ f)
  degree_comp {X Y Z : Space k} [Good X] [Good Y] [Good Z]
    {f : X ⟶ Y} {g : Y ⟶ Z} (α : Op f) (β : Op g)
    {x : pt k ⟶ X} (hf : IsolatedAt f x) (hg : IsolatedAt g (x ≫ f)) :
    (β.thenOp α).localDegree x = α.localDegree x * β.localDegree (x ≫ f)

  degree_open {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} (hf : OpenImm f) (x : pt k ⟶ X) :
    (flatOp f).localDegree x = 1
  degree_unit {X : Space k} [Good X] (x : pt k ⟶ X) : (Op.unit X).localDegree x = 1
  /-- Mass at an isolated point after evaluating any operation. -/
  mass_eval {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} (α : Op f)
    {x : pt k ⟶ X} (hx : IsOpen ({bpt x} : Set X.Pt))
    (hy : IsOpen ({bpt (x ≫ f)} : Set Y.Pt)) (b : CH Y) :
    massAt (bpt x) (α.eval b) = α.localDegree x * massAt (bpt (x ≫ f)) b

variable [Good X] [Good Y] [Good Z] [LocalDegreeAPI k]

lemma localDegree_comp
    {f : X ⟶ Y} {g : Y ⟶ Z} {x : pt k ⟶ X}
    (hf : IsolatedAt f x) (hg : IsolatedAt g (x ≫ f))
    (a : CH X) {b : CH Y} {c : CH Z} {m n : ℤ}
    (hb : Duality b m) (hc : Duality c n) :
    localDegree (f ≫ g) x a c = localDegree f x a b * localDegree g (x ≫ f) b c := by
  obtain ⟨α,rfl⟩ := hb.surj f a
  obtain ⟨β,rfl⟩ := hc.surj g b
  rw [localDegree_eval hb, localDegree_eval hc, ← Op.thenAs_eval β α rfl (.of_good _),
    localDegree_eval hc]
  exact LocalDegreeAPI.degree_comp α β hf hg

lemma localDegree_open {f : X ⟶ Y} (hf : OpenImm f) (x : pt k ⟶ X)
    {b : CH Y} {n : ℤ} (hb : Duality b n) :
    localDegree f x ((flatOp f).eval b) b = 1 := by
  rw [localDegree_eval hb]
  exact LocalDegreeAPI.degree_open hf x

lemma localDegree_id (x : pt k ⟶ X) {a : CH X} {n : ℤ} (ha : Duality a n) :
    localDegree (𝟙 X) x a a = 1 := by
  have := localDegree_eval ha (Op.unit X) x
  simpa only [Op.unit_eval, LocalDegreeAPI.degree_unit] using this

lemma IsolatedAt.descend {f : X ⟶ Y} {g : Y ⟶ Z} {x : pt k ⟶ X}
    (h : IsolatedAt (f ≫ g) x)
    {a : CH X} {b : CH Y} (ne : localDegree f x a b ≠ 0) : IsolatedAt g (x ≫ f) := by
  rw [localDegree, dite_eq_left (inferInstance : Good Y)] at ne
  exact LocalDegreeAPI.isolated_descent h ne

/-- Lifting source and target orientations in a Cartesian square
preserves local degree. -/
lemma localDegree_base {X' Y' : Space k} [Good X'] [Good Y']
    {g : Y' ⟶ Y} {g' : X' ⟶ X} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (s : IsPullback g' f' f g) {x : pt k ⟶ X'} (hf : IsolatedAt f' x)
    (a : CH X) {b : CH Y} {m n : ℤ} (hb : Duality b m)
    (β : Op g) (hb' : Duality (β.eval b) n) :
    localDegree f' x (β.act s.flip a) (β.eval b) = localDegree f (x ≫ g') a b := by
  obtain ⟨α,rfl⟩ := hb.surj f a
  rw [Op.exchange, ← Op.base_eval, localDegree_eval hb', localDegree_eval hb]
  exact LocalDegreeAPI.degree_base s α hf

end OAI.NumberTheory.Langlands.AG
