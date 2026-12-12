import OAI.CategoryTheory.BigradedDG.Morita.IndexedCategory

/-!
We describe generation, orthogonality and shifts in categories with graded morphisms.
-/

namespace OAI.CategoryTheory.Graded.ScalarExtension

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

set_option genInjectivity false

structure GradedCategory where
  Obj : Type
  h : Obj → Obj → Type
  [group : ∀ x y, AddCommGroup (h x y)]
  [module : ∀ x y, Module ℂ (h x y)]
  homogeneousPart : ∀ x y, Degree → Submodule ℂ (h x y)
  span {x y} (p : h x y → Prop) :
    (∀ d a, a ∈ homogeneousPart x y d → p a) → (∀ a b, p a → p b → p (a+b)) → ∀ a, p a
  mul {x y z} : h y z →ₗ[ℂ] h x y →ₗ[ℂ] h x z
  one : ∀ x, h x x
  assoc {w x y z} (a : h y z) (b : h x y) (c : h w x) :
    mul (mul a b) c = mul a (mul b c)
  mul_one {x y} (a : h x y) : mul a (one x) = a
  one_mul {x y} (a : h x y) : mul (one y) a = a
  one_mem (x) : one x ∈ homogeneousPart x x 0
  mul_mem {x y z d e a b} : a ∈ homogeneousPart y z d → b ∈ homogeneousPart x y e →
    mul a b ∈ homogeneousPart x z (d+e)

instance : CoeSort GradedCategory Type := ⟨GradedCategory.Obj⟩
attribute [instance] GradedCategory.group GradedCategory.module

scoped infixr:70 " ▪ " => GradedCategory.mul _

namespace GradedCategory

variable (S T : GradedCategory)

/-- Grade predicate for `GradedCategory` arrows. -/
def IsHomogeneous {x y} (d : Degree) (a : S.h x y) := a ∈ S.homogeneousPart x y d

lemma one_g (x) : S.IsHomogeneous 0 (S.one x) := S.one_mem _

@[elab_as_elim] lemma homogeneousPartInd {x y} (p : S.h x y → Prop)
    (band : ∀ d a, S.IsHomogeneous d a → p a)
    (add : ∀ a b, p a → p b → p (a+b)) (a) : p a :=
  S.span _ band add a

/-- Graded linear functor. -/
structure GradedFunctor where
  obj : S → T
  h {x y} : S.h x y →ₗ[ℂ] T.h (obj x) (obj y)
  grade {x y} {a : S.h x y} {d} : S.IsHomogeneous d a → T.IsHomogeneous d (h a)
  comp {x y z} (a : S.h y z) (b : S.h x y) : h (a ▪ b) = h a ▪ h b
  iden (x) : h (S.one x) = T.one (obj x)

def GeneratedBy (x : S) (set : S → Degree → Prop) : Prop :=
  ∃ (n : ℕ) (y : Fin n → S) (u : ∀ i, S.h x (y i)) (v : ∀ i, S.h (y i) x),
    (∀ i, ∃ d, set (y i) d ∧ S.IsHomogeneous (-d) (u i) ∧ S.IsHomogeneous d (v i)) ∧
    ∑ i, v i ▪ u i = S.one _

def GeneratedByOne (x y : S) (d : Degree) : Prop :=
  S.GeneratedBy x (fun z g => z = y ∧ g = d)

def GeneratedInTotalZero (x : S) (p : S → Prop) : Prop :=
  S.GeneratedBy x (fun z g => p z ∧ g.1 + g.2 = 0)

def TotalZeroSpan (x y : S) : Prop :=
  S.GeneratedBy x (fun z g => z = y ∧ g.1 + g.2 = 0)

def Orthogonal (x y : S) : Prop :=
  Subsingleton (S.h x y) ∧ Subsingleton (S.h y x)

def EquivalentShift (x y : S) (d : Degree) :=
  S.GeneratedByOne x y d ∧ S.GeneratedByOne y x (-d)

def HasDegree (x y : S) (d : Degree) :=
  ∃ a : S.h x y, S.IsHomogeneous d a ∧ a ≠ 0

variable {S T} {x y z w : S} {d e : Degree}

namespace IsHomogeneous

variable {a b : S.h x y}

lemma zero : S.IsHomogeneous d (0 : S.h x y) := Submodule.zero_mem _

lemma add (ha : S.IsHomogeneous d a) (hb : S.IsHomogeneous d b) : S.IsHomogeneous d (a+b) :=
  Submodule.add_mem _ ha hb

lemma sub (ha : S.IsHomogeneous d a) (hb : S.IsHomogeneous d b) : S.IsHomogeneous d (a-b) :=
  Submodule.sub_mem _ ha hb

lemma smul (ha : S.IsHomogeneous d a) (c : ℂ) : S.IsHomogeneous d (c • a) :=
  Submodule.smul_mem _ _ ha

lemma sum {ι : Type*} {s : Finset ι} {f : ι → S.h x y}
    (h : ∀ i ∈ s, S.IsHomogeneous d (f i)) : S.IsHomogeneous d (∑ i ∈ s, f i) :=
  Submodule.sum_mem _ h

lemma mul {f : S.h w x} (ha : S.IsHomogeneous d a) (hf : S.IsHomogeneous e f) :
    S.IsHomogeneous (d+e) (a ▪ f) :=
  S.mul_mem ha hf

lemma mulL {f : S.h w x} (ha : S.IsHomogeneous 0 a) (hf : S.IsHomogeneous e f) :
    S.IsHomogeneous e (a ▪ f) := by simpa using ha.mul hf

lemma mulR {f : S.h w x} (ha : S.IsHomogeneous d a) (hf : S.IsHomogeneous 0 f) :
    S.IsHomogeneous d (a ▪ f) := by simpa using ha.mul hf

end IsHomogeneous

lemma mul_sum {ι : Type*} (a : S.h y z) (s : Finset ι) (b : ι → S.h x y) :
    a ▪ (∑ i ∈ s, b i) = ∑ i ∈ s, a ▪ b i := map_sum ..

lemma zero_mul (a : S.h x y) : (0 : S.h y z) ▪ a = 0 :=
  map_zero (S.mul.flip a)

lemma mul_zero (a : S.h y z) : a ▪ (0 : S.h x y) = 0 :=
  map_zero _

lemma subsingleton_iff :
    Subsingleton (S.h x y) ↔ ∀ d, ¬S.HasDegree x y d := by
  constructor
  · rintro h _ ⟨a, _, n⟩; exact n (h.elim ..)
  intro h
  have z (a : S.h x y) : a = 0 := by
    induction a using S.homogeneousPartInd with
    | band d a g => by_contra n; exact h d ⟨a,g,n⟩
    | add => simp_all
  exact ⟨fun a b => (z a).trans (z b).symm⟩

variable {P Q : S → Degree → Prop}

inductive GeneratedByList (S : GradedCategory) {x : S} (P : S → Degree → Prop) : S.h x x → Prop
| zero : S.GeneratedByList P 0
| add {a b} : S.GeneratedByList P a → S.GeneratedByList P b → S.GeneratedByList P (a+b)
| factor {y : S} {d : Degree} {i : S.h x y} {p : S.h y x} :
    P y d → S.IsHomogeneous (-d) i → S.IsHomogeneous d p → S.GeneratedByList P (p ▪ i)

lemma GeneratedByList.sum {ι : Type*} {s : Finset ι} {f : ι → S.h x x}
    (h : ∀ i ∈ s, S.GeneratedByList P (f i)) :
    S.GeneratedByList P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (h _ (by simp)) (ih (fun i m => h i (by simp [m])))

lemma GeneratedByList.mono {a : S.h x x} (h : S.GeneratedByList P a)
    (f : ∀ x d, P x d → Q x d) :
    S.GeneratedByList Q a := by
  induction h with
  | zero => exact .zero
  | add _ _ p q => exact .add p q
  | factor m gi gp => exact .factor (f _ _ m) gi gp

private structure FactorizationTerm (x : S) (P : S → Degree → Prop) where
  y : S
  u : S.h x y
  v : S.h y x
  hasDegree : ∃ d, P y d ∧ S.IsHomogeneous (-d) u ∧ S.IsHomogeneous d v

private def FactorizationTerm.val (t : FactorizationTerm x P) := t.v ▪ t.u

private lemma GeneratedByList.finite {a : S.h x x} (h : S.GeneratedByList P a) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → FactorizationTerm x P), ∑ i, (t i).val = a := by
  induction h with
  | zero => exact ⟨Empty, inferInstance, Empty.elim, by simp⟩
  | add _ _ h k =>
    obtain ⟨ι, f, t, rfl⟩ := h
    obtain ⟨κ, g, u, rfl⟩ := k
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim t u, ?_⟩
    rw [Fintype.sum_sum_type]
    rfl
  | @factor y d i p m gi gp =>
    exact ⟨Unit, inferInstance, (fun _ => ⟨y, i, p, d, m, gi, gp⟩), by simp [FactorizationTerm.val]⟩

lemma GeneratedByList.map_generation (h : S.GeneratedByList P (S.one x)) : S.GeneratedBy x P := by
  obtain ⟨ι, f, t, h⟩ := h.finite
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun i => (t (e i)).y, fun i => (t (e i)).u, fun i => (t (e i)).v,
    fun i => (t (e i)).hasDegree, (e.sum_comp (fun i => (t i).val)).trans h⟩

lemma GeneratedBy.through (h : S.GeneratedBy x P) : S.GeneratedByList P (S.one x) := by
  obtain ⟨n, y, u, v, k, h⟩ := h
  rw [← h]
  refine .sum (fun i _ => ?_)
  obtain ⟨d, m, gi, gp⟩ := k i
  exact .factor m gi gp

lemma GeneratedByList.wrap {a : S.h y y} {i : S.h x y} {p : S.h y x}
    (h : S.GeneratedByList (fun z e => Q z (d+e)) a) (gi : S.IsHomogeneous (-d) i)
      (gp : S.IsHomogeneous d p) :
    S.GeneratedByList Q (p ▪ a ▪ i) := by
  induction h with
  | zero => rw [zero_mul,mul_zero]; exact .zero
  | add _ _ h k =>
    rw [map_add, LinearMap.add_apply, map_add]
    exact .add h k
  | factor m bi bp =>
    rw [S.assoc, ← S.assoc]
    exact .factor m (by rw [neg_add_rev]; exact bi.mul gi) (gp.mul bp)

namespace GeneratedBy

lemma of_zero (h : S.one x = 0) : S.GeneratedBy x P :=
  GeneratedByList.map_generation (h.symm ▸ GeneratedByList.zero)

lemma single {i : S.h x y} {p : S.h y x} (m : P y d)
    (gi : S.IsHomogeneous (-d) i) (gp : S.IsHomogeneous d p) (h : p ▪ i = S.one x) :
    S.GeneratedBy x P :=
  GeneratedByList.map_generation (h ▸ GeneratedByList.factor m gi gp)

lemma of (m : P x 0) : S.GeneratedBy x P :=
  single m (by simpa using S.one_g x) (S.one_g x) (S.one_mul _)

lemma mono (h : S.GeneratedBy x P) (f : ∀ x d, P x d → Q x d) : S.GeneratedBy x Q :=
  (h.through.mono f).map_generation

lemma test (h : S.GeneratedBy x P) (R : S.h x x → Prop) (zero : R 0)
    (add : ∀ a b, R a → R b → R (a+b))
    (factor : ∀ y d (i : S.h x y) (p : S.h y x),
      P y d → S.IsHomogeneous (-d) i → S.IsHomogeneous d p → R (p ▪ i)) :
    R (S.one x) := by
  have e := h.through
  generalize S.one x = a at e ⊢
  induction e with
  | zero => exact zero
  | add _ _ u v => exact add _ _ u v
  | factor m gi gp => exact factor _ _ _ _ m gi gp

lemma trans (h : S.GeneratedBy x P)
    (k : ∀ y d, P y d → S.GeneratedBy y (fun z e => Q z (d+e))) :
    S.GeneratedBy x Q := by
  refine GeneratedByList.map_generation (h.test _ .zero (fun _ _ => GeneratedByList.add) ?_)
  intro y d i p m gi gp
  have e := (k y d m).through.wrap gi gp
  rwa [S.one_mul] at e

lemma erase (h : S.GeneratedBy x P)
    (f : ∀ y d (i : S.h x y) (p : S.h y x),
      P y d → S.IsHomogeneous (-d) i → S.IsHomogeneous d p → ¬Q y d → p ▪ i = 0) :
    S.GeneratedBy x Q := by
  refine GeneratedByList.map_generation (h.test _ .zero (fun _ _ => GeneratedByList.add) ?_)
  intro y d i p m gi gp
  by_cases q : Q y d
  · exact .factor q gi gp
  · rw [f _ _ _ _ m gi gp q]; exact .zero

lemma map_to (h : S.GeneratedBy x P) (F : S.GradedFunctor T) {R : T → Degree → Prop}
    (f : ∀ y d, P y d → R (F.obj y) d) : T.GeneratedBy (F.obj x) R := by
  obtain ⟨n, y, u, v, k, h⟩ := h
  refine ⟨n, (fun i => F.obj (y i)), fun i => F.h (u i), fun i => F.h (v i), ?_, ?_⟩
  · intro i
    obtain ⟨d, m, gi, gp⟩ := k i
    exact ⟨d, f _ _ m, F.grade gi, F.grade gp⟩
  · simp only [← F.comp, ← map_sum, h, F.iden]

lemma map (h : S.GeneratedBy x P) (F : S.GradedFunctor T) :
    T.GeneratedBy (F.obj x) (fun z d => ∃ y, P y d ∧ z = F.obj y) :=
  h.map_to F (fun y _ m => ⟨y, m, rfl⟩)

lemma pull (F : S.GradedFunctor T)
    (surj : ∀ x y d (a : T.h (F.obj x) (F.obj y)), T.IsHomogeneous d a →
      ∃ b, S.IsHomogeneous d b ∧ F.h b = a)
    (inj : Function.Injective (F.h (x := x) (y := x)))
    (h : T.GeneratedBy (F.obj x) (fun z d => ∃ y, P y d ∧ z = F.obj y)) :
    S.GeneratedBy x P := by
  refine GeneratedByList.map_generation ?_
  suffices ∃ a, S.GeneratedByList P a ∧ F.h a = T.one (F.obj x) by
    obtain ⟨a, t, k⟩ := this
    rwa [← inj (k.trans (F.iden x).symm)]
  refine h.test (fun b => ∃ a, S.GeneratedByList P a ∧ F.h a = b) ⟨0, .zero, map_zero _⟩ ?_ ?_
  · rintro _ _ ⟨a, ta, rfl⟩ ⟨b, tb, rfl⟩
    exact ⟨a+b, .add ta tb, map_add ..⟩
  · rintro _ d i p ⟨y, m, rfl⟩ gi gp
    obtain ⟨i', g, rfl⟩ := surj _ _ _ _ gi
    obtain ⟨p', k, rfl⟩ := surj _ _ _ _ gp
    exact ⟨p' ▪ i', .factor m g k, F.comp ..⟩

lemma detects_out (h : S.GeneratedBy x P) {a b : S.h x z}
    (f : ∀ y d (p : S.h y x), P y d → S.IsHomogeneous d p → a ▪ p = b ▪ p) :
    a = b := by
  rw [← S.mul_one a, ← S.mul_one b]
  refine h.test (fun t => a ▪ t = b ▪ t) ?_ ?_ ?_
  · rw [mul_zero, mul_zero]
  · intro _ _ ha hb; rw [map_add, map_add, ha, hb]
  · intro _ _ _ _ m _ gp; rw [← S.assoc, ← S.assoc, f _ _ _ m gp]

lemma detects_in (h : S.GeneratedBy x P) {a b : S.h z x}
    (f : ∀ y d (i : S.h x y), P y d → S.IsHomogeneous (-d) i → i ▪ a = i ▪ b) :
    a = b := by
  rw [← S.one_mul a, ← S.one_mul b]
  refine h.test (fun t => t ▪ a = t ▪ b) ?_ ?_ ?_
  · rw [zero_mul, zero_mul]
  · intro _ _ ha hb; rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  · intro _ _ _ _ m gi _; rw [S.assoc, S.assoc, f _ _ _ m gi]

lemma hasDegree_out (h : S.GeneratedBy x P) (s : S.HasDegree x z e) :
    ∃ y d, P y d ∧ S.HasDegree y z (e+d) := by
  obtain ⟨a, g, n⟩ := s
  by_contra k
  refine n (h.detects_out (fun y d p m gp => ?_))
  rw [zero_mul]
  exact Classical.byContradiction (fun u => k ⟨y, d, m, _, g.mul gp, u⟩)

lemma hasDegree_in (h : S.GeneratedBy x P) (s : S.HasDegree z x e) :
    ∃ y d, P y d ∧ S.HasDegree z y (e-d) := by
  obtain ⟨a, g, n⟩ := s
  by_contra k
  refine n (h.detects_in (fun y d i m gi => ?_))
  rw [mul_zero]
  exact Classical.byContradiction (fun u => k ⟨y, d, m, i ▪ a,
    by rw [sub_eq_add_neg,add_comm]; exact gi.mul g, u⟩)

lemma hasDegree (h : S.GeneratedBy x P) (k : S.GeneratedBy y Q) (s : S.HasDegree x y e) :
    ∃ z d, P z d ∧ ∃ w f, Q w f ∧ S.HasDegree z w (e+d-f) := by
  obtain ⟨z, d, m, s⟩ := h.hasDegree_out s
  exact ⟨z, d, m, k.hasDegree_in s⟩

lemma orthogonal (h : S.GeneratedBy x P)
    (f : ∀ y d, P y d → S.Orthogonal y z) : S.Orthogonal x z :=
  ⟨⟨fun _ _ => h.detects_out (fun _ _ _ m _ => (f _ _ m).1.elim ..)⟩,
   ⟨fun _ _ => h.detects_in (fun _ _ _ m _ => (f _ _ m).2.elim ..)⟩⟩

end GeneratedBy

lemma Orthogonal.symm (h : S.Orthogonal x y) : S.Orthogonal y x := ⟨h.2, h.1⟩

lemma GeneratedBy.apart₂ (h : S.GeneratedBy x P) (k : S.GeneratedBy y Q)
    (f : ∀ z d, P z d → ∀ w e, Q w e → S.Orthogonal z w) : S.Orthogonal x y :=
  h.orthogonal fun z d m => (k.orthogonal fun w e n => (f z d m w e n).symm).symm

/-- May drop targets orthogonal to the source. -/
lemma GeneratedBy.filter (h : S.GeneratedBy x P)
    (f : ∀ y d, P y d → ¬Q y d → S.Orthogonal x y) : S.GeneratedBy x Q :=
  h.erase fun y d i p m _ _ n => by rw [(f y d m n).1.elim i 0, mul_zero]

variable {p q : S → Prop}

namespace GeneratedByOne

lemma map_generation (h : S.GeneratedByOne x y d) : S.GeneratedBy x (fun z g => z = y ∧ g = d) := h

lemma refl (x : S) : S.GeneratedByOne x x 0 :=
  GeneratedBy.of (P := fun z g => z = x ∧ g = 0) ⟨rfl, rfl⟩

lemma use (h : S.GeneratedByOne x y d) (m : P y d) : S.GeneratedBy x P :=
  h.map_generation.mono (by rintro _ _ ⟨rfl, rfl⟩; exact m)

lemma mapGeneration_next (h : S.GeneratedByOne x y d) (k : S.GeneratedBy y (fun z e => Q z (d+e))) :
    S.GeneratedBy x Q :=
  h.map_generation.trans (by rintro _ _ ⟨rfl, rfl⟩; exact k)

lemma mapGeneration_zero (h : S.GeneratedByOne x y 0) (k : S.GeneratedBy y Q) : S.GeneratedBy x Q :=
  h.mapGeneration_next (by simpa)

lemma trans (h : S.GeneratedByOne x y d) (k : S.GeneratedByOne y z e) :
    S.GeneratedByOne x z (d+e) :=
  h.mapGeneration_next (Q := fun a g => a = z ∧ g = d+e) (k.use ⟨rfl, rfl⟩)

lemma transL (h : S.GeneratedByOne x y 0) (k : S.GeneratedByOne y z d) :
    S.GeneratedByOne x z d := by
  simpa using h.trans k

lemma transR (h : S.GeneratedByOne x y d) (k : S.GeneratedByOne y z 0) :
    S.GeneratedByOne x z d := by
  simpa using h.trans k

lemma map (h : S.GeneratedByOne x y d) (F : S.GradedFunctor T) :
    T.GeneratedByOne (F.obj x) (F.obj y) d := by
  apply h.map_generation.map_to F
  rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

lemma single {i : S.h x y} {p : S.h y x}
    (gi : S.IsHomogeneous (-d) i) (gp : S.IsHomogeneous d p) (h : p ▪ i = S.one x) :
    S.GeneratedByOne x y d :=
  GeneratedBy.single (P := fun z g => z = y ∧ g = d) ⟨rfl, rfl⟩ gi gp h

lemma totalZeroSpan (h : S.GeneratedByOne x y d) (hd : d.1 + d.2 = 0) : S.TotalZeroSpan x y := by
  apply h.use
  exact ⟨rfl, hd⟩

lemma totalZeroSpan_zero (h : S.GeneratedByOne x y 0) : S.TotalZeroSpan x y := h.totalZeroSpan rfl

lemma orthogonal (h : S.GeneratedByOne x y d) (k : S.Orthogonal y z) : S.Orthogonal x z :=
  h.map_generation.orthogonal (by rintro _ _ ⟨rfl, _⟩; exact k)

lemma hasDegree (h : S.GeneratedByOne x z d) (k : S.GeneratedByOne y w e) {g}
    (s : S.HasDegree x y g) :
    S.HasDegree z w (g+d-e) := by
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, t⟩ := h.map_generation.hasDegree k.map_generation s
  exact t

end GeneratedByOne

namespace GeneratedInTotalZero

lemma map_generation (h : S.GeneratedInTotalZero x p) :
    S.GeneratedBy x (fun y d => p y ∧ d.1 + d.2 = 0) := h

lemma of (m : p x) : S.GeneratedInTotalZero x p :=
  GeneratedBy.of (P := fun y d => p y ∧ d.1 + d.2 = 0) ⟨m, rfl⟩

lemma use (h : S.GeneratedInTotalZero x p) (f : ∀ y d, p y → d.1 + d.2 = 0 → P y d) :
    S.GeneratedBy x P :=
  h.map_generation.mono (fun _ _ m => f _ _ m.1 m.2)

lemma mono (h : S.GeneratedInTotalZero x p) (f : ∀ y, p y → q y) : S.GeneratedInTotalZero x q := by
  apply h.use
  exact fun _ _ m n => ⟨f _ m, n⟩

lemma trans (h : S.GeneratedInTotalZero x p) (k : ∀ y, p y → S.GeneratedInTotalZero y q) :
    S.GeneratedInTotalZero x q := by
  apply h.map_generation.trans
  rintro y d ⟨m, a⟩
  exact (k _ m).use (fun z e n b => ⟨n, by rw [Prod.fst_add, Prod.snd_add]; omega⟩)

lemma map_to (h : S.GeneratedInTotalZero x p) (F : S.GradedFunctor T) {r}
    (f : ∀ y, p y → r (F.obj y)) :
    T.GeneratedInTotalZero (F.obj x) r := by
  apply h.map_generation.map_to
  exact fun _ _ m => ⟨f _ m.1, m.2⟩

lemma map (h : S.GeneratedInTotalZero x p) (F : S.GradedFunctor T) :
    T.GeneratedInTotalZero (F.obj x) (fun z => ∃ y, p y ∧ z = F.obj y) :=
  h.map_to F (fun y m => ⟨y, m, rfl⟩)

lemma orthogonal (h : S.GeneratedInTotalZero x p) (f : ∀ y, p y → S.Orthogonal y z) :
    S.Orthogonal x z :=
  h.map_generation.orthogonal (fun y _ m => f y m.1)

lemma apart₂ (h : S.GeneratedInTotalZero x p) (k : S.GeneratedInTotalZero y q)
    (f : ∀ z, p z → ∀ w, q w → S.Orthogonal z w) : S.Orthogonal x y :=
  h.map_generation.apart₂ k.map_generation (fun z _ m w _ n => f z m.1 w n.1)

lemma totalZeroSpan (h : S.GeneratedInTotalZero x p) (k : ∀ y, p y → S.TotalZeroSpan y z) :
    S.TotalZeroSpan x z :=
  h.trans (q := fun a => a = z) k

end GeneratedInTotalZero

namespace TotalZeroSpan

lemma map_generation (h : S.TotalZeroSpan x y) :
    S.GeneratedBy x (fun z d => z = y ∧ d.1 + d.2 = 0) := h

lemma generatedTotalZero (h : S.TotalZeroSpan x y) : S.GeneratedInTotalZero x (fun z => z = y) := h

lemma refl (x : S) : S.TotalZeroSpan x x := (GeneratedByOne.refl x).totalZeroSpan_zero

lemma use (h : S.TotalZeroSpan x y) (m : p y) : S.GeneratedInTotalZero x p :=
  h.generatedTotalZero.mono (by rintro _ rfl; exact m)

lemma mapGeneration_next (h : S.TotalZeroSpan x y) (k : S.GeneratedInTotalZero y p) :
    S.GeneratedInTotalZero x p :=
  h.generatedTotalZero.trans (by rintro _ rfl; exact k)

lemma trans (h : S.TotalZeroSpan x y) (k : S.TotalZeroSpan y z) : S.TotalZeroSpan x z :=
  h.mapGeneration_next k.generatedTotalZero

lemma map (h : S.TotalZeroSpan x y) (F : S.GradedFunctor T) : T.TotalZeroSpan (F.obj x) (F.obj y) :=
  h.generatedTotalZero.map_to F (r := fun z => z = F.obj y) (by rintro _ rfl; rfl)

lemma orthogonal (h : S.TotalZeroSpan x y) (k : S.Orthogonal y z) : S.Orthogonal x z :=
  h.generatedTotalZero.orthogonal (by rintro _ rfl; exact k)

end TotalZeroSpan

namespace EquivalentShift

lemma refl (x : S) : S.EquivalentShift x x 0 :=
  ⟨.refl _, by rw [neg_zero]; exact .refl _⟩

lemma trans (h : S.EquivalentShift x y d) (k : S.EquivalentShift y z e) :
    S.EquivalentShift x z (d+e) :=
  ⟨h.1.trans k.1, by rw [neg_add_rev]; exact k.2.trans h.2⟩

lemma transL (h : S.EquivalentShift x y 0) (k : S.EquivalentShift y z d) :
    S.EquivalentShift x z d := by
  simpa using h.trans k

lemma transR (h : S.EquivalentShift x y d) (k : S.EquivalentShift y z 0) :
    S.EquivalentShift x z d := by
  simpa using h.trans k

lemma symm (h : S.EquivalentShift x y d) : S.EquivalentShift y x (-d) :=
  ⟨h.2, by rw [neg_neg]; exact h.1⟩

lemma symm_zero (h : S.EquivalentShift x y 0) : S.EquivalentShift y x 0 := by
  simpa using h.symm

lemma map (h : S.EquivalentShift x y d) (F : S.GradedFunctor T) :
    T.EquivalentShift (F.obj x) (F.obj y) d :=
  ⟨h.1.map F, h.2.map F⟩

lemma of_iso {i : S.h x y} {p : S.h y x} (gi : S.IsHomogeneous (-d) i) (gp : S.IsHomogeneous d p)
    (h : p ▪ i = S.one x) (k : i ▪ p = S.one y) : S.EquivalentShift x y d :=
  ⟨.single gi gp h, .single (by simpa using gp) gi k⟩

end EquivalentShift

end GradedCategory

end

end OAI.CategoryTheory.Graded.ScalarExtension
