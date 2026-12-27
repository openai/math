module
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finite formal integral combinations

A continuation-based presentation, to have strict functoriality of mapping and evaluation.
`Word A` behaves like `A →₀ ℤ`, but is represented by how to sum against a function on
`A` valued in any small abelian group. This summation is called `run`. Besides `run`
we have basic operations `single`, `bind`, `map`, and the predicate `All` (a property
holds on the support).
-/

@[expose] public section

noncomputable section

universe v v' v'' u u' u''

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Word

abbrev Raw (A : Type u) :=
  ∀ (M : Type) [AddCommGroup M], (A → M) → M

inductive Good {A : Type u} : Raw A → Prop
| single (a : A) : Good (fun _ _ f => f a)
| zero : Good (fun _ _ _ => 0)
| add {x y} (hx : Good x) (hy : Good y) : Good (fun M _ f => x M f + y M f)
| neg {x} (hx : Good x) : Good (fun M _ f => -(x M f))

variable {A : Type u} {x y : Raw A}

lemma Good.sub (hx : Good x) (hy : Good y) : Good (fun M _ f => x M f - y M f) := by
  simp only [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Good.nsmul (hx : Good x) (n : ℕ) : Good (fun M _ f => n • x M f) := by
  induction n with
  | zero => simp only [zero_nsmul]; exact Good.zero
  | succ _ ih => simp only [succ_nsmul]; exact ih.add hx

lemma Good.zsmul (hx : Good x) (n : ℤ) : Good (fun M _ f => n • x M f) := by
  cases n with
  | ofNat m =>
      change Good (fun M _ f => (m:ℤ) • x M f)
      simp only [natCast_zsmul]
      exact hx.nsmul m
  | negSucc m =>
      simp only [negSucc_zsmul]
      exact (hx.nsmul _).neg

end Word

/-- Free integral additive word on a type; strict continuation representation. -/
structure Word (A : Type u) where
  /-- Sum against a function. -/
  run : ∀ {M : Type} [AddCommGroup M], (A → M) → M
  good : Word.Good (@run)

namespace Word

variable {A : Type u} {B : Type v} {C : Type u'}
  {M N : Type} [AddCommGroup M] [AddCommGroup N]

@[instance_reducible] def single (a : A) : Word A where
  run f := f a
  good := Good.single a

theorem ext {x y : Word A}
    (h : ∀ (M : Type) [AddCommGroup M] (f : A → M), x.run f = y.run f) : x = y := by
  cases x; cases y; congr; funext M inst f; exact h M f

instance : AddCommGroup (Word A) where
  zero := { run := fun _ => 0, good := Good.zero }
  add x y := { run := fun f => x.run f + y.run f, good := x.good.add y.good }
  neg x := { run := fun f => -(x.run f), good := x.good.neg }
  sub x y := { run := fun f => x.run f - y.run f, good := x.good.sub y.good }
  nsmul n x := { run := fun f => n • x.run f, good := x.good.nsmul n }
  zsmul n x := { run := fun f => n • x.run f, good := x.good.zsmul n }
  add_assoc x _ _ := ext fun _ _ f => add_assoc (x.run f) _ _
  zero_add x := ext fun _ _ f => zero_add (x.run f)
  add_zero x := ext fun _ _ f => add_zero (x.run f)
  nsmul_zero x := ext fun _ _ f => zero_nsmul (x.run f)
  nsmul_succ n x := ext fun _ _ f => succ_nsmul (x.run f) n
  sub_eq_add_neg x _ := ext fun _ _ f => sub_eq_add_neg (x.run f) _
  zsmul_zero' x := ext fun _ _ f => zero_zsmul (x.run f)
  zsmul_succ' n x := ext fun _ _ f => SubNegMonoid.zsmul_succ' n (x.run f)
  zsmul_neg' n x := ext fun _ _ f => SubNegMonoid.zsmul_neg' n (x.run f)
  neg_add_cancel x := ext fun _ _ f => neg_add_cancel (x.run f)
  add_comm x _ := ext fun _ _ f => add_comm (x.run f) _

@[elab_as_elim]
theorem induction_on {motive : Word A → Prop} (x : Word A)
    (single : ∀ a, motive (single a)) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (neg : ∀ x, motive x → motive (-x)) : motive x := by
  obtain ⟨x,hx⟩ := x
  induction hx with
  | single a => exact single a
  | zero => exact zero
  | add hx hy ih kh => exact add ⟨_,hx⟩ ⟨_,hy⟩ ih kh
  | neg hx ih => exact neg ⟨_,hx⟩ ih

section Run

variable (w : Word A)

@[simp] lemma run_single (a : A) (f : A → M) :
    (single a).run f = f a := rfl

@[simp] lemma run_zero (f : A → M) :
    (0 : Word A).run f = 0 := rfl

@[simp] lemma run_add (x y : Word A) (f : A → M) :
    (x + y).run f = x.run f + y.run f := rfl

@[simp] lemma run_neg (x : Word A) (f : A → M) :
    (-x).run f = -x.run f := rfl

@[simp] lemma run_sub (x y : Word A) (f : A → M) :
    (x - y).run f = x.run f - y.run f := rfl

@[simp] lemma run_nsmul (n : ℕ) (x : Word A) (f : A → M) :
    (n • x).run f = n • x.run f := rfl

@[simp] lemma run_zsmul (n : ℤ) (x : Word A) (f : A → M) :
    (n • x).run f = n • x.run f := rfl

def runHom (f : A → M) : Word A →+ M where
  toFun x := x.run f
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma run_sum {ι : Type*} (s : Finset ι) (x : ι → Word A) (f : A → M) :
    (∑ i ∈ s, x i).run f = ∑ i ∈ s, (x i).run f :=
  map_sum (runHom f) x s

@[simp] lemma run_zero_fn : w.run (fun _ => (0:M)) = 0 := by
  induction w using Word.induction_on <;> simp [*]

@[simp] lemma run_add_fn (f g : A → M) :
    w.run (fun a => f a + g a) = w.run f + w.run g := by
  induction w using Word.induction_on with
  | single | zero => simp
  | add x y ih kh => rw [run_add, run_add, run_add, ih, kh, add_add_add_comm]
  | neg x ih => simp [*, add_comm]

def sumHom : (A → M) →+ M where
  toFun := w.run
  map_zero' := w.run_zero_fn
  map_add' := w.run_add_fn

@[simp] lemma run_neg_fn (x : A → M) :
    w.run (fun a => -x a) = -w.run x :=
  map_neg w.sumHom x

@[simp] lemma run_sub_fn (x y : A → M) :
    w.run (fun a => x a - y a) = w.run x - w.run y :=
  map_sub w.sumHom x y

@[simp] lemma run_nsmul_fn (n : ℕ) (x : A → M) :
    w.run (fun a => n • x a) = n • w.run x :=
  map_nsmul w.sumHom n x

@[simp] lemma run_zsmul_fn (n : ℤ) (x : A → M) :
    w.run (fun a => n • x a) = n • w.run x :=
  map_zsmul w.sumHom n x

lemma map_run {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (g : F) (f : A → M) :
    g (w.run f) = w.run (fun a => g (f a)) := by
  induction w using Word.induction_on <;> simp [*]

lemma apply_run (f : A → M) {g : M → N} (hg : ∀ x y, g (x+y) = g x + g y) :
    g (w.run f) = w.run (fun a => g (f a)) :=
  w.map_run (AddMonoidHom.mk' g hg) f

lemma run_comm (v : Word B) (f : A → B → M) :
    w.run (fun a => v.run (f a)) = v.run (fun b => w.run (fun a => f a b)) := by
  induction w using Word.induction_on <;> simp [*]

end Run

section Bind

variable (w : Word A)

lemma good_bind (f : A → Word B) :
    Good (fun _ _ g => w.run (fun a => (f a).run g)) := by
  induction w using Word.induction_on with
  | single a => exact (f a).good
  | zero => exact Good.zero
  | add _ _ ih kh => exact ih.add kh
  | neg _ ih => exact ih.neg

/-- Substitute words. -/
@[instance_reducible] def bind (f : A → Word B) : Word B where
  run g := w.run (fun a => (f a).run g)
  good := w.good_bind f

@[instance_reducible] def map (f : A → B) : Word B := w.bind (fun a => single (f a))

@[simp] lemma run_bind (f : A → Word B) (g : B → M) :
    (w.bind f).run g = w.run (fun a => (f a).run g) := rfl

@[simp] lemma run_map (f : A → B) (g : B → M) :
    (w.map f).run g = w.run (fun a => g (f a)) := rfl

@[simp] lemma bind_bind (f : A → Word B) (g : B → Word C) :
    (w.bind f).bind g = w.bind (fun a => (f a).bind g) := rfl

@[simp] lemma bind_single : w.bind single = w := rfl

@[simp] lemma single_bind (a : A) (f : A → Word B) : (single a).bind f = f a := rfl

@[simp] lemma map_id : w.map id = w := rfl

@[simp] lemma map_id' : w.map (fun a => a) = w := rfl

@[simp] lemma map_single (a : A) (f : A → B) :
    (single a).map f = single (f a) := rfl

@[simp] lemma map_map (f : A → B) (g : B → C) :
    (w.map f).map g = w.map (fun a => g (f a)) := rfl

@[simp] lemma bind_map (f : A → B) (g : B → Word C) :
    (w.map f).bind g = w.bind (fun a => g (f a)) := rfl

@[simp] lemma map_bind (f : A → Word B) (g : B → C) :
    (w.bind f).map g = w.bind (fun a => (f a).map g) := rfl

@[simp] lemma bind_single_fn (f : A → B) : w.bind (fun a => single (f a)) = w.map f := rfl

lemma bind_comm (v : Word B) (f : A → B → Word C) :
    w.bind (fun a => v.bind (f a)) = v.bind (fun b => w.bind (fun a => f a b)) :=
  ext fun _ _ g => w.run_comm v (fun a b => (f a b).run g)

@[simp] lemma zero_bind (f : A → Word B) :
    (0 : Word A).bind f = 0 := rfl

@[simp] lemma add_bind (x y : Word A) (f : A → Word B) :
    (x + y).bind f = x.bind f + y.bind f := rfl

@[simp] lemma neg_bind (x : Word A) (f : A → Word B) :
    (-x).bind f = -x.bind f := rfl

@[simp] lemma sub_bind (x y : Word A) (f : A → Word B) :
    (x - y).bind f = x.bind f - y.bind f := rfl

@[simp] lemma nsmul_bind (n : ℕ) (x : Word A) (f : A → Word B) :
    (n • x).bind f = n • x.bind f := rfl

@[simp] lemma zsmul_bind (n : ℤ) (x : Word A) (f : A → Word B) :
    (n • x).bind f = n • x.bind f := rfl

@[simp] lemma map_zero (f : A → B) :
    (0 : Word A).map f = 0 := rfl

@[simp] lemma map_add (x y : Word A) (f : A → B) :
    (x + y).map f = x.map f + y.map f := rfl

@[simp] lemma map_neg (x : Word A) (f : A → B) :
    (-x).map f = -x.map f := rfl

@[simp] lemma map_sub (x y : Word A) (f : A → B) :
    (x - y).map f = x.map f - y.map f := rfl

@[simp] lemma map_nsmul (n : ℕ) (x : Word A) (f : A → B) :
    (n • x).map f = n • x.map f := rfl

@[simp] lemma map_zsmul (n : ℤ) (x : Word A) (f : A → B) :
    (n • x).map f = n • x.map f := rfl

@[simp] lemma bind_zero :
    w.bind (fun _ => (0 : Word B)) = 0 :=
  ext fun _ _ _ => by simp

@[simp] lemma bind_add (x y : A → Word B) :
    w.bind (fun a => x a + y a) = w.bind x + w.bind y :=
  ext fun _ _ _ => by simp

@[simp] lemma bind_neg (x : A → Word B) :
    w.bind (fun a => -x a) = -w.bind x :=
  ext fun _ _ _ => by simp

@[simp] lemma bind_sub (x y : A → Word B) :
    w.bind (fun a => x a - y a) = w.bind x - w.bind y :=
  ext fun _ _ _ => by simp

@[simp] lemma bind_nsmul (n : ℕ) (x : A → Word B) :
    w.bind (fun a => n • x a) = n • w.bind x :=
  ext fun _ _ _ => by simp

@[simp] lemma bind_zsmul (n : ℤ) (x : A → Word B) :
    w.bind (fun a => n • x a) = n • w.bind x :=
  ext fun _ _ _ => by simp

end Bind

section All

/-- Predicate holds on the support. -/
structure All (w : Word A) (P : A → Prop) : Prop where
  congr {M : Type} [AddCommGroup M] {f g : A → M} (h : ∀ a, P a → f a = g a) : w.run f = w.run g

variable {w x y : Word A} {P P' : A → Prop} {Q : B → Prop}

lemma All.run_zero (hw : w.All P) {f : A → M} (h : ∀ a, P a → f a = 0) : w.run f = 0 :=
  (hw.congr h).trans w.run_zero_fn

lemma All.bind_congr (hw : w.All P) {f g : A → Word B} (h : ∀ a, P a → f a = g a) :
    w.bind f = w.bind g :=
  ext fun _ _ _ => hw.congr fun a ha => by rw [h a ha]

lemma All.map_congr (hw : w.All P) {f g : A → B} (h : ∀ a, P a → f a = g a) :
    w.map f = w.map g :=
  hw.bind_congr fun a ha => congrArg single (h a ha)

lemma All.eq_zero (hw : w.All P) (h : ∀ a, ¬ P a) : w = 0 :=
  ext fun _ _ _ => hw.run_zero fun a ha => (h a ha).elim

lemma All.of_forall (h : ∀ a, P a) : w.All P :=
  All.mk fun he => congrArg _ (funext fun a => he a (h a))

lemma All.mono (hw : w.All P) (h : ∀ a, P a → P' a) : w.All P' :=
  All.mk fun he => hw.congr fun a ha => he a (h a ha)

lemma All.and (hw : w.All P) (hw' : w.All P') : w.All (fun a => P a ∧ P' a) := by
  classical
  constructor
  intro _ _ f g he
  calc
    _ = w.run (fun a => if P a then f a else g a) := hw.congr fun a ha => (_root_.ite_eq_left ha).symm
    _ = _ := hw'.congr fun a ha' => by
      split
      · exact he a ⟨by assumption, ha'⟩
      · rfl

lemma All.single {a : A} (h : P a) : (single a).All P :=
  All.mk fun he => he a h

lemma All.zero :
    (0 : Word A).All P := All.mk fun _ => rfl

lemma All.add (hx : x.All P) (hy : y.All P) :
    (x + y).All P := by
  constructor
  intro _ _ f g he
  rw [run_add, run_add, hx.congr he, hy.congr he]

lemma All.neg (hx : x.All P) :
    (-x).All P := by
  constructor
  intro _ _ f g he
  rw [run_neg, run_neg, hx.congr he]

lemma All.sub (hx : x.All P) (hy : y.All P) :
    (x - y).All P := by
  constructor
  intro _ _ f g he
  rw [run_sub, run_sub, hx.congr he, hy.congr he]

lemma All.nsmul (hx : x.All P) (n : ℕ) :
    (n • x).All P := by
  constructor
  intro _ _ f g he
  rw [run_nsmul, run_nsmul, hx.congr he]

lemma All.zsmul (hx : x.All P) (n : ℤ) :
    (n • x).All P := by
  constructor
  intro _ _ f g he
  rw [run_zsmul, run_zsmul, hx.congr he]

lemma All.bind (hw : w.All P) {f : A → Word B} (h : ∀ a, P a → (f a).All Q) :
    (w.bind f).All Q :=
  All.mk fun he => hw.congr fun a ha => (h a ha).congr he

lemma All.map (hw : w.All P) {f : A → B} (h : ∀ a, P a → Q (f a)) : (w.map f).All Q :=
  hw.bind fun a ha => .single (h a ha)

lemma All.sum {ι : Type*} {s : Finset ι} {x : ι → Word A} (h : ∀ i ∈ s, (x i).All P) :
    (∑ i ∈ s, x i).All P := by
  constructor
  intro _ _ f g he
  rw [run_sum, run_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).congr he

lemma All.bind_zero (hw : w.All P) {f : A → Word B} (h : ∀ a, P a → f a = 0) : w.bind f = 0 :=
  (hw.bind_congr h).trans w.bind_zero

lemma All.lift (hw : w.All P) {f : B → A} (h : ∀ a, P a → ∃ b, Q b ∧ f b = a) :
    ∃ v : Word B, v.All Q ∧ v.map f = w := by
  classical
  let g (a : A) := if ha : P a then Word.single (h a ha).choose else 0
  refine ⟨w.bind g, hw.bind fun a ha => ?_, ?_⟩
  · dsimp only [g]
    rw [_root_.dite_eq_left ha]
    exact .single (h a ha).choose_spec.1
  · rw [map_bind]
    refine Eq.trans (hw.bind_congr (g := Word.single) fun a ha => ?_) w.bind_single
    dsimp only [g]
    rw [_root_.dite_eq_left ha, map_single, (h a ha).choose_spec.2]

/-- Induction with support constraint. -/
lemma All.induction {R : Word A → Prop} (hw : w.All P)
    (single : ∀ a, P a → R (Word.single a)) (zero : R 0)
    (add : ∀ x y, R x → R y → R (x + y)) (neg : ∀ x, R x → R (-x)) : R w := by
  obtain ⟨v, -, rfl⟩ := hw.lift (f := fun a : { a // P a } => a.1) (Q := fun _ => True)
    (fun a ha => ⟨⟨a,ha⟩, trivial, rfl⟩)
  clear hw
  induction v using induction_on with
  | single a => exact single a.1 a.2
  | zero => exact zero
  | add _ _ ih kh => exact add _ _ ih kh
  | neg _ ih => exact neg _ ih

lemma All.run_induction (hw : w.All P) {f : A → M} {R : M → Prop} (h : ∀ a, P a → R (f a))
    (zero : R 0) (add : ∀ x y, R x → R y → R (x + y)) (neg : ∀ x, R x → R (-x)) :
    R (w.run f) :=
  hw.induction (R := fun v => R (v.run f)) h zero (fun _ _ => add _ _) (fun _ => neg _)

lemma map_injective {f : A → B} (hf : Function.Injective f) :
    Function.Injective (fun w : Word A => w.map f) := by
  intro w v e
  refine ext fun M _ g => ?_
  classical
  let h := Function.extend f g (fun _ => (0 : M))
  have hh : (fun a => h (f a)) = g := funext fun a => hf.extend_apply _ _ a
  rw [← hh]
  exact congrArg (fun v : Word B => v.run h) e

lemma exists_finset (w : Word A) : ∃ s : Finset A, w.All (· ∈ s) := by
  classical
  induction w using induction_on with
  | single a => exact ⟨{a}, .single (Finset.mem_singleton_self a)⟩
  | zero => exact ⟨∅, .zero⟩
  | add _ _ ih kh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := kh
    exact ⟨s ∪ t, .add (hs.mono fun _ h => Finset.mem_union_left _ h)
      (ht.mono fun _ h => Finset.mem_union_right _ h)⟩
  | neg _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, hs.neg⟩

end All

open Classical in
def coeff (w : Word A) (a : A) : ℤ :=
  w.run fun b => if a = b then 1 else 0

lemma coeff_single [DecidableEq A] (a b : A) :
    (single a).coeff b = if b = a then 1 else 0 := by
  simp [coeff]

@[simp] lemma coeff_zero (a : A) :
    (0 : Word A).coeff a = 0 := rfl

@[simp] lemma coeff_add (x y : Word A) (a : A) :
    (x + y).coeff a = x.coeff a + y.coeff a := rfl

@[simp] lemma coeff_neg (x : Word A) (a : A) :
    (-x).coeff a = -x.coeff a := rfl

@[simp] lemma coeff_sub (x y : Word A) (a : A) :
    (x - y).coeff a = x.coeff a - y.coeff a := rfl

@[simp] lemma coeff_nsmul (n : ℕ) (x : Word A) (a : A) :
    (n • x).coeff a = n • x.coeff a := rfl

@[simp] lemma coeff_zsmul (n : ℤ) (x : Word A) (a : A) :
    (n • x).coeff a = n • x.coeff a := rfl

/-- Expand a word into a finite sum of generators with their coefficients. -/
lemma expansion {w : Word A} {s : Finset A} (h : w.All (· ∈ s)) :
    ∑ a ∈ s, w.coeff a • single a = w := by
  classical
  refine h.induction (R := fun v => ∑ a ∈ s, v.coeff a • single a = v) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [coeff_single]
    · intro b _ hba
      simp [coeff_single, hba]
  · simp
  · intro x y ih kh
    simp only [coeff_add, add_zsmul, Finset.sum_add_distrib, ih, kh]
  · intro x ih
    simp only [coeff_neg, neg_zsmul, Finset.sum_neg_distrib, ih]

def support (w : Word A) : Set A := {a | w.coeff a ≠ 0}

lemma All.of_mem {w : Word A} {P : A → Prop} (h : w.All P) {a : A} (ha : a ∈ w.support) :
    P a := by
  classical
  by_contra hn
  exact ha (h.run_zero fun b hb => _root_.ite_eq_right (fun e : a = b => hn (e ▸ hb)))

lemma finite_support (w : Word A) : w.support.Finite :=
  let ⟨s,h⟩ := w.exists_finset
  s.finite_toSet.subset (fun _ ha => h.of_mem ha)

lemma all_support (w : Word A) : w.All (· ∈ w.support) := by
  obtain ⟨s,h⟩ := w.exists_finset
  suffices (∑ a ∈ s, w.coeff a • single a).All (· ∈ w.support) by rwa [expansion h] at this
  refine All.sum fun a _ => ?_
  by_cases ha : w.coeff a = 0
  · rw [ha, zero_zsmul]
    exact .zero
  · apply All.zsmul
    apply All.single
    exact ha

lemma all_iff {w : Word A} {P : A → Prop} :
    w.All P ↔ ∀ a ∈ w.support, P a :=
  ⟨fun h _ => h.of_mem, fun h => w.all_support.mono h⟩

lemma coeff_ext {w v : Word A} (h : ∀ a, w.coeff a = v.coeff a) : w = v := by
  rw [← sub_eq_zero]
  refine (w-v).all_support.eq_zero fun a ha => ha ?_
  rw [coeff_sub, h, sub_self]

lemma single_injective : Function.Injective (single (A := A)) := by
  classical
  intro a b e
  by_contra h
  have := congrArg (fun w : Word A => w.coeff a) e
  simp [coeff_single, h] at this

end Word
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
