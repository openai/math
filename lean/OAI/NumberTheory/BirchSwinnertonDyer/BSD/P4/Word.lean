module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Bind


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
universe u v u' v'

namespace BSD.P4


inductive Word {α : Type u} (E : α → α → Type v) (a : α) : α → Type (max u v)
  | nil : Word E a a
  | snoc {b c : α} : Word E a b → E b c → Word E a c

abbrev Expr {α : Type u} (E : α → α → Type v) (a b : α) :=
  Multiset (Bool × Word E a b)

variable {α : Type u} {E : α → α → Type v} {a b c d : α}

namespace Word

def single (e : E a b) : Word E a b := nil.snoc e

@[simp] def comp {c : α} (w : Word E a b) : Word E b c → Word E a c
  | .nil => w
  | .snoc p e => (w.comp p).snoc e

@[simp] theorem nil_comp (w : Word E a b) : nil.comp w = w := by
  induction w <;> simp [*]

theorem assoc (w : Word E a b) (p : Word E b c) (q : Word E c d) :
    (w.comp p).comp q = w.comp (p.comp q) := by
  induction q <;> simp [*]

theorem comp_single (w : Word E a b) (e : E b c) : w.comp (single e) = w.snoc e := rfl

@[simp] def length {b : α} : Word E a b → ℕ
  | .nil => 0
  | .snoc p _ => p.length + 1

@[simp] theorem length_comp (w : Word E a b) (p : Word E b c) :
    (w.comp p).length = w.length + p.length := by
  induction p <;> simp [*, Nat.add_assoc]

@[simp] theorem length_single (e : E a b) : (single e).length = 1 := rfl

section
variable (P : ∀ {i j}, E i j → Prop) (Q : α → Prop)

@[simp] def All {b : α} : Word E a b → Prop
  | .nil => True
  | .snoc p e => p.All ∧ P e

@[simp] def On {b : α} : Word E a b → Prop
  | .nil => Q a
  | .snoc p _ => p.On ∧ Q b

@[simp] theorem all_comp (w : Word E a b) (p : Word E b c) :
    (w.comp p).All P ↔ w.All P ∧ p.All P := by
  induction p <;> simp [*, and_assoc]

@[simp] theorem all_single (e : E a b) : (single e).All P ↔ P e := by simp [single]

theorem On.src {Q : α → Prop} {w : Word E a b} (h : w.On Q) : Q a := by
  induction w with
  | nil => exact h
  | snoc p e ih => exact ih h.1

theorem On.dst {Q : α → Prop} {w : Word E a b} (h : w.On Q) : Q b := by
  cases w with
  | nil => exact h
  | snoc => exact h.2

@[simp] theorem on_comp (w : Word E a b) (p : Word E b c) :
    (w.comp p).On Q ↔ w.On Q ∧ p.On Q := by
  induction p with
  | nil =>
    change w.On Q ↔ w.On Q ∧ Q b
    exact ⟨fun h => ⟨h,h.dst⟩, And.left⟩
  | snoc p e ih => simp [ih, and_assoc]

@[simp] theorem on_single (e : E a b) : (single e).On Q ↔ Q a ∧ Q b := .rfl

end

theorem All.imp {P Q : ∀ {i j}, E i j → Prop} {w : Word E a b} (h : w.All P)
    (h' : ∀ {i j} (e : E i j), P e → Q e) : w.All Q := by
  induction w with
  | nil => trivial
  | snoc p e ih => exact ⟨ih h.1, h' e h.2⟩

theorem On.imp {P Q : α → Prop} {w : Word E a b} (h : w.On P) (h' : ∀ i, P i → Q i) : w.On Q := by
  induction w with
  | nil => exact h' a h
  | snoc p e ih => exact ⟨ih h.1, h' _ h.2⟩

theorem on_iff (Q : α → Prop) (w : Word E a b) :
    w.On Q ↔ Q a ∧ w.All (fun {_ j} _ => Q j) := by
  induction w <;> simp [*, and_assoc]

section
variable {M : Type*} [AddMonoid M] (f : ∀ {i j}, E i j → M)

@[simp] def weight {b : α} : Word E a b → M
  | .nil => 0
  | .snoc p e => p.weight + f e

@[simp] theorem weight_comp (w : Word E a b) (p : Word E b c) :
    (w.comp p).weight f = w.weight f + p.weight f := by
  induction p <;> simp [*, add_assoc]

@[simp] theorem weight_single (e : E a b) : (single e).weight f = f e := zero_add _

end


/-- Interpretation in a category, using summands given by idempotents if desired. -/
structure Val {α : Type u} (E : α → α → Type v) (C : Type u') [Category.{v'} C] where
  X : α → C
  unit (a : α) : X a ⟶ X a
  step {a b : α} : E a b → (X a ⟶ X b)
  idem (a : α) : unit a ≫ unit a = unit a
  unit_step {a b : α} (e : E a b) : unit a ≫ step e = step e
  step_unit {a b : α} (e : E a b) : step e ≫ unit b = step e

attribute [reassoc (attr := simp)] Val.idem Val.unit_step Val.step_unit

variable {C : Type u'} [Category.{v'} C]

@[instance_reducible] def Val.total (X : α → C) (step : ∀ {a b : α}, E a b → (X a ⟶ X b)) : Val E C where
  X := X
  unit _ := 𝟙 _
  step := step
  idem _ := Category.id_comp _
  unit_step _ := Category.id_comp _
  step_unit _ := Category.comp_id _

variable (F : Val E C)

@[simp] def eval {b : α} : Word E a b → (F.X a ⟶ F.X b)
  | .nil => F.unit a
  | .snoc p e => p.eval ≫ F.step e

@[simp] theorem eval_single (e : E a b) : (single e).eval F = F.step e := F.unit_step e

@[reassoc (attr := simp)] theorem unit_eval (w : Word E a b) : F.unit a ≫ w.eval F = w.eval F := by
  induction w with
  | nil => exact F.idem a
  | snoc p e ih => rw [eval, ← Category.assoc, ih]

@[reassoc (attr := simp)] theorem eval_unit (w : Word E a b) : w.eval F ≫ F.unit b = w.eval F := by
  cases w <;> simp

@[simp] theorem eval_comp (w : Word E a b) (p : Word E b c) :
    (w.comp p).eval F = w.eval F ≫ p.eval F := by
  induction p <;> simp [*]

variable (G : Val E C) (f : ∀ i, F.X i ⟶ G.X i)
  {D : Type*} [Category* D] (H : C ⥤ D)

@[reassoc]
theorem naturality_of_all (w : Word E a b)
    (hu : F.unit a ≫ f a = f a ≫ G.unit a)
    (hs : w.All fun {i j} e => F.step e ≫ f j = f i ≫ G.step e) :
    w.eval F ≫ f b = f a ≫ w.eval G := by
  induction w with
  | nil => exact hu
  | snoc p e ih => rw [eval, eval, Category.assoc, hs.2, ← Category.assoc, ih hs.1, Category.assoc]

@[instance_reducible] def Val.map : Val E D where
  X i := H.obj (F.X i)
  unit i := H.map (F.unit i)
  step e := H.map (F.step e)
  idem _ := by rw [← H.map_comp, F.idem]
  unit_step _ := by rw [← H.map_comp, F.unit_step]
  step_unit _ := by rw [← H.map_comp, F.step_unit]

theorem map_eval (w : Word E a b) : H.map (w.eval F) = w.eval (F.map H) := by
  induction w with
  | nil => rfl
  | snoc p e ih => rw [eval, eval, H.map_comp, ih]; rfl

end Word


namespace Expr

def sign {A : Type*} [Neg A] : Bool → A → A
  | true, x => x
  | false, x => -x

@[simp] theorem sign_true {A : Type*} [Neg A] (x : A) : sign true x = x := rfl
@[simp] theorem sign_false {A : Type*} [Neg A] (x : A) : sign false x = -x := rfl

def one (w : Word E a b) : Expr E a b := {(true,w)}

def single (e : E a b) : Expr E a b := one (.single e)

def neg (p : Expr E a b) : Expr E a b := p.map fun x => (!x.1, x.2)

/-- Compose two signed sums. -/
def comp (p : Expr E a b) (q : Expr E b c) : Expr E a c :=
  p.bind fun x => q.map fun y => (x.1 == y.1, x.2.comp y.2)

variable {β : Type*} {E' : β → β → Type*} {i j : β}

/-- Perform signed substitution on words. -/
def subWords (p : Expr E a b) (f : Word E a b → Expr E' i j) : Expr E' i j :=
  p.bind fun x => if x.1 then f x.2 else (f x.2).neg

def All (p : Expr E a b) (P : Word E a b → Prop) : Prop := ∀ x ∈ p, P x.2

variable (p : Expr E a b) (q : Expr E b c) (f : Word E a b → Expr E' i j)


section
variable (P : Word E a b → Prop)

@[simp] theorem all_zero : All 0 P := by simp [All]

@[simp] theorem all_add (r : Expr E a b) : All (p+r) P ↔ p.All P ∧ r.All P := by
  simp [All, or_imp, forall_and]

@[simp] theorem all_sum {ι : Type*} (s : Finset ι) (g : ι → Expr E a b) :
    All (∑ i ∈ s, g i) P ↔ ∀ i ∈ s, (g i).All P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp [h, ih]

@[simp] theorem all_one (w : Word E a b) : (one w).All P ↔ P w := by
  simp [All, one]

@[simp] theorem all_single (e : E a b) : (single e).All P ↔ P (.single e) := all_one ..

@[simp] theorem all_neg : p.neg.All P ↔ p.All P := by
  constructor
  · intro h x hx
    exact h (!x.1,x.2) (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact h x hx

end

@[simp] theorem all_comp (P : Word E a c → Prop) :
    (p.comp q).All P ↔ p.All fun w => q.All fun v => P (w.comp v) := by
  constructor
  · intro h x hx y hy
    exact h _ (Multiset.mem_bind.mpr ⟨x,hx,Multiset.mem_map.mpr ⟨y,hy,rfl⟩⟩)
  · intro h z hz
    obtain ⟨x,hx,hz'⟩ := Multiset.mem_bind.mp hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz'
    exact h _ hx _ hy

theorem All.imp {p : Expr E a b} {P Q : Word E a b → Prop} (h : p.All P)
    (h' : ∀ w, P w → Q w) : p.All Q :=
  fun _ hx => h' _ (h _ hx)

theorem All.comp {p : Expr E a b} {q : Expr E b c}
    {P : Word E a b → Prop} {Q : Word E b c → Prop} {R : Word E a c → Prop}
    (hp : p.All P) (hq : q.All Q) (h : ∀ w v, P w → Q v → R (w.comp v)) :
    (p.comp q).All R :=
  (all_comp ..).mpr (hp.imp fun _ hw => hq.imp fun _ hv => h _ _ hw hv)

@[simp] theorem card_one (w : Word E a b) : (one w).card = 1 := Multiset.card_singleton _
@[simp] theorem card_single (e : E a b) : (single e).card = 1 := card_one _
@[simp] theorem card_neg : p.neg.card = p.card := Multiset.card_map ..

@[simp] theorem card_comp : (p.comp q).card = p.card * q.card := by
  induction p using Multiset.induction with
  | empty => simp [comp]
  | cons x p ih =>
    unfold comp at *
    rw [Multiset.cons_bind, Multiset.card_add, ih, Multiset.card_map, Multiset.card_cons,
      add_mul, one_mul, add_comm]


@[simp] theorem all_cons (x : Bool × Word E a b) (P : Word E a b → Prop) :
    All (x ::ₘ p) P ↔ P x.2 ∧ p.All P := by
  constructor
  · intro h
    exact ⟨h x (by simp), fun _ hy => h _ (by simp [hy])⟩
  · rintro ⟨h,h'⟩ y hy
    rcases Multiset.mem_cons.mp hy with rfl|hy
    · exact h
    · exact h' _ hy

@[simp] theorem subWords_zero : subWords 0 f = 0 := by simp [subWords]

theorem subWords_cons (x : Bool × Word E a b) :
    subWords (x ::ₘ p) f = (if x.1 then f x.2 else (f x.2).neg) + p.subWords f :=
  Multiset.cons_bind ..

@[simp] theorem all_subWords (P : Word E' i j → Prop) :
    (p.subWords f).All P ↔ p.All fun w => (f w).All P := by
  induction p using Multiset.induction with
  | empty => simp
  | cons x p ih =>
    rw [subWords_cons, all_add, ih, all_cons]
    split <;> simp

theorem card_subWords_le (m : ℕ) (h : p.All fun w => (f w).card ≤ m) :
    (p.subWords f).card ≤ p.card * m := by
  induction p using Multiset.induction with
  | empty => simp
  | cons x p ih =>
    rw [all_cons] at h
    rw [subWords_cons, Multiset.card_add, Multiset.card_cons, add_mul, one_mul]
    rw [add_comm (p.card*m)]
    refine Nat.add_le_add ?_ (ih h.2)
    split
    · exact h.1
    · rw [card_neg]; exact h.1


section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (g : Word E a b → A)

/-- Sum the values of words with their signs. -/
def collect : Expr E a b →+ A where
  toFun r := (r.map (fun x => sign x.1 (g x.2))).sum
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp] theorem collect_cons (x : Bool × Word E a b) :
    collect g (x ::ₘ p) = sign x.1 (g x.2) + collect g p := by
  simp [collect]

@[simp] theorem collect_one (w : Word E a b) : collect g (one w) = g w := by
  simp [one, collect]

@[simp] theorem collect_neg : collect g p.neg = -collect g p := by
  induction p using Multiset.induction with
  | empty => simp [neg]
  | cons x p ih =>
    unfold neg at *
    rw [Multiset.map_cons, collect_cons, ih, collect_cons]
    rcases x with ⟨_ | _, w⟩ <;> simp [add_comm]

theorem collect_congr (g' : Word E a b → A) (h : p.All fun w => g w = g' w) :
    collect g p = collect g' p := by
  induction p using Multiset.induction with
  | empty => simp
  | cons x p ih =>
    rw [all_cons] at h
    rw [collect_cons, collect_cons, h.1, ih h.2]

theorem map_collect (k : A →+ B) : k (collect g p) = collect (fun w => k (g w)) p := by
  induction p using Multiset.induction with
  | empty => simp
  | cons x p ih =>
    rw [collect_cons, collect_cons, map_add, ih]
    cases x.1 <;> simp


theorem collect_subWords (g' : Word E' i j → A) :
    collect g' (p.subWords f) = collect (fun w => collect g' (f w)) p := by
  induction p using Multiset.induction with
  | empty => simp
  | cons x p ih =>
    rw [subWords_cons, map_add, ih, collect_cons]
    cases x.1 <;> simp

theorem collect_comp (g' : Word E a c → A) :
    collect g' (p.comp q) = collect (fun w => collect (fun v => g' (w.comp v)) q) p := by
  induction p using Multiset.induction with
  | empty => simp [comp]
  | cons x p ih =>
    unfold comp at *
    rw [Multiset.cons_bind, map_add, ih, collect_cons]
    congr 1
    clear ih
    induction q using Multiset.induction with
    | empty => cases x.1 <;> simp
    | cons y q ih =>
      rw [Multiset.map_cons, collect_cons, ih, collect_cons]
      rcases x with ⟨_ | _, w⟩ <;> rcases y with ⟨_ | _, v⟩ <;> simp [add_comm]

end

variable {C : Type u'} [Category.{v'} C] [Preadditive C]

theorem collect_post {X Y Z : C} (g : Word E a b → (X ⟶ Y)) (h : Y ⟶ Z) :
    collect g p ≫ h = collect (fun w => g w ≫ h) p :=
  map_collect p g (Preadditive.rightComp X h)

theorem collect_pre {X Y Z : C} (g : Word E a b → (Y ⟶ Z)) (h : X ⟶ Y) :
    h ≫ collect g p = collect (fun w => h ≫ g w) p :=
  map_collect p g (Preadditive.leftComp Z h)


def eval (F : Word.Val E C) (r : Expr E a b) : F.X a ⟶ F.X b :=
  collect (Word.eval F) r

-- conventional F first
section
variable (F : Word.Val E C) (r : Expr E a b)

@[simp] theorem eval_zero : eval F (0 : Expr E a b) = 0 := map_zero _
@[simp] theorem eval_add (s : Expr E a b) :
    eval F (r + s) = r.eval F + s.eval F := map_add _ _ _
@[simp] theorem eval_sum {ι : Type*} (s : Finset ι) (g : ι → Expr E a b) :
    eval F (∑ i ∈ s, g i) = ∑ i ∈ s, (g i).eval F := map_sum _ _ _

@[simp] theorem eval_cons (x : Bool × Word E a b) :
    eval F (x ::ₘ r) = sign x.1 (x.2.eval F) + r.eval F := collect_cons ..

@[simp] theorem eval_one (w : Word E a b) : (one w).eval F = w.eval F := collect_one ..

@[simp] theorem eval_single (e : E a b) : (single e).eval F = F.step e := by simp [single]

@[simp] theorem eval_neg : r.neg.eval F = -r.eval F := collect_neg ..

@[simp] theorem eval_comp (s : Expr E b c) :
    (r.comp s).eval F = r.eval F ≫ s.eval F := by
  unfold eval
  rw [collect_comp, collect_post]
  simp_rw [collect_pre, Word.eval_comp]

@[reassoc (attr := simp)] theorem unit_eval :
    F.unit a ≫ r.eval F = r.eval F := by simp_rw [eval, collect_pre, Word.unit_eval]

@[reassoc (attr := simp)] theorem eval_unit :
    r.eval F ≫ F.unit b = r.eval F := by simp_rw [eval, collect_post, Word.eval_unit]


@[reassoc] theorem naturality_of_all (G : Word.Val E C) (h : ∀ i, F.X i ⟶ G.X i)
    (hu : F.unit a ≫ h a = h a ≫ G.unit a)
    (hs : r.All fun w => w.All fun {i j} e => F.step e ≫ h j = h i ≫ G.step e) :
    r.eval F ≫ h b = h a ≫ r.eval G := by
  unfold eval
  rw [collect_post, collect_pre]
  exact collect_congr _ _ _ (hs.imp fun w => w.naturality_of_all F G h hu)

theorem map_eval {D : Type*} [Category* D] [Preadditive D] (H : C ⥤ D) [H.Additive] :
    H.map (r.eval F) = r.eval (F.map H) :=
  (map_collect r (Word.eval F) H.mapAddHom).trans
    (collect_congr _ _ _ fun _ _ => Word.map_eval ..)

end

theorem eval_subWords (F : Word.Val E' C) :
    (p.subWords f).eval F = collect (fun w => (f w).eval F) p := collect_subWords ..

end Expr
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
