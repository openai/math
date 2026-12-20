module

public import OAI.NumberTheory.EllipticRank.ANG.Studio

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory Wind
open Filter

/-- Temperature profile. The argument is a variable depth of a common floor. -/
abbrev Temp (ι : Type) [Fintype ι] := ℝ → Face ι

variable {ι : Type} [Fintype ι]

def vert (d : ℝ) : Temp ι := fun _ => d • coord none

@[simp] lemma vert_dir (d r : ℝ) (s : Slope ι) :
    vert d r (dir s) = d := by simp [vert]

/-- Angular deduction rules. Sound for deriving free price discounts.
All signals available at a common (variable-depth) floor.
Use `R.Held x d` for vertical taps, `R.Has X` for tests, `R.Holds x p` in general. -/
structure Realm (E : Studio ι) where
  Holds {A : Type} : (E.Ω → A) → Temp ι → Prop
  ground {A : Type} (x : E.Ω → A) : Holds x (fun d => vert d d)
  move {A : Type} {x : E.Ω → A} {p q : Temp ι} {k : Sector ι} :
    Holds x p → Typed k x → (∀ d s, s ∈ k → q d (dir s) ≤ p d (dir s)) → Holds x q
  down {A : Type} {x : E.Ω → A} {a b : ℝ} :
    Holds x (vert a) → b ≤ a → Holds x (vert b)
  read {A : Type} {x : E.Ω → A} {p : Temp ι}
      {I : Type} [Finite I] {B : I → Type} (y : ∀ i, E.Ω → B i) :
    (∀ i, Holds (y i) p) →
    (∀ u v, (∀ i, y i u = y i v) → x u = x v) → Holds x p
  pivot {A : Type} [AddCommGroup A] {x y : E.Ω → A} {p : Temp ι} {k l : Sector ι}
      (f : Face ι) (ne : f ≠ 0) :
    Typed k x → Typed l y →
    (∀ s ∈ k, f (dir s) ≤ 0) → (∀ s ∈ l, 0 ≤ f (dir s)) →
    Holds (x + y) p → Holds x p
  key (a : E.lex.Key) (mem : ∀ᶠ c in E.lex.charts, LEX.Env.Spot.key a ∈ c) (d : ℝ → ℝ) :
    Holds a.res (fun s => vert (d s) s)

variable {E : Studio ι} {R : Realm E} {A B D : Type} {x : E.Ω → A} {p q : Temp ι}

/-- Transparent signal (free at arbitrary angular sites). -/
def Black (x : E.Ω → A) : Prop :=
  ∀ (R : Realm E) (p : Temp ι), R.Holds x p

/-- Agreement in transparent algebra. -/
def Agree [Sub A] (x y : E.Ω → A) : Prop :=
  Black (x - y)

namespace Realm

abbrev Held (R : Realm E) (x : E.Ω → A) (d : ℝ) := R.Holds x (vert d)

def Has (R : Realm E) (X : Exact E.Ω) : Prop :=
  ∀ r ∈ X, R.Held r.fn r.depth

namespace Holds

lemma move {k : Sector ι} (h : R.Holds x p) (t : Typed k x)
    (le : ∀ d s, s ∈ k → q d (dir s) ≤ p d (dir s)) : R.Holds x q :=
  R.move h t le

lemma down {a b : ℝ} (h : R.Held x a) (le : b ≤ a) : R.Held x b := R.down h le

lemma const (e : ∀ u v, x u = x v) : R.Holds x p :=
  R.read (B := fun _ : Empty => Unit) (fun _ _ => ()) (fun i => i.elim)
    fun u v _ => e u v

lemma constant (a : A) : R.Holds (fun _ => a) p := const fun _ _ => rfl

lemma zero [Zero A] : R.Holds (0 : E.Ω → A) p := constant 0

variable {y : E.Ω → B}

lemma by_eq (h : R.Holds x p) (e : ∀ u v, x u = x v → y u = y v) : R.Holds y p :=
  R.read (B := fun _ : Unit => A) (fun _ => x) (fun _ => h) fun u v t => e u v (t ())

lemma map (h : R.Holds x p) (f : A → B) : R.Holds (fun u => f (x u)) p :=
  h.by_eq fun _ _ => congrArg f

lemma by_pair {z : E.Ω → D} (h : R.Holds x p) (j : R.Holds y p)
    (e : ∀ u v, x u = x v → y u = y v → z u = z v) : R.Holds z p :=
  R.read (B := fun | false => A | true => B)
    (fun | false => x | true => y)
    (fun | false => h | true => j)
    fun u v t => e u v (t false) (t true)

lemma pair (h : R.Holds x p) (j : R.Holds y p) :
    R.Holds (fun u => (x u, y u)) p :=
  h.by_pair j fun _ _ => congrArg₂ Prod.mk

lemma neg [Neg A] (h : R.Holds x p) : R.Holds (-x) p := h.map _

lemma add [Add A] {y : E.Ω → A} (h : R.Holds x p) (j : R.Holds y p) :
    R.Holds (x + y) p :=
  h.by_pair j fun _ _ => congrArg₂ (·+·)

lemma sub [Sub A] {y : E.Ω → A} (h : R.Holds x p) (j : R.Holds y p) :
    R.Holds (x - y) p :=
  h.by_pair j fun _ _ => congrArg₂ (·-·)

lemma mul [Mul A] {y : E.Ω → A} (h : R.Holds x p) (j : R.Holds y p) :
    R.Holds (x * y) p :=
  h.by_pair j fun _ _ => congrArg₂ (·*·)

lemma pi {I : Type} [Finite I] {V : I → Type} {z : E.Ω → ∀ i, V i}
    (h : ∀ i, R.Holds (fun u => z u i) p) : R.Holds z p :=
  R.read _ h fun _ _ => funext

lemma sum {I : Type} [AddCommMonoid A] {s : Finset I} {z : I → E.Ω → A}
    (h : ∀ i ∈ s, R.Holds (z i) p) : R.Holds (∑ i ∈ s, z i) p :=
  Finset.sum_induction z (R.Holds · p) (fun _ _ => add) zero h

end Holds

variable {X Y : Exact E.Ω}

@[simp] lemma has_tap (d) : R.Has (.exact d x) ↔ R.Held x d := by simp [Has, Flow.Read.exact]
@[simp] lemma has_add : R.Has (X + Y) ↔ R.Has X ∧ R.Has Y := by simp [Has, or_imp, forall_and]
@[simp] lemma has_zero : R.Has 0 := by simp [Has]
@[simp] lemma has_sum {I : Type} {s : Finset I} {z : I → Exact E.Ω} :
    R.Has (∑ i ∈ s, z i) ↔ ∀ i ∈ s, R.Has (z i) := by
  classical induction s using Finset.induction_on <;> simp [*]

end Realm

namespace Black
lemma const (e : ∀ u v, x u = x v) : Black x := fun _ _ => .const e

lemma zero [Zero A] : Black (0 : E.Ω → A) := const fun _ _ => rfl

lemma map (h : Black x) (f : A → B) : Black (fun u => f (x u)) :=
  fun _ _ => (h ..).map _

lemma add [Add A] {y : E.Ω → A} (h : Black x) (j : Black y) : Black (x+y) :=
  fun _ _ => (h ..).add (j ..)

lemma sub [Sub A] {y : E.Ω → A} (h : Black x) (j : Black y) : Black (x-y) :=
  fun _ _ => (h ..).sub (j ..)
end Black

namespace Agree
variable [AddCommGroup A] {y z : E.Ω → A}

@[refl, simp] lemma refl (x : E.Ω → A) : Agree x x := by simp [Agree, Black.zero]

lemma of_eq (h : x = y) : Agree x y := by rw [h]

@[symm] lemma symm (h : Agree x y) : Agree y x := fun _ _ => by
  simpa using (h ..).neg

lemma trans (h : Agree x y) (j : Agree y z) : Agree x z := fun _ _ => by
  simpa using (h ..).add (j ..)

instance : Trans Agree Agree (Agree (E := E) (A := A)) := ⟨trans⟩

lemma holds (h : Agree x y) (j : R.Holds x p) : R.Holds y p := by
  simpa using j.sub (h R p)

lemma black (h : Agree x y) (j : Black x) : Black y := fun _ _ => h.holds (j ..)

lemma neg (h : Agree x y) : Agree (-x) (-y) := fun _ _ => by
  simpa [sub_eq_add_neg, add_comm] using h.symm ..

lemma add {w : E.Ω → A} (h : Agree x y) (j : Agree z w) :
    Agree (x+z) (y+w) := fun _ _ => by
  rw [add_sub_add_comm]
  exact (h ..).add (j ..)

lemma sub {w : E.Ω → A} (h : Agree x y) (j : Agree z w) :
    Agree (x-z) (y-w) := by simpa [sub_eq_add_neg] using h.add j.neg

lemma map [AddCommGroup B] {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (h : Agree x y) (f : F) :
    Agree (fun u => f (x u)) (fun u => f (y u)) := fun _ _ =>
  (h ..).by_eq fun u v e => by simpa using congrArg f e

lemma sum {I : Type} {s : Finset I} {x y : I → E.Ω → A}
    (h : ∀ i ∈ s, Agree (x i) (y i)) :
    Agree (∑ i ∈ s, x i) (∑ i ∈ s, y i) := fun _ _ => by
  rw [← Finset.sum_sub_distrib]
  exact .sum fun i hi => h i hi _ _

end Agree

@[simp] lemma agree_zero [AddCommGroup A] : Agree x 0 ↔ Black x := by simp [Agree]

end OAI.NumberTheory.EllipticRank.ANG
