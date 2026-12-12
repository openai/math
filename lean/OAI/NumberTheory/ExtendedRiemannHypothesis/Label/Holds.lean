module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View
variable {E : Type}

/-- Closure of the `Has` relation under local computation and convexity. -/
inductive Holds (V : View Plane E) : Plane → {X : Type} → (E → X) → Prop
  | actual {s : Plane} {X : Type} {x : E → X} (h : V.Has s x) : V.Holds s x
  | combine {s : Plane} {X Y Z : Type} {x : E → X} {y : E → Y} {z : E → Z}
      (hx : V.Holds s x) (hy : V.Holds s y)
      (h : ∀ e e', x e = x e' → y e = y e' → z e = z e') : V.Holds s z
  | segment {s t : Plane} {X : Type} {x : E → X}
      (hs : V.Holds s x) (ht : V.Holds t x)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      V.Holds (a • s + b • t) x

variable {E' X Y Z : Type}

/-- Holding at each point. -/
def HoldsOn (V : View Plane E) (S : Set Plane) (x : E → X) : Prop :=
  ∀ s ∈ S, V.Holds s x

variable {V W : View Plane E} {s : Plane} {x : E → X} {y : E → Y}

lemma Has.holds (h : V.Has s x) : V.Holds s x :=
  .actual h

namespace Holds

lemma pair (hx : V.Holds s x) (hy : V.Holds s y) :
    V.Holds s (fun e => (x e, y e)) :=
  hx.combine hy fun _ _ ex ey => Prod.ext ex ey

lemma of_fiber (hx : V.Holds s x) (h : ∀ e e', x e = x e' → y e = y e') :
    V.Holds s y :=
  hx.combine hx fun _ _ e _ => h _ _ e

lemma map (hx : V.Holds s x) (f : X → Y) : V.Holds s (fun e => f (x e)) :=
  hx.of_fiber fun _ _ e => congrArg f e

lemma map₂ (hx : V.Holds s x) (hy : V.Holds s y) (f : X → Y → Z) :
    V.Holds s (fun e => f (x e) (y e)) :=
  (hx.pair hy).map (fun z => f z.1 z.2)

lemma congr (hx : V.Holds s x) {x' : E → X} (h : ∀ e, x e = x' e) :
    V.Holds s x' :=
  funext h ▸ hx

lemma mono (hx : V.Holds s x) (h : V ≤ W) : W.Holds s x := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx (h e)
  | combine _ _ hz hx hy => exact hx.combine hy hz
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab

lemma comap (hx : V.Holds s x) (f : E' → E) :
    (V.comap f).Holds s (fun e => x (f e)) := by
  induction hx with
  | actual hx => exact .actual fun _ _ e => hx e
  | combine _ _ hz hx hy => exact hx.combine hy fun _ _ => hz _ _
  | segment _ _ ha hb hab hs ht => exact hs.segment ht ha hb hab

lemma pull {f : E' → E} {W : View Plane E'}
    (hx : V.Holds s x) (h : V.comap f ≤ W) :
    W.Holds s (fun e => x (f e)) :=
  (hx.comap f).mono h

/-- Combining a finite family. -/
lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.Holds s (x i)) :
    V.Holds s (fun e i => x i e) := by
  classical
  cases nonempty_fintype ι
  have aux (t : Finset ι) : V.Holds s (fun e (i : t) => x i e) := by
    induction t using Finset.induction_on with
    | empty =>
      apply actual
      intro _ _ _
      funext i
      exact (Finset.notMem_empty _ i.property).elim
    | @insert i t _ ih =>
      apply combine (hx i) ih
      intro e e' hi ht
      funext j
      obtain ⟨j, hj⟩ := j
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hi
      · exact congrFun ht ⟨j, h⟩
  exact (aux Finset.univ).map fun u i => u ⟨i, Finset.mem_univ _⟩

lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.Holds s x) (h : V.comap f ≤ W.center) :
    W.center.Holds s (fun e => x (f e)) :=
  hx.pull fun _ _ _ hw => ⟨h hw, fun hs => congrArg f (hw.2 hs)⟩

end Holds

lemma holds_const (V : View Plane E) (s : Plane) (x : X) : V.Holds s (fun _ => x) :=
  .actual fun _ _ _ => rfl

lemma holds_zero (V : View Plane E) (x : E → X) : V.center.Holds 0 x :=
  .actual fun _ _ h => congrArg x (h.2 rfl)

lemma convex_holds (V : View Plane E) (x : E → X) :
    Convex ℝ {s | V.Holds s x} :=
  fun _ hs _ ht _ _ => Holds.segment hs ht

namespace HoldsOn
variable {S : Set Plane}

lemma pair (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) :
    V.HoldsOn S (fun e => (x e, y e)) :=
  fun s hs => (hx s hs).pair (hy s hs)

lemma of_fiber (hx : V.HoldsOn S x) (h : ∀ e e', x e = x e' → y e = y e') :
    V.HoldsOn S y :=
  fun s hs => (hx s hs).of_fiber h

lemma map (hx : V.HoldsOn S x) (f : X → Y) : V.HoldsOn S (fun e => f (x e)) :=
  fun s hs => (hx s hs).map f

lemma map₂ (hx : V.HoldsOn S x) (hy : V.HoldsOn S y) (f : X → Y → Z) :
    V.HoldsOn S (fun e => f (x e) (y e)) :=
  fun s hs => (hx s hs).map₂ (hy s hs) f

lemma congr (hx : V.HoldsOn S x) {x' : E → X} (h : ∀ e, x e = x' e) :
    V.HoldsOn S x' :=
  funext h ▸ hx

lemma mono (hx : V.HoldsOn S x) (h : V ≤ W) : W.HoldsOn S x :=
  fun s hs => (hx s hs).mono h

lemma comap (hx : V.HoldsOn S x) (f : E' → E) :
    (V.comap f).HoldsOn S (fun e => x (f e)) :=
  fun s hs => (hx s hs).comap f

lemma pull {f : E' → E} {W : View Plane E'}
    (hx : V.HoldsOn S x) (h : V.comap f ≤ W) :
    W.HoldsOn S (fun e => x (f e)) :=
  (hx.comap f).mono h

lemma subset {T : Set Plane} (hx : V.HoldsOn S x) (h : T ⊆ S) : V.HoldsOn T x :=
  fun s hs => hx s (h hs)

lemma union {T : Set Plane} (hs : V.HoldsOn S x) (ht : V.HoldsOn T x) :
    V.HoldsOn (S ∪ T) x :=
  fun s h => Or.elim h (hs s) (ht s)

lemma convexHull (hx : V.HoldsOn S x) : V.HoldsOn (convexHull ℝ S) x :=
  fun _ hs => convexHull_min (fun {_} h => hx _ h) (V.convex_holds x) hs

lemma pi {ι : Type} [Finite ι] {X : ι → Type} {x : ∀ i, E → X i}
    (hx : ∀ i, V.HoldsOn S (x i)) :
    V.HoldsOn S (fun e i => x i e) :=
  fun s hs => Holds.pi fun i => hx i s hs

lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.HoldsOn S x) (h : V.comap f ≤ W.center) :
    W.center.HoldsOn S (fun e => x (f e)) :=
  fun _ hs => (hx _ hs).pull_center h

lemma insert_zero (hx : V.center.HoldsOn S x) :
    V.center.HoldsOn (insert 0 S) x := by
  rintro s (rfl | hs)
  · exact V.holds_zero _
  · exact hx s hs

end HoldsOn

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
