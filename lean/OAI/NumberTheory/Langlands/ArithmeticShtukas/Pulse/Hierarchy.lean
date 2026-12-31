module

public import Mathlib.Order.Filter.Curry

/-!
# Hierarchical tuples

Elementary logical tool linking interpolation with direct recovery. For
`pulse:interpolation` we only need one order of hierarchical lags.
`pulse:direct` recovers *all* separated lags despite starting with just
this one order.

Suppose we can bound tests on arbitrary separated lags knowing a bound
when one lag is replaced by an arbitrarily large fresh one. Then any
estimate on hierarchical tuples in a fixed order propagates to all
separated tuples. We can replace the coordinates one at a time by fresh
ones, in order from slowest to fastest; the final tuple is hierarchical.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Filter

variable {I I' J A B : Type}

/-- A hierarchical tuple `x`: each new coordinate in the list (fastest
first, so reading **right-to-left**) can be required to be arbitrarily
late even after fixing the slower coordinates. -/
def Hier (F : J → Filter A) (l : Filter I) (x : I → J → A) : List J → Prop
  | [] => True
  | j :: js =>
    (∀ p : (J → A) → A → Prop, (∀ a, ∀ᶠ b in F j, p a b) →
      (∀ a a' : J → A, (∀ k ∈ js, a k = a' k) → p a = p a') →
      ∀ᶠ i in l, p (x i) (x i j)) ∧ Hier F l x js

namespace Hier

variable {F : J → Filter A} {l : Filter I} {x : I → J → A} {js : List J}

lemma tendsto_coord (hx : Hier F l x js) (j : J) (hj : j ∈ js) :
    Tendsto (fun i => x i j) l (F j) := by
  induction js with
  | nil => simp at hj
  | cons i js ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact fun s hs => hx.1 (fun _ b => b ∈ s) (fun _ => hs) (fun _ _ _ => rfl)
    · exact ih hx.2 hj

/-- Change coordinates by cofinal maps, e.g. use powers along qualified
lags in a hierarchy defined along all motions. -/
lemma map (hx : Hier F l x js) (f : J → A → B) {G : J → Filter B}
    (hf : ∀ j, Tendsto (f j) (F j) (G j)) :
    Hier G l (fun i j => f j (x i j)) js := by
  induction js with
  | nil => trivial
  | cons j js ih =>
    refine ⟨fun p hp dep => ?_, ih hx.2⟩
    refine hx.1 (fun a b => p (fun k => f k (a k)) (f j b))
      (fun a => (hf j).eventually (hp _)) ?_
    intro a a' h
    rw [dep (fun k => f k (a k)) (fun k => f k (a' k)) (fun k hk => by rw [h k hk])]

lemma lift (hx : Hier F l x js) {m : Filter I'} {π : I' → I} (hπ : Tendsto π m l)
    {y : I' → J → A} (hy : ∀ i j, j ∈ js → y i j = x (π i) j) : Hier F m y js := by
  induction js with
  | nil => trivial
  | cons j js ih =>
    have h : ∀ i k, k ∈ js → y i k = x (π i) k :=
      fun i k hk => hy i k (List.mem_cons_of_mem j hk)
    refine ⟨fun p hp dep => ?_, ih hx.2 h⟩
    filter_upwards [hπ.eventually <| hx.1 p hp dep] with i hi
    rw [dep _ _ (h i), hy i j (by simp)]
    exact hi

variable [DecidableEq J]

lemma fresh (hx : Hier F l x js) {j : J} (hj : j ∉ js) :
    Hier F (l.curry (F j))
      (fun i => Function.update (x i.1) j i.2) (j :: js) := by
  have eq (a : J → A) (b : A) (k : J) (hk : k ∈ js) :
      Function.update a j b k = a k :=
    Function.update_of_ne (fun (h : k = j) => hj (h ▸ hk)) _ _
  constructor
  · intro p hp dep
    rw [eventually_curry_iff]
    refine Eventually.of_forall fun i => (hp (x i)).mono fun b hb => ?_
    dsimp only
    rw [Function.update_self, dep _ _ (eq _ _)]
    exact hb
  · exact hx.lift (tendsto_fst.mono_left curry_le_prod) (fun _ => eq _ _)

end Hier

variable [DecidableEq J]

/-- Blend a moving tuple with fixed low entries outside the varying axes. -/
def fill (js : List J) (x a : J → A) (k : J) : A :=
  if k ∈ js then x k else a k

namespace fill

variable {js : List J}
variable {x y a : J → A}

lemma cong (h : ∀ k ∈ js, x k = y k) : fill js x a = fill js y a := by
  funext k
  unfold fill
  split <;> simp_all

lemma cons (j : J) :
    fill (j :: js) x a = Function.update (fill js x a) j (x j) := by
  funext k
  by_cases h : k = j
  · subst k; simp [fill]
  · simp [h, fill]

lemma update {j : J} (hj : j ∉ js) (b : A) :
    Function.update (fill js x a) j b = fill js x (Function.update a j b) := by
  funext k
  by_cases h : k = j
  · subst k; simp [hj, fill]
  · simp [h, fill]

@[simp] lemma nil : fill [] x a = a := by funext; simp [fill]

lemma all (h : ∀ k : J, k ∈ js) : fill js x a = x := by funext; simp [fill, h]

end fill

lemma Hier.eventually {F : J → Filter A} {l : Filter I} {x : I → J → A}
    {j : J} {js : List J} (hx : Hier F l x (j :: js)) (a : J → A)
    {p : (J → A) → A → Prop} (hp : ∀ y, ∀ᶠ b in F j, p y b) :
    ∀ᶠ i in l, p (fill js (x i) a) (x i j) :=
  hx.1 (fun y => p (fill js y a)) (fun _ => hp _) fun _ _ h => congrArg p (fill.cong h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
