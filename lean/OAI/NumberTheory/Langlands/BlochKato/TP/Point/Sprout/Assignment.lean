module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Solve

/-!
# Assignments

Assign values in X to variables, solving the active rules.
Assignments on bases can be extended freely, resulting in endomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

variable {W : Field}

theorem recur {Y : Type} (f : ∀ n : Node W, (n.L.idx → Y) → ℕ → Y) :
    ∃ x : Var W → Y, ∀ n k, x (n,k) = f n (x ∘ n.up) k := by
  let r : Node W → ℕ → Y := Node.rec
    (fun L t a port p val => f (.grow L t a port p) (fun i => val i (port i)))
  exact ⟨Function.uncurry r,fun n k => by cases n; rfl⟩

variable {s t : Set (Node W)} {x y : Var W → X W} {n : Node W}

def Checks (x : Var W → X W) (n : Node W) :=
  n ∈ active → n.L.rules.sat (x ∘ n.vars)

def Assignment (s : Set (Node W)) (x : Var W → X W) : Prop :=
  ∀ n ∈ s, Checks x n

theorem Assignment.mono (h : Assignment t x) (le : s ⊆ t) : Assignment s x :=
  fun _ r => h _ (le r)

theorem Assignment.congr (h : Assignment s x) (b : Base s) (e : EqOn x y (vars s)) :
    Assignment s y := by
  intro n hn
  unfold Checks
  have eq : x ∘ n.vars = y ∘ n.vars :=
    funext (Sum.rec (fun i => e (b hn i)) (fun _ => e hn))
  rw [← eq]
  exact h _ hn

theorem assignment_iff :
    Assignment s x ↔ ∀ A ∈ ctx s, x ∈ eval A := by
  constructor
  · rintro h _ ⟨n,b,a,_,t,rfl⟩
    exact h _ b a _ t
  · exact fun h n b a _ t => h _ ⟨n,b,a,_,t,rfl⟩

theorem assignment_var : Assignment s var :=
  assignment_iff.mpr (fun _ g => eval_var.mpr
    (Conj.gen (ctx_mono (subset_univ s) g)).need)

theorem Assignment.accepts (h : Assignment s x) {A} (r : Need (ctx s) A) :
    x ∈ eval A :=
  eval_need (assignment_iff.mp h) r

theorem Assignment.trigger (h : Assignment s x) (b : Base s) (r : Ready s n) (a : n ∈ active)
    (A) (t : A ∈ n.L.rules.basis) :
    x ∘ n.up ∈ eval A.left :=
  eval_sub.mp (h.accepts ((active_eq.le a).2 s b r A t))

theorem Assignment.extend (h : Assignment s x) (b : Base s) :
    ∃ y, Assignment univ y ∧ EqOn y x (vars s) := by
  classical
  obtain ⟨y,r⟩ := recur (fun n p =>
    if n ∈ s then (x ∘ Prod.mk n) else
    Classical.epsilon (fun v => n.L.rules.sat (Sum.elim p v)))
  have eq : EqOn y x (vars s) := by
    rintro ⟨n,k⟩ hn
    rw [r,ite_eq_left (show n ∈ s from hn)]
    rfl
  refine ⟨y,fun n _ => ?_,eq⟩
  refine propagate (Checks y) b (h.congr b eq.symm) ?_ n
  intro t bt le good m hm ready a
  let p := y ∘ m.up
  have : ∃ v, m.L.rules.sat (Sum.elim p v) :=
    solve _ _ (Assignment.trigger good bt ready a)
  let v := Classical.epsilon (fun v => m.L.rules.sat (Sum.elim p v))
  have e : y ∘ m.vars = Sum.elim p v := by
    funext i
    cases i with
    | inl => rfl
    | inr k =>
      change y (m,k) = v k
      rw [r,ite_eq_right (fun h => hm (le h))]
  rw [e]
  exact Classical.epsilon_spec this

@[ext]
structure Endo (W : Field) where
  act : X W → X W
  preserves : ∀ {α} (A : Obs W α) (x), x ∈ eval A → act ∘ x ∈ eval A

instance : Monoid (Endo W) where
  one := ⟨id,fun _ _ h => h⟩
  mul f g := ⟨f.act ∘ g.act, fun A _ h => f.preserves A _ (g.preserves A _ h)⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

instance : MulAction (Endo W) (X W) where
  smul := Endo.act
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

abbrev Endo.values (f : Endo W) : Var W → X W := f.act ∘ var

theorem Endo.assigns (f : Endo W) (s) : Assignment s (f.values) :=
  fun n hn a A t => f.preserves A _ (assignment_var n hn a A t)

theorem Endo.ext_var {f g : Endo W} (e : f.values = g.values) : f = g :=
  Endo.ext (funext fun x => named x ▸ congrFun e (name x))

theorem Assignment.realize (h : Assignment s x) (b : Base s) :
    ∃ f : Endo W, EqOn (f.values) x (vars s) := by
  obtain ⟨y,a,e⟩ := h.extend b
  have g (v) : y (name (var v)) = y v :=
    (eval_same _ _).mp (a.accepts (eval_var.mp ((eval_same _ _).mpr (named _))))
  refine ⟨⟨y ∘ name,?_⟩,fun v hv => (g v).trans (e hv)⟩
  intro α A z hz
  rw [Function.comp_assoc]
  apply eval_sub.mp
  apply a.accepts
  apply eval_var.mp
  apply eval_sub.mpr
  rwa [← Function.comp_assoc,show var ∘ name = id from funext named]

theorem Assignment.union (h : Assignment s x) (k : Assignment t x) :
    Assignment (s ∪ t) x := fun _ => Or.rec (fun a => h _ a) (fun a => k _ a)

theorem Base.union (h : Base s) (k : Base t) : Base (s ∪ t) := by
  rintro n (a|a)
  · exact (h a).mono subset_union_left
  · exact (k a).mono subset_union_right

/-- Agreement on the overlap is enough. -/
theorem Assignment.glue (h : Assignment s x) (k : Assignment t y)
    (bs : Base s) (bt : Base t)
    (eq : EqOn x y (vars s ∩ vars t)) :
    ∃ z, Assignment (s ∪ t) z ∧ EqOn z x (vars s) ∧ EqOn z y (vars t) := by
  classical
  let z := (vars s).piecewise x y
  have ex : EqOn z x (vars s) := fun _ a => ite_eq_left a
  have ey : EqOn z y (vars t) := by
    intro v b
    by_cases a : v ∈ vars s
    · exact (ex a).trans (eq ⟨a,b⟩)
    · exact ite_eq_right a
  exact ⟨_,(h.congr bs ex.symm).union (k.congr bt ey.symm),ex,ey⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
