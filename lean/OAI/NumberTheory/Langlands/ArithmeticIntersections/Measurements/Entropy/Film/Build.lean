module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Programs with cost and residual obligations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

/-!
A machine has transitions. A transition has
* cost at most δ,
* a constraint on final-desk tests, and
* for each such test, a residual obligation Q that would guarantee quietness of
  all pads created by the transition.

In use, state handles freshness (a counter) and is not part of a test.
The machine need not actually *find* a test satisfying its constraints.

`Build` is a specification for "starting in any state, one can achieve..."
The junction `cut` enables reasoning separately in two phases:
* choose steps and intermediate results;
* on any final test satisfying the constraints, verify the postcondition, with access
  to all the intermediate postconditions.
In particular, quietness of the inputs will imply the residual obligation. The postcondition
carries this obligation as a Prop argument.

Parallel composition just means finitely many calls on the *same* test.
Note: this mechanism does not need a computation order for actions. One can place
side copies also with access to **future** pads. Only freshness and guarantees on
the final desk matter here.
-/

universe u

structure Machine (T : Type u) where
  State : Type
  Move : State → State → ℝ → (T → Prop → Prop) → Prop
  nil (s) : Move s s 0 (fun _ Q => Q)
  mono {s s' c c' post post'} :
    Move s s' c post →
    c ≤ c' →
    (∀ t Q, post t Q → ∃ Q', post' t Q' ∧ (Q' → Q)) →
    Move s s' c' post'
  seq {s m s' c c' post post'} :
    Move s m c post → Move m s' c' post' →
    Move s s' (c+c') (fun t Q => ∃ A B : Prop, post t A ∧ post' t B ∧ Q = (A ∧ B))


variable {T : Type*} {X Y : Type*}

/-- Can build some result `x` satisfying `ok`. On each final test there is a
residual obligation `Q` with `post x t Q`. -/
def Build (M : Machine T) (δ : ℝ) (ok : X → Prop) (post : X → T → Prop → Prop) : Prop :=
  ∀ s, ∃ x, ok x ∧ ∃ s', M.Move s s' δ (post x)

namespace Build

variable {M : Machine T} {δ ε : ℝ} {ok : X → Prop} {p : X → T → Prop → Prop}
    {ok' : Y → Prop} {p' : Y → T → Prop → Prop}

theorem ret (h : 0 ≤ δ) (x) (hx : ok x) (hp : ∀ t, p x t True) :
    Build M δ ok p :=
  fun s => ⟨x, hx, s, M.mono (M.nil s) h fun t _ hQ => ⟨True,hp t,fun _ => hQ⟩⟩

theorem mono (b : Build M ε ok p) (h : ε ≤ δ) : Build M δ ok p := by
  intro s
  obtain ⟨x,hx,s',m⟩ := b s
  exact ⟨x,hx,s',M.mono m h fun _ Q hp => ⟨Q,hp,id⟩⟩

/-- Use a subroutine. From its result `x`, we can meet the target specification with the
remaining budget; in this second phase the target postcondition is guarded by the subroutine
postcondition. -/
theorem cut (b : Build M ε ok p)
    (k : ∀ x, ok x → Build M (δ-ε) ok'
      (fun y t Q => ∀ A, p x t A → p' y t (A ∧ Q))) :
    Build M δ ok' p' := by

  intro s
  obtain ⟨x,hx,m,h₁⟩ := b s
  obtain ⟨y,hy,s',h₂⟩ := k x hx m
  refine ⟨y,hy,s',M.mono (M.seq h₁ h₂) (by simp) ?_⟩
  rintro t _ ⟨A,B,hA,hB,rfl⟩
  exact ⟨_, hB A hA,id⟩

/-- Final subroutine followed by any (pure) postprocessing. -/
theorem map (b : Build M ε ok p) (h : ε ≤ δ)
    (k : ∀ x, ok x → ∃ y, ok' y ∧ ∀ t Q, p x t Q → p' y t Q) :
    Build M δ ok' p' := by
  intro s
  obtain ⟨x,hx,s',m⟩ := b s
  obtain ⟨y,hy,h'⟩ := k x hx
  exact ⟨y,hy,s',M.mono m h fun t Q hp => ⟨_,h' t Q hp,id⟩⟩

theorem mapQ (b : Build M ε ok p) (h : ε ≤ δ)
    (k : ∀ x, ok x → ∃ y, ok' y ∧ ∀ t Q, p x t Q → ∃ Q', p' y t Q' ∧ (Q' → Q)) :
    Build M δ ok' p' := by
  intro s
  obtain ⟨x,hx,s',m⟩ := b s
  obtain ⟨y,hy,h'⟩ := k x hx
  exact ⟨y,hy,s',M.mono m h h'⟩


/-- Parallel obligations: postcondition in each index with some obligation in
that index; if all are met then `Q` is met. -/
def All {ι : Type*} (p : ι → Prop → Prop) (Q : Prop) : Prop :=
  ∃ q : ι → Prop, (∀ i, p i (q i)) ∧ ((∀ i, q i) → Q)

theorem parallelOn {ι : Type*} {Z : ι → Type*} [∀ i, Nonempty (Z i)]
    (s : Finset ι) {c : ι → ℝ}
    {o : ∀ i, Z i → Prop} {p : ∀ i, Z i → T → Prop → Prop}
    (b : ∀ i ∈ s, Build M (c i) (o i) (p i)) :
    Build M (∑ i ∈ s, c i) (fun x : ∀ i, Z i => ∀ i ∈ s, o i (x i))
      (fun x t Q => ∃ q : ι → Prop, (∀ i ∈ s, p i (x i) t (q i)) ∧ ((∀ i ∈ s, q i) → Q)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ret (by simp) (fun _ => Classical.choice inferInstance) (by simp) ?_
    exact fun _ => ⟨fun _ => True, by simp⟩
  | @insert i s hi ih =>
    apply (b i (by simp)).cut
    intro z hz
    refine (ih (fun j hj => b j (by simp [hj]))).map (by simp [hi]) ?_
    intro x hx
    have hne : ∀ j ∈ s, j ≠ i := by rintro j hj rfl; contradiction
    refine ⟨Function.update x i z, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa
      · simpa [hne j hj] using hx j hj
    · rintro t Q ⟨q,hq,g⟩ A ha
      refine ⟨Function.update q i A, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simpa
        · simpa [hne j hj] using hq j hj
      · intro h
        exact ⟨by simpa using h i (by simp),
          g (fun j hj => by simpa [hne j hj] using h j (by simp [hj]))⟩


theorem parallel {ι : Type*} [Fintype ι] {Z : ι → Type*} {c : ι → ℝ}
    {o : ∀ i, Z i → Prop} {p : ∀ i, Z i → T → Prop → Prop}
    (b : ∀ i, Build M (c i) (o i) (p i)) :
    Build M (∑ i, c i) (fun x : ∀ i, Z i => ∀ i, o i (x i))
      (fun x t => All (fun i => p i (x i) t)) := by
  intro s
  have : ∀ i, Nonempty (Z i) := fun i =>
    let ⟨x,_⟩ := b i s
    ⟨x⟩
  unfold All
  simpa using parallelOn Finset.univ (fun i _ => b i) s

end Build

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
