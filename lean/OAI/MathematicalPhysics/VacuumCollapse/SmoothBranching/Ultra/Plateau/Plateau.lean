module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Diagonalizing countable intersections of internal tests

`Plateau P` is our predicate meaning such a countable intersection.
In particular it gives a quick criterion for saturation and overspill,
and is closed e.g. under existential quantification of a hyper-variable.
`Plateau.select` internalizes a family of choices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open Filter

variable {α β : Type*}

/-- A countable intersection of internal predicates. -/
def Plateau (P : Hy α → Prop) : Prop :=
  ∃ f : Hy (ℕ → α → Prop), ∀ x : Hy α, P x ↔ ∀ n : ℕ, Ev (f n x)

namespace Plateau

variable {P Q : Hy α → Prop}

lemma ev (f : Hy (α → Prop)) : Plateau (fun x : Hy α => Ev (f x)) :=
  ⟨fun _ => f, fun _ => ⟨fun h _ => h, fun h => h 0⟩⟩

lemma const (p : Prop) : Plateau (fun _ : Hy α => p) := by
  simpa only [ev_const] using ev (fun _ : α => p)

lemma congr (h : Plateau P) (e : ∀ x : Hy α, P @x ↔ Q @x) : Plateau Q := by
  have : P = Q := funext fun x : Hy α => propext (e x)
  exact this ▸ h

lemma pull (h : Plateau P) (g : Hy (β → α)) :
    Plateau (fun x : Hy β => P (g x)) :=
  let ⟨f, hf⟩ := h
  ⟨fun n x => f n (g x), fun _ => hf _⟩

lemma and (h : Plateau P) (g : Plateau Q) :
    Plateau (fun x : Hy α => P @x ∧ Q @x) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨k, hk⟩ := g
  refine ⟨fun n x => f n x ∧ k n x, fun x => ?_⟩
  simp only [hf, hk, ev_and, forall_and]

lemma countable {ι : Sort*} [Countable ι] {p : Hy α → ι → Prop}
    (h : ∀ i, Plateau (fun x : Hy α => p @x i)) :
    Plateau (fun x : Hy α => ∀ i, p @x i) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simpa using const (α:=α) True
  | inr _ =>
    choose f hf using h
    obtain ⟨s, hs⟩ := exists_surjective_nat ι
    refine ⟨fun k => f (s k.unpair.1) k.unpair.2, fun x => ?_⟩
    dsimp only
    constructor
    · intro hx k
      exact (hf _ x).mp (hx _) _
    intro hx i
    obtain ⟨m, rfl⟩ := hs i
    exact (hf _ x).mpr fun n => by simpa using hx (m.pair n)

lemma or (h : Plateau P) (g : Plateau Q) :
    Plateau (fun x : Hy α => P @x ∨ Q @x) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨k, hk⟩ := g
  have hg : Plateau fun x : Hy α => ∀ m : ℕ, ∀ n : ℕ, Ev (f m x ∨ k n x) :=
    countable fun m => countable fun n => ev (fun x => f m x ∨ k n x)
  apply hg.congr
  intro x
  simp only [ev_or, hf, hk, forall_or_right, forall_or_left]

lemma imp (h : Plateau (fun x : Hy α => ¬ P @x)) (g : Plateau Q) :
    Plateau (fun x : Hy α => P @x → Q @x) :=
  (h.or g).congr fun _ => imp_iff_not_or.symm

lemma all {p : Hy α → Hy β → Prop}
    (h : Plateau (fun z : Hy (α × β) => p z.1 z.2)) :
    Plateau (fun x : Hy α => ∀ y : Hy β, p @x @y) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun n x => ∀ y, f n (x,y), fun x => ?_⟩
  simp only [ev_forall]
  rw [forall_comm (α:=ℕ)]
  exact forall_congr' fun y => hf (x,y)

private lemma ev_init {p : Hy (ℕ → Prop)} (h : ∀ n : ℕ, Ev (p n)) (n : ℕ) :
    Ev (∀ k ≤ n, p k) := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    filter_upwards [ih, h (n+1)] with _ ih h k hk
    rcases hk.eq_or_lt with rfl | hk
    · exact h
    exact ih k (by omega)

lemma ex {p : Hy α → Hy β → Prop}
    (h : Plateau (fun z : Hy (α × β) => p z.1 z.2)) :
    Plateau (fun x : Hy α => ∃ y : Hy β, p @x @y) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun n x => ∃ y, ∀ k ≤ n, f k (x,y), fun x => ?_⟩
  constructor
  · rintro ⟨y,hy⟩ n
    exact ev_exists.mpr ⟨y, ev_init ((hf (x,y)).mp hy) n⟩
  intro h
  obtain ⟨y,hy⟩ := sat (fun n y => f n (x,y)) h
  exact ⟨y, (hf (x,y)).mpr hy⟩

lemma ev_congr (h : Plateau P) {x y : Hy α} (e : Ev (x = y)) :
    P x ↔ P y := by
  obtain ⟨f,hf⟩ := h
  rw [hf, hf]
  exact forall_congr' fun _ => ev_iff.mp (e.mono fun e => by rw [e])

lemma diag {p : ℕ → Hy α → Prop} (h : ∀ n, Plateau (p n))
    (g : ∀ n : ℕ, ∃ x : Hy α, ∀ m ≤ n, p m x) :
    ∃ x : Hy α, ∀ n : ℕ, p n x := by
  choose f hf using h
  let t : Hy (ℕ → α → Prop) := fun n x => ∀ m ≤ n, ∀ k ≤ n, f m k x
  have ht (n : ℕ) : Ev (∃ x, ∀ i ≤ n, t i x) := by
    obtain ⟨x,hx⟩ := g n
    refine ev_exists.mpr ⟨x, ?_⟩
    have g' (m : ℕ) : Ev (m ≤ n → ∀ k ≤ n, f m k x) :=
      ev_imp.mpr fun h => ev_init ((hf _ x).mp (hx m (ev_const.mp h))) n
    filter_upwards [ev_init g' n] with _ h i hi m hm k hk using
      h m (hm.trans hi) (hm.trans hi) k (hk.trans hi)
  obtain ⟨x,hx⟩ := sat t ht
  exact ⟨x, fun m => (hf m x).mpr fun k =>
    (hx _).mono fun h => h m (le_max_left m k) k (le_max_right ..)⟩

lemma overspill {p : Hy ℕ → Prop} (h : Plateau p)
    (g : ∃ᶠ n : ℕ in atTop, p n) :
    ∃ n : Hy ℕ, Near atTop n ∧ p n := by
  have k (i : ℕ) : Plateau fun x : Hy ℕ => Ev (i ≤ x) ∧ p x :=
    and (ev fun x => i ≤ x) h
  obtain ⟨n,hn⟩ := diag k fun i => by
    obtain ⟨x,hx,hp⟩ := frequently_atTop.mp g i
    exact ⟨x, fun m hm => ⟨ev_const.mpr (hm.trans hx), hp⟩⟩
  exact ⟨n, near_atTop.mpr (fun i => (hn i).1), (hn 0).2⟩

private lemma longest (S : β → ℕ → Prop) [Nonempty β] (hS : ∀ y, Antitone (S y))
    (n : ℕ) : ∃ y, ∀ k ≤ n, (∃ z, S z k) → S y k := by
  induction n with
  | zero =>
    by_cases h : ∃ y, S y 0
    · obtain ⟨y,hy⟩ := h
      exact ⟨y, fun _ hk _ => hS y hk hy⟩
    exact ⟨Classical.ofNonempty, fun k hk hex => (h (by rwa [Nat.eq_zero_of_le_zero hk] at hex)).elim⟩
  | succ n ih =>
    by_cases h : ∃ y, S y (n+1)
    · obtain ⟨y,hy⟩ := h
      exact ⟨y, fun _ hk _ => hS y hk hy⟩
    obtain ⟨y,hy⟩ := ih
    refine ⟨y, fun k hk hex => ?_⟩
    rcases hk.eq_or_lt with rfl | hk
    · contradiction
    exact hy k (by omega) hex

/-- Internalize a selection satisfying a plateau everywhere that it is satisfiable. -/
lemma select [Nonempty β] {p : Hy α → Hy β → Prop}
    (h : Plateau (fun z : Hy (α × β) => p z.1 z.2)) :
    ∃ g : Hy (α → β), ∀ x : Hy α, (∃ y : Hy β, p x y) → p x (g x) := by
  obtain ⟨f,hf⟩ := h
  let S : Hy (α → β → ℕ → Prop) := fun x y n => ∀ k ≤ n, f k (x,y)
  have e : Ev (∃ g : α → β, ∀ x : α, ∀ n ≤ UIdx.index, (∃ y, S x y n) → S x (g x) n) :=
    .of_forall (Classical.skolem.mp fun x =>
      longest (S x) (fun _ _ _ hl hk _ hi => hk _ (hi.trans hl)) UIdx.index)
  obtain ⟨g,hg⟩ := ev_exists.mp e
  refine ⟨g, ?_⟩
  rintro x ⟨y,hy⟩
  apply (hf (x,g x)).mpr
  intro n
  filter_upwards [hg, ev_index n, ev_init ((hf (x,y)).mp hy) n] with _ hg hn hy
  exact hg x n hn ⟨y,hy⟩ n le_rfl

end Plateau

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
