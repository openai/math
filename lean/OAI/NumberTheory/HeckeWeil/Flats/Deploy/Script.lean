module

public import OAI.NumberTheory.HeckeWeil.Flats.TaskSpec

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Scale

variable (c : Scale)

-- A worker acts on `bankCount` banks in parallel, each a flat shelf
-- of `bankLen` chunks plus a script (sparse list of jobs).
@[oom_hint] def bankLen := 2 * c.maxInputs
@[oom_hint] def bankCount := c.pageCount * c.T / c.maxInputs + 1
@[oom_inline] abbrev Bank := Fin c.bankCount
@[oom_inline] abbrev Position := Fin c.bankLen
@[oom_inline] abbrev ReadAt := c.Position × Fin c.q
@[oom_inline] abbrev Shelf := c.ReadAt → Bool
@[oom_inline] abbrev Saved := c.TaskState × SignType
@[oom_inline] abbrev Script := c.Position → Option (c.Size × c.TaskKey)

variable {c}

namespace Script

-- Each job specifies chunk count via `Size`, starting at its position.
-- We give a semantics for *any* script, not requiring non-overlap etc.
def itemSize (i : Option (c.Size × c.TaskKey)) : ℕ :=
  i.elim 0 (fun p => p.1.val + 1)

def fits (s : c.Script) : Prop :=
  (∑ j, itemSize (s j)) ≤ c.bankLen

def move (j : c.Position) (i : c.Size) : c.Position :=
  if h : j.val + i.val < c.bankLen then ⟨_, h⟩ else j

def input (j : c.Position) (a : c.Size) (x : c.Shelf) : c.Size → Bits c.q :=
  fun i k => if i ≤ a then x (move j i, k) else false

def itemSign (d : c.Dictionary) (x : c.Shelf) (j : c.Position)
    (i : Option (c.Size × c.TaskKey)) : SignType :=
  i.elim 1 (fun p => (d p.1 p.2).eval (p.1.val + 1) (input j p.1 x))

/-- Result of executing the script. -/
def value (s : c.Script) (d : c.Dictionary) (x : c.Shelf) :=
  ∏ j, itemSign d x j (s j)

end Script

namespace Micro

def someRead : c.ReadAt := (⟨0, by oom⟩, ⟨0, by oom⟩)

/-- Each step may inspect one input bit. -/
structure BitOp (c : Scale) where
  ask : c.Saved → c.ReadAt
  act : c.Shelf → c.Saved → c.Saved
  congr (x y u) : x (ask u) = y (ask u) → act x u = act y u

def pureOp (f : c.Saved → c.Saved) : BitOp c :=
  ⟨fun _ => someRead, fun _ => f, by intros; rfl⟩

abbrev Program (c : Scale) := ℕ → BitOp c

def state (p : Program c) (x : c.Shelf) (u : c.Saved) : ℕ → c.Saved
  | 0 => u
  | t + 1 => (p t).act x (state p x u t)

variable {m n : ℕ}

/-- Execute a state update in exactly `n` steps; full non-uniformity in the steps. -/
def Can (n : ℕ) (f : c.Shelf → c.Saved → c.Saved) : Prop :=
  ∃ p : Program c, ∀ x u, state p x u n = f x u

lemma Can.rep (n : ℕ) (f : BitOp c) : Can n (fun x => (f.act x)^[n]) := by
  refine ⟨fun _ => f, fun x u => ?_⟩
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [state, ih, Function.iterate_succ_apply']

lemma Can.pure (f : c.Saved → c.Saved) : Can 1 (fun _ => f) :=
  rep 1 (pureOp f)

lemma Can.idle (n : ℕ) : Can (c := c) n (fun _ => id) := by
  have h := rep n (pureOp (c := c) id)
  simpa [pureOp] using h

lemma Can.chain {f g : c.Shelf → c.Saved → c.Saved}
    (hf : Can m f) (hg : Can n g) : Can (m + n) (fun x u => g x (f x u)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  let r := fun t => if t < m then p t else q (t - m)
  refine ⟨r, fun x u => ?_⟩
  dsimp only
  rw [← hq]
  suffices ∀ k, state r x u (m + k) = state q x (f x u) k from this _
  intro k; induction k with
  | zero =>
    rw [state, ← hp, Nat.add_zero]
    suffices ∀ k ≤ m, state r x u k = state p x u k from this _ le_rfl
    intro k; induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro h; rw [state, state, ih (by omega)]
      have : r k = p k := ite_eq_left h
      rw [this]
  | succ k ih =>
    rw [← Nat.add_assoc, state, state, ih]
    have : r (m + k) = q k := by simp [r]
    rw [this]

/-- Can tally a sign, using the `TaskState` part as scratch. -/
def Earn (n : ℕ) (v : c.Shelf → SignType) : Prop :=
  ∃ f, Can n f ∧ ∀ x u, (f x u).2 = u.2 * v x

lemma Earn.one (n : ℕ) : Earn (c := c) n (fun _ => 1) :=
  ⟨_, Can.idle n, by simp⟩

lemma Earn.mul {v w : c.Shelf → SignType} (h : Earn m v) (j : Earn n w) :
    Earn (m + n) (fun x => v x * w x) := by
  obtain ⟨_, f, h⟩ := h; obtain ⟨_, g, j⟩ := j
  exact ⟨_, f.chain g, fun x u => by simp [j, h, mul_assoc]⟩

lemma Earn.prod {ι : Type} (s : Finset ι) {v : ι → c.Shelf → SignType} {b : ι → ℕ}
    (h : ∀ i, Earn (b i) (v i)) :
    Earn (∑ i ∈ s, b i) (fun x => ∏ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Earn.one (c := c) 0
  | @insert i s hi ih => simpa [hi] using (h i).mul ih

lemma Earn.weaken {v : c.Shelf → SignType} (h : Earn m v) (e : m ≤ n) : Earn n v := by
  simpa [Nat.add_sub_of_le e] using h.mul (Earn.one (n - m))

open Script

def jobStep (p : c.Processor) (j : c.Position) (a : c.Size) : BitOp c where
  ask u := (p.query u.1).elim someRead (fun b => (move j b.1, b.2))
  act x u := (p.run (input j a x) u.1, u.2)
  congr x y u := by
    unfold Processor.run
    cases p.query u.1 <;> simp only [Option.elim_none, Option.elim_some, input]
    · intro; trivial
    · intro e; rw [e]

lemma item (d : c.Dictionary) (j : c.Position) (i : Option (c.Size × c.TaskKey)) :
    Earn (10 * itemSize i * c.q) (fun x => itemSign d x j i) := by
  rcases i with _ | ⟨a, k⟩
  · exact Earn.one _
  let p := d a k
  let n := 8 * (a.val + 1) * c.q
  let op := jobStep p j a
  refine Earn.weaken ⟨_, ((Can.pure (fun u => (p.start, u.2))).chain (Can.rep n op)).chain
    (Can.pure (fun u => (u.1, u.2 * p.finish u.1))), fun x u => ?_⟩ ?_
  · dsimp only
    have h (m) : (op.act x)^[m] (p.start, u.2) =
        ((p.run (input j a x))^[m] p.start, u.2) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        rfl
    rw [h]
    rfl
  · change 1 + (8 * (a.val + 1) * c.q) + 1 ≤ 10 * (a.val + 1) * c.q
    have : 1 ≤ (a.val + 1) * c.q := by oom
    rw [mul_assoc, mul_assoc]
    omega

lemma script {s : c.Script} (h : s.fits) (d : c.Dictionary) :
    Earn (10 * c.bankLen * c.q) (s.value d) :=
  Earn.weaken (Earn.prod univ (fun j => item d j (s j))) <| by
    rw [← sum_mul, ← mul_sum]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

def clean : c.Saved := (fun _ => false, 1)

/-- Every fitting script can be executed in the allotted time. -/
lemma findProgram (d : c.Dictionary) (hn : 10 * c.bankLen * c.q ≤ n) :
    ∃ b : c.Script → Program c, ∀ s, fits s → ∀ x, (state (b s) x clean n).2 = s.value d x := by
  suffices ∀ s : c.Script, ∃ p : Program c,
      fits s → ∀ x, (state p x clean n).2 = s.value d x from Classical.skolem.mp this
  intro s
  by_cases h : s.fits
  · obtain ⟨f, ⟨p, e⟩, h⟩ := (script h d).weaken hn
    refine ⟨p, fun _ x => ?_⟩
    rw [e, h]; exact one_mul _
  · exact ⟨fun _ => pureOp id, fun e => (h e).elim⟩

end OAI.NumberTheory.HeckeWeil.Flats.Scale.Micro
