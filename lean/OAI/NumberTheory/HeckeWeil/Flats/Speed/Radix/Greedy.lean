module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Expand

/-!
# A partial matching with sparse residuals

Given two masks of equal population, build a matching by scanning
edges of a rich graph. We always pick up a match when both ends
are in the masks and not taken yet. Not trying for low depth;
linear gate cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

section Fall

variable {n : ℕ}

def Fall (p : Fin (n + 1) → Prop) (e : Fin n) :=
  p e.castSucc ∧ ¬ p e.succ

lemma stay {p : Fin (n + 1) → Prop} (h : p 0) (g : ∀ e, ¬ Fall p e) :
    ∀ k, p k := Fin.induction h (fun e ih => by_contra (fun no => g e ⟨ih, no⟩))

lemma fall_unique {p : Fin (n + 1) → Prop} (hp : Antitone p) {e f : Fin n}
    (he : Fall p e) (hf : Fall p f) : e = f := by
  rcases lt_trichotomy e f with h | h | h
  · exact (he.2 (hp (h : e.succ ≤ f.castSucc) hf.1)).elim
  · exact h
  · exact (hf.2 (hp (h : f.succ ≤ e.castSucc) he.1)).elim

end Fall

variable {I : Type}

@[oom_inline] abbrev PairMask (I : Type) := (I → Prop) × (I → Prop)

/-- A matching on the indicated sides except for equally sparse residuals. -/
structure Almost (r : Link I I) (p : PairMask I) : Prop where
  matching : r.Matching
  dom : r.dom ≤ p.1
  ran : r.ran ≤ p.2
  eq : pop (fun i => p.1 i ∧ ¬ r.dom i) = pop (fun j => p.2 j ∧ ¬ r.ran j)
  few : pop (fun i => p.1 i ∧ ¬ r.dom i) ≤ sparse I

namespace Greedy
variable {n : ℕ} (s t : Fin n → I)

/-- Active flags: clear both upon match. -/
def flags (p : PairMask I) :=
  run n p fun e q =>
    (writeAt (s e) q.1 (q.1 (s e) ∧ ¬ q.2 (t e)),
     writeAt (t e) q.2 (q.2 (t e) ∧ ¬ q.1 (s e)))

/-- Picked edges of the matching. -/
def picked (p : PairMask I) : Fin n → Prop :=
  let u := flags s t p
  fun e => (u e.castSucc).1 (s e) ∧ (u e.castSucc).2 (t e)

lemma picked_gates [Finite I] :
    Gates (picked s t) (256 * n) := by
  unfold picked flags
  wire; oom

end Greedy

open Greedy

private lemma greedy_ok [Finite I] (s t : Fin (richSize I) → I)
    (hr : Rich fun e => (s e, t e)) (p : PairMask I) (hp : pop p.1 = pop p.2) :
    Almost (edge s t (picked s t p)) p := by
  let r := edge s t (picked s t p)
  let x i k := (flags s t p k).1 i
  let y j k := (flags s t p k).2 j
  have mx i : Antitone (x i) := by
    rw [Fin.antitone_iff_succ_le]
    intro e
    simp only [x, flags, run_succ, writeAt]
    split
    · subst i; exact And.left
    · exact le_rfl
  have my j : Antitone (y j) := by
    rw [Fin.antitone_iff_succ_le]
    intro e
    simp only [y, flags, run_succ, writeAt]
    split
    · subst j; exact And.left
    · exact le_rfl
  -- If picked, that endpoint flag falls (once!). Conversely
  -- falling implies picked, so missed positions stay active.
  have fx i e : Fall (x i) e ↔ picked s t p e ∧ s e = i := by
    by_cases h : i = s e
    · subst i
      simp only [Fall, x, picked, flags, run_succ, writeAt, ite_true]
      tauto
    simp [Fall, x, flags, run_succ, writeAt, h, Ne.symm h]
  have fy j e : Fall (y j) e ↔ picked s t p e ∧ t e = j := by
    by_cases h : j = t e
    · subst j
      simp only [Fall, y, picked, flags, run_succ, writeAt, ite_true]
      tauto
    simp [Fall, y, flags, run_succ, writeAt, h, Ne.symm h]
  have M : r.Matching := by
    constructor
    · rintro i j j' ⟨e, h, a, rfl⟩ ⟨f, g, b, rfl⟩
      exact congrArg t (fall_unique (mx i) ((fx _ _).2 ⟨h, a⟩) ((fx _ _).2 ⟨g, b⟩))
    · rintro i i' j ⟨e, h, rfl, a⟩ ⟨f, g, rfl, b⟩
      exact congrArg s (fall_unique (my j) ((fy _ _).2 ⟨h, a⟩) ((fy _ _).2 ⟨g, b⟩))
  have ha : r.dom ≤ p.1 := by
    rintro _ ⟨_, e, h, rfl, _⟩
    exact mx _ (Fin.zero_le e.castSucc) h.1
  have hb : r.ran ≤ p.2 := by
    rintro _ ⟨_, e, h, _, rfl⟩
    exact my _ (Fin.zero_le e.castSucc) h.2
  have eq : pop (fun i => p.1 i ∧ ¬ r.dom i) = pop (fun j => p.2 j ∧ ¬ r.ran j) := by
    have := pop_sdiff_add ha
    have := pop_sdiff_add hb
    have := M.pop
    omega
  refine ⟨M, ha, hb, eq, ?_⟩
  change pop (fun i => p.1 i ∧ ¬ r.dom i) ≤ _
  by_contra! big
  -- Some edge allegedly in the misses would have been picked.
  obtain ⟨e, ⟨a, c⟩, ⟨b, d⟩⟩ := hr _ _ big (big.trans_eq eq)
  apply c
  refine ⟨t e, e, ⟨stay (p := x _) a ?_ _, stay (p := y _) b ?_ _⟩, rfl, rfl⟩
  · intro f fall
    obtain ⟨h, g⟩ := (fx _ _).1 fall
    exact c ⟨_, f, h, g, rfl⟩
  · intro f fall
    obtain ⟨h, g⟩ := (fy _ _).1 fall
    exact d ⟨_, f, h, rfl, g⟩

/-- A fabric and circuit for almost matching masks. -/
lemma greedy [Finite I] :
    ∃ (f : Fabric I I) (pick : PairMask I → f.Knob),
      f.toll ≤ 2 ^ shield 600 * Nat.card I ∧
      Gates pick (2 ^ shield 600 * Nat.card I) ∧
      ∀ p, pop p.1 = pop p.2 → Almost (f.get (pick p)) p := by
  obtain ⟨edges, h⟩ := rich_exists (I := I)
  let s e := (edges e).1
  let t e := (edges e).2
  exact ⟨.edges s t, picked s t, by oom, (picked_gates s t).le (by oom), greedy_ok s t h⟩

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
