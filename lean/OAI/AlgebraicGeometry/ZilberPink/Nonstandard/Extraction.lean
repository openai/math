module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Search
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Compactness


@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter

/-- Internal predicate symbol. Applied to `(n : ★ ℕ)` gives a predicate on numerals. -/
abbrev intPredicate [M : World] (P : ℕ → ℕ → Prop) (n k : ★ ℕ) : Prop :=
  ☆(P n k)

namespace Extraction

open Raw Core

abbrev N : Ctx := fun w => simple w ℕ

lemma ctx : HasCtx N := by
  intro p hp h
  have hc := ext_ok emp _ emp_ok (simple_ok emp ℕ)
  have hx := HasVal.last _ emp (fun w _ => N w) _ (HasVal.self _)
  filter_upwards [hc (fun w z => p w z.2)
    (Trace.Rel.pull hp hx) (fun z => h z.2)] with w hw x
  exact hw ⟨(),x⟩

lemma step_ok : HasVal N (fun w _ => N w) step :=
  operation_ok N ctx N (fun w _ => N w) _ _ _ (HasVal.self _) (simple_ok N ℕ)

lemma link (P : ℕ → ℕ → Prop) :
    ∃ q : Question Sym, ∀ᶠ w in World.sound, ∀ n k,
      ¬ w.raw.Has (q.deny n k) ↔ @intPredicate w P (num w n) (num w k) := by
  obtain ⟨z,hz⟩ := num_ok emp emp_ok 0
  obtain ⟨s,hs⟩ := step_ok
  obtain ⟨t,ht⟩ := predicate_has (fun w => both w (N w) (N w)) (fun x => P x.1 x.2)
  let q : Question Sym := ⟨z,s,t⟩

  refine ⟨q, ?_⟩
  filter_upwards [hz,hs,ht] with w hz hs ht n k
  have he (x y : w.raw.R) (i : ℕ) :
      w.raw.eval x y (q.num i) = (N w).enc (num w i) := by
    induction i with
    | zero => exact (hz ()).symm
    | succ i ih =>
      rw [Question.num, Model.eval, ih, num_succ]
      exact (hs _).symm
  simp only [Model.Has, Model.ClauseAt, Question.deny, Question.term, List.mem_singleton,
    forall_eq, List.not_mem_nil, false_and, exists_false, Model.eval, he, forall_const]
  exact not_not.trans (ht ⟨num w n,num w k⟩).symm

end Extraction

/-- There is a partial recursive function that finds a witness, halting on valid inputs. -/
def RecursiveWitness (valid : ℕ → Prop) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ f : ℕ → Part ℕ, Partrec f ∧
    (∀ n k, k ∈ f n → P n k) ∧
    ∀ n, valid n → (f n).Dom

lemma RecursiveWitness.computable {P : ℕ → ℕ → Prop} (h : RecursiveWitness (fun _ => True) P) :
    ∃ f, Computable f ∧ ∀ n, P n (f n) := by
  obtain ⟨g,hg,s,d⟩ := h
  refine ⟨_, hg.of_eq (fun n => Part.eq_some_iff.mpr ⟨d n trivial,rfl⟩),
    fun n => s n _ ⟨_,rfl⟩⟩

open Raw Compact in
/--
Extraction. It suffices to exhibit an arbitrary (not necessarily recursive)
sequence of candidate outputs such that in each sufficiently good world some entry works,
and along the sequence the success predicate is monotone.

The witness our search finds does not have to be from that sequence;
the search does not require access to the sequence!
-/
theorem recursive_witness (valid : ℕ → Prop) (P : ℕ → ℕ → Prop) (w : ℕ → ℕ → ℕ)
    (h : ∀ᵂ M, ∀ n : ℕ, valid n →
      (∃ i, intPredicate P n (w n i)) ∧ Monotone fun i => intPredicate P n (w n i)) :
    RecursiveWitness valid P := by
  obtain ⟨q,hq⟩ := Extraction.link P
  have key : ∀ᶠ u in World.good, ∀ n, valid n →
      (∃ i, ¬ u.raw.Has (q.deny n (w n i))) ∧ Monotone fun i => ¬ u.raw.Has (q.deny n (w n i)) := by
    filter_upwards [Arith.event,hq.filter_mono World.good_le,h] with u _ e hu
    simpa only [e, NumFacts.num_eq] using hu
  obtain ⟨B,hB⟩ := budget key
  obtain ⟨f,hf,s,d⟩ := q.search B.cs
  refine ⟨f,hf,?_,?_⟩
  · intro n k hk
    apply (World.std_of hq n k).mp
    intro bad
    exact s n k hk (Consistent.down.{9} ⟨standard,List.forall_mem_cons.mpr ⟨bad,B.std⟩⟩)
  · intro n hn
    obtain ⟨k,hk⟩ := single B _ (fun u hu => hB u hu n hn)
    exact d n ⟨w n k,hk⟩

/-- When we know a specific output for each valid input, working uniformly across worlds. -/
theorem recursive_out (valid : ℕ → Prop) (P : ℕ → ℕ → Prop) (w : ℕ → ℕ)
    (h : ∀ᵂ M, ∀ n : ℕ, valid n → intPredicate P n (w n)) :
    RecursiveWitness valid P := by
  apply recursive_witness valid P (fun n _ => w n)
  eventually M =>
  exact fun n hn => ⟨⟨0,‡h n hn⟩, monotone_const⟩

/-- When the success predicate is monotone in the second argument. -/
theorem recursive_bound (valid : ℕ → Prop) (P : ℕ → ℕ → Prop) (mono : ∀ n, Monotone (P n))
    (h : ∀ᵂ M, ∀ n : ℕ, valid n → ∃ k : ℕ, intPredicate P n k) :
    RecursiveWitness valid P := by
  apply recursive_witness valid P (fun _ k => k)
  eventually M =>
  intro n hn
  refine ⟨‡h n hn, ?_⟩
  intro i j hij
  change intPredicate P ↑n ↑i → intPredicate P ↑n ↑j
  transfer [show (i : ★ ℕ) ≤ j by exact_mod_cast hij]
  exact mono _ ‹_›

theorem computable_bound (P : ℕ → ℕ → Prop) (mono : ∀ n, Monotone (P n))
    (h : ∀ᵂ M, ∀ n : ℕ, ∃ k : ℕ, intPredicate P n k) :
    ∃ f, Computable f ∧ ∀ n, P n (f n) := by
  apply RecursiveWitness.computable
  apply recursive_bound _ _ mono
  eventually M =>
  exact fun n _ => ‡h n

/-- Reflection of an ordinary proposition. -/
theorem reflect_true {P : Prop} (h : ∀ᵂ M, ☆P) : P := by
  by_contra hn
  have h' : ∀ᵂ M, False := by
    eventually M =>
    have : ¬ ☆P := by transfer; exact hn
    exact this ‡h
  obtain ⟨_,ha,hf⟩ := (Arith.event.and h').exists
  exact hf

universe u

/--
Version with realizations `Z`. Here `E` absorbs the precondition:
if these data satisfy the hypothesis, then the estimate holds.
-/
theorem proof_search (valid : ℕ → Prop) {Z : Type u} [Core.Fits.{u}]
    (E : ℕ → Z → ℕ → Prop) (mono : ∀ n z, Monotone (E n z))
    (h : ∀ᵂ M, ∀ n : ℕ, valid n → ∀ z : ★ Z, ∃ k : ℕ,
      ☆(E ⬡(n : ★ ℕ) z ⬡(k : ★ ℕ))) :
    RecursiveWitness valid (fun n k => ∀ z, E n z k) := by
  apply recursive_bound
  · exact fun n _ _ hij hi z => mono n z hij (hi z)
  eventually M =>
  intro n hn
  by_contra! bad
  obtain ⟨z,hz⟩ : ∃ z : ★ Z, ∀ k : ℕ, ¬ ☆(E ⬡(n : ★ ℕ) z ⬡(k : ★ ℕ)) := by
    saturate
    intro s
    let b := s.sup id
    obtain ⟨z,hz⟩ : ∃ z : ★ Z, ¬ ☆(E ⬡(n : ★ ℕ) z ⬡(b : ★ ℕ)) := by
      transfer [bad b]; exact not_forall.mp ‹_›
    refine ⟨z, fun i hi hp => hz ?_⟩
    have hib : i ≤ b := Finset.le_sup (f := id) hi
    transfer [hp, show (i : ★ ℕ) ≤ b by exact_mod_cast hib]
    exact mono _ _ ‹_› hp
  obtain ⟨k,hk⟩ := ‡h n hn z
  exact hz k hk

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
