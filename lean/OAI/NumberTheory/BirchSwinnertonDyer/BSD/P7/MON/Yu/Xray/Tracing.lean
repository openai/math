module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray.Rays

/-!
# Exceptional checker: subsystem decision tree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray

/-!
A conservative list of candidates up to Weyl. We want it ordered (the next file
certifies that we can use that order to triangularize the leading contacts).
We don't even need that a listed candidate really is a subsystem.

This file defines necessary conditions `Leader` on bit strings of lexicographically
maximal subsystem representatives; the checker enumerates a superset.
-/

open scoped RealInnerProductSpace
open Classical

def move (b : Book) (l : List ℕ) (i : ℕ) : ℕ :=
  List.rec i (fun r _ t => b.perm r t) l

structure Leader (b : Book) (p : ℕ → Prop) : Prop where
  closed : ∀ {i j}, i < b.m → j < b.m → p i → p j → p (b.perm i j)
  spans : ∀ (f g : ℕ → ℕ), (∀ r < b.m, p r → b.dot r f = b.dot r g) →
    ∀ j < b.n, f j = g j
  lex : ∀ (l : List ℕ), (∀ r ∈ l, r < b.m) → ∀ i < b.m,
    (∀ j < i, p j → p (move b l j)) → p (move b l i) → p i

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {b : Book} {R S T : Finset V} (w : World b R)

variable {C : Type*}

/-- Greedy lexicographic maximum with a finite horizon. -/
lemma greedy (A : Set C) (hne : A.Nonempty) (p : C → ℕ → Prop) (m : ℕ) :
    ∃ x ∈ A, ∀ y ∈ A, ∀ i < m, (∀ j < i, p x j → p y j) → p y i → p x i := by
  induction m with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨x, hx, top⟩ := ih
    by_cases h : ∃ y ∈ A, (∀ j < m, p x j → p y j) ∧ p y m
    · obtain ⟨y, hy, he, hm⟩ := h
      refine ⟨y, hy, fun z hz i hi hz' hz'' => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt' | rfl
      · exact he i lt' (top z hz i lt' (fun j hj px =>
          hz' j hj (he j (hj.trans lt') px)) hz'')
      · exact hm
    · refine ⟨x, hx, fun y hy i hi he pm => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt' | rfl
      · exact top y hy i lt' he pm
      · exact (h ⟨y, hy, he, pm⟩).elim

def World.marks (S : Finset V) (r : ℕ) : Prop := w.ray r ∈ S


lemma World.play (l : List ℕ) (h : ∀ r ∈ l, r < b.m) :
    ∃ g ∈ W R, ∀ i < b.m, move b l i < b.m ∧ PM (g (w.ray i)) (w.ray (move b l i)) := by
  induction l with
  | nil =>
    exact ⟨1, (W R).one_mem, fun _ hi => ⟨hi, .inl rfl⟩⟩
  | cons r l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨g, hg, hm⟩ := ih h.2
    refine ⟨_, (W R).mul_mem (refl_mem (w.sound r h.1).1) hg, ?_⟩
    intro i hi
    obtain ⟨ht, hp⟩ := hm i hi
    exact ⟨w.valid.bound h.1 ht, (hp.map (refl (w.ray r))).trans (w.reflect h.1 ht)⟩

lemma World.leader [FiniteDimensional ℝ V] (h : Full R S) :
    ∃ T, Conj R S T ∧ Leader b (w.marks T) := by
  obtain ⟨T, c, htop⟩ := greedy {U | Conj R S U} ⟨S, conj_refl⟩ w.marks b.m
  change Conj R S T at c
  have ht := h.conj w.roots c
  refine ⟨T, c, ?_, ?_, ?_⟩
  · exact fun hi hj pi pj =>
      ((w.reflect hi hj).mem ht.roots).mp (ht.roots.reflect pi pj)
  · intro f g eq j hj
    obtain ⟨x, hx, dx⟩ := w.realize f
    obtain ⟨y, hy, dy⟩ := w.realize g
    have agree : ∀ v ∈ span T, ⟪v, x⟫ = ⟪v, y⟫ := by
      intro v hv
      change v ∈ Submodule.span ℝ (T : Set V) at hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨r, hr, p⟩ := w.exhaust v (ht.sub hv)
        have d := eq r hr ((p.mem ht.roots).mp hv)
        rcases p with rfl | rfl
        · rw [dx, dy, d]
        · rw [inner_neg_left, inner_neg_left, dx, dy, d]
      | zero => simp
      | add _ _ _ _ ih ih' => rw [inner_add_left, inner_add_left, ih, ih']
      | smul _ _ _ ih => rw [real_inner_smul_left, real_inner_smul_left, ih]
    rw [ht.spans] at agree
    have := agree _ (mem_span (w.shape.mem ⟨j, hj⟩))
    rwa [hx, hy, Nat.cast_inj] at this
  · intro l hl i hi ha hp
    obtain ⟨g, hg, hm⟩ := w.play l hl
    have hmove {j} (hj : j < b.m) (q : w.marks T (move b l j)) :
        w.marks (act g⁻¹ T) j :=
      mem_act.mpr ⟨_, ((hm j hj).2.mem ht.roots).mpr q, by simp⟩
    exact htop _ (c.trans ⟨_, (W R).inv_mem hg, rfl⟩) i hi
      (fun j hj q => hmove (hj.trans hi) (ha j hj q)) (hmove hi hp)

end

/-! ### Checker -/

-- Packed masks.
def bit (x i : ℕ) := !(Nat.beq (Nat.land 1 (Nat.shiftRight x i)) 0)
def put (x i : ℕ) := Nat.lor x (Nat.pow 2 i)

structure Index where
  length : ℕ
  entry : ℕ → ℕ

variable (b : Book) (d : Index)

/-- Positive and negative information stored as masks. -/
structure State where
  y : ℕ
  n : ℕ

/-- All possible leaders consistent with the state are listed. -/
def Cover (s : State) : Prop :=
  ∀ p, Leader b p →
    (∀ i, bit s.y i → p i) → (∀ i, bit s.n i → ¬p i) →
    ∃ a < d.length, ∀ i < b.m, p i ↔ bit (d.entry a) i

inductive Tree where
  | fork (i : ℕ) (yes no : Tree)
  | clash (i j : ℕ)
  | rise (i : ℕ) (l : List ℕ)
  | thin (j : ℕ) (f g : ℕ → ℕ)
  | leaf (a : ℕ)
  | jump

def checkClash (i j y n : ℕ) :=
  lt i b.m && lt j b.m && bit y i && bit y j && bit n (b.perm i j)

def checkRise (i : ℕ) (l : List ℕ) (y n : ℕ) :=
  (l.all fun r => lt r b.m) &&
  lt i b.m && bit n i && bit y (move b l i) &&
  every i fun j => bit n j || eqn (move b l j) j || bit y (move b l j)

def checkThin (j : ℕ) (f g : ℕ → ℕ) (_ n : ℕ) :=
  lt j b.n && !eqn (f j) (g j) &&
  every b.m fun r => bit n r || eqn (b.dot r f) (b.dot r g)

def checkLeaf (a y n : ℕ) :=
  lt a d.length && every b.m (fun r =>
    bif bit (d.entry a) r then bit y r else bit n r)

/-- `out` lists states left to other pages. -/
def check (out : List State) (t : Tree) : ℕ → ℕ → Bool :=
  Tree.rec
    (fun i _ _ yes no y n => yes (put y i) n && no y (put n i))
    (checkClash b)
    (checkRise b)
    (checkThin b)
    (checkLeaf b d)
    (fun y n => out.any fun s => eqn y s.y && eqn n s.n)
    t

inductive Covers : List State → Prop where
  | nil : Covers []
  | cons {s out} : Cover b d s → Covers out → Covers (s :: out)

variable {b d}

lemma Covers.get {out s} (h : Covers b d out) (hs : s ∈ out) : Cover b d s := by
  induction h with
  | nil => simp at hs
  | cons p _ ih =>
    rcases List.mem_cons.mp hs with rfl | h
    · exact p
    · exact ih h

lemma bit_iff (y j) : bit y j ↔ y.testBit j := by
  rw [bit, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, Nat.testBit, bne_iff_ne]
  rfl

lemma bit_put (y i j) : bit (put y i) j ↔ bit y j ∨ i = j := by
  rw [bit_iff, bit_iff]
  change (y ||| 2 ^ i).testBit j = true ↔ y.testBit j = true ∨ i = j
  simp [Nat.testBit_two_pow]

lemma check_sound {out} (rest : Covers b d out) (t : Tree) (y n : ℕ)
    (ok : check b d out t y n) :
    Cover b d ⟨y,n⟩ := by
  intro p lead hy hn
  change ∀ i, bit y i → p i at hy
  change ∀ i, bit n i → ¬p i at hn
  induction t generalizing y n with
  | fork i yt nt yes no =>
    change (check b d out yt (put y i) n && check b d out nt y (put n i)) = true at ok
    rw [Bool.and_eq_true] at ok
    by_cases h : p i
    · refine yes _ _ ok.1 ?_ hn
      intro j hj
      rcases (bit_put ..).mp hj with hj' | rfl
      · exact hy j hj'
      · exact h
    · refine no _ _ ok.2 hy ?_
      intro j hj
      rcases (bit_put ..).mp hj with hj' | rfl
      · exact hn j hj'
      · exact h
  | clash i j =>
    change checkClash b i j y n = true at ok
    simp only [checkClash, Bool.and_eq_true, lt_iff] at ok
    obtain ⟨⟨⟨⟨hi, hj⟩, pi⟩, pj⟩, neg⟩ := ok
    exact (hn _ neg (lead.closed hi hj (hy _ pi) (hy _ pj))).elim
  | rise i l =>
    change checkRise b i l y n = true at ok
    simp only [checkRise, Bool.and_eq_true, List.all_eq_true, every_iff,
      Bool.or_eq_true, lt_iff, eqn_iff] at ok
    obtain ⟨⟨⟨⟨hl, hi⟩, neg⟩, pos⟩, h⟩ := ok
    exfalso
    refine hn i neg (lead.lex l hl i hi ?_ (hy _ pos))
    intro j hj pj
    rcases h j hj with (neg' | eq) | pos'
    · exact (hn j neg' pj).elim
    · rwa [eq]
    · exact hy _ pos'
  | thin j f g =>
    change checkThin b j f g y n = true at ok
    simp only [checkThin, Bool.and_eq_true, every_iff, Bool.or_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, lt_iff, eqn_iff] at ok
    obtain ⟨⟨hj, ne⟩, h⟩ := ok
    exfalso
    refine ne (lead.spans f g ?_ j hj)
    intro r hr pr
    exact (h r hr).resolve_left (fun n' => hn r n' pr)
  | leaf a =>
    change checkLeaf b d a y n = true at ok
    simp only [checkLeaf, Bool.and_eq_true, every_iff, lt_iff] at ok
    refine ⟨a, ok.1, fun i hi => ?_⟩
    have := ok.2 i hi
    cases e : bit (d.entry a) i
    · rw [e] at this
      exact iff_of_false (hn i this) (by decide)
    · rw [e] at this
      exact iff_of_true (hy i this) rfl
  | jump =>
    change (out.any fun s => eqn y s.y && eqn n s.n) = true at ok
    simp only [List.any_eq_true, Bool.and_eq_true, eqn_iff] at ok
    obtain ⟨s, hs, rfl, rfl⟩ := ok
    exact rest.get hs p lead hy hn

structure Page where
  start : State
  out : List State
  tree : Tree

def Page.ok (f : Page) (b : Book) (d : Index) :=
  check b d f.out f.tree f.start.y f.start.n

theorem Page.close (f : Page) (h : f.ok b d) (rest : Covers b d f.out) :
    Cover b d f.start :=
  check_sound rest _ _ _ h

theorem Cover.entries (h : Cover b d ⟨0,0⟩) {p} (lead : Leader b p) :
    ∃ a < d.length, ∀ i < b.m, p i ↔ bit (d.entry a) i :=
  h p lead (by simp [bit_iff]) (by simp [bit_iff])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray
