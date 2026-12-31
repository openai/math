module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Twist

/-!
# Leaf-first certificates for forests

P9 Frame API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

/-- Predicate on seams (licences to cut, oriented from the endpoint that pays). -/
abbrev Roads (S : Type) := ℕ → ℕ → S → Prop

/-- An oriented cut. -/
inductive Job (P S : Type)
  | tag (i : ℕ) (p : P)
  | edge (i j : ℕ) (x : S)

/-- A list of oriented cuts. -/
inductive Route (P S : Type)
  | nil
  | cons (c : Job P S) (l : Route P S)

variable {P S : Type}

namespace Job

def payer : Job P S → ℕ
  | tag i _ => i
  | edge i _ _ => i

@[simp] theorem payer_tag (i : ℕ) (p : P) : payer (tag (S := S) i p) = i := rfl
@[simp] theorem payer_edge (i j : ℕ) (x : S) : payer (edge (P := P) i j x) = i := rfl

def used : Job P S → Finset ℕ
  | tag i _ => {i}
  | edge i j _ => {i, j}

@[simp] theorem used_tag (i : ℕ) (p : P) : used (tag (S := S) i p) = {i} := rfl
@[simp] theorem used_edge (i j : ℕ) (x : S) : used (edge (P := P) i j x) = {i,j} := rfl

lemma payer_mem_used (c : Job P S) : c.payer ∈ c.used := by cases c <;> simp

variable [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S]

/-- Admissibility of a single cut. -/
def Legal (a : Roads S) : Job P S → Prop
  | tag _ p => 0 ≤ p
  | edge i j x => i ≠ j ∧ 0 ≤ x ∧ a i j x

@[simp] theorem legal_tag (a : Roads S) (i : ℕ) (p : P) : Legal a (tag i p) ↔ 0 ≤ p := Iff.rfl
@[simp] theorem legal_edge (a : Roads S) (i j : ℕ) (x : S) :
    Legal a (edge (P := P) i j x) ↔ i ≠ j ∧ 0 ≤ x ∧ a i j x := Iff.rfl

lemma Legal.mono {a b : Roads S} {c : Job P S} (h : c.Legal a) (hle : a ≤ b) :
    c.Legal b := by
  cases c
  · exact h
  · exact ⟨h.1, h.2.1, hle _ _ _ h.2.2⟩

variable [Turn S]

/-- The cut to perform. -/
def val : Job P S → Twist P S
  | tag i p => mark i p
  | edge i j x => seam i j x

omit [PartialOrder P] in
@[simp] theorem val_tag (i : ℕ) (p : P) : val (tag (S := S) i p) = mark i p := rfl

omit [PartialOrder P] in
@[simp] theorem val_edge (i j : ℕ) (x : S) : val (edge (P := P) i j x) = seam i j x := rfl

lemma Legal.nonneg {a : Roads S} {c : Job P S} (h : c.Legal a) : 0 ≤ c.val := by
  cases c
  · exact mark_nonneg.mpr h
  · exact seam_nonneg h.2.1

end Job

namespace Route

@[simp]
def jobs : Route P S → List (Job P S)
  | nil => []
  | cons c l => c :: l.jobs

@[simp]
def pay : Route P S → Finset ℕ
  | nil => ∅
  | cons c l => insert c.payer l.pay

@[simp]
def used : Route P S → Finset ℕ
  | nil => ∅
  | cons c l => c.used ∪ l.used

lemma pay_sub_used (l : Route P S) : l.pay ⊆ l.used := by
  induction l with
  | nil => exact Finset.Subset.rfl
  | cons c _ ih =>
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact Finset.mem_union_left _ c.payer_mem_used
    · exact Finset.mem_union_right _ (ih h)

lemma used_mono {k l : Route P S} (h : k.jobs ⊆ l.jobs) : k.used ⊆ l.used := by
  have aux (k : Route P S) (i : ℕ) : i ∈ k.used ↔ ∃ c ∈ k.jobs, i ∈ c.used := by
    induction k with
    | nil => simp
    | cons _ _ ih => simp [ih]
  intro i hi
  obtain ⟨c,hc,hi⟩ := (aux _ _).mp hi
  exact (aux _ _).mpr ⟨c,h hc,hi⟩

variable [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S]

/-- The first payer is a fresh leaf, and so on. Each cut is paid for by one
axis, and never imposes costs on a previous payer. -/
@[simp]
def Legal (a : Roads S) : Route P S → Prop
  | nil => True
  | cons c l => c.Legal a ∧ c.payer ∉ l.used ∧ l.Legal a

variable {a : Roads S} {l : Route P S}

lemma Legal.mono {b : Roads S} (h : l.Legal a) (hle : a ≤ b) : l.Legal b := by
  induction l with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1.mono hle,h.2.1,ih h.2.2⟩

lemma Legal.job (h : l.Legal a) {c : Job P S} (hc : c ∈ l.jobs) : c.Legal a := by
  induction l with
  | nil => simp at hc
  | cons _ _ ih =>
    rcases List.mem_cons.mp hc with rfl|hc
    · exact h.1
    · exact ih h.2.2 hc

lemma Legal.pay_card (h : l.Legal a) : l.pay.card = l.jobs.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [pay, Finset.card_insert_of_notMem (fun hx => h.2.1 (pay_sub_used _ hx)), ih h.2.2]
    rfl

variable [Turn S]

@[simp]
def cuts : Route P S → Set (Twist P S)
  | nil => ∅
  | cons c l => insert c.val l.cuts

omit [PartialOrder P] in
lemma mem_cuts {x : Twist P S} : x ∈ l.cuts ↔ ∃ c ∈ l.jobs, c.val = x := by
  induction l <;> simp [*, eq_comm (a := x)]

lemma Legal.nonneg (h : l.Legal a) {x : Twist P S} (hx : x ∈ l.cuts) : 0 ≤ x := by
  obtain ⟨_,hc,rfl⟩ := mem_cuts.mp hx
  exact (h.job hc).nonneg

omit [PartialOrder P] in
lemma cuts_finite (l : Route P S) : l.cuts.Finite := by
  induction l with
  | nil => exact Set.finite_empty
  | cons _ _ ih => exact ih.insert _

end Route

variable [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [Turn S]

/-- A forest of cuts. -/
def Forest (a : Roads S) (K : Set (Twist P S)) : Prop :=
  ∃ l : Route P S, l.Legal a ∧ l.cuts = K

/-- A set of unary marks. -/
def marks (T : Finset ℕ) (p : ℕ → P) : Set (Twist P S) :=
  {x | ∃ i ∈ T, mark i (p i) = x}


section
omit [PartialOrder P] [PartialOrder S] [Turn S]

@[simp]
lemma marks_empty (p : ℕ → P) : marks (S := S) ∅ p = ∅ := by ext; simp [marks]

@[simp]
lemma marks_insert (i : ℕ) (T : Finset ℕ) (p : ℕ → P) :
    marks (S := S) (insert i T) p = insert (mark i (p i)) (marks T p) := by
  ext d; simp [marks,eq_comm (a := d)]

@[simp]
lemma marks_singleton (i : ℕ) (p : ℕ → P) :
    marks (S := S) {i} p = {mark i (p i)} := by
  ext d; simp [marks,eq_comm (a := d)]

end

lemma exists_tags (a : Roads S) (T : Finset ℕ) (p : ℕ → P) (hp : ∀ i ∈ T, 0 ≤ p i) :
    ∃ l : Route P S, l.Legal a ∧ l.pay = T ∧ l.used = T ∧ l.cuts = marks T p := by
  induction T using Finset.induction_on with
  | empty => exact ⟨.nil, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨l,hl,h1,h2,h3⟩ := ih fun j hj => hp j (Finset.mem_insert_of_mem hj)
    exact ⟨.cons (.tag i (p i)) l, by simp [hl,h1,h2,h3,hp,hi]⟩

namespace Forest

variable {a : Roads S} {K : Set (Twist P S)}

lemma mono {b : Roads S} (h : Forest a K) (hle : a ≤ b) : Forest b K := by
  obtain ⟨l,hl,rfl⟩ := h
  exact ⟨l,hl.mono hle,rfl⟩

lemma nonneg (h : Forest a K) {x : Twist P S} (hx : x ∈ K) : 0 ≤ x := by
  obtain ⟨l,hl,rfl⟩ := h
  exact hl.nonneg hx

lemma finite (h : Forest a K) : K.Finite := by
  obtain ⟨l,-,rfl⟩ := h
  exact l.cuts_finite

lemma marks (a : Roads S) {T : Finset ℕ} {p : ℕ → P} (hp : ∀ i ∈ T, 0 ≤ p i) :
    Forest a (marks T p) := by
  obtain ⟨l,hl,-,-,hk⟩ := exists_tags a T p hp
  exact ⟨l,hl,hk⟩

end Forest

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
